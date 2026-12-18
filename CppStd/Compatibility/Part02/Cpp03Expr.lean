import CppStd.Compatibility.Part02.Diff
import CppStd.Compatibility.Part02.Cpp03Lex
import CppStd.Grammar
import CppStd.Lex.Token

/-!
# [diff.cpp03.expr]: differences from ISO C++03 in expressions
-/

namespace CppStd.Compatibility.Part02

/-! ## [diff.cpp03.expr]/1 ([conv.ptr]): only literals are integer null
pointer constants -/

/-- Constant expressions of the kind the example of [diff.cpp03.expr]/1
needs: integer literals, `a * b` and a non-type template parameter `N` of
type `int` whose value is known at the point of use. -/
inductive ConstExpr where
  /-- integer-literal. -/
  | lit (v : Int)
  /-- `a * b`. -/
  | mul (a b : ConstExpr)
  /-- a template parameter of type `int` ([temp.param]), with its value. -/
  | param (v : Int)
  deriving Repr, DecidableEq

/-- The value of the constant expression ([expr.const]). -/
def ConstExpr.value : ConstExpr → Int
  | .lit v => v
  | .mul a b => a.value * b.value
  | .param v => v

/-- Whether the expression *is* an integer literal with value zero (as
opposed to merely evaluating to zero). -/
def ConstExpr.isLiteralZero : ConstExpr → Bool
  | .lit 0 => true
  | _ => false

/-- [conv.ptr]: an integer null pointer constant is an integer *literal*
with value zero in this revision; in ISO C++03 it was any integer constant
expression evaluating to zero. -/
def isNullPointerConstant (lang : Lang) (e : ConstExpr) : Bool :=
  match lang with
  | .cpp03 => e.value == 0
  | _ => e.isLiteralZero

/-- The two overloads of the example: `#1: void f(void*)` and
`#2: void f(...)`. -/
inductive FOverload where
  | ptrVoid
  | ellipsis
  deriving Repr, DecidableEq, Inhabited

/-- The overload selected for `f(e)`: a null pointer constant converts to
`void*` by a pointer conversion, which beats the ellipsis ([over.ics.rank]);
an `int` prvalue that is not a null pointer constant has no conversion to
`void*`, so only `f(...)` is viable. -/
def selectF (lang : Lang) (e : ConstExpr) : FOverload :=
  if isNullPointerConstant lang e then .ptrVoid else .ellipsis

/- The example: inside `template<int N> void g()`, the call `f(0*N)` with
`N = 0` selected `#1` in ISO C++03 and selects `#2` here. -/
#guard selectF .cpp03 (.mul (.lit 0) (.param 0)) == .ptrVoid
#guard selectF .cpp (.mul (.lit 0) (.param 0)) == .ellipsis
#guard selectF .cpp (.lit 0) == .ptrVoid

/-- A literal `0` is a null pointer constant under both standards. -/
theorem selectF_literal_zero (lang : Lang) : selectF lang (.lit 0) = .ptrVoid := by
  simp [selectF, isNullPointerConstant]; cases lang <;> rfl

/-- Entry [diff.cpp03.expr]/1. Rationale: removing surprising interactions
with templates and constant expressions. -/
def cpp03ExprConvPtr : DiffEntry :=
  { label := "diff.cpp03.expr", affected := ["conv.ptr"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.expr]/2 ([expr.typeid]): evaluation of operands -/

/-- The value category of `C().b`, a member of a class prvalue
([basic.lval]): an rvalue (prvalue) in ISO C++03, which has no xvalues, and
an xvalue in this revision. -/
def memberOfTemporaryCategory (lang : Lang) : ValueCategory :=
  match lang with
  | .cpp03 => .prvalue
  | _ => .xvalue

/-- [expr.typeid]: the operand of `typeid` is evaluated only when it is a
glvalue of polymorphic class type. In ISO C++03 only lvalues counted, so an
xvalue operand (e.g. `C().b`) was unevaluated; here it is evaluated. -/
def typeidOperandEvaluated (lang : Lang) (vc : ValueCategory) (polymorphic : Bool) : Bool :=
  polymorphic &&
    (match lang with
    | .cpp03 => vc == .lvalue
    | _ => vc.isGlvalue)

/- The example: `typeid(C().b)` with polymorphic `B`. -/
#guard typeidOperandEvaluated .cpp03 (memberOfTemporaryCategory .cpp03) true == false
#guard typeidOperandEvaluated .cpp (memberOfTemporaryCategory .cpp) true == true

/-- An lvalue of polymorphic type is evaluated under both standards; a
prvalue or non-polymorphic operand under neither. -/
theorem typeidOperandEvaluated_lvalue (lang : Lang) (poly : Bool) :
    typeidOperandEvaluated lang .lvalue poly = poly := by
  cases lang <;> simp [typeidOperandEvaluated, ValueCategory.isGlvalue]
/-- A prvalue operand of `typeid` is never evaluated in either standard. -/
theorem typeidOperandEvaluated_prvalue (lang : Lang) (poly : Bool) :
    typeidOperandEvaluated lang .prvalue poly = false := by
  cases lang <;> simp [typeidOperandEvaluated, ValueCategory.isGlvalue]

/-- Entry [diff.cpp03.expr]/2. Rationale: introduce additional expression
value categories. -/
def cpp03ExprTypeid : DiffEntry :=
  { label := "diff.cpp03.expr", affected := ["expr.typeid"], effect := .semanticsChanged }

/-! ## [diff.cpp03.expr]/3 ([expr.mul]): rounding of `/` and `%` -/

/-- [expr.mul]/4 in this revision: the quotient is truncated towards zero:
the magnitude of the quotient is the magnitude of the dividend divided by
that of the divisor and its sign is the product of theirs. -/
def cppDiv : Int → Int → Int
  | .ofNat n, .ofNat k => .ofNat (n / k)
  | .ofNat n, .negSucc k => -(.ofNat (n / (k + 1)))
  | .negSucc n, .ofNat k => -(.ofNat ((n + 1) / k))
  | .negSucc n, .negSucc k => .ofNat ((n + 1) / (k + 1))

/-- [expr.mul]/4: `a%b` is `a - (a/b)*b`. -/
def cppMod (a b : Int) : Int := a - b * cppDiv a b

/-- The identity `(a/b)*b + a%b == a` of [expr.mul]/4. -/
theorem cppDiv_mul_add_cppMod (a b : Int) : cppDiv a b * b + cppMod a b = a := by
  rw [cppMod, Int.mul_comm]
  omega

/-- The remainder is the dividend minus the product of divisor and quotient. -/
theorem cppMod_eq (a b : Int) : cppMod a b = a - b * cppDiv a b := rfl

/-- The remainder of a nonpositive dividend by a positive divisor is
nonpositive: it has the sign of the dividend unless it is zero. -/
theorem ofNatMul (k q : Nat) : Int.ofNat k * Int.ofNat q = Int.ofNat (k * q) := rfl

/-- Auxiliary: the `Nat` cast into `Int` is `Int.ofNat` (used to unfold literals). -/
theorem ofNatCast (n : Nat) : Int.ofNat n = (n : Int) := rfl

/-- The remainder of a nonpositive dividend by a positive divisor is
nonpositive ([expr.mul]/4: the sign of `(a/b)*b + a%b` equals `a%b`). -/
theorem cppMod_nonpos : ∀ {a b : Int}, a ≤ 0 → 0 < b → cppMod a b ≤ 0 := by
  intro a b ha hb
  match a, b, ha, hb with
  | .negSucc n, .ofNat k, ha, hb =>
    show Int.negSucc n - Int.ofNat k * -Int.ofNat ((n + 1) / k) ≤ 0
    have hn : (Int.negSucc n : Int) = -((n : Int) + 1) := rfl
    have hprod : Int.ofNat k * -(Int.ofNat ((n + 1) / k)) =
        -(((k * ((n + 1) / k) : Nat) : Int)) := by rw [Int.mul_neg, ofNatMul, ofNatCast]
    rw [hprod, hn]
    have h : (((k * ((n + 1) / k) : Nat) : Int)) ≤ (((n + 1 : Nat) : Int)) :=
      Int.ofNat_le.mpr (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    have h2 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
    omega
  | .ofNat n, .ofNat k, ha, hb =>
    show Int.ofNat n - Int.ofNat k * Int.ofNat (n / k) ≤ 0
    rw [ofNatCast] at ha
    have := Int.natCast_nonneg n
    have h0 : n = 0 := by omega
    subst h0
    rw [Nat.zero_div]
    simp
  | .ofNat n, .negSucc k, ha, hb => simp at hb
  | .negSucc n, .negSucc k, ha, hb => simp at hb

/-- The remainder of a nonnegative dividend by a positive divisor is
nonnegative. -/
theorem cppMod_nonneg : ∀ {a b : Int}, 0 ≤ a → 0 < b → 0 ≤ cppMod a b := by
  intro a b ha hb
  match a, b, ha, hb with
  | .ofNat n, .ofNat k, ha, hb =>
    show 0 ≤ Int.ofNat n - Int.ofNat k * Int.ofNat (n / k)
    have hm : Int.ofNat k * Int.ofNat (n / k) = (((k * (n / k) : Nat) : Int)) := by
      rw [ofNatMul, ofNatCast]
    rw [ofNatCast (n : Nat), hm]
    have h : (((k * (n / k) : Nat) : Int)) ≤ (n : Int) :=
      Int.ofNat_le.mpr (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    omega
  | .negSucc n, .ofNat k, ha, hb =>
    exact absurd ha (by simp)

/- Example ([diff.cpp03.expr]/3): ISO C++03 allowed `-7/2` to be `-3` or
`-4`; here it is `-3`, and `-7%2` is `-1`. -/
#guard cppDiv (-7) 2 == -3
#guard cppMod (-7) 2 == -1
#guard cppDiv 7 2 == 3 && cppMod 7 2 == 1
#guard cppDiv (-8) 2 == -4 && cppMod (-8) 2 == 0

/-- Rounding towards negative infinity, the other ISO C++03 choice
([expr.mul] there: implementation-defined), gives a different quotient. -/
def divFloor (a b : Int) : Int :=
  cppDiv a b - if cppMod a b != 0 && ((a < 0) != (b < 0)) then 1 else 0

#guard divFloor (-7) 2 == -4
#guard divFloor 7 2 == 3

/-- Entry [diff.cpp03.expr]/3. Rationale: increase portability, C99
compatibility. -/
def cpp03ExprMul : DiffEntry :=
  { label := "diff.cpp03.expr", affected := ["expr.mul"], effect := .semanticsChanged }

/-! ## [diff.cpp03.expr]/4 ([expr.log.and]): `&&` in a type-name -/

/-- The alternatives of `ptr-operator` under the two standards: `&&`
(rvalue reference) is a pointer-like operator only in this revision. -/
def ptrOperatorAlternatives (lang : Lang) : List (List CppStd.Grammar.Sym) :=
  if lang == .cpp then [[.t "*"], [.t "&"], [.t "&&"]] else [[.t "*"], [.t "&"]]

/-- The grammar consisting of the `ptr-operator` rule of [dcl.ptr]. -/
def ptrOperatorGrammar (lang : Lang) : CppStd.Grammar.Grammar :=
  [⟨"ptr-operator", "dcl.ptr", ptrOperatorAlternatives lang⟩]

/-- The grammar's single rule, as a membership fact. -/
theorem ptrOperatorGrammar_mem (lang : Lang) (r : CppStd.Grammar.Rule) :
    r ∈ ptrOperatorGrammar lang ↔ r = ⟨"ptr-operator", "dcl.ptr", ptrOperatorAlternatives lang⟩ := by
  simp [ptrOperatorGrammar]

/-- A single terminal symbol derives exactly its own spelling. -/
theorem derivesSeq_single_t {g : CppStd.Grammar.Grammar} {interp : String → List String → Prop}
    (s : String) {w : List String} (h : CppStd.Grammar.DerivesSeq g interp [.t s] w) :
    w = [s] := by
  cases h with
  | cons h1 hrest => cases h1; cases hrest; rfl

/-- A single terminal symbol `s` cannot derive the word `["&&"]` unless
`s` is `&&`. -/
theorem derivesSeq_single_t_ne {g : CppStd.Grammar.Grammar} {interp : String → List String → Prop}
    (s : String) (h : s ≠ "&&") (hseq : CppStd.Grammar.DerivesSeq g interp [.t s] ["&&"]) :
    False := by
  have := derivesSeq_single_t s hseq
  simp only [List.cons.injEq, and_true] at this
  exact h this.symm

/-- `&&` derives `ptr-operator` exactly in this revision. -/
theorem derives_ptrOperator_and_iff (lang : Lang) (interp : String → List String → Prop) :
    CppStd.Grammar.Derives (ptrOperatorGrammar lang) interp (.nt "ptr-operator") ["&&"]
      ↔ lang = .cpp := by
  constructor
  · intro h
    cases h with
    | @nt n r alt w hr hname halt hseq =>
      have hr' := (ptrOperatorGrammar_mem lang r).mp hr
      rw [hr', ptrOperatorAlternatives] at halt
      split at halt
      · rename_i hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false] at halt
        rcases halt with rfl | rfl | rfl
        · exact (derivesSeq_single_t_ne "*" (by decide) hseq).elim
        · exact (derivesSeq_single_t_ne "&" (by decide) hseq).elim
        · simp at hcond; exact hcond
      · rename_i hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false] at halt
        rcases halt with rfl | rfl
        · exact (derivesSeq_single_t_ne "*" (by decide) hseq).elim
        · exact (derivesSeq_single_t_ne "&" (by decide) hseq).elim
  · intro h
    subst h
    have hin : (⟨"ptr-operator", "dcl.ptr", [[.t "*"], [.t "&"], [.t "&&"]]⟩ :
        CppStd.Grammar.Rule) ∈ ptrOperatorGrammar .cpp := by
      apply (ptrOperatorGrammar_mem .cpp _).mpr; rfl
    exact CppStd.Grammar.Derives.nt hin rfl (by decide) (.cons (.t "&&") .nil)

/-- Outcome of parsing `new` followed by the token sequence after it. -/
inductive NewExprResult where
  /-- Parsed as `(new T) && operand`: the value of the `bool` expression
  (a non-null pointer converts to `true`). -/
  | boolExpression (value : Bool)
  /-- Parsed as `new (T && declarator-id)`: `T &&` is the type-id and the
  next token names the declarator. -/
  | declarator (name : String)
  /-- `T &&` is the longest type-id and the following token cannot be a
  declarator-id (it is a keyword). -/
  | illFormed
  deriving Repr, DecidableEq

/-- Tokens of the examples after `new`: a type-specifier `int`, then
`&& false`. -/
def newIntAndFalse : List String := ["int", "&&", "false"]

/-- [expr.new]: the type-id of a new-expression is the longest
type-specifier-seq followed by an optional declarator part ([intro.syntax]/2
maximal munch). ISO C++03 has no `&&` pointer operator, so the type-id is
`int` and `&& false` continues the expression; here `int &&` is the type-id
and `false` would have to be a declarator-id, which a keyword cannot be. -/
def parseNewExpr (lang : Lang) (toks : List String) : NewExprResult :=
  match toks with
  | [_t, "&&", rest] =>
    if lang == .cpp then
      if rest ∈ CppStd.Lex.keywords then .illFormed else .declarator rest
    else .boolExpression (isTruthyAfterAnd rest)
  | _ => .boolExpression true
where
  /-- `&& false` yields `false`, `&& true` yields the left operand's truth
  (a pointer is `true`). -/
  isTruthyAfterAnd (s : String) : Bool := s != "false"

/- The example: `new int && false` was `false` in ISO C++03 and is
ill-formed here. -/
#guard parseNewExpr .cpp03 newIntAndFalse == .boolExpression false
#guard parseNewExpr .cpp newIntAndFalse == .illFormed

/-- Entry [diff.cpp03.expr]/4. Rationale: required for new features. -/
def cpp03ExprLogAnd : DiffEntry :=
  { label := "diff.cpp03.expr", affected := ["expr.log.and"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.expr]/5 ([expr.cond]): fewer copies in the conditional
operator -/

/-- [expr.cond]: in ISO C++03 the operands of `?:` were rvalues, so a class
member of a temporary (`BB().b`) was copied by the lvalue-to-rvalue
conversion before the conditional; here such an xvalue is used directly and
the copy is elided. The count is the number of extra copies of the operand. -/
def conditionalExtraCopies (lang : Lang) (operand : ValueCategory) : Nat :=
  match lang with
  | .cpp03 => if operand == .prvalue then 1 else 0
  | _ => 0

/- The example: `true ? BB().b : DD().d`. -/
#guard conditionalExtraCopies .cpp03 (memberOfTemporaryCategory .cpp03) == 1
#guard conditionalExtraCopies .cpp (memberOfTemporaryCategory .cpp) == 0

/-- No extra copies are ever made in this revision. -/
theorem conditionalExtraCopies_cpp (vc : ValueCategory) : conditionalExtraCopies .cpp vc = 0 := rfl

/-- Entry [diff.cpp03.expr]/5. Rationale: introduce additional expression
value categories. -/
def cpp03ExprCond : DiffEntry :=
  { label := "diff.cpp03.expr", affected := ["expr.cond"], effect := .semanticsChanged }

/-- All entries of [diff.cpp03.expr]. -/
def cpp03ExprEntries : List DiffEntry :=
  [cpp03ExprConvPtr, cpp03ExprTypeid, cpp03ExprMul, cpp03ExprLogAnd, cpp03ExprCond]

end CppStd.Compatibility.Part02

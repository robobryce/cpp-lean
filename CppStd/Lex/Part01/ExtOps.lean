import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Integer
import CppStd.Lex.Token
import CppStd.Lex.Part01.Ccon
import CppStd.Lex.Part01.Ext
import CppStd.Lex.Part01.Fcon
import CppStd.Lex.Part01.Ppnumber
import CppStd.Lex.Part01.StringUnits

/-!
# [lex.ext] Literal operators

The declarations that unqualified lookup finds for `operator ""X` ([over.literal])
as data, and the form of the call a user-defined literal is treated as,
computed from them.
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-! ## Declarations found by lookup -/

/-- [temp.arg.nontype]: the kind of constant template parameter of a
literal operator template for which a string literal can be a
template-argument. -/
inductive ConstTemplateParam where
  /-- A pointer to const `Char`: the literal's array decays to a pointer. -/
  | pointer (elem : Fundamental)
  /-- An array of `n` const `Char`: the bound must equal the literal's. -/
  | array (elem : Fundamental) (n : Nat)
  /-- A class type (or reference to one): the literal is converted;
  well-formedness of that conversion is owned by [temp.arg.nontype] and
  [over.literal]. -/
  | class_
  deriving Repr, DecidableEq

/-- [lex.ext]/5: whether `str`, a string literal whose array has element
type `elem` and size `n` (including the terminating null), is a
well-formed template-argument for the parameter. -/
def ConstTemplateParam.accepts (elem : Fundamental) (n : Nat) : ConstTemplateParam → Bool
  | .pointer e => e == elem
  | .array e m => e == elem && m == n
  | .class_ => true

/-- [over.literal]: a declaration found by unqualified lookup for
`literal-operator-id`. -/
inductive LiteralOperatorDecl where
  /-- `operator ""X(T)`: a literal operator whose only parameter has type
  `T` (`unsigned long long` or `long double` for numeric literals, the type
  of `ch` for character literals). -/
  | operator (T : Fundamental)
  /-- A raw literal operator `operator ""X(const Char*)`. -/
  | raw (elem : Fundamental)
  /-- A numeric literal operator template
  `template <char...> X operator ""X()`. -/
  | numericTemplate
  /-- A literal operator template with a constant template parameter. -/
  | stringTemplate (param : ConstTemplateParam)
  /-- A string literal operator `operator ""X(const Char*, size_t)`. -/
  | stringOperator (elem : Fundamental)
  deriving Repr, DecidableEq

/-- A literal operator whose only parameter has type `T`. -/
def isOperatorWith (T : Fundamental) (d : LiteralOperatorDecl) : Bool := d == .operator T

/-- A raw literal operator. -/
def isRawDecl (d : LiteralOperatorDecl) : Bool :=
  match d with | .raw _ => true | _ => false

/-- A numeric literal operator template. -/
def isNumericTemplateDecl (d : LiteralOperatorDecl) : Bool := d == .numericTemplate

/-- A literal operator template with a constant template parameter. -/
def isStringTemplateDecl (d : LiteralOperatorDecl) : Bool :=
  match d with | .stringTemplate _ => true | _ => false

/-- A literal operator with parameter type `unsigned long long` or
`long double`. -/
def isNumericOperatorDecl (d : LiteralOperatorDecl) : Bool :=
  d == .operator .unsignedLongLong || d == .operator .longDouble

/-- [lex.ext]/3, /4, /6: `S` contains a literal operator whose only
parameter has type `T`. -/
def hasOperatorWith (T : Fundamental) (S : List LiteralOperatorDecl) : Bool := S.any (isOperatorWith T)

/-- [lex.ext]/3, /4: `S` contains a raw literal operator. -/
def hasRaw (S : List LiteralOperatorDecl) : Bool := S.any isRawDecl

/-- [lex.ext]/3, /4: `S` contains a numeric literal operator template. -/
def hasNumericTemplate (S : List LiteralOperatorDecl) : Bool := S.any isNumericTemplateDecl

/-- [lex.ext]/5: `S` contains a literal operator template with a constant
template parameter for which `str` is a well-formed template-argument. -/
def hasStringTemplateFor (elem : Fundamental) (n : Nat) (S : List LiteralOperatorDecl) : Bool :=
  S.any fun
    | .stringTemplate p => p.accepts elem n
    | _ => false

/-- [over.literal]/5: `S` contains a string literal operator whose first
parameter has element type `elem`. -/
def hasStringOperatorFor (elem : Fundamental) (S : List LiteralOperatorDecl) : Bool :=
  S.any (· == .stringOperator elem)

theorem countP_pos_iff_any {α : Type} (p : α → Bool) (cs : List α) :
    0 < cs.countP p ↔ cs.any p = true := by
  induction cs with
  | nil => simp
  | cons a cs ih => simp

theorem any_or {α : Type} (p q : α → Bool) (cs : List α) :
    cs.any (fun d => p d || q d) = (cs.any p || cs.any q) := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [ih, Bool.or_assoc, Bool.or_left_comm]

/-- The `decide`d test on a count, as the `any` predicate. -/
theorem decide_countP_pos {α : Type} (p : α → Bool) (cs : List α) :
    (decide (0 < cs.countP p)) = cs.any p := by
  by_cases h : 0 < cs.countP p
  · have := (countP_pos_iff_any p cs).mp h
    simp [h, this]
  · have hany : cs.any p = false := by
      cases hc : cs.any p with
      | true => exact absurd ((countP_pos_iff_any p cs).mpr hc) h
      | false => rfl
    simp [h, hany]

/-- The test that a count is zero, as the negation of the `any` predicate. -/
theorem countP_zero_eq_not_any {α : Type} (p : α → Bool) (cs : List α) :
    (cs.countP p == 0) = !cs.any p := by
  cases hc : cs.any p with
  | true =>
      have : 0 < cs.countP p := (countP_pos_iff_any p cs).mpr hc
      simp [Nat.ne_of_gt this, hc] <;> exact hc
  | false =>
      have hn : ¬ 0 < cs.countP p := fun hp => absurd ((countP_pos_iff_any p cs).mp hp) (by simp [hc])
      have h0 : cs.countP p = 0 := Nat.le_zero.mp (Nat.not_lt.mp hn)
      simp [h0, hc] <;> exact hc

/-- [lex.ext]/3, /4: `S` contains a literal operator with parameter type
`unsigned long long` or `long double`. -/
def hasNumericOperator (S : List LiteralOperatorDecl) : Bool := S.any isNumericOperatorDecl

theorem hasNumericOperator_iff (S : List LiteralOperatorDecl) :
    hasNumericOperator S = (hasOperatorWith .unsignedLongLong S || hasOperatorWith .longDouble S) := by
  simp only [hasNumericOperator, hasOperatorWith]
  rw [show S.any isNumericOperatorDecl = S.any (fun d => d == .operator .unsignedLongLong || d == .operator .longDouble) from rfl]
  exact any_or _ _ S

/-- The set `S` of declarations found by lookup, as the counts the existing
`LiteralOperatorSet` records. -/
def LiteralOperatorSet.ofDecls (X : String) (S : List LiteralOperatorDecl) : LiteralOperatorSet X where
  numeric := S.countP isNumericOperatorDecl
  raw := S.countP isRawDecl
  template := S.countP isNumericTemplateDecl
  stringTemplate := S.countP isStringTemplateDecl

theorem LiteralOperatorSet.ofDecls_numeric (X : String) (S : List LiteralOperatorDecl) :
    (0 < (LiteralOperatorSet.ofDecls X S).numeric) ↔ hasNumericOperator S = true := by
  simp only [LiteralOperatorSet.ofDecls, hasNumericOperator]
  exact countP_pos_iff_any isNumericOperatorDecl S

theorem LiteralOperatorSet.ofDecls_raw (X : String) (S : List LiteralOperatorDecl) :
    (decide (0 < (LiteralOperatorSet.ofDecls X S).raw)) = hasRaw S := by
  simp only [LiteralOperatorSet.ofDecls, hasRaw]
  exact decide_countP_pos isRawDecl S

theorem LiteralOperatorSet.ofDecls_template (X : String) (S : List LiteralOperatorDecl) :
    (decide (0 < (LiteralOperatorSet.ofDecls X S).template)) = hasNumericTemplate S := by
  simp only [LiteralOperatorSet.ofDecls, hasNumericTemplate]
  exact decide_countP_pos isNumericTemplateDecl S

theorem LiteralOperatorSet.ofDecls_template_zero (X : String) (S : List LiteralOperatorDecl) :
    ((LiteralOperatorSet.ofDecls X S).template == 0) = !hasNumericTemplate S := by
  simp only [LiteralOperatorSet.ofDecls, countP_zero_eq_not_any, hasNumericTemplate]

theorem LiteralOperatorSet.ofDecls_raw_zero (X : String) (S : List LiteralOperatorDecl) :
    ((LiteralOperatorSet.ofDecls X S).raw == 0) = !hasRaw S := by
  simp only [LiteralOperatorSet.ofDecls, countP_zero_eq_not_any, hasRaw]

theorem LiteralOperatorSet.ofDecls_numeric_pos (X : String) (S : List LiteralOperatorDecl) :
    (decide (0 < (LiteralOperatorSet.ofDecls X S).numeric)) = hasNumericOperator S := by
  simp only [LiteralOperatorSet.ofDecls, hasNumericOperator]
  exact decide_countP_pos isNumericOperatorDecl S

theorem LiteralOperatorSet.ofDecls_stringTemplate_pos (X : String) (S : List LiteralOperatorDecl) :
    (decide (0 < (LiteralOperatorSet.ofDecls X S).stringTemplate)) = S.any isStringTemplateDecl := by
  simp only [LiteralOperatorSet.ofDecls]
  exact decide_countP_pos isStringTemplateDecl S

/-- [lex.ext]/2: `S` shall not be empty, for a literal operator set computed
from declarations. -/
theorem LiteralOperatorSet.ofDecls_nonempty_iff (X : String) (S : List LiteralOperatorDecl) :
    (LiteralOperatorSet.ofDecls X S).nonempty = true ↔
      (hasNumericOperator S || hasRaw S || hasNumericTemplate S || S.any isStringTemplateDecl) = true := by
  simp only [LiteralOperatorSet.nonempty]
  rw [LiteralOperatorSet.ofDecls_numeric_pos X S, LiteralOperatorSet.ofDecls_raw X S,
    LiteralOperatorSet.ofDecls_template X S, LiteralOperatorSet.ofDecls_stringTemplate_pos X S]

/-! ## The form of the call -/

/-- The form of the call a user-defined literal is treated as
([lex.ext]/3–/6). -/
inductive LiteralCall where
  /-- `operator ""X(n)` with the argument spelling. -/
  | numeric (arg : String)
  /-- `operator ""X("n")`: the source character sequence. -/
  | raw (spelling : String)
  /-- `operator ""X<'c₁', …, 'cₖ'>()`. -/
  | template (chars : List TChar)
  /-- `operator ""X<str>()`. -/
  | stringTemplate (str : String)
  /-- `operator ""X(str, len)`. -/
  | stringWithLength (str : String) (len : Nat)
  /-- `operator ""X(ch)`. -/
  | character (ch : CharLiteral)
  deriving Repr, DecidableEq

/-- The call form an `UdCall` denotes; `.illFormed` is the absence of a form. -/
def UdCall.agreeOption : UdCall → Option LiteralCall
  | .numeric a => some (.numeric a)
  | .raw s => some (.raw s)
  | .template cs => some (.template cs)
  | .stringWithLength s n => some (.stringWithLength s n)
  | .character ch => some (.character ch)
  | .illFormed => none

/-- [lex.ext]/3: a user-defined integer literal `n``_X` is treated as the
call `operator ""X(nULL)` if `S` contains a literal operator with parameter
type `unsigned long long`; otherwise `S` shall contain a raw literal
operator or a numeric literal operator template but not both, and `L` is
treated as `operator ""X("n")` or as `operator ""X<'c₁', …, 'cₖ'>()` where
`n` is the source character sequence `c₁…cₖ`. `none` if these requirements
fail. -/
def integerCall (n : String) (S : List LiteralOperatorDecl) : Option LiteralCall :=
  if hasOperatorWith .unsignedLongLong S then some (.numeric (n ++ "ULL"))
  else if hasRaw S && hasNumericTemplate S then none
  else if hasRaw S then some (.raw n)
  else if hasNumericTemplate S then some (.template n.toList)
  else none

/-- [lex.ext]/4: likewise for a user-defined floating-point literal `f``_X`,
with `long double` and `operator ""X(fL)`. -/
def floatCall (f : String) (S : List LiteralOperatorDecl) : Option LiteralCall :=
  if hasOperatorWith .longDouble S then some (.numeric (f ++ "L"))
  else if hasRaw S && hasNumericTemplate S then none
  else if hasRaw S then some (.raw f)
  else if hasNumericTemplate S then some (.template f.toList)
  else none

/-- The choice between the raw and the template form from the counts of
raw operators and numeric templates in `S`. -/
def rawOrTemplate (S : List LiteralOperatorDecl) (n : List TChar) : Option LiteralCall :=
  if hasRaw S && hasNumericTemplate S then none
  else if hasRaw S then some (.raw (String.ofList n))
  else if hasNumericTemplate S then some (.template n)
  else none

/-- [lex.ext]/3, /4: the existing count-based computation chooses the
numeric form whenever `S` has any numeric operator, and otherwise makes the
raw/template choice that `rawOrTemplate` computes. -/
theorem rawOrTemplate_eq_call (n : String) (l : IntegerLiteral) (X : String) (S : List LiteralOperatorDecl) :
    (UdLiteralKind.call l X (LiteralOperatorSet.ofDecls X S) n).agreeOption
      = (if hasNumericOperator S then some (.numeric (n ++ "ULL")) else rawOrTemplate S n.toList) := by
  simp only [UdLiteralKind.call, UdCall.agreeOption, rawOrTemplate, hasRaw, hasNumericTemplate,
    hasNumericOperator, LiteralOperatorSet.ofDecls_raw, LiteralOperatorSet.ofDecls_template,
    LiteralOperatorSet.ofDecls_template_zero, LiteralOperatorSet.ofDecls_raw_zero,
    LiteralOperatorSet.ofDecls_numeric_pos, LiteralOperatorSet.ofDecls_numeric]
  by_cases h1 : S.any isNumericOperatorDecl = true
  · by_cases h2 : S.any isRawDecl = true
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]
  · by_cases h2 : S.any isRawDecl = true
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]

/-- [lex.ext]/4: the same for the existing floating-point computation. -/
theorem rawOrTemplate_eq_floatCall (f : String) (X : String) (S : List LiteralOperatorDecl) :
    (UdLiteralKind.floatCall f X (LiteralOperatorSet.ofDecls X S)).agreeOption
      = (if hasNumericOperator S then some (.numeric (f ++ "L")) else rawOrTemplate S f.toList) := by
  simp only [UdLiteralKind.floatCall, UdCall.agreeOption, rawOrTemplate, hasRaw, hasNumericTemplate,
    hasNumericOperator, LiteralOperatorSet.ofDecls_raw, LiteralOperatorSet.ofDecls_template,
    LiteralOperatorSet.ofDecls_template_zero, LiteralOperatorSet.ofDecls_raw_zero,
    LiteralOperatorSet.ofDecls_numeric_pos, LiteralOperatorSet.ofDecls_numeric]
  by_cases h1 : S.any isNumericOperatorDecl = true
  · by_cases h2 : S.any isRawDecl = true
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]
  · by_cases h2 : S.any isRawDecl = true
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]
    · by_cases h3 : S.any isNumericTemplateDecl = true <;> simp [h1, h2, h3]

/-- [lex.ext]/3: the existing computation from counts in `S` agrees with
`integerCall` whenever a `long double` operator in `S` is accompanied by an
`unsigned long long` operator (the existing computation accepts any numeric
operator for integer literals; the draft requires `unsigned long long`). -/
theorem integerCall_eq_call (n : String) (l : IntegerLiteral) (X : String) (S : List LiteralOperatorDecl)
    (hld : hasOperatorWith .longDouble S → hasOperatorWith .unsignedLongLong S) :
    (UdLiteralKind.call l X (LiteralOperatorSet.ofDecls X S) n).agreeOption = integerCall n S := by
  rw [rawOrTemplate_eq_call n l X S]
  simp only [integerCall, hasNumericOperator_iff, rawOrTemplate]
  cases h1 : hasOperatorWith .unsignedLongLong S with
  | true =>
      have h2 : hasOperatorWith .longDouble S = true → hasOperatorWith .unsignedLongLong S = true := hld
      cases hl : hasOperatorWith .longDouble S with
      | true => rw [h2 hl] at h1; simp [h1]
      | false => simp [h1, hl]
  | false =>
      have hl : hasOperatorWith .longDouble S = false := by
        cases hl : hasOperatorWith .longDouble S with
        | true => rw [hld hl] at h1; simp at h1
        | false => rfl
      simp [h1, hl]

/-- [lex.ext]/4: likewise for floating-point literals, with the roles of
the two numeric operator types exchanged. -/
theorem floatCall_eq_floatCall (f : String) (X : String) (S : List LiteralOperatorDecl)
    (hull : hasOperatorWith .unsignedLongLong S → hasOperatorWith .longDouble S) :
    (UdLiteralKind.floatCall f X (LiteralOperatorSet.ofDecls X S)).agreeOption = floatCall f S := by
  rw [rawOrTemplate_eq_floatCall f X S]
  simp only [floatCall, hasNumericOperator_iff, rawOrTemplate]
  cases h1 : hasOperatorWith .longDouble S with
  | true =>
      cases hl : hasOperatorWith .unsignedLongLong S with
      | true => simp [h1, hl]
      | false => simp [h1, hl]
  | false =>
      have hl : hasOperatorWith .unsignedLongLong S = false := by
        cases hl : hasOperatorWith .unsignedLongLong S with
        | true => rw [hull hl] at h1; simp at h1
        | false => rfl
      simp [h1, hl]

/-- [lex.ext]/3: the draft's rule is sharper than the existing count-based
computation: with only a `long double` operator, `12_w` is not
`operator ""_w(12ULL)`; the raw/template rule applies and `S` contains
neither, so the program is ill-formed. -/
theorem integerCall_sharper_than_call :
    (UdLiteralKind.call ⟨.decimal, 12, ⟨false, .none⟩⟩ "_w"
      (LiteralOperatorSet.ofDecls "_w" [.operator .longDouble]) "12").agreeOption
      = some (.numeric "12ULL")
    ∧ integerCall "12" [.operator .longDouble] = none := by
  decide

/-- [lex.ext]/3, /4: both `operator ""X(nULL)`-style and raw/template
operators present: the numeric operator wins. -/
theorem integerCall_numeric_wins (n : String) (S : List LiteralOperatorDecl) (h : hasOperatorWith .unsignedLongLong S) :
    integerCall n S = some (.numeric (n ++ "ULL")) := by
  simp only [integerCall, h, if_true]

/-- [lex.ext]/3, /4: `S` contains a raw literal operator and a numeric
literal operator template but no `unsigned long long` operator: the program
is ill-formed. -/
theorem integerCall_both_illFormed (n : String) (S : List LiteralOperatorDecl)
    (h₁ : ¬ hasOperatorWith .unsignedLongLong S) (h₂ : hasRaw S) (h₃ : hasNumericTemplate S) :
    integerCall n S = none := by
  simp only [integerCall, h₁, if_false, h₂, h₃, Bool.and_true, if_true]
  rfl

/-- [lex.ext]/3, /4: `S` contains neither kind: the program is ill-formed. -/
theorem integerCall_none (n : String) (S : List LiteralOperatorDecl)
    (h₁ : ¬ hasOperatorWith .unsignedLongLong S) (h₂ : ¬ hasRaw S) (h₃ : ¬ hasNumericTemplate S) :
    integerCall n S = none := by
  simp [integerCall, h₁, h₂, h₃]

/-! ## String and character literals -/

/-- [lex.ext]/5: `str`, the literal without its `ud-suffix`, spelled with
its encoding prefix and quotes. -/
def StringLiteral.sourceSpelling (l : StringLiteral) : String :=
  (match l.encPrefix with
    | .none => "" | .L => "L" | .u8 => "u8" | .u => "u" | .U => "U")
  ++ (if l.raw then
        "R\"" ++ String.ofList l.delimiter ++ "(" ++ String.ofList l.chars ++ ")" ++ String.ofList l.delimiter ++ "\""
      else "\"" ++ String.ofList l.chars ++ "\"")

#guard (lit "u\"one\"").sourceSpelling = "u\"one\""
#guard (lit "\"two\"").sourceSpelling = "\"two\""
#guard (lit "R\"(a)\"").sourceSpelling = "R\"(a)\""

/-- [lex.ext]/5: the form of the call a user-defined string literal
`str``_X` is treated as: `operator ""X<str>()` if `S` contains a literal
operator template with a constant template parameter for which `str` is a
well-formed template-argument; otherwise `operator ""X(str, len)`, where
`len` is the number of code units of `str` excluding the terminating null. -/
def stringCall (I : Implementation) (T : ElementTypes I) (U : UnicodeData) (C : CharsetImpl)
    (l : StringLiteral) (E : StringEncoding (C.encodeWith l.encPrefix)) (S : List LiteralOperatorDecl) :
    Option LiteralCall :=
  let str := l.sourceSpelling
  match StringLiteral.unitCount I T U C l E with
  | none => none
  | some n =>
      if hasStringTemplateFor l.encPrefix.charType n S then some (.stringTemplate str)
      else some (.stringWithLength str (n - 1))

/-- [lex.ext]/5: the form `operator ""X(str, len)` resolves only if `S`
contains a string literal operator whose parameter has the literal's
element type ([over.literal]/5). -/
def stringCallApplicable (l : StringLiteral) (S : List LiteralOperatorDecl) : Bool :=
  hasStringTemplateFor l.encPrefix.charType 0 S || hasStringOperatorFor l.encPrefix.charType S

/-- [lex.ext]/6: `S` shall contain a literal operator whose only parameter
has the type of `ch`; `L` is treated as `operator ""X(ch)`. -/
def characterCall (ch : CharLiteral) (S : List LiteralOperatorDecl) : Option LiteralCall :=
  if hasOperatorWith ch.type S then some (.character ch) else none

theorem characterCall_none (ch : CharLiteral) (S : List LiteralOperatorDecl)
    (h : ¬ hasOperatorWith ch.type S) : characterCall ch S = none := by
  simp [characterCall, h]

/-! ## The example of [lex.ext]/7 -/

/-- The declarations of the example. -/
def exampleS : List LiteralOperatorDecl :=
  [.operator .longDouble, .stringOperator .char16T, .raw .char]

/-- [lex.ext]/7 example: `1.2_w` calls `operator ""_w(1.2L)`. -/
theorem example_float_call : floatCall "1.2" exampleS = some (.numeric "1.2L") := by
  decide

/-- [lex.ext]/7 example: `u"one"_w` calls `operator ""_w(u"one", 3)`. -/
theorem example_string_call :
    (lit "u\"one\"").unitCount latin1Impl latin1ElementTypes asciiUnicode codepointCharset
        (LiteralEncoding.stateless utf16LiteralEncoding) = some 4
    ∧ stringCall latin1Impl latin1ElementTypes asciiUnicode codepointCharset (lit "u\"one\"")
        (LiteralEncoding.stateless utf16LiteralEncoding) exampleS
      = some (.stringWithLength "u\"one\"" 3) := by
  decide

/-- [lex.ext]/7 example: `12_w` calls `operator ""_w("12")`. -/
theorem example_int_call : integerCall "12" exampleS = some (.raw "12") := by
  decide

/-- [lex.ext]/7 example: `"two"_w` is an error: it is treated as a call
`operator ""_w("two", 3)`, and `S` contains no string literal operator or
literal operator template that accepts a `const char*` argument. -/
theorem example_no_operator_computed :
    stringCall latin1Impl latin1ElementTypes asciiUnicode codepointCharset (lit "\"two\"") cpStateless exampleS
      = some (.stringWithLength "\"two\"" 3)
    ∧ stringCallApplicable (lit "\"two\"") exampleS = false := by
  decide

/-- Adding a string literal operator for `char` makes `"two"_w` call it. -/
theorem example_string_operator_added :
    stringCallApplicable (lit "\"two\"") (exampleS ++ [.stringOperator .char]) = true := by
  decide

/-- Adding a literal operator template `template <const char* S>
operator ""_w()` makes `"two"_w` a call `operator ""_w<"two">()`: the
template form is preferred over `(str, len)`. -/
theorem example_string_template_added :
    stringCall latin1Impl latin1ElementTypes asciiUnicode codepointCharset (lit "\"two\"") cpStateless
        (exampleS ++ [.stringOperator .char, .stringTemplate (.pointer .char)])
      = some (.stringTemplate "\"two\"") := by
  decide

/-- A template parameter `const char16_t[N]` does not accept an ordinary
literal, and `const char[3]` does not accept `"two"` whose array has 4
elements. -/
theorem template_argument_mismatch :
    (ConstTemplateParam.array .char16T 4).accepts .char 4 = false
    ∧ (ConstTemplateParam.array .char 3).accepts .char 4 = false
    ∧ (ConstTemplateParam.array .char 4).accepts .char 4 = true
    ∧ stringCall latin1Impl latin1ElementTypes asciiUnicode codepointCharset (lit "\"two\"") cpStateless
        [.stringTemplate (.array .char 3), .stringOperator .char]
      = some (.stringWithLength "\"two\"" 3) := by
  decide

/-! ## The longest sequence preceding a `ud-suffix` -/

/-- Whether `pre` is an integer-literal or a floating-point literal in its
entirety. -/
def isNumericLiteralBody (pre : List TChar) : Bool :=
  (parseIntegerLiteral (String.ofList pre)).isSome || (parseFloatLiteral pre).map (fun r => r.2.isEmpty) == some true

/-- All ways to split a token into a prefix and a suffix, longest prefix
first. -/
def tokenSplits (cs : List TChar) : List (List TChar × List TChar) :=
  ((List.range (cs.length + 1)).map fun k => (cs.take k, cs.drop k)).reverse

/-- [lex.ext]/1: a token that is not itself an integer or floating-point
literal is a user-defined integer or floating-point literal when the longest
prefix that could match the preceding non-terminal is followed by an
identifier, the `ud-suffix`; `none` if the token is another literal kind or
is not a user-defined literal. -/
def udNumericSplit (U : UnicodeData) (cs : List TChar) : Option (List TChar × List TChar) :=
  if isNumericLiteralBody cs then none
  else (tokenSplits cs).find? fun (pre, suf) => isNumericLiteralBody pre && isIdentifierSyntax U suf

/-- [lex.ext]/1 example: `123_km` is a user-defined literal with the
non-terminal `123`; `12LL` is an integer-literal, not a user-defined literal. -/
theorem example_ud_split :
    udNumericSplit asciiUnicode "123_km".toList = some (("123".toList, "_km".toList))
    ∧ udNumericSplit asciiUnicode "12LL".toList = none := by
  decide

/-- [lex.ext]/1: the longest sequence is taken: in `12LL_km` the
non-terminal is `12LL`, in `0x1e_w` it is `0x1e` (the digit `e` belongs to
the hexadecimal literal, not to the suffix). -/
theorem example_ud_split_longest :
    udNumericSplit asciiUnicode "12LL_km".toList = some (("12LL".toList, "_km".toList))
    ∧ udNumericSplit asciiUnicode "0x1e_w".toList = some (("0x1e".toList, "_w".toList)) := by
  decide

/-- [lex.ext]/1: the prefix and suffix of a user-defined numeric literal
reconstitute the token, and the suffix is an identifier. -/
theorem udNumericSplit_suffix (U : UnicodeData) (cs pre suf : List TChar)
    (h : udNumericSplit U cs = some (pre, suf)) : isIdentifierSyntax U suf = true := by
  simp only [udNumericSplit, h] at *
  split at h
  · exact absurd h (by simp)
  · have hb := List.find?_some h
    exact (Bool.and_eq_true .. |>.mp hb).2

end CppStd.Lex.Part01

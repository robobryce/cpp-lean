import CppStd.Core

/-!
# [concepts.general], [concepts.equality]: equality preservation
-/

namespace CppStd.Concepts.Part01
open CppStd

/-! ## [concepts.general] -/

/-- [concepts.general]/2, Table [tab:concepts.summary]: one row of the
library summary table: subclause label, its title, and the header (if any). -/
structure SummaryRow where
  subclause : String
  title : String
  header : Option String
  deriving Repr, DecidableEq

/-- [concepts.general]/2, Table [tab:concepts.summary] "Fundamental concepts
library summary". -/
def conceptsSummary : List SummaryRow :=
  [ ⟨"concepts.equality", "Equality preservation", none⟩,
    ⟨"concepts.lang", "Language-related concepts", some "<concepts>"⟩,
    ⟨"concepts.compare", "Comparison concepts", none⟩,
    ⟨"concepts.object", "Object concepts", none⟩,
    ⟨"concepts.callable", "Callable concepts", none⟩ ]

#guard conceptsSummary.length = 5
#guard (conceptsSummary.filterMap (·.header)) = ["<concepts>"]

/-! ## [concepts.equality]/1: operands -/

/-- A fragment of the expression grammar ([expr]) sufficient to state
[concepts.equality]: *id-expression*s, invocations of `std::move`,
`std::forward` and `std::declval`, and other (unary / binary) expressions.
`declval` records whether its type argument is `const` and its reference
kind. -/
inductive Expr where
  /-- [expr.prim.id] *id-expression*. -/
  | id (name : String)
  /-- [forward] `std::move(e)`. -/
  | move (e : Expr)
  /-- [forward] `std::forward<T>(e)`. -/
  | forward (e : Expr)
  /-- [declval] `std::declval<T>()`. -/
  | declval (isConst : Bool) (ref : Option RefKind)
  /-- Any other expression with one subexpression. -/
  | unary (op : String) (e : Expr)
  /-- Any other expression with two subexpressions. -/
  | binary (op : String) (l r : Expr)
  deriving Repr, DecidableEq, Inhabited

namespace Expr

/-- [concepts.equality]/1: an expression that includes only an
*id-expression* and invocations of `std::move`, `std::forward` and
`std::declval`. -/
def isOperandShaped : Expr → Bool
  | .id _ => true
  | .move e => e.isOperandShaped
  | .forward e => e.isOperandShaped
  | .declval .. => true
  | .unary .. => false
  | .binary .. => false

/-- [concepts.equality]/1: the operands of an expression are the *largest*
subexpressions that include only an *id-expression* and invocations of
`std::move`, `std::forward`, `std::declval`. -/
def operands : Expr → List Expr
  | .id n => [.id n]
  | .declval c r => [.declval c r]
  | .move e => if e.isOperandShaped then [.move e] else e.operands
  | .forward e => if e.isOperandShaped then [.forward e] else e.operands
  | .unary _ e => e.operands
  | .binary _ l r => l.operands ++ r.operands

/-- [concepts.equality]/1: every operand has the operand shape (the operands really are
subexpressions of the kind described in [concepts.equality]/1). -/
theorem operands_shaped (e : Expr) : ∀ o ∈ e.operands, o.isOperandShaped = true := by
  induction e with
  | id n => intro o h; simp [operands] at h; subst h; rfl
  | declval c r => intro o h; simp [operands] at h; subst h; rfl
  | move e ih =>
    intro o h; unfold operands at h; split at h
    · simp at h; subst h; simpa [isOperandShaped]
    · exact ih o h
  | forward e ih =>
    intro o h; unfold operands at h; split at h
    · simp at h; subst h; simpa [isOperandShaped]
    · exact ih o h
  | unary _ e ih => intro o h; exact ih o h
  | binary _ l r ihl ihr =>
    intro o h; simp [operands] at h
    cases h with
    | inl h => exact ihl o h
    | inr h => exact ihr o h

/-- [concepts.equality]/1, maximality: an expression of operand shape is its own single operand. -/
theorem operands_of_shaped (e : Expr) (h : e.isOperandShaped = true) : e.operands = [e] := by
  cases e <;> simp_all [operands, isOperandShaped]

end Expr

/-- [concepts.equality]/1, example: the operands of `a = std::move(b)` are
`a` and `std::move(b)`. -/
example : (Expr.binary "=" (.id "a") (.move (.id "b"))).operands
    = [.id "a", .move (.id "b")] := by decide

/-! ## [concepts.equality]/1–3: equality preservation, domain, stability -/

/-- [concepts.equality]/1–2: the abstract meaning of an expression. Its
*inputs* are (the values of) its operands, of type `In`; its *output* is its
result (type `Res`) together with the (final values of the) operands, of
which the modified ones may differ from the inputs. `domain` is the set of
input values for which the expression is required to be well-defined
(/2); `post i o` holds when evaluating on inputs `i` may produce output
`o`. -/
structure Evaluation (In Res : Type) where
  domain : In → Prop
  post : In → Res × In → Prop

/-- [concepts.equality]/1: the "equal" of [concepts.equality] when it is plain identity of abstract
values (used for the draft's examples). -/
def eqSetoid (α : Type) : Setoid α := ⟨Eq, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩

namespace Evaluation
variable {In Res : Type}

/-- [concepts.equality]/2: the expression is well-defined on its domain. -/
def WellDefined (e : Evaluation In Res) : Prop :=
  ∀ i, e.domain i → ∃ o, e.post i o

/-- [concepts.equality]/1: an expression is *equality-preserving* if, given
equal inputs (in its domain, /2), the expression results in equal outputs:
equal results and equal final operand values. `≈` is the notion "equal" on
the value domains. -/
def EqualityPreserving [Setoid In] [Setoid Res] (e : Evaluation In Res) : Prop :=
  ∀ i₁ i₂, e.domain i₁ → e.domain i₂ → i₁ ≈ i₂ →
    ∀ o₁ o₂, e.post i₁ o₁ → e.post i₂ o₂ → o₁.1 ≈ o₂.1 ∧ o₁.2 ≈ o₂.2

/-- [concepts.equality]/5: an expression *modifies* an input (the part of the
inputs selected by `π`) if it may alter its value in a manner observable to
equality-preserving expressions, i.e. up to "equal". -/
def Modifies {α : Type} [Setoid α] (π : In → α) (e : Evaluation In Res) : Prop :=
  ∃ i o, e.domain i ∧ e.post i o ∧ ¬ π o.2 ≈ π i

/-- [concepts.equality]/5: the expression does not modify the input selected
by `π` ("required to not be modified"). -/
def NonModifying {α : Type} [Setoid α] (π : In → α) (e : Evaluation In Res) : Prop :=
  ∀ i o, e.domain i → e.post i o → π o.2 ≈ π i

/-- [concepts.equality]/5: non-modifying is the negation of modifying. -/
theorem nonModifying_iff_not_modifies {α : Type} [Setoid α] (π : In → α)
    (e : Evaluation In Res) : NonModifying π e ↔ ¬ Modifies π e := by
  constructor
  · intro h ⟨i, o, hd, hp, hn⟩; exact hn (h i o hd hp)
  · intro h i o hd hp
    apply Classical.byContradiction
    intro hn; exact h ⟨i, o, hd, hp, hn⟩

/-- [concepts.equality]/1: a deterministic expression over value domains whose "equal" is identity
is equality-preserving. -/
theorem equalityPreserving_of_functional (e : Evaluation In Res)
    (h : ∀ i o₁ o₂, e.post i o₁ → e.post i o₂ → o₁ = o₂) :
    @EqualityPreserving In Res (eqSetoid In) (eqSetoid Res) e := by
  intro i₁ i₂ _ _ hi o₁ o₂ h₁ h₂
  have hi : i₁ = i₂ := hi
  subst hi
  have := h i₁ o₁ o₂ h₁ h₂
  subst this
  exact ⟨rfl, rfl⟩

end Evaluation

/-- [concepts.equality]/3: the setting in which stability is stated. `State`
is the program state; `inputs s` are the current values of the expression's
input objects; `step s explicit s'` is any activity between two evaluations,
flagged with whether it is an explicit modification of those input objects. -/
structure World (In : Type) where
  State : Type
  inputs : State → In
  step : State → Bool → State → Prop

/-- [concepts.equality]/3: `s'` is reachable from `s` without any explicit
intervening modification of the input objects. -/
inductive World.Quiet {In : Type} (W : World In) : W.State → W.State → Prop where
  | refl (s : W.State) : W.Quiet s s
  | step {s s' s'' : W.State} : W.Quiet s s' → W.step s' false s'' → W.Quiet s s''

/-- [concepts.equality]/3: an expression is *stable* if two evaluations of it
with the same input objects have equal outputs absent any explicit
intervening modification of those input objects. -/
def Evaluation.Stable {In Res : Type} [Setoid In] [Setoid Res] (W : World In)
    (e : Evaluation In Res) : Prop :=
  ∀ s s', W.Quiet s s' → e.domain (W.inputs s) → e.domain (W.inputs s') →
    ∀ o o', e.post (W.inputs s) o → e.post (W.inputs s') o' → o.1 ≈ o'.1 ∧ o.2 ≈ o'.2

/-- [concepts.equality]/3, note: stability "effectively forbids spontaneous
changes to an object". Conversely, in a world where non-explicit steps leave
the input objects equal, every equality-preserving expression is stable. -/
theorem Evaluation.stable_of_no_spontaneous_change {In Res : Type} [Setoid In] [Setoid Res]
    (W : World In) (e : Evaluation In Res)
    (hW : ∀ s s', W.step s false s' → W.inputs s ≈ W.inputs s')
    (he : e.EqualityPreserving) : e.Stable W := by
  have hq : ∀ s s', W.Quiet s s' → W.inputs s ≈ W.inputs s' := by
    intro s s' h
    induction h with
    | refl => exact Setoid.refl _
    | step _ hs ih => exact Setoid.trans ih (hW _ _ hs)
  intro s s' h hd hd' o o' ho ho'
  exact he _ _ hd hd' (hq s s' h) o o' ho ho'

/-- [concepts.equality]/3: an expression required to be equality-preserving
is required to be both equality-preserving and stable. -/
structure Evaluation.RequiredEqualityPreserving {In Res : Type} [Setoid In] [Setoid Res]
    (W : World In) (e : Evaluation In Res) : Prop where
  preserving : e.EqualityPreserving
  stable : e.Stable W

/-- [concepts.equality]/2, example: integer division `a / b`; its domain
excludes `b = 0`; it modifies neither operand. -/
def intDivision : Evaluation (Int × Int) Int where
  domain i := i.2 ≠ 0
  post i o := o = (i.1 / i.2, i)

/-- [concepts.equality]/2, example: not all input values are in the domain of
`a / b` ... -/
example : ¬ intDivision.domain (1, 0) := by simp [intDivision]

/-- [concepts.equality]/2, example: ... which does not preclude `a / b` being
equality-preserving. -/
example : @Evaluation.EqualityPreserving _ _ (eqSetoid _) (eqSetoid _) intDivision :=
  Evaluation.equalityPreserving_of_functional _ (by
    intro i o₁ o₂ h₁ h₂; simp [intDivision] at h₁ h₂; rw [h₁, h₂])

/-- [concepts.equality]/2: `a / b` is well-defined on its domain. -/
example : intDivision.WellDefined := fun _ _ => ⟨_, rfl⟩

/-! ## [concepts.equality]/4–5: the notational conventions of requires-expressions -/

/-- [concepts.equality]/4: an expression declared in a *requires-expression*
of the library clauses, with whether it carries the comment "not required to
be equality-preserving". -/
structure DeclaredExpr where
  expr : Expr
  notRequiredEqualityPreserving : Bool := false
  deriving Repr, DecidableEq

/-- [concepts.equality]/4: expressions declared in a *requires-expression*
are required to be equality-preserving, except those annotated with "not
required to be equality-preserving" (which may be, but need not be). -/
def DeclaredExpr.requiredEqualityPreserving (d : DeclaredExpr) : Bool :=
  !d.notRequiredEqualityPreserving

/-- [concepts.equality]/5: a parameter of a *requires-expression*, of type
`[const] T [&|&&]`, where the template type parameter `T` is assumed to
denote a cv-unqualified complete non-array object type. -/
structure ParamDecl where
  name : String
  isConst : Bool
  ref : Option RefKind := none
  deriving Repr, DecidableEq

/-- [concepts.equality]/5: cv-qualification (constant or not) and value
category of an operand. -/
structure OperandKind where
  isConst : Bool
  isLvalue : Bool
  deriving Repr, DecidableEq

/-- [concepts.equality]/5: the cv-qualification and value category of each
operand, determined by assuming that each template type parameter denotes a
cv-unqualified complete non-array object type: an *id-expression* naming a
parameter is an lvalue with the parameter's constness; `std::move` and
`std::forward<T>` (with `T` an object type) give rvalues of the same
constness; `declval<T>()` is an lvalue only for an lvalue-reference `T`. -/
def operandKind (ps : List ParamDecl) : Expr → Option OperandKind
  | .id n => (ps.find? (·.name == n)).map fun p => ⟨p.isConst, true⟩
  | .move e => (operandKind ps e).map fun k => ⟨k.isConst, false⟩
  | .forward e => (operandKind ps e).map fun k => ⟨k.isConst, false⟩
  | .declval c r => some ⟨c, r == some .lvalue⟩
  | _ => none

/-- [concepts.equality]/5: except where otherwise specified, an operand that
is a non-constant lvalue or rvalue may be modified; operands that are
constant lvalues or rvalues are required to not be modified. -/
def OperandKind.mayBeModified (k : OperandKind) : Bool := !k.isConst

/-- [concepts.equality]/5: the operands of a declared expression that it may
modify under the notational convention. -/
def modifiableOperands (ps : List ParamDecl) (e : Expr) : List Expr :=
  e.operands.filter fun o =>
    match operandKind ps o with
    | some k => k.mayBeModified
    | none => false

/-! ## [concepts.equality]/6: implicit expression variations -/

/-- [concepts.equality]/6: the forms accepted for an operand that is a
constant lvalue (for which the declared expression is non-modifying): the
operand itself, and the variations with a non-constant lvalue or a (possibly
constant) rvalue in its place. `twin c` names a non-constant lvalue of the
same type as the constant lvalue `c`. Other operands have no variations. -/
def operandForms (ps : List ParamDecl) (twin : String → String) (o : Expr) : List Expr :=
  match o with
  | .id c =>
    match operandKind ps o with
    | some ⟨true, true⟩ => [.id c, .move (.id c), .id (twin c), .move (.id (twin c))]
    | _ => [o]
  | _ => [o]

/-- [concepts.equality]/6: all expressions obtained from a declared expression
by independently choosing a form for each operand (including the declared
expression itself). -/
def allForms (ps : List ParamDecl) (twin : String → String) : Expr → List Expr
  | .unary op e =>
    if (Expr.unary op e).isOperandShaped then operandForms ps twin (.unary op e)
    else (allForms ps twin e).map (.unary op)
  | .binary op l r =>
    (allForms ps twin l).flatMap fun l' => (allForms ps twin r).map fun r' => .binary op l' r'
  | .move e =>
    if e.isOperandShaped then operandForms ps twin (.move e) else (allForms ps twin e).map .move
  | .forward e =>
    if e.isOperandShaped then operandForms ps twin (.forward e)
    else (allForms ps twin e).map .forward
  | e => operandForms ps twin e

/-- [concepts.equality]/6: the *implicit expression variations* of a declared
expression: the additional variations that accept a non-constant lvalue or
(possibly constant) rvalue for a constant lvalue operand, except those
explicitly required (declared in `explicit`) with differing semantics. -/
def implicitVariations (ps : List ParamDecl) (twin : String → String) (explicit : List Expr)
    (e : Expr) : List Expr :=
  (allForms ps twin e).filter fun v => v != e && !explicit.contains v

/-- [concepts.equality]/6: an expression without constant lvalue operands has
no implicit expression variations — checked on #2 of the example below. -/
example : implicitVariations
    [⟨"a", false, none⟩, ⟨"b", false, none⟩, ⟨"c", true, none⟩, ⟨"d", true, none⟩]
    id [] (.binary "=" (.id "a") (.move (.id "b"))) = [] := by decide

/-- [concepts.equality]/6: the extent to which an implementation validates the
syntax of the implicit expression variations is unspecified; an
implementation's choice. -/
structure VariationValidation where
  validates : Expr → Bool

/-- [concepts.equality]/6, /8: the status of a program that requires `C<T>`
when `T` satisfies the explicitly stated syntactic requirements
(`explicitSatisfied`) and `invalid` are the implicit expression variations
whose syntax `T` does not support: the program is diagnosed as ill-formed
only if the implementation validates one of those variations. -/
def diagnoseRequirement (impl : VariationValidation) (explicitSatisfied : Bool)
    (invalid : List Expr) : Conformance :=
  if !explicitSatisfied then .illFormed
  else if invalid.any impl.validates then .illFormed
  else .wellFormed

/-! ## [concepts.equality]/7: example -/

namespace Example7

/-- [concepts.equality]/7: the parameters `(T a, T b, const T c, const T d)`. -/
def params : List ParamDecl :=
  [⟨"a", false, none⟩, ⟨"b", false, none⟩, ⟨"c", true, none⟩, ⟨"d", true, none⟩]

def a := Expr.id "a"
def b := Expr.id "b"
def c := Expr.id "c"
def d := Expr.id "d"
/-- [concepts.equality]/7: `x == y`. -/
def eq (x y : Expr) := Expr.binary "==" x y
/-- [concepts.equality]/7: `x = y`. -/
def asg (x y : Expr) := Expr.binary "=" x y
def mv := Expr.move

/-- [concepts.equality]/7: `c == d; // #1`. -/
def e1 := eq c d
/-- [concepts.equality]/7: `a = std::move(b); // #2`. -/
def e2 := asg a (mv b)
/-- [concepts.equality]/7: `a = c; // #3`. -/
def e3 := asg a c

/-- [concepts.equality]/7: in #1 the non-constant lvalues standing for `c`, `d` are `a`, `b`. -/
def twin1 : String → String
  | "c" => "a" | "d" => "b" | s => s
/-- [concepts.equality]/7: in #3 the non-constant lvalue standing for `c` is `b`. -/
def twin3 : String → String
  | "c" => "b" | s => s

/-- [concepts.equality]/7, first bullet: #1 does not modify either of its
operands, #2 modifies both of its operands, #3 modifies only `a`. -/
example : modifiableOperands params e1 = [] ∧
    modifiableOperands params e2 = [a, mv b] ∧
    modifiableOperands params e3 = [a] := by decide

/-- [concepts.equality]/7, second bullet: the 15 additional variations
required by #1, exactly as listed in the draft. -/
def expected1 : List Expr :=
  [ eq c b,
    eq c (mv d), eq c (mv b),
    eq (mv c) d, eq (mv c) b,
    eq (mv c) (mv d), eq (mv c) (mv b),
    eq a d, eq a b,
    eq a (mv d), eq a (mv b),
    eq (mv a) d, eq (mv a) b,
    eq (mv a) (mv d), eq (mv a) (mv b) ]

/-- [concepts.equality]/7: the generated variations of #1 are exactly those
listed (as a set). -/
example :
    let vs := implicitVariations params twin1 [e1, e2, e3] e1
    vs.length = 15 ∧ expected1.all vs.contains ∧ vs.all expected1.contains := by decide

/-- [concepts.equality]/7, third bullet: #3 implicitly requires `a = b` and
`a = std::move(c)`, but not the variation with a non-constant rvalue second
operand, since #2 declares exactly that expression explicitly. -/
example : implicitVariations params twin3 [e1, e2, e3] e3 = [asg a (mv c), asg a b] := by decide

/-- [concepts.equality]/7: #2 has no implicit variations. -/
example : implicitVariations params twin3 [e1, e2, e3] e2 = [] := by decide

end Example7

/-! ## [concepts.equality]/8: example -/

/-- [concepts.equality]/8: `struct T { bool operator==(const T&) const;
bool operator==(T&) = delete; }` satisfies the explicit requirements of `C`
but the implicit variations with a non-constant lvalue right operand (e.g.
`c == b`) are invalid. It is unspecified whether an implementation diagnoses
a program requiring `C<T>`: one that validates the variation rejects it, one
that validates nothing accepts it. -/
example :
    diagnoseRequirement ⟨fun _ => true⟩ true [Example7.eq Example7.c Example7.b] = .illFormed ∧
    diagnoseRequirement ⟨fun _ => false⟩ true [Example7.eq Example7.c Example7.b]
      = .wellFormed := by decide

end CppStd.Concepts.Part01

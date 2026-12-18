import CppStd.Classes.Part04.Default
import CppStd.Classes.Part04.Example

/-!
# [class.eq] Equality operator
-/

namespace CppStd.Classes.Part04

/-! ## Paragraph 1: return type -/

/-- [class.eq]/1: "If the declared return type of a defaulted `==` operator
function contains a placeholder type, its return type is deduced as if from
`return true;`." -/
def eqReturnType (r : DeclaredReturn) : Option QualType := resolveReturn r boolType

/-- [class.eq]/1: "A defaulted `==` operator function shall have the return
type `bool`." -/
def eqReturnConformance (r : DeclaredReturn) : Conformance := boolReturnConformance r

/-- [class.eq]/1: the function is well-formed exactly when its (possibly
deduced) return type is `bool`. -/
theorem eqReturnConformance_iff (r : DeclaredReturn) :
    eqReturnConformance r = .wellFormed ↔ ∃ t, eqReturnType r = some t ∧ isBool t = true := by
  unfold eqReturnConformance boolReturnConformance eqReturnType
  cases resolveReturn r boolType with
  | none => simp
  | some t => by_cases h : isBool t = true <;> simp [h]

/-! ## Paragraph 2: deletion -/

/-- [class.eq]/2: "A defaulted `==` operator function for a class `C` is
defined as deleted unless, for each `xᵢ` in the expanded list of subobjects
for an object `x` of type `C`, `xᵢ == xᵢ` is usable." `f` is the defaulted
function (lookup and access are performed from its body) and `objCV` the
cv-qualification of `x`. -/
def eqDeletedBySubobjects (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV) : Bool :=
  !(C.subobjects.all fun s =>
    usable S (implicitDefinitionContext f) .eq (s.operand objCV) (s.operand objCV))

/-- [class.compare.default]/2 and [class.eq]/2 together: whether a defaulted
`==` operator function for `C` is defined as deleted. -/
def defaultedEqDeleted (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV) : Bool :=
  deletedByClassShape .eq C || eqDeletedBySubobjects S f C objCV

/-- [class.eq]/2: the function is not deleted by this rule iff every
`xᵢ == xᵢ` is usable. -/
theorem eqDeletedBySubobjects_eq_false (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV) :
    eqDeletedBySubobjects S f C objCV = false ↔
      ∀ s ∈ C.subobjects,
        usable S (implicitDefinitionContext f) .eq (s.operand objCV) (s.operand objCV) = true := by
  simp [eqDeletedBySubobjects]

/-- [class.eq]/2: a class with no bases and no members has a non-deleted
defaulted `==` (provided it has no variant members). -/
theorem defaultedEqDeleted_empty (S : Semantics) (f : EntityId) (objCV : CV) :
    defaultedEqDeleted S f { bases := [], members := [] } objCV = false := by
  simp [defaultedEqDeleted, deletedByClassShape, ClassInfo.hasReferenceMember,
    eqDeletedBySubobjects, ClassInfo.subobjects, ClassInfo.baseSubobjects,
    ClassInfo.memberSubobjects]

/-! ## Paragraph 3: return value -/

/-- [class.eq]/3, [class.spaceship]/5: "the first index `i` where" the
predicate holds, scanning "in increasing index order". -/
def firstIndex {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | a :: as => if p a then some 0 else (firstIndex p as).map (· + 1)

/-- [class.eq]/3: there is no such index iff the predicate fails
everywhere. -/
theorem firstIndex_eq_none {α : Type} (p : α → Bool) (l : List α) :
    firstIndex p l = none ↔ ∀ a ∈ l, p a = false := by
  induction l with
  | nil => simp [firstIndex]
  | cons a l ih =>
    by_cases h : p a = true
    · simp [firstIndex, h]
    · simp [firstIndex, h, ih]

/-- [class.eq]/3: the index found is the *first* one: the predicate holds
there and fails at every smaller index. -/
theorem firstIndex_eq_some {α : Type} (p : α → Bool) (l : List α) (i : Nat)
    (h : firstIndex p l = some i) :
    ∃ hi : i < l.length, p l[i] = true ∧ ∀ j (hj : j < i), p (l[j]'(Nat.lt_trans hj hi)) = false := by
  induction l generalizing i with
  | nil => simp [firstIndex] at h
  | cons a l ih =>
    by_cases hp : p a = true
    · simp only [firstIndex, hp, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simpa using hp, by intro j hj; omega⟩
    · simp only [firstIndex, hp, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      obtain ⟨hi, h1, h2⟩ := ih k hk
      refine ⟨by simp; omega, by simpa using h1, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hp
      | succ j => simpa using h2 j (by omega)

/-- [class.eq]/3: the first index `i` where `xᵢ == yᵢ`, contextually converted
to `bool`, yields `false`; `rs` lists those results in index order. -/
def eqFirstFalse (rs : List Bool) : Option Nat := firstIndex (fun b => !b) rs

/-- [class.eq]/3: "The return value is `false` if such an index exists and
`true` otherwise." -/
def eqValue (rs : List Bool) : Bool := (eqFirstFalse rs).isNone

/-- [class.eq]/3: the return value is the conjunction of all element
comparisons. -/
theorem eqValue_eq_all (rs : List Bool) : eqValue rs = rs.all id := by
  induction rs with
  | nil => rfl
  | cons b rs ih =>
    cases b
    · simp [eqValue, eqFirstFalse, firstIndex]
    · simpa [eqValue, eqFirstFalse, firstIndex] using ih

/-- [class.eq]/3: comparison proceeds "until the first index" yielding
`false`: the number of element comparisons evaluated. -/
def eqComparisonsEvaluated (rs : List Bool) : Nat :=
  match eqFirstFalse rs with
  | some i => i + 1
  | none => rs.length

/-- [class.eq]/3 as an evaluation procedure: evaluate the element comparisons
in increasing index order and stop at the first that yields `false`. -/
def evalEq {m : Type → Type} [Monad m] : List (m Bool) → m Bool
  | [] => pure true
  | c :: cs => do
    if (← c) then evalEq cs else pure false

/-- An element comparison that yields `b` and counts itself in the state. -/
def countedComparison (b : Bool) : StateM Nat Bool := fun n => (b, n + 1)

/-- [class.eq]/3: the evaluation procedure returns `eqValue` and evaluates
exactly the comparisons up to and including the first `false` one. -/
theorem evalEq_counted (rs : List Bool) (n : Nat) :
    (evalEq (rs.map countedComparison)).run n = (eqValue rs, n + eqComparisonsEvaluated rs) := by
  induction rs generalizing n with
  | nil => rfl
  | cons b rs ih =>
    cases b
    · rfl
    · have h := ih (n + 1)
      simp only [List.map, evalEq, StateT.run, bind, StateT.bind, countedComparison, ite_true] at h ⊢
      rw [h]
      simp only [eqValue, eqFirstFalse, firstIndex, eqComparisonsEvaluated]
      cases firstIndex (fun b => !b) rs <;> simp <;> congr 1 <;> omega

/-- [class.eq]/3: the defaulted `==` on two objects given by their expanded
lists of subobjects, with `cmp xᵢ yᵢ` the value of `xᵢ == yᵢ` contextually
converted to `bool`. -/
def defaultedEq {α : Type} (cmp : α → α → Bool) (xs ys : List α) : Bool :=
  eqValue (List.zipWith cmp xs ys)

theorem defaultedEq_cons {α : Type} (cmp : α → α → Bool) (x y : α) (xs ys : List α) :
    defaultedEq cmp (x :: xs) (y :: ys) = (cmp x y && defaultedEq cmp xs ys) := by
  simp [defaultedEq, eqValue_eq_all]

theorem defaultedEq_nil {α : Type} (cmp : α → α → Bool) :
    defaultedEq cmp [] [] = true := rfl

/-- [class.eq]/3: if every element `==` is reflexive, so is the defaulted
`==`. -/
theorem defaultedEq_refl {α : Type} (cmp : α → α → Bool) (h : ∀ a, cmp a a = true)
    (xs : List α) : defaultedEq cmp xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [defaultedEq_cons, h, ih]

/-- [class.eq]/3: if every element `==` is symmetric, so is the defaulted
`==`. -/
theorem defaultedEq_symm {α : Type} (cmp : α → α → Bool) (h : ∀ a b, cmp a b = cmp b a)
    (xs ys : List α) : defaultedEq cmp xs ys = defaultedEq cmp ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [defaultedEq_cons, h x y, ih ys]

/-- [class.eq]/3: if every element `==` is transitive, so is the defaulted
`==` (on objects of the same class, whose expanded lists have the same
length). -/
theorem defaultedEq_trans {α : Type} (cmp : α → α → Bool)
    (h : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true)
    (xs ys zs : List α) (hxy : xs.length = ys.length) (hyz : ys.length = zs.length)
    (h₁ : defaultedEq cmp xs ys = true) (h₂ : defaultedEq cmp ys zs = true) :
    defaultedEq cmp xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases zs with
      | nil => rfl
      | cons z zs => simp at hyz
    | cons y ys => simp at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      cases zs with
      | nil => simp at hyz
      | cons z zs =>
        simp only [defaultedEq_cons, Bool.and_eq_true] at h₁ h₂ ⊢
        exact ⟨h _ _ _ h₁.1 h₂.1,
          ih ys zs (by simpa using hxy) (by simpa using hyz) h₁.2 h₂.2⟩

/-- [class.eq]/3: when every element `==` is equality of values, the
defaulted `==` is equality of the lists of subobject values. -/
theorem defaultedEq_beq_iff {α : Type} [BEq α] [LawfulBEq α] (xs ys : List α)
    (hlen : xs.length = ys.length) :
    defaultedEq (· == ·) xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => simp [defaultedEq_nil]
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp [defaultedEq_cons, ih ys (by simpa using hlen)]

/-! ## Paragraph 4: examples -/

section Examples

private def intT : QualType := .unqual (.fundamental .int)
private def noOverloads : ResolutionContext → CompOp → Operand → Operand → OverloadResult :=
  fun _ _ _ _ => .noViable

-- `struct D { int i; friend bool operator==(const D& x, const D& y) = default; };`
-- OK, returns `x.i == y.i`
#guard eqReturnConformance (.type boolType) = .wellFormed
#guard defaultedEqDeleted (exampleSemantics noOverloads) ⟨1⟩
  { bases := [], members := [{ type := intT }] } .c = false
#guard defaultedEq (· == ·) [(3 : Int)] [3] = true
#guard defaultedEq (· == ·) [(3 : Int)] [4] = false
example (xi yi : Int) : defaultedEq (· == ·) [xi] [yi] = (xi == yi) := by
  simp [defaultedEq_cons, defaultedEq_nil]

-- `struct E { struct N {} n; auto* operator==(const E&) const = default; };`
-- error: cannot deduce `auto*` from `true`
#guard eqReturnType (.placeholder (.pointer .auto)) |>.isNone
#guard eqReturnConformance (.placeholder (.pointer .auto)) = .illFormed
-- (independently, `n == n` is not usable, so a well-formed `==` for `E` would be deleted)
#guard defaultedEqDeleted (exampleSemantics noOverloads) ⟨1⟩
  { bases := [], members := [{ type := .unqual (.class_ ⟨50⟩) }] } .c = true

-- comparison stops at the first `false`
#guard eqFirstFalse [true, false, true, false] = some 1
#guard eqComparisonsEvaluated [true, false, true, false] = 2
#guard eqComparisonsEvaluated [true, true] = 2
#guard defaultedEq (· == ·) [1, 2, 3] [1, 2, 3] = true
#guard defaultedEq (· == ·) [1, 2, 3] [1, 5, 3] = false

end Examples

end CppStd.Classes.Part04

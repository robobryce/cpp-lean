import CppStd.Numerics.Part04.Subset

/-!
# [template.valarray] members and [valarray.nonmembers], on array values

Constructors, assignment, unary operators, compound assignment, the member
functions of [valarray.members] and the non-member operations, as functions
and relations on the abstract value `Valarray T`. The aspects that concern
object identity (references, iterators, invalidation, the reference
templates) are in `CppStd.Numerics.Part04.Store`.

Convention: an operation with a *Mandates* element returns `Option`; `none`
means the element is violated (the program is ill-formed), and the
companion `…Mandates` definition gives the `Conformance`.
-/

namespace CppStd.Numerics.Part04

namespace Valarray
variable {T : Type}

/-! ## [valarray.cons] Constructors -/

/-- [valarray.cons]/1 `valarray()`: constructs a valarray that has zero
length. -/
def empty : Valarray T := ⟨[]⟩

/-- [valarray.cons]/1: Supporting lemma for the preceding declaration (`size_empty`). -/
theorem size_empty : (empty : Valarray T).size = 0 := rfl

/-- [valarray.cons]/2 `explicit valarray(size_t n)`: length `n`; each
element is value-initialized. -/
def ofSize (E : ElementType T) (n : Nat) : Valarray T := ⟨List.replicate n E.valueInit⟩

/-- [valarray.cons]/3 `valarray(const T& v, size_t n)`: length `n`; each
element is initialized with `v`. -/
def ofValue (v : T) (n : Nat) : Valarray T := ⟨List.replicate n v⟩

/-- [valarray.cons]/3: Supporting lemma for the preceding declaration (`size_ofSize`). -/
@[simp] theorem size_ofSize (E : ElementType T) (n : Nat) : (ofSize E n).size = n := by
  simp [ofSize, size]

/-- [valarray.cons]/3: Supporting lemma for the preceding declaration (`size_ofValue`). -/
@[simp] theorem size_ofValue (v : T) (n : Nat) : (ofValue v n).size = n := by
  simp [ofValue, size]

/-- [valarray.cons]/3: Supporting lemma for the preceding declaration (`get?_ofValue`). -/
theorem get?_ofValue (v : T) (n i : Nat) (h : i < n) : (ofValue v n).get? i = some v := by
  simp [ofValue, get?, h]

/-- [valarray.cons]/3: Supporting lemma for the preceding declaration (`get?_ofSize`). -/
theorem get?_ofSize (E : ElementType T) (n i : Nat) (h : i < n) :
    (ofSize E n).get? i = some E.valueInit := by
  simp [ofSize, get?, h]

/-- [valarray.cons]/4–5 `valarray(const T* p, size_t n)`. The pointer is
modelled by the sequence `pointed` of values that can be read starting at
`p`. *Preconditions*: `[p, p + n)` is a valid range. *Effects*: length `n`,
initialized with the first `n` values pointed to. -/
def ofPointer (pointed : List T) (n : Nat) : Outcome (Valarray T) :=
  Outcome.expects (decide (n ≤ pointed.length)) (.ok ⟨pointed.take n⟩)

/-- [valarray.cons]/4: Supporting lemma for the preceding declaration (`ofPointer_size`). -/
theorem ofPointer_size (pointed : List T) (n : Nat) (h : n ≤ pointed.length) :
    ofPointer pointed n = .ok ⟨pointed.take n⟩ ∧ (pointed.take n).length = n := by
  simp [ofPointer, Outcome.expects, h]

/-- [valarray.cons]/4: an invalid range is undefined behavior. -/
theorem ofPointer_undefined (pointed : List T) (n : Nat) (h : pointed.length < n) :
    (ofPointer pointed n).behavior = .undefined := by
  have : ¬ n ≤ pointed.length := by omega
  simp [ofPointer, Outcome.expects, this, Outcome.behavior]

/-- [valarray.cons]/6 `valarray(const valarray& v)`: same length as `v`;
elements initialized with the values of the corresponding elements of `v`.
(That the new array is a distinct object is `Store.construct_fresh`.) -/
def copy (v : Valarray T) : Valarray T := ⟨v.elems⟩

/-- [valarray.cons]/6: Supporting lemma for the preceding declaration (`copy_eq`). -/
theorem copy_eq (v : Valarray T) : copy v = v := rfl

/-- [valarray.cons]/7 `valarray(valarray&& v) noexcept`: the new array has
the same length as `v` and the values of its elements (the values `v` had
before the call). `after` is the pair (new array, `v` after the call); the
draft says nothing about `v` afterwards, so `after.2` is unconstrained. -/
def MoveConstructs (vBefore : Valarray T) (after : Valarray T × Valarray T) : Prop :=
  after.1.size = vBefore.size ∧ ∀ i, after.1.get? i = vBefore.get? i

/-- [valarray.cons]/7: the result of move construction is the old value of
the source. -/
theorem MoveConstructs.eq {vBefore : Valarray T} {after : Valarray T × Valarray T}
    (h : MoveConstructs vBefore after) : after.1 = vBefore := by
  apply Valarray.ext
  apply List.ext_getElem?
  intro i; exact h.2 i

/-- [valarray.cons]/7: any state of the moved-from array conforms. -/
theorem MoveConstructs.any_source (v w : Valarray T) : MoveConstructs v (v, w) :=
  ⟨rfl, fun _ => rfl⟩

/-- [valarray.cons]/9 `valarray(initializer_list<T> il)`: equivalent to
`valarray(il.data(), il.size())`. -/
def ofInitList (il : List T) : Outcome (Valarray T) := ofPointer il il.length

/-- [valarray.cons]/9: the precondition of the pointer constructor always
holds, and the array has the elements of the list. -/
theorem ofInitList_eq (il : List T) : ofInitList il = .ok ⟨il⟩ := by
  simp [ofInitList, ofPointer, Outcome.expects]

/-! ## [valarray.assign] Assignment -/

/-- [valarray.assign]/1–3 `operator=(const valarray& v)`: each element of
`*this` is assigned the value of the corresponding element of `v`, after
resizing `*this` (as if by `resize(v.size())`) when the lengths differ.
Returns `*this` (the new value). -/
def copyAssign (_this v : Valarray T) : Valarray T := v

/-- [valarray.assign]/1: whether copy assignment resizes `*this` (and so
invalidates references and iterators, [valarray.members]/15). -/
def copyAssignResizes (this v : Valarray T) : Bool := this.size != v.size

/-- [valarray.assign]/2 *Postconditions*: `size() == v.size()`. -/
theorem size_copyAssign (this v : Valarray T) : (copyAssign this v).size = v.size := rfl

/-- [valarray.assign]/4–5 `operator=(valarray&& v) noexcept`: `*this`
obtains the value of `v`; the value of `v` after the assignment is not
specified. `after` is the pair (`*this`, `v`) after the call; `after.2` is
unconstrained. Returns `*this`. -/
def MoveAssigns (vBefore : Valarray T) (after : Valarray T × Valarray T) : Prop :=
  after.1 = vBefore

/-- [valarray.assign]/4: any value of the moved-from array is conforming. -/
theorem MoveAssigns.any_source (v w : Valarray T) : MoveAssigns v (v, w) := rfl

/-- [valarray.assign]/7 `operator=(initializer_list<T> il)`: equivalent to
`return *this = valarray(il);`. -/
def assignInitList (this : Valarray T) (il : List T) : Outcome (Valarray T) :=
  (ofInitList il).map (copyAssign this)

/-- [valarray.assign]/7: Supporting lemma for the preceding declaration (`assignInitList_eq`). -/
theorem assignInitList_eq (this : Valarray T) (il : List T) :
    assignInitList this il = .ok ⟨il⟩ := by
  simp [assignInitList, ofInitList_eq, Outcome.map, copyAssign]

/-- [valarray.assign]/8–9 `operator=(const T& v)`: assigns `v` to each
element of `*this`; returns `*this`. -/
def assignValue (this : Valarray T) (v : T) : Valarray T := this.map (fun _ => v)

/-- [valarray.assign]/8: Supporting lemma for the preceding declaration (`size_assignValue`). -/
theorem size_assignValue (this : Valarray T) (v : T) : (assignValue this v).size = this.size := by
  simp [assignValue]

/-- [valarray.assign]/8: Supporting lemma for the preceding declaration (`assignValue_eq`). -/
theorem assignValue_eq (this : Valarray T) (v : T) : assignValue this v = ofValue v this.size := by
  apply Valarray.ext
  simp [assignValue, ofValue, map, size, List.map_const']

/-- [valarray.assign]/10, [valarray.cassign]/2: "The value of an element in
the left-hand side of a valarray (compound) assignment operator does not
depend on the value of another element in that left-hand side." The
right-hand side is given as a function of the current value of the
left-hand side (it may be an expression that reads it, e.g. through a
reference template or a replacement type); independence means that element
`i` of the right-hand side is determined by element `i` of the left-hand
side alone. -/
def ElementwiseIndependent (rhs : Valarray T → Valarray T) : Prop :=
  ∀ (a b : Valarray T) (i : Nat), a.size = b.size → a.get? i = b.get? i →
    (rhs a).get? i = (rhs b).get? i

/-- A right-hand side that does not read the left-hand side (a distinct
array: arrays do not alias, [valarray.access]/4) is independent. -/
theorem elementwiseIndependent_const (w : Valarray T) :
    ElementwiseIndependent (fun _ => w) := fun _ _ _ _ _ => rfl

/-- The left-hand side itself (`v @= v`) is independent: element `i`
depends on element `i` only. -/
theorem elementwiseIndependent_id : ElementwiseIndependent (fun a : Valarray T => a) :=
  fun _ _ _ _ h => h

/-- A subset of the left-hand side taken at shifted positions (e.g.
`v = v[slice(1, n, 1)]`-like expressions) is in general *not* independent. -/
theorem not_elementwiseIndependent_shift :
    ¬ ElementwiseIndependent (fun a : Valarray Nat => a.pick [1, 0]) := by
  intro h
  have := h ⟨[0, 1]⟩ ⟨[0, 2]⟩ 0 rfl rfl
  simp [pick, get?] at this

/-! ## [valarray.unary] Unary operators -/

/-- [valarray.unary]/1 *Mandates* for `operator+`, `operator-`,
`operator~`: the operator can be applied to operands of type `T` and
returns a value of type `T` or implicitly convertible to it. -/
def unaryMandates (E : ElementType T) (o : UnaryOp) : Conformance :=
  mandates (E.unary o).isSome

/-- [valarray.unary]/2: a valarray whose length is `size()`; each element
is initialized with the result of applying the indicated operator to the
corresponding element of the array. -/
def unary (E : ElementType T) (o : UnaryOp) (v : Valarray T) : Option (Valarray T) :=
  (E.unary o).map (fun f => v.map f)

/-- [valarray.unary]/1 *Mandates* for `operator!` (result `bool`). -/
def lnotMandates (E : ElementType T) : Conformance := mandates E.lnot.isSome

/-- [valarray.unary]/2 for `valarray<bool> operator!() const`. -/
def lnot (E : ElementType T) (v : Valarray T) : Option (Valarray Bool) :=
  E.lnot.map (fun f => v.map f)

/-- [valarray.unary]/2: the result has length `size()`. -/
theorem size_unary (E : ElementType T) (o : UnaryOp) (v r : Valarray T)
    (h : unary E o v = some r) : r.size = v.size := by
  simp only [unary, Option.map_eq_some_iff] at h
  obtain ⟨f, _, rfl⟩ := h; simp

/-- [valarray.unary]/2: Supporting lemma for the preceding declaration (`size_lnot`). -/
theorem size_lnot (E : ElementType T) (v : Valarray T) (r : Valarray Bool)
    (h : lnot E v = some r) : r.size = v.size := by
  simp only [lnot, Option.map_eq_some_iff] at h
  obtain ⟨f, _, rfl⟩ := h; simp

/-- [valarray.unary]: the operation is defined exactly when the *Mandates*
element holds. -/
theorem unary_isSome_iff (E : ElementType T) (o : UnaryOp) (v : Valarray T) :
    (unary E o v).isSome ↔ unaryMandates E o = .wellFormed := by
  simp [unary, unaryMandates, mandates_wellFormed_iff]

/-! ## [valarray.cassign] Compound assignment -/

/-- [valarray.cassign]/1, /6 *Mandates*: the indicated operator can be
applied to two operands of type `T`. -/
def compoundMandates (E : ElementType T) (o : BinaryOp) : Conformance :=
  mandates (E.compound o).isSome

/-- [valarray.cassign]/2–4 `operator@=(const valarray& v)` where `v` does
not depend on `*this`. *Preconditions*: `size() == v.size()`. *Effects*:
performs the indicated operation on each of the elements of `*this` and the
corresponding element of `v`. *Returns*: `*this` (the new value). -/
def compoundAssign (E : ElementType T) (o : BinaryOp) (this v : Valarray T) :
    Option (Outcome (Valarray T)) :=
  (E.compound o).map (fun f =>
    Outcome.expects (this.size == v.size) (.ok (zipWith f this v)))

/-- [valarray.cassign]/2–4 in general: the right-hand side may be an
expression reading `*this` (`rhs`). The outcome is the element-wise result
when both preconditions hold (equal sizes, and no element of the left-hand
side depends on another element of it); otherwise undefined behavior. -/
def CompoundAssignSpec (E : ElementType T) (o : BinaryOp) (this : Valarray T)
    (rhs : Valarray T → Valarray T) (out : Outcome (Valarray T)) : Prop :=
  ∃ f, E.compound o = some f ∧
    ((this.size = (rhs this).size ∧ ElementwiseIndependent rhs →
        out = .ok (zipWith f this (rhs this))) ∧
     (¬ (this.size = (rhs this).size ∧ ElementwiseIndependent rhs) → out = .undefined))

/-- `compoundAssign` meets the general specification for an independent
right-hand side array. -/
theorem compoundAssign_spec (E : ElementType T) (o : BinaryOp) (this v : Valarray T)
    (out : Outcome (Valarray T)) (h : compoundAssign E o this v = some out) :
    CompoundAssignSpec E o this (fun _ => v) out := by
  simp only [compoundAssign, Option.map_eq_some_iff] at h
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨f, hf, ?_, ?_⟩
  · intro ⟨hs, _⟩; simp [Outcome.expects, hs]
  · intro hn
    have : ¬ this.size = v.size := fun hs => hn ⟨hs, elementwiseIndependent_const v⟩
    simp [Outcome.expects, this]

/-- [valarray.cassign]/7–8 `operator@=(const T& v)`: applies the indicated
operation to each element of `*this` and `v`; returns `*this`. -/
def compoundAssignValue (E : ElementType T) (o : BinaryOp) (this : Valarray T) (v : T) :
    Option (Valarray T) :=
  (E.compound o).map (fun f => this.map (fun x => f x v))

/-- Compound assignment never changes the length of the array (the basis of
the *Remarks* [valarray.cassign]/5, /9; see `Store.compoundAssign_valid`). -/
theorem size_compoundAssign (E : ElementType T) (o : BinaryOp) (this v r : Valarray T)
    (h : compoundAssign E o this v = some (.ok r)) : r.size = this.size := by
  simp only [compoundAssign, Option.map_eq_some_iff] at h
  obtain ⟨f, _, h⟩ := h
  by_cases hs : this.size = v.size
  · simp [Outcome.expects, hs] at h; subst h; exact size_zipWith _ _ _ hs
  · simp [Outcome.expects, hs] at h

/-- [valarray.cassign]/5: Supporting lemma for the preceding declaration (`size_compoundAssignValue`). -/
theorem size_compoundAssignValue (E : ElementType T) (o : BinaryOp) (this r : Valarray T) (v : T)
    (h : compoundAssignValue E o this v = some r) : r.size = this.size := by
  simp only [compoundAssignValue, Option.map_eq_some_iff] at h
  obtain ⟨f, _, rfl⟩ := h; simp

/-! ## [valarray.members] Member functions -/

/-- [valarray.members]/1 `void swap(valarray& v) noexcept`: `*this` obtains
the value of `v`; `v` obtains the value of `*this`. The result is the pair
(new `*this`, new `v`). -/
def swap (this v : Valarray T) : Valarray T × Valarray T := (v, this)

/-- Swapping twice restores both arrays. -/
theorem swap_swap (a b : Valarray T) : swap (swap a b).1 (swap a b).2 = (a, b) := rfl

/-- [valarray.members]/5 *Mandates* of `sum()`: `operator+=` can be applied
to operands of type `T`. -/
def sumMandates (E : ElementType T) : Conformance := mandates (E.compound .add).isSome

/-- [valarray.members]/7: what `sum()` may return. The value is calculated
by applying `operator+=` to a copy of an element of the array and all other
elements of the array in an unspecified order: any arrangement
`x :: rest` of the elements is allowed. -/
def IsSum (E : ElementType T) (v : Valarray T) (r : T) : Prop :=
  ∃ f, E.compound .add = some f ∧
    ∃ (x : T) (rest : List T), (x :: rest).Perm v.elems ∧ r = rest.foldl f x

/-- [valarray.members]/5–7 `T sum() const`, one conforming choice of the
unspecified order (index order). *Preconditions*: `size() > 0`. -/
def sum (E : ElementType T) (v : Valarray T) : Option (Outcome T) :=
  (E.compound .add).map (fun f =>
    match v.elems with
    | [] => .undefined
    | x :: rest => .ok (rest.foldl f x))

/-- The executable `sum` is one of the permitted results. -/
theorem sum_isSum (E : ElementType T) (v : Valarray T) (r : T)
    (h : sum E v = some (.ok r)) : IsSum E v r := by
  simp only [sum, Option.map_eq_some_iff] at h
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, ?_⟩
  cases hv : v.elems with
  | nil => simp [hv] at h
  | cons x rest =>
    simp only [hv, Outcome.ok.injEq] at h
    exact ⟨x, rest, List.Perm.refl _, h.symm⟩

/-- [valarray.members]/7: "If the array has length 1, returns the value of
element 0", whatever order is chosen. -/
theorem IsSum.of_length_one (E : ElementType T) (x r : T) (h : IsSum E ⟨[x]⟩ r) : r = x := by
  obtain ⟨f, _, y, rest, hp, rfl⟩ := h
  have hl := hp.length_eq
  simp at hl
  subst hl
  have := List.Perm.mem_iff hp (a := y)
  simp at this
  simp [this]

/-- [valarray.members]/6: `sum()` of an empty array is undefined behavior. -/
theorem sum_empty (E : ElementType T) (f : T → T → T) (h : E.compound .add = some f) :
    sum E (empty : Valarray T) = some .undefined := by
  simp [sum, h, empty]

/-- The minimum of a non-empty sequence, determined using `<`: a later
element replaces the current candidate when it is less than it. -/
def minWith (lt : T → T → Bool) : List T → Option T
  | [] => none
  | x :: xs => some (xs.foldl (fun acc y => if lt y acc then y else acc) x)

/-- The maximum of a non-empty sequence, determined using `<`. -/
def maxWith (lt : T → T → Bool) : List T → Option T
  | [] => none
  | x :: xs => some (xs.foldl (fun acc y => if lt acc y then y else acc) x)

/-- [valarray.members]/8–9 `T min() const`. *Preconditions*: `size() > 0`.
*Returns*: the minimum value contained in `*this`; for an array of length 1
the value of element 0; otherwise the determination is made using
`operator<` (`none` if `T` has no usable `operator<`). -/
def min (E : ElementType T) (v : Valarray T) : Option (Outcome T) :=
  (E.logical .lt).map (fun lt =>
    match minWith lt v.elems with
    | none => .undefined
    | some r => .ok r)

/-- [valarray.members]/10–11 `T max() const`. *Preconditions*:
`size() > 0`. *Returns*: the maximum value contained in `*this`, determined
using `operator<`. -/
def max (E : ElementType T) (v : Valarray T) : Option (Outcome T) :=
  (E.logical .lt).map (fun lt =>
    match maxWith lt v.elems with
    | none => .undefined
    | some r => .ok r)

/-- [valarray.members]/9, /11: for an array of length 1, the value of
element 0 is returned. -/
theorem minWith_singleton (lt : T → T → Bool) (x : T) :
    minWith lt [x] = some x ∧ maxWith lt [x] = some x := ⟨rfl, rfl⟩

/-- The maximum is the minimum for the converse ordering. -/
theorem maxWith_eq_minWith (lt : T → T → Bool) (l : List T) :
    maxWith lt l = minWith (fun a b => lt b a) l := by
  cases l <;> rfl

/-- [valarray.members]/9: Supporting lemma for the preceding declaration (`foldl_min_mem`). -/
theorem foldl_min_mem (lt : T → T → Bool) (xs : List T) (acc : T) :
    xs.foldl (fun acc y => if lt y acc then y else acc) acc ∈ acc :: xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have := ih (if lt y acc then y else acc)
    by_cases h : lt y acc = true <;> simp [h] at this ⊢ <;> rcases this with h' | h' <;> simp [h']

/-- [valarray.members]/9: the returned value is contained in `*this`. -/
theorem minWith_mem (lt : T → T → Bool) (l : List T) (r : T) (h : minWith lt l = some r) :
    r ∈ l := by
  cases l with
  | nil => simp [minWith] at h
  | cons x xs =>
    simp only [minWith, Option.some.injEq] at h
    subst h; exact foldl_min_mem lt xs x

/-- [valarray.members]/9: Supporting lemma for the preceding declaration (`foldl_min_spec`). -/
theorem foldl_min_spec (lt : T → T → Bool)
    (trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List T) (acc : T) :
    ∀ r, r = xs.foldl (fun acc y => if lt y acc then y else acc) acc →
    (r = acc ∨ lt r acc = true) ∧ ∀ y ∈ xs, lt y r = true → lt r r = true := by
  induction xs generalizing acc with
  | nil => intro r hr; simp [hr]
  | cons y ys ih =>
    intro r hr
    simp only [List.foldl_cons] at hr
    have ih' := ih (if lt y acc then y else acc) r hr
    obtain ⟨h1, h2⟩ := ih'
    by_cases hy : lt y acc = true
    · simp only [hy, ite_true] at h1 h2
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1
        · right; show lt r acc = true; rw [show r = y from h1]; exact hy
        · right; exact trans _ _ _ h1 hy
      · intro z hz hlt
        rcases List.mem_cons.1 hz with rfl | hz
        · rcases h1 with h1 | h1
          · rw [show r = z from h1] at hlt ⊢; exact hlt
          · exact trans _ _ _ h1 hlt
        · exact h2 z hz hlt
    · have hy' : lt y acc = false := by simpa using hy
      simp only [hy', Bool.false_eq_true, ite_false] at h1 h2
      refine ⟨h1, ?_⟩
      intro z hz hlt
      rcases List.mem_cons.1 hz with rfl | hz
      · rcases h1 with h1 | h1
        · rw [h1] at hlt; exact absurd hlt hy
        · exact absurd (trans _ _ _ hlt h1) hy
      · exact h2 z hz hlt

/-- [valarray.members]/9: when `operator<` is irreflexive and transitive,
the value returned by `min()` is a minimum: no element of the array is
less than it. -/
theorem minWith_le (lt : T → T → Bool) (irrefl : ∀ a, lt a a = false)
    (trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (l : List T) (r : T) (h : minWith lt l = some r) : ∀ y ∈ l, lt y r = false := by
  cases l with
  | nil => simp [minWith] at h
  | cons x xs =>
    simp only [minWith, Option.some.injEq] at h
    have hs := foldl_min_spec lt trans xs x r h.symm
    obtain ⟨h1, h2⟩ := hs
    intro y hy
    cases hlt : lt y r with
    | false => rfl
    | true =>
      have : lt r r = true := by
        rcases List.mem_cons.1 hy with rfl | hy
        · rcases h1 with h1 | h1
          · rw [h1] at hlt ⊢; exact hlt
          · exact trans _ _ _ h1 hlt
        · exact h2 y hy hlt
      rw [irrefl] at this; cases this

/-- [valarray.members]/11: the value returned by `max()` is contained in
`*this`, and (for an irreflexive, transitive `operator<`) it is not less
than any element. -/
theorem maxWith_ge (lt : T → T → Bool) (irrefl : ∀ a, lt a a = false)
    (trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (l : List T) (r : T) (h : maxWith lt l = some r) :
    r ∈ l ∧ ∀ y ∈ l, lt r y = false := by
  rw [maxWith_eq_minWith] at h
  exact ⟨minWith_mem _ l r h,
    minWith_le (fun a b => lt b a) irrefl (fun a b c h₁ h₂ => trans c b a h₂ h₁) l r h⟩

/-- [valarray.members]/12 `valarray shift(int n) const`: a valarray of
length `size()`, each of whose elements `I` is `(*this)[I + n]` if `I + n`
is non-negative and less than `size()`, otherwise `T()`. -/
def shift (E : ElementType T) (v : Valarray T) (n : Int) : Valarray T :=
  ⟨(List.range v.size).map (fun (I : Nat) =>
      let k : Int := (I : Int) + n
      if 0 ≤ k ∧ k < (v.size : Int) then v.elems.getD k.toNat E.valueInit else E.valueInit)⟩

/-- [valarray.members]/14 `valarray cshift(int n) const`: a valarray of
length `size()` that is a circular shift of `*this`: a non-negative `n`
shifts the elements circularly left `n` places and a negative `n` shifts
them circularly right `-n` places; element `I` of the result is element
`(I + n) mod size()` of `*this`. -/
def cshift (v : Valarray T) (n : Int) : Valarray T :=
  ⟨(List.range v.size).filterMap (fun (I : Nat) => v.elems[(((I : Int) + n) % (v.size : Int)).toNat]?)⟩

/-- [valarray.members]/14: Supporting lemma for the preceding declaration (`size_shift`). -/
@[simp] theorem size_shift (E : ElementType T) (v : Valarray T) (n : Int) :
    (shift E v n).size = v.size := by
  simp [shift, size]

/-- [valarray.members]/12: element `I` of the result. -/
theorem get?_shift (E : ElementType T) (v : Valarray T) (n : Int) (I : Nat) (h : I < v.size) :
    (shift E v n).get? I = some
      (if 0 ≤ (I : Int) + n ∧ (I : Int) + n < (v.size : Int)
        then v.elems.getD ((I : Int) + n).toNat E.valueInit else E.valueInit) := by
  simp only [size] at h
  simp [shift, get?, size, h]

/-- [valarray.members]/12: shifting by more than the length in either
direction leaves only value-initialized elements. -/
theorem shift_out (E : ElementType T) (v : Valarray T) (n : Int)
    (h : (v.size : Int) ≤ n ∨ n ≤ -(v.size : Int)) : shift E v n = ofSize E v.size := by
  apply Valarray.ext
  simp only [shift, ofSize]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < v.size
  · have : ¬ (0 ≤ (i : Int) + n ∧ (i : Int) + n < (v.size : Int)) := by omega
    simp [hi, this]
  · simp [hi]

/-- [valarray.members]/14: a circular shift has length `size()`. -/
@[simp] theorem size_cshift (v : Valarray T) (n : Int) : (cshift v n).size = v.size := by
  simp only [cshift, size]
  have key : ∀ (m : Nat), m ≤ v.elems.length →
      ((List.range m).filterMap (fun (I : Nat) =>
        v.elems[(((I : Int) + n) % (v.elems.length : Int)).toNat]?)).length = m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos : (0 : Int) < (v.elems.length : Int) := by omega
      have h1 := Int.emod_nonneg ((m : Int) + n) (Int.ne_of_gt hpos)
      have h2 := Int.emod_lt_of_pos ((m : Int) + n) hpos
      have hlt : (((m : Int) + n) % (v.elems.length : Int)).toNat < v.elems.length := by omega
      simp [List.range_succ, List.filterMap_append, ih (by omega), List.getElem?_eq_getElem hlt]
  exact key _ (Nat.le_refl _)

/-- [valarray.members]/14: shifting by a multiple of the length gives the
same result (the shift is circular). -/
theorem cshift_add_size (v : Valarray T) (n : Int) :
    cshift v (n + v.size) = cshift v n := by
  simp only [cshift, ← Int.add_assoc, Int.add_emod_right]

/-- [valarray.members]/15 `valarray apply(T func(T)) const` and
`apply(T func(const T&)) const`: a valarray whose length is `size()`; each
element is the value returned by applying the argument function to the
corresponding element of `*this`. -/
def apply (v : Valarray T) (func : T → T) : Valarray T := v.map func

/-- [valarray.members]/15: Supporting lemma for the preceding declaration (`size_apply`). -/
theorem size_apply (v : Valarray T) (func : T → T) : (apply v func).size = v.size := by
  simp [apply]

/-- [valarray.members]/16 `void resize(size_t sz, T c = T())`: changes the
length of the `*this` array to `sz` and then assigns to each element the
value of the second argument. (Invalidation of pointers and references is
`Store.resize`.) -/
def resize (_this : Valarray T) (sz : Nat) (c : T) : Valarray T := ofValue c sz

/-- [valarray.members]/16 with the default argument `c = T()`. -/
def resizeDefault (E : ElementType T) (this : Valarray T) (sz : Nat) : Valarray T :=
  resize this sz E.valueInit

/-- [valarray.members]/16: Supporting lemma for the preceding declaration (`size_resize`). -/
@[simp] theorem size_resize (this : Valarray T) (sz : Nat) (c : T) : (resize this sz c).size = sz := by
  simp [resize]

/-- [valarray.members]/16: after `resize` every element has the value `c`:
the old values are not preserved. -/
theorem get?_resize (this : Valarray T) (sz : Nat) (c : T) (i : Nat) (h : i < sz) :
    (resize this sz c).get? i = some c := get?_ofValue c sz i h

/-! ## [valarray.binary] Binary operators -/

/-- [valarray.binary]/1, /4 *Mandates*: the indicated operator can be
applied to operands of type `T` and returns a value of type `T` or which
can be unambiguously implicitly converted to `T`. -/
def binaryMandates (E : ElementType T) (o : BinaryOp) : Conformance :=
  mandates (E.binary o).isSome

/-- [valarray.binary]/2–3 `operator@(const valarray<T>&, const
valarray<T>&)`. *Preconditions*: the argument arrays have the same length.
*Returns*: a valarray of that length, each element initialized with the
result of applying the operator to the corresponding elements. -/
def binary (E : ElementType T) (o : BinaryOp) (a b : Valarray T) :
    Option (Outcome (Valarray T)) :=
  (E.binary o).map (fun f => Outcome.expects (a.size == b.size) (.ok (zipWith f a b)))

/-- [valarray.binary]/5 `operator@(const valarray<T>&, const value_type&)`:
a valarray whose length is that of the array argument; each element is the
result of applying the operator to the corresponding element of the array
argument and the non-array argument. -/
def binaryArrayValue (E : ElementType T) (o : BinaryOp) (a : Valarray T) (x : T) :
    Option (Valarray T) :=
  (E.binary o).map (fun f => a.map (fun e => f e x))

/-- [valarray.binary]/5 `operator@(const value_type&, const valarray<T>&)`. -/
def binaryValueArray (E : ElementType T) (o : BinaryOp) (x : T) (a : Valarray T) :
    Option (Valarray T) :=
  (E.binary o).map (fun f => a.map (fun e => f x e))

/-- [valarray.binary]/3: the result has the common length. -/
theorem size_binary (E : ElementType T) (o : BinaryOp) (a b r : Valarray T)
    (h : binary E o a b = some (.ok r)) : r.size = a.size ∧ r.size = b.size := by
  simp only [binary, Option.map_eq_some_iff] at h
  obtain ⟨f, _, h⟩ := h
  by_cases hs : a.size = b.size
  · simp [Outcome.expects, hs] at h; subst h
    have := size_zipWith f a b hs
    exact ⟨this, this.trans hs⟩
  · simp [Outcome.expects, hs] at h

/-- [valarray.binary]/2: arrays of different lengths give undefined
behavior. -/
theorem binary_undefined (E : ElementType T) (o : BinaryOp) (a b : Valarray T)
    (f : T → T → T) (hf : E.binary o = some f) (hs : a.size ≠ b.size) :
    binary E o a b = some .undefined := by
  simp [binary, hf, Outcome.expects, hs]

/-- [valarray.binary]/5: the array-with-value forms agree with the
array-with-array form applied to an array filled with the value. -/
theorem binaryArrayValue_eq (E : ElementType T) (o : BinaryOp) (a : Valarray T) (x : T) :
    (binaryArrayValue E o a x).map Outcome.ok = binary E o a (ofValue x a.size) := by
  cases h : E.binary o with
  | none => simp [binaryArrayValue, binary, h]
  | some f =>
    simp only [binaryArrayValue, binary, h, Option.map_some, size_ofValue, beq_self_eq_true,
      Outcome.expects, ite_true]
    congr 2
    apply Valarray.ext
    simp only [map, zipWith, ofValue, size]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < a.elems.length <;> simp [hi]

/-! ## [valarray.comparison] Logical operators -/

/-- [valarray.comparison]/1, /4 *Mandates*: the indicated operator can be
applied to operands of type `T` and returns a value of type `bool` or
which can be unambiguously implicitly converted to `bool`. -/
def logicalMandates (E : ElementType T) (o : LogicalOp) : Conformance :=
  mandates (E.logical o).isSome

/-- [valarray.comparison]/2–3 `operator@(const valarray<T>&, const
valarray<T>&)` for `== != < > <= >= && ||`. *Preconditions*: the two
array arguments have the same length. *Returns*: a `valarray<bool>` of that
length, element-wise. -/
def logical (E : ElementType T) (o : LogicalOp) (a b : Valarray T) :
    Option (Outcome (Valarray Bool)) :=
  (E.logical o).map (fun f => Outcome.expects (a.size == b.size) (.ok (zipWith f a b)))

/-- [valarray.comparison]/5 array with value. -/
def logicalArrayValue (E : ElementType T) (o : LogicalOp) (a : Valarray T) (x : T) :
    Option (Valarray Bool) :=
  (E.logical o).map (fun f => a.map (fun e => f e x))

/-- [valarray.comparison]/5 value with array. -/
def logicalValueArray (E : ElementType T) (o : LogicalOp) (x : T) (a : Valarray T) :
    Option (Valarray Bool) :=
  (E.logical o).map (fun f => a.map (fun e => f x e))

/-- [valarray.comparison]/3: the result has the common length. -/
theorem size_logical (E : ElementType T) (o : LogicalOp) (a b : Valarray T) (r : Valarray Bool)
    (h : logical E o a b = some (.ok r)) : r.size = a.size := by
  simp only [logical, Option.map_eq_some_iff] at h
  obtain ⟨f, _, h⟩ := h
  by_cases hs : a.size = b.size
  · simp [Outcome.expects, hs] at h; subst h; exact size_zipWith f a b hs
  · simp [Outcome.expects, hs] at h

/-- [valarray.comparison]/5: the result has the length of the array
argument. -/
theorem size_logicalArrayValue (E : ElementType T) (o : LogicalOp) (a : Valarray T) (x : T)
    (r : Valarray Bool) (h : logicalArrayValue E o a x = some r) : r.size = a.size := by
  simp only [logicalArrayValue, Option.map_eq_some_iff] at h
  obtain ⟨f, _, rfl⟩ := h; simp

/-! ## [valarray.transcend] Transcendentals -/

/-- [valarray.transcend]/1 *Mandates* (one-argument functions): a unique
function with the indicated name can be applied (unqualified) to an
operand of type `T`, returning `T` or a type implicitly convertible to
`T`. -/
def unaryFnMandates (E : ElementType T) (f : UnaryFn) : Conformance :=
  mandates (E.unaryFn f).isSome

/-- [valarray.transcend]/1 *Mandates* (`atan2`, `pow`). -/
def binaryFnMandates (E : ElementType T) (f : BinaryFn) : Conformance :=
  mandates (E.binaryFn f).isSome

/-- [valarray.transcend] `abs`, `acos`, …, `tanh` on an array: the function
found for `T` applied to each element. (The draft gives only the
*Mandates* element for these functions; the element-wise meaning is the
one the mandated function makes possible.) -/
def applyUnaryFn (E : ElementType T) (f : UnaryFn) (a : Valarray T) : Option (Valarray T) :=
  (E.unaryFn f).map (fun g => a.map g)

/-- [valarray.transcend] `atan2`/`pow` on two arrays, element-wise
(same-length precondition as for the binary operators). -/
def applyBinaryFn (E : ElementType T) (f : BinaryFn) (a b : Valarray T) :
    Option (Outcome (Valarray T)) :=
  (E.binaryFn f).map (fun g => Outcome.expects (a.size == b.size) (.ok (zipWith g a b)))

/-- [valarray.transcend] `atan2`/`pow` on an array and a value. -/
def applyBinaryFnArrayValue (E : ElementType T) (f : BinaryFn) (a : Valarray T) (x : T) :
    Option (Valarray T) :=
  (E.binaryFn f).map (fun g => a.map (fun e => g e x))

/-- [valarray.transcend] `atan2`/`pow` on a value and an array. -/
def applyBinaryFnValueArray (E : ElementType T) (f : BinaryFn) (x : T) (a : Valarray T) :
    Option (Valarray T) :=
  (E.binaryFn f).map (fun g => a.map (fun e => g x e))

/-- [valarray.transcend]/1: the function template can be used exactly when
the *Mandates* element holds. -/
theorem applyUnaryFn_isSome_iff (E : ElementType T) (f : UnaryFn) (a : Valarray T) :
    (applyUnaryFn E f a).isSome ↔ unaryFnMandates E f = .wellFormed := by
  simp [applyUnaryFn, unaryFnMandates, mandates_wellFormed_iff]

/-! ## [valarray.special] Specialized algorithms -/

/-- [valarray.special]/1 `template<class T> void swap(valarray<T>& x,
valarray<T>& y) noexcept`: equivalent to `x.swap(y)`. -/
def swapNonMember (x y : Valarray T) : Valarray T × Valarray T := x.swap y

/-- [valarray.special]/1: Supporting lemma for the preceding declaration (`swapNonMember_eq`). -/
theorem swapNonMember_eq (x y : Valarray T) : swapNonMember x y = (y, x) := rfl

end Valarray

/-! ## [template.valarray.overview] -/

/-- [template.valarray.overview]: the deduction guide
`template<class T, size_t cnt> valarray(const T(&)[cnt], size_t) -> valarray<T>;`
Given the type of the first argument, an array of `cnt` elements of
(possibly const) `T`, the guide deduces the element type `T` of the
`valarray` (and not the array type `T[cnt]`, which the constructor
`valarray(const T&, size_t)` would deduce). -/
def deductionGuide : CppType → Option CppType
  | .array (.mk _ t) (some _) => some t
  | _ => none

/-- What the implicit guide from `valarray(const T&, size_t)` would deduce
for the same argument: `T` is the whole argument type. -/
def deduceFromConstRefCtor (arg : CppType) : CppType := arg

/-- `valarray v("abc", 3)`-like initialization from a `const char[4]`
deduces `valarray<char>`. -/
example : deductionGuide (.array (.mk CV.c (.fundamental .char)) (some 4))
    = some (.fundamental .char) := rfl

/-- The guide does not apply to a non-array argument. -/
example : deductionGuide (.fundamental .int) = none := rfl

/-- [template.valarray.overview]: the member types of `valarray<T>` fixed
by the synopsis: `value_type = T`; `iterator` and `const_iterator` are
unspecified types constrained by [valarray.range]/1. -/
structure MemberTypes (T : CppType) where
  /-- `using value_type = T;` -/
  valueType : CppType
  valueType_eq : valueType = T
  /-- `using iterator = unspecified;` -/
  iterator : CppType
  /-- `using const_iterator = unspecified;` -/
  constIterator : CppType

end CppStd.Numerics.Part04

import CppStd.Ranges.Part05.ConcatIterator

/-!
# [range.concat.iterator] Further members of `concat_view::iterator`

`iterator_concept` and `iterator_category`, the default and converting
constructors, the notation introduced for the relational and the difference
operators, the `sized_sentinel_for` remarks on the two `operator-` overloads
with `default_sentinel` and the `noexcept` specifications of `iter_move` and
`iter_swap`.
-/

namespace CppStd.Ranges.Part05

/-! ### View types with prescribed facts -/

/-- A view type whose own type has the facts `f` and that is not a range when
`const`. -/
def ViewType.ofFacts (f : RangeFacts) (hi : f.input = true) : ViewType where
  isView := true
  self := f
  const := none
  sameIter := false
  sameSent := false
  hsameIter := fun h => absurd h (by simp)
  hsameSent := fun h => absurd h (by simp)
  hisView := fun _ => hi

theorem ViewType.ofFacts_maybeConst (f : RangeFacts) (hi : f.input = true) :
    (ViewType.ofFacts f hi).maybeConst false = some f := by simp [ViewType.ofFacts, ViewType.maybeConst]

/-- Facts of a type that models `input_range` but none of the stronger range
concepts. -/
def RangeFacts.inputOnly : RangeFacts where
  range := true
  input := true
  forward := false
  bidirectional := false
  randomAccess := false
  contiguous := false
  common := false
  sized := false
  approxSized := false
  constant := false
  hi := fun _ => rfl
  hf := fun h => absurd h (by simp)
  hb := fun h => absurd h (by simp)
  hr := fun h => absurd h (by simp)
  hc := fun h => absurd h (by simp)
  hs := fun h => absurd h (by simp)

/-- Lookup of a per-view fact at view index `n` (`false` outside the pack). -/
def ViewType.at (vs : List ViewType) (n : Nat) (g : ViewType → Bool) : Bool :=
  match vs[n]? with
  | some V => g V
  | none => false

theorem ViewType.at_eq (vs : List ViewType) {n : Nat} (h : n < vs.length) (g : ViewType → Bool) :
    ViewType.at vs n g = g vs[n] := by simp [ViewType.at, List.getElem?_eq_getElem h]

/-! ### `iterator_concept` ([range.concat.iterator]/1) -/

/-- [range.concat.iterator]/1: `iterator_concept` is `random_access_iterator_tag`
if `concat-is-random-access<Const, Views...>` is modeled, otherwise
`bidirectional_iterator_tag` if `concat-is-bidirectional<Const, Views...>` is
modeled, otherwise `forward_iterator_tag` if `all-forward<Const, Views...>` is
modeled, and `input_iterator_tag` otherwise. -/
def ConcatIter.iteratorConcept (c : Bool) (vs : List ViewType) : IteratorTag :=
  if concatIsRandomAccess c vs then .randomAccess
  else if concatIsBidirectional c vs then .bidirectional
  else if allForward c vs then .forward
  else .input

/-- `concat-is-random-access` gives `random_access_iterator_tag`. -/
theorem ConcatIter.iteratorConcept_of_randomAccess {c : Bool} {vs : List ViewType}
    (h : concatIsRandomAccess c vs = true) : ConcatIter.iteratorConcept c vs = .randomAccess := by
  simp [ConcatIter.iteratorConcept, h]

/-- `concat-is-bidirectional` without `concat-is-random-access` gives
`bidirectional_iterator_tag`. -/
theorem ConcatIter.iteratorConcept_of_bidirectional {c : Bool} {vs : List ViewType}
    (h₁ : concatIsRandomAccess c vs = false) (h₂ : concatIsBidirectional c vs = true) :
    ConcatIter.iteratorConcept c vs = .bidirectional := by
  simp [ConcatIter.iteratorConcept, h₁, h₂]

/-- `all-forward` without the two stronger concepts gives `forward_iterator_tag`. -/
theorem ConcatIter.iteratorConcept_of_forward {c : Bool} {vs : List ViewType}
    (h₁ : concatIsRandomAccess c vs = false) (h₂ : concatIsBidirectional c vs = false)
    (h₃ : allForward c vs = true) : ConcatIter.iteratorConcept c vs = .forward := by
  simp [ConcatIter.iteratorConcept, h₁, h₂, h₃]

/-- Without `all-forward` the concept is `input_iterator_tag`. -/
theorem ConcatIter.iteratorConcept_of_input {c : Bool} {vs : List ViewType}
    (h : allForward c vs = false) : ConcatIter.iteratorConcept c vs = .input := by
  have hn : ¬ (allForward c vs = true) := by rw [h]; simp
  have h₁ : concatIsRandomAccess c vs = false := Bool.eq_false_iff.2 fun hc =>
    hn (allForward_of_concatIsBidirectional (concatIsBidirectional_of_randomAccess hc))
  have h₂ : concatIsBidirectional c vs = false := Bool.eq_false_iff.2 fun hc =>
    hn (allForward_of_concatIsBidirectional hc)
  simp [ConcatIter.iteratorConcept, h₁, h₂]
  exact h

/-- The concept is one of the four tags and never `contiguous_iterator_tag`. -/
theorem ConcatIter.iteratorConcept_ne_contiguous (c : Bool) (vs : List ViewType) :
    ConcatIter.iteratorConcept c vs ≠ .contiguous := by
  by_cases h1 : concatIsRandomAccess c vs = true <;>
    by_cases h2 : concatIsBidirectional c vs = true <;>
    by_cases h3 : allForward c vs = true <;>
    simp [ConcatIter.iteratorConcept, h1, h2, h3]

/-! ### `iterator_category` ([range.concat.iterator]/2) -/

/-- [range.concat.iterator]/2: `iterator_category` is declared if and only if
`all-forward<Const, Views...>` is modeled (`none` models "not declared"). It is
`input_iterator_tag` if `concat-reference-t<maybe-const<Const, Views>...>` is
not a reference (`refIsReference = false`). Otherwise, with `Cs` the pack
`iterator_traits<iterator_t<maybe-const<Const, Views>>>::iterator_category...`
(here `cat V` for each `V` in `vs`), it is `random_access_iterator_tag` if every `C` derives
from `random_access_iterator_tag` and `concat-is-random-access` is modeled,
else `bidirectional_iterator_tag` if every `C` derives from it and
`concat-is-bidirectional` is modeled, else `forward_iterator_tag` if every
`C` derives from it, else `input_iterator_tag`. -/
def ConcatIter.iteratorCategory (c : Bool) (vs : List ViewType) (cat : ViewType → IteratorTag)
    (refIsReference : Bool) : Option IteratorTag :=
  if allForward c vs then
    if refIsReference then
      if vs.all (fun V => IteratorTag.derivedFrom (cat V) .randomAccess) && concatIsRandomAccess c vs then
        some .randomAccess
      else if vs.all (fun V => IteratorTag.derivedFrom (cat V) .bidirectional) && concatIsBidirectional c vs then
        some .bidirectional
      else if vs.all (fun V => IteratorTag.derivedFrom (cat V) .forward) then
        some .forward
      else some .input
    else some .input
  else none

/-- `iterator_category` is declared only when `all-forward` is modeled. -/
theorem ConcatIter.iteratorCategory_of_notForward {c : Bool} {vs : List ViewType}
    {cat : ViewType → IteratorTag} {r : Bool} (h : allForward c vs = false) :
    ConcatIter.iteratorCategory c vs cat r = none := by
  simp [ConcatIter.iteratorCategory, h]

/-- `iterator_category` is `input_iterator_tag` when `concat-reference-t` is a
prvalue, whatever the underlying categories. -/
theorem ConcatIter.iteratorCategory_of_prvalue {c : Bool} {vs : List ViewType}
    {cat : ViewType → IteratorTag} (hf : allForward c vs = true) :
    ConcatIter.iteratorCategory c vs cat false = some .input := by
  simp [ConcatIter.iteratorCategory, hf]

/-- `iterator_category` is `random_access_iterator_tag` exactly when
`all-forward` holds, `concat-reference-t` is a reference, every underlying
category derives from `random_access_iterator_tag` and
`concat-is-random-access` is modeled. -/
theorem ConcatIter.iteratorCategory_eq_randomAccess_iff {c : Bool} {vs : List ViewType}
    {cat : ViewType → IteratorTag} {r : Bool} :
    ConcatIter.iteratorCategory c vs cat r = some .randomAccess ↔
      allForward c vs = true ∧ r = true ∧ concatIsRandomAccess c vs = true ∧
        ∀ V ∈ vs, IteratorTag.derivedFrom (cat V) .randomAccess = true := by
  simp only [ConcatIter.iteratorCategory]
  by_cases hf : allForward c vs = true
  · rw [ite_eq_left hf]
    by_cases hr : r = true
    · rw [ite_eq_left hr]
      by_cases h1 : (vs.all (fun V => IteratorTag.derivedFrom (cat V) .randomAccess) &&
          concatIsRandomAccess c vs) = true
      · have h1' := Bool.and_eq_true_iff.1 h1
        rw [ite_eq_left h1]
        constructor
        · intro _; exact ⟨hf, hr, h1'.2, List.all_eq_true.1 h1'.1⟩
        · intro _; rfl
      · rw [ite_eq_right h1]
        constructor
        · intro h'
          split at h'
          · exact absurd h' (by decide)
          split at h'
          · exact absurd h' (by decide)
          · exact absurd h' (by decide)
        · intro h
          exact absurd (Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 h.2.2.2, h.2.2.1⟩) h1
    · rw [ite_eq_right hr]
      constructor
      · intro h'; cases h' 
      · intro h
        exact absurd h.2.1 hr
  · rw [ite_eq_right hf]
    constructor
    · intro h'; cases h' 
    · intro h
      exact absurd h.1 hf

theorem ViewType.ofFacts_randomAccessAt (f : RangeFacts) (hi : f.input = true) :
    (ViewType.ofFacts f hi).randomAccessAt false = f.randomAccess := by
  simp [ViewType.randomAccessAt, ViewType.ofFacts, ViewType.maybeConst]

theorem ViewType.ofFacts_commonAt (f : RangeFacts) (hi : f.input = true) :
    (ViewType.ofFacts f hi).commonAt false = f.common := by
  simp [ViewType.commonAt, ViewType.ofFacts, ViewType.maybeConst]

theorem ViewType.ofFacts_forwardAt (f : RangeFacts) (hi : f.input = true) :
    (ViewType.ofFacts f hi).forwardAt false = f.forward := by
  simp [ViewType.forwardAt, ViewType.ofFacts, ViewType.maybeConst]

theorem ViewType.ofFacts_sizedAt (f : RangeFacts) (hi : f.input = true) :
    (ViewType.ofFacts f hi).sizedAt false = f.sized := by
  simp [ViewType.sizedAt, ViewType.ofFacts, ViewType.maybeConst]

theorem allForward_singleton {c : Bool} {V : ViewType} (h : V.forwardAt c = true) :
    allForward c [V] = true := by simp [allForward, h]

/-- [range.concat.iterator]/2 example: a concatenation of list-backed ranges
(random access, common, contiguous iterators) has `iterator_concept` and
`iterator_category` `random_access_iterator_tag`. -/
example : ConcatIter.iteratorConcept false [ViewType.ofFacts (RangeFacts.listOf false) rfl] = .randomAccess
  ∧ ConcatIter.iteratorCategory false [ViewType.ofFacts (RangeFacts.listOf false) rfl] (fun _ => .contiguous) true
    = some .randomAccess := by
  have hra : concatIsRandomAccess false [ViewType.ofFacts (RangeFacts.listOf false) rfl] = true := by
    simp [concatIsRandomAccess, allRandomAccess, ViewType.ofFacts_randomAccessAt, RangeFacts.listOf]
  refine ⟨ConcatIter.iteratorConcept_of_randomAccess hra, ?_⟩
  rw [ConcatIter.iteratorCategory_eq_randomAccess_iff.2 ⟨allForward_singleton (by
    simp [ViewType.ofFacts_forwardAt, RangeFacts.listOf]), rfl, hra, fun V hV => by
    have hV' : V = ViewType.ofFacts (RangeFacts.listOf false) rfl := List.mem_singleton.1 hV
    subst hV'
    simp [IteratorTag.derivedFrom, IteratorTag.rank]⟩]

/-- A concatenation of input-only ranges has `iterator_concept` `input_iterator_tag`
and no `iterator_category`. -/
example : ConcatIter.iteratorConcept false [ViewType.ofFacts RangeFacts.inputOnly rfl] = .input
  ∧ ConcatIter.iteratorCategory false [ViewType.ofFacts RangeFacts.inputOnly rfl] (fun _ => .forward) true = none := by
  have hf : allForward false [ViewType.ofFacts RangeFacts.inputOnly rfl] = false := by
    simp [allForward, ViewType.ofFacts_forwardAt, RangeFacts.inputOnly]
  exact ⟨ConcatIter.iteratorConcept_of_input hf, ConcatIter.iteratorCategory_of_notForward hf⟩

/-! ### Constructors ([range.concat.iterator]/7, /8, /9, /10) -/

/-- [range.concat.iterator]/7: the private constructor
`iterator(parent, args...)` initializes `parent_` with `parent` and `it_` with
`args...` (modeled as the given alternative index and underlying iterator). -/
def ConcatIter.mk' (P : Pack α) (q : Nat × Nat) : ConcatIter α := ⟨P, some q⟩

theorem ConcatIter.mk'_parent (P : Pack α) (q : Nat × Nat) : (ConcatIter.mk' P q).parent = P := rfl
theorem ConcatIter.mk'_it (P : Pack α) (q : Nat × Nat) : (ConcatIter.mk' P q).it = some q := rfl

/-- `it.valueless_by_exception()`. -/
def ConcatIter.valueless (x : ConcatIter α) : Bool := x.it.isNone

theorem ConcatIter.valueless_mk' (P : Pack α) (q : Nat × Nat) : (ConcatIter.mk' P q).valueless = false := rfl

/-- [range.concat.iterator]/8: `iterator() = default`. `parent_` is
`nullptr`, and `it_` is default-constructed as the `variant` of the underlying
iterator types: it holds a default-constructed `iterator_t<maybe-const<Const, Views>[0]>`
when that type is default constructible ([variant.ctor]), in which case the
constructor is non-deleted; the constructor is deleted otherwise (modeled as
`none`). -/
def ConcatIter.defaultIt (firstIterDefaultConstructible : Bool) : Option (Nat × Nat) :=
  if firstIterDefaultConstructible then some (0, 0) else none

theorem ConcatIter.defaultIt_eq_true {b : Bool} (h : b = true) :
    ConcatIter.defaultIt b = some (0, 0) := by simp [ConcatIter.defaultIt, h]

/-- [range.concat.iterator]/9, /10: the converting constructor from
`iterator<!Const>` requires `it.it_.valueless_by_exception()` to be `false`
and initializes `it_` with `std::get<i>(std::move(it.it_))` where `i` is
`it.it_.index()`: the alternative and the underlying iterator are kept. -/
theorem ConcatIter.toConst_it (x : ConcatIter α) : (x.toConst).it = x.it := rfl
theorem ConcatIter.toConst_parent (x : ConcatIter α) : (x.toConst).parent = x.parent := rfl

/-- A non-valueless iterator stays non-valueless after the conversion. -/
theorem ConcatIter.toConst_valueless (x : ConcatIter α) (h : x.valueless = false) :
    (x.toConst).valueless = false := h

/-- The conversion preserves the global offset. -/
theorem ConcatIter.toConst_global (x : ConcatIter α) : (x.toConst).global = x.global := rfl

/-! ### The relational operators ([range.concat.iterator]/24, /25, /26, /27) -/

/-- [range.concat.iterator]/26: "Let `op` be the operator": one of `<`, `>`,
`<=`, `>=` (and `op<=>` for the three-way comparison, [range.concat.iterator]/28). -/
inductive RelOp where
  /-- `<` -/
  | lt
  /-- `>` -/
  | gt
  /-- `<=` -/
  | le
  /-- `>=` -/
  | ge
  deriving Repr, DecidableEq

/-- [range.concat.iterator]/25, /26, /27: for each relational operator `op`,
`x op y` is `x.it_ op y.it_`: the alternatives are compared by index first and,
when they are equal, the underlying iterators by offset ([variant.relops]). -/
def ConcatIter.relOp (op : RelOp) (x y : ConcatIter α) : Bool :=
  match x.it, y.it with
  | some (nx, px), some (ny, py) =>
      match op with
      | .lt => variantLt nx px ny py
      | .gt => variantLt ny py nx px
      | .le => !variantLt ny py nx px
      | .ge => !variantLt nx px ny py
  | _, _ => false

/-- `operator<` is the `<` instance of the common definition. -/
theorem ConcatIter.relOp_lt (x y : ConcatIter α) : x.relOp .lt y = x.lt y := rfl

/-- `operator>` is `y.it_ < x.it_`. -/
theorem ConcatIter.relOp_gt (x y : ConcatIter α) {nx px ny py : Nat}
    (hx : x.it = some (nx, px)) (hy : y.it = some (ny, py)) :
    x.relOp .gt y = variantLt ny py nx px := by simp [ConcatIter.relOp, hx, hy]

/-- `operator<=` is `!(y.it_ < x.it_)` and `operator>=` is `!(x.it_ < y.it_)`
for non-valueless iterators. -/
theorem ConcatIter.relOp_le (x y : ConcatIter α) (hx : x.valueless = false) (hy : y.valueless = false) :
    x.relOp .le y = !x.relOp .gt y ∧ x.relOp .ge y = !x.relOp .lt y := by
  match hx' : x.it, hy' : y.it with
  | some (nx, px), some (ny, py) => simp [ConcatIter.relOp, hx', hy']
  | none, _ => rw [ConcatIter.valueless, hx'] at hx; exact absurd hx (by simp)
  | some _, none => rw [ConcatIter.valueless, hy'] at hy; exact absurd hy (by simp)

/-- `variant` ordering: different alternatives are ordered by index, the same
alternative by offset. -/
theorem variantLt_iff (nx px ny py : Nat) : variantLt nx px ny py = true ↔ nx < ny ∨ (nx = ny ∧ px < py) := by
  simp only [variantLt]
  by_cases h : nx ≠ ny
  · rw [ite_eq_left h, decide_eq_true_eq]
    constructor
    · intro hl; exact Or.inl hl
    · intro hr
      cases hr with
      | inl hl => exact hl
      | inr hne' => exact absurd hne'.1 h
  · rw [ite_eq_right h, decide_eq_true_eq]
    have heq : nx = ny := by simpa using h
    constructor
    · intro hp; exact Or.inr ⟨heq, hp⟩
    · intro hr
      cases hr with
      | inl hl => exact absurd heq (by omega)
      | inr e => exact e.2

/-- For non-valueless iterators exactly one of `x < y`, `y < x` holds or the
iterators are equal, so `x <= y` is `x < y ∨ x == y`. -/
theorem ConcatIter.relOp_le_iff (P : Pack α) (nx px ny py : Nat) :
    (⟨P, some (nx, px)⟩ : ConcatIter α).relOp .le ⟨P, some (ny, py)⟩ = true ↔
      (⟨P, some (nx, px)⟩ : ConcatIter α).lt ⟨P, some (ny, py)⟩ = true ∨
        (⟨P, some (nx, px)⟩ : ConcatIter α).equal ⟨P, some (ny, py)⟩ = true := by
  simp only [ConcatIter.relOp, ConcatIter.lt, ConcatIter.equal, beq_iff_eq, Option.some.injEq,
    Prod.mk.injEq]
  have hl := variantLt_iff nx px ny py
  have hr := variantLt_iff ny py nx px
  by_cases h : variantLt ny py nx px = true
  · rw [h, Bool.not_true]
    simp only [Bool.false_eq_true, false_iff]
    intro hlt
    rcases hlt with hlt | ⟨heq, hlt⟩
    · rcases hl.1 hlt with hlt' | ⟨heq, _⟩
      · rcases hr.1 h with nyx | ⟨heq2, _⟩
        · exact absurd hlt' (by omega)
        · exact absurd heq2 (by omega)
      · rcases hr.1 h with nyx | ⟨_, hpy⟩
        · exact absurd heq (by omega)
        · exact absurd hlt (by omega)
    · rcases hr.1 h with nyx | ⟨_, hpy⟩
      · exact absurd heq (by omega)
      · exact absurd hlt (by omega)
  · have hfalse : variantLt ny py nx px = false := by
      cases hv : variantLt ny py nx px with
      | false => rfl
      | true => rw [hv] at h; exact absurd rfl h
    rw [hfalse, Bool.not_false]
    constructor
    · intro _
      by_cases hlt : variantLt nx px ny py = true
      · exact Or.inl hlt
      · have hny : ¬ nx < ny := fun hn => absurd (hl.2 (Or.inl hn)) hlt
        have hyn : ¬ ny < nx := fun hn => absurd (hr.2 (Or.inl hn)) h
        have hxy : nx = ny :=
          Nat.le_antisymm (Nat.le_of_not_lt (a := ny) (b := nx) hyn) (Nat.le_of_not_lt (a := nx) (b := ny) hny)
        subst hxy
        have hpy : ¬ px < py := fun hp => absurd (hl.2 (Or.inr ⟨rfl, hp⟩)) hlt
        have hypx : ¬ py < px := fun hp => absurd (hr.2 (Or.inr ⟨rfl, hp⟩)) h
        exact Or.inr ⟨rfl, Nat.le_antisymm (Nat.le_of_not_lt (a := py) (b := px) hypx)
          (Nat.le_of_not_lt (a := px) (b := py) hpy)⟩
    · intro _; rfl

/-- [range.concat.iterator]/27, /28: `x <=> y` is `x.it_ <=> y.it_`: `lt` when
`x.it_ < y.it_`, `eq` when `x.it_ == y.it_` and `gt` otherwise (`none` when
valueless). -/
def ConcatIter.cmp (x y : ConcatIter α) : Option Ordering :=
  match x.it, y.it with
  | some _, some _ =>
      if x.lt y then some .lt else if x.equal y then some .eq else some .gt
  | _, _ => none

/-- [range.concat.iterator]/27: `x < y` gives `x <=> y == lt`. -/
theorem ConcatIter.cmp_of_lt (P : Pack α) (nx px ny py : Nat) (h : variantLt nx px ny py = true) :
    (⟨P, some (nx, px)⟩ : ConcatIter α).cmp ⟨P, some (ny, py)⟩ = some .lt := by
  simp only [ConcatIter.cmp, ConcatIter.lt]
  exact ite_eq_left (by simpa using h)

/-- [range.concat.iterator]/27: `x == y` gives `x <=> y == eq`. -/
theorem ConcatIter.cmp_of_eq (P : Pack α) (nx px ny py : Nat) (h : nx = ny ∧ px = py) :
    (⟨P, some (nx, px)⟩ : ConcatIter α).cmp ⟨P, some (ny, py)⟩ = some .eq := by
  obtain ⟨h1, h2⟩ := h
  subst h1
  subst h2
  simp [ConcatIter.cmp, ConcatIter.lt, ConcatIter.equal, variantLt]

/-- [range.concat.iterator]/27: `y < x` gives `x <=> y == gt`. -/
theorem ConcatIter.cmp_of_gt (P : Pack α) (nx px ny py : Nat) (h : variantLt ny py nx px = true) :
    (⟨P, some (nx, px)⟩ : ConcatIter α).cmp ⟨P, some (ny, py)⟩ = some .gt := by
  have hlt : ¬ ((⟨P, some (nx, px)⟩ : ConcatIter α).lt ⟨P, some (ny, py)⟩ = true) := by
    intro hl
    have h1 := (variantLt_iff nx px ny py).1 (by simpa [ConcatIter.lt] using hl)
    have h2 := (variantLt_iff ny py nx px).1 h
    rcases h1 with h1 | ⟨_, _⟩ <;> rcases h2 with h2 | ⟨_, _⟩ <;> omega
  have heq : ¬ ((⟨P, some (nx, px)⟩ : ConcatIter α).equal ⟨P, some (ny, py)⟩ = true) := by
    intro he
    simp only [ConcatIter.equal, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at he
    rw [he.1, he.2] at h
    simp [variantLt] at h
  simp only [ConcatIter.cmp, ite_eq_right hlt, ite_eq_right heq]

/-- [range.concat.iterator]/27: the three-way result determines which of
`x < y`, `x == y`, `y < x` holds; for non-valueless iterators exactly one does. -/
theorem ConcatIter.lt_of_cmp {P : Pack α} {nx px ny py : Nat}
    (h : (⟨P, some (nx, px)⟩ : ConcatIter α).cmp ⟨P, some (ny, py)⟩ = some .lt) :
    (⟨P, some (nx, px)⟩ : ConcatIter α).lt ⟨P, some (ny, py)⟩ = true := by
  simp only [ConcatIter.cmp] at h
  by_cases hlt : (⟨P, some (nx, px)⟩ : ConcatIter α).lt ⟨P, some (ny, py)⟩ = true
  · exact hlt
  · rw [ite_eq_right hlt] at h
    by_cases heq : (⟨P, some (nx, px)⟩ : ConcatIter α).equal ⟨P, some (ny, py)⟩ = true
    · rw [ite_eq_left heq] at h; exact absurd h (by decide)
    · rw [ite_eq_right heq] at h; exact absurd h (by decide)

theorem ConcatIter.eq_of_cmp {P : Pack α} {nx px ny py : Nat}
    (h : (⟨P, some (nx, px)⟩ : ConcatIter α).cmp ⟨P, some (ny, py)⟩ = some .eq) :
    (⟨P, some (nx, px)⟩ : ConcatIter α).equal ⟨P, some (ny, py)⟩ = true := by
  simp only [ConcatIter.cmp] at h
  by_cases hlt : (⟨P, some (nx, px)⟩ : ConcatIter α).lt ⟨P, some (ny, py)⟩ = true
  · rw [ite_eq_left hlt] at h; exact absurd h (by decide)
  · rw [ite_eq_right hlt] at h
    by_cases heq : (⟨P, some (nx, px)⟩ : ConcatIter α).equal ⟨P, some (ny, py)⟩ = true
    · exact heq
    · rw [ite_eq_right heq] at h; exact absurd h (by decide)

theorem ConcatIter.gt_of_cmp {P : Pack α} {nx px ny py : Nat}
    (h : (⟨P, some (nx, px)⟩ : ConcatIter α).cmp ⟨P, some (ny, py)⟩ = some .gt) :
    (⟨P, some (ny, py)⟩ : ConcatIter α).lt ⟨P, some (nx, px)⟩ = true := by
  simp only [ConcatIter.cmp] at h
  by_cases hlt : (⟨P, some (nx, px)⟩ : ConcatIter α).lt ⟨P, some (ny, py)⟩ = true
  · rw [ite_eq_left hlt] at h; exact absurd h (by decide)
  · rw [ite_eq_right hlt] at h
    by_cases heq : (⟨P, some (nx, px)⟩ : ConcatIter α).equal ⟨P, some (ny, py)⟩ = true
    · rw [ite_eq_left heq] at h; exact absurd h (by decide)
    · rw [ite_eq_right heq] at h
      have h1 : ¬ (nx < ny ∨ (nx = ny ∧ px < py)) := fun hr => hlt ((variantLt_iff nx px ny py).2 hr)
      have h2 : ¬ (nx = ny ∧ px = py) := fun he => heq (by
        simp only [ConcatIter.equal, beq_iff_eq, Option.some.injEq, Prod.mk.injEq]
        exact he)
      refine (variantLt_iff ny py nx px).2 ?_
      by_cases hnxny : nx = ny
      · subst hnxny
        exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl (by omega)

/-- [range.concat.iterator]/14: the `operator++(int)` that returns `iterator`
(`= default`, present when `all-forward` is modeled) returns the iterator
before the increment and increments it. -/
def ConcatIter.postIncIter (x : ConcatIter α) : ConcatIter α × ConcatIter α := (x, x.next)

theorem ConcatIter.postIncIter_snd (x : ConcatIter α) : x.postIncIter.2 = x.next := rfl

/-- [range.concat.iterator]/29: `operator+(difference_type n, const iterator& it)`
is `it + n`. -/
def ConcatIter.addLeft (n : Int) (x : ConcatIter α) : ConcatIter α := x.add n

theorem ConcatIter.addLeft_eq (n : Int) (x : ConcatIter α) : x.addLeft n = x.add n := rfl

/-! ### `operator-(x, y)` and `operator-` with `default_sentinel` ([range.concat.iterator]/31-37) -/

/-- [range.concat.iterator]/32: `i_x` denotes `x.it_.index()` and `i_y` denotes
`y.it_.index()`. -/
def ConcatIter.index (x : ConcatIter α) : Option Nat := x.it.map Prod.fst

/-- The offset of `x.it_` within its alternative (the `std::get<i_x>(x.it_)`). -/
def ConcatIter.offset (x : ConcatIter α) : Option Nat := x.it.map Prod.snd

theorem ConcatIter.index_mk' (P : Pack α) (n p : Nat) : (ConcatIter.mk' P (n, p)).index = some n := rfl
theorem ConcatIter.offset_mk' (P : Pack α) (n p : Nat) : (ConcatIter.mk' P (n, p)).offset = some p := rfl

/-- `d_y`: `ranges::distance(std::get<i_y>(y.it_), ranges::end(...))`, the
number of elements from the iterator to the end of its view (as an
`iter_difference_t`). -/
def Pack.distToEnd (_P : Pack α) (n p : Nat) : Int := (_P.sizeAt n : Int) - p

/-- `d_x`: `ranges::distance(ranges::begin(...), std::get<i_x>(x.it_))`, the
number of elements from the begin of the view to the iterator. -/
def Pack.distFromBegin (_P : Pack α) (_n p : Nat) : Int := p

/-- [range.concat.iterator]/31, /32, /33: `x - y` in terms of the notation of
`/32`: `some` of `x.parent.diffIter` when both iterators are non-valueless,
`none` otherwise. -/
def ConcatIter.diff (x y : ConcatIter α) : Option Int :=
  x.index.bind fun nx => x.offset.bind fun px =>
    y.index.bind fun ny => y.offset.bind fun py => some (x.parent.diffIter nx px ny py)

/-- For non-valueless iterators `x - y` is `diffIter` on the indices and offsets. -/
theorem ConcatIter.diff_eq (x y : ConcatIter α) {nx px ny py : Nat}
    (hx : x.it = some (nx, px)) (hy : y.it = some (ny, py)) :
    x.diff y = some (x.parent.diffIter nx px ny py) := by
  simp [ConcatIter.diff, ConcatIter.index, ConcatIter.offset, hx, hy]

/-- `operator-(x, y)` is `none` (not evaluated: a precondition fails) when `x`
is valueless. -/
theorem ConcatIter.diff_of_valueless (x y : ConcatIter α) (h : x.valueless = true) : x.diff y = none := by
  simp only [ConcatIter.valueless, Option.isNone_iff_eq_none] at h
  simp [ConcatIter.diff, ConcatIter.index, h]

/-- The definition of [range.concat.iterator]/31 in terms of the distances
`d_y`, `d_x` of `/32`: `d_y + s + d_x` when `i_x > i_y`, `-(y - x)` when
`i_x < i_y` and the difference of the underlying iterators otherwise. -/
theorem Pack.diffIter_def (P : Pack α) (nx px ny py : Nat) :
    P.diffIter nx px ny py =
      if nx > ny then
        P.distToEnd ny py + (P.sumSizes (ny + 1) nx : Int) + P.distFromBegin nx px
      else if nx < ny then -(P.diffIter ny py nx px)
      else P.distFromBegin nx px - P.distFromBegin ny py := by
  rw [diffIter]
  simp only [Pack.distToEnd, Pack.distFromBegin]

/-- [range.concat.iterator]/34: `x - default_sentinel` agrees with
`x - end()` when `end()` yields the iterator at the end of the last view. -/
theorem Pack.diffDefault_eq_end (P : Pack α) (nx px : Nat) (hnx : nx < P.count) :
    P.diffDefault nx px = P.diffIter nx px (P.count - 1) (P.sizeAt (P.count - 1)) := by
  by_cases hl : nx + 1 = P.count
  · have hny : P.count - 1 = nx := by omega
    rw [diffDefault, diffIter, hny]
    simp only [gt_iff_lt]
    rw [ite_eq_right (Nat.lt_irrefl nx), ite_eq_right (Nat.lt_irrefl nx)]
    have hs : P.sumSizes (nx + 1) P.count = 0 := by
      simp only [sumSizes]
      rw [← hl, P.offsetOf_succ nx, Nat.sub_self]
    rw [hs]
    simp only [Int.natCast_zero]
    omega
  · have hlt : nx < P.count - 1 := by omega
    rw [diffDefault, diffIter]
    simp only [gt_iff_lt]
    rw [ite_eq_right (by omega : ¬ P.count - 1 < nx), ite_eq_left hlt, diffIter]
    simp only [gt_iff_lt]
    rw [ite_eq_left hlt]
    have hc1 : P.count - 1 + 1 = P.count := by omega
    have hoff : P.offsetOf P.count = P.offsetOf (P.count - 1) + P.sizeAt (P.count - 1) := by
      rw [← P.offsetOf_succ (P.count - 1), hc1]
    have hs : P.sumSizes (nx + 1) P.count = P.sumSizes (nx + 1) (P.count - 1) + P.sizeAt (P.count - 1) := by
      simp only [sumSizes]
      rw [hoff]
      have hle : P.offsetOf (nx + 1) ≤ P.offsetOf (P.count - 1) := P.offsetOf_le_of_le _ _ (by omega)
      omega
    rw [hs, Int.natCast_add]
    omega

/-! ### The `sized_sentinel_for` remarks ([range.concat.iterator]/35, /37) -/

/-- Facts about the iterator and sentinel types of the views that the
`requires`-clauses and `noexcept` specifications of [range.concat.iterator]
mention; one `Bool` per view type. -/
structure IterTypeFacts where
  /-- `sized_sentinel_for<sentinel_t<maybe-const<Const, V>>, iterator_t<maybe-const<Const, V>>>` -/
  sizedSentinelFor : ViewType → Bool
  /-- `is_nothrow_invocable_v<decltype(ranges::iter_move), const iterator_t<maybe-const<Const, V>>&>` -/
  nothrowIterMove : ViewType → Bool
  /-- `is_nothrow_convertible_v<range_rvalue_reference_t<maybe-const<Const, V>>, concat-rvalue-reference-t<...>>` -/
  nothrowConvert : ViewType → Bool
  /-- `indirectly_swappable<iterator_t<maybe-const<Const, V>>>` -/
  indirectlySwappable : ViewType → Bool
  /-- `noexcept(ranges::iter_swap(its, its))` for lvalues `its` of type
  `const iterator_t<maybe-const<Const, V>>` -/
  nothrowIterSwap : ViewType → Bool

/-- The number of `++` applications needed by `ranges::distance(i, s)` for an
iterator at offset `p` and a sentinel at offset `sz`: `1` (a single `-`) when
`sized_sentinel_for` is modeled ([iterator.concept.sizedsentinel]/1),
`sz - p` when the distance is computed by incrementing. -/
def distanceCost (sizedSentinel : Bool) (sz p : Nat) : Nat :=
  if sizedSentinel then 1 else sz - p

theorem distanceCost_true (sz p : Nat) : distanceCost true sz p = 1 := by simp [distanceCost]
theorem distanceCost_false (sz p : Nat) : distanceCost false sz p = sz - p := by simp [distanceCost]

/-- [range.concat.iterator]/35: the expression in the `requires`-clause of
`operator-(const iterator& x, default_sentinel_t)`: `sized_sentinel_for` for
every view and `sized_range<maybe-const<Const, Fs>>` for the pack `Fs` of all
views except the first. -/
def diffDefaultRequires (c : Bool) (f : IterTypeFacts) (vs : List ViewType) : Bool :=
  vs.all (fun V => f.sizedSentinelFor V) && (vs.drop 1).all (fun V => V.sizedAt c)

/-- [range.concat.iterator]/37: the `requires`-clause of
`operator-(default_sentinel_t, const iterator& x)` is the same expression. -/
def diffDefaultRevRequires (c : Bool) (f : IterTypeFacts) (vs : List ViewType) : Bool :=
  diffDefaultRequires c f vs

theorem diffDefaultRevRequires_eq (c : Bool) (f : IterTypeFacts) (vs : List ViewType) :
    diffDefaultRevRequires c f vs = diffDefaultRequires c f vs := rfl

/-- The first view need not be a `sized_range`. -/
theorem diffDefaultRequires_cons (c : Bool) (f : IterTypeFacts) (V : ViewType) (vs : List ViewType) :
    diffDefaultRequires c f (V :: vs) =
      (f.sizedSentinelFor V && vs.all (fun W => f.sizedSentinelFor W) && vs.all (fun W => W.sizedAt c)) := by
  simp [diffDefaultRequires, Bool.and_assoc]

/-- For views whose ranges are all sized (e.g. list-backed ranges), the second
conjunct holds. -/
theorem diffDefaultRequires_of_all_sized {c : Bool} {f : IterTypeFacts} {vs : List ViewType}
    (h : ∀ V ∈ vs, V.sizedAt c = true ∧ f.sizedSentinelFor V = true) :
    diffDefaultRequires c f vs = true := by
  simp only [diffDefaultRequires, List.all_eq_true, Bool.and_eq_true]
  refine ⟨fun V hV => (h V hV).2, fun V hV => (h V (List.drop_subset 1 vs hV)).1⟩

/-- Cost of `ranges::distance(std::get<i>(views_))` summed over the views with
index in `[n, count)`, each `1` when `g i` (the view is sized) and the view's
size otherwise; auxiliary with fuel `m`. -/
def Pack.sizeCostAux (P : Pack α) (g : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n => distanceCost (g n) (P.sizeAt n) 0 + P.sizeCostAux g m (n + 1)

/-- Cost of `ranges::distance(std::get<i>(views_))` summed over the views with
index in `[n, count)`. -/
def Pack.sizeCost (P : Pack α) (g : Nat → Bool) (n : Nat) : Nat := P.sizeCostAux g (P.count - n) n

theorem Pack.sizeCost_eq (P : Pack α) (g : Nat → Bool) (n : Nat) (hn : n < P.count) :
    P.sizeCost g n = distanceCost (g n) (P.sizeAt n) 0 + P.sizeCost g (n + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, P.count - n = m + 1 := ⟨P.count - (n + 1), by omega⟩
  rw [show P.sizeCost g n = P.sizeCostAux g (P.count - n) n from rfl, hm, Pack.sizeCostAux]
  have hm' : m = P.count - (n + 1) := by omega
  rw [hm']
  rfl

/-- Membership of the `n`-th element (`n > 0`) in `drop 1`. -/
theorem List.mem_drop_one_of_lt {α : Type} : ∀ (vs : List α) (n : Nat) (hn : n < vs.length), 0 < n →
    vs[n]'hn ∈ vs.drop 1
  | [], n, h, _ => absurd h (Nat.not_lt_zero n)
  | _ :: l, n + 1, _, _ => by
      have hn : n < l.length := by simpa using ‹n + 1 < (_ :: l).length›
      show l[n]'(by simpa using hn) ∈ List.drop 1 (_ :: l)
      simp only [List.drop_one, List.tail_cons]
      exact List.getElem_mem hn

/-- Every view from `n0` on sized: the cost is the number of views. -/
theorem Pack.sizeCostAux_const (P : Pack α) {g : Nat → Bool} (n0 : Nat)
    (hg : ∀ n, n0 ≤ n → n < P.count → g n = true) :
    ∀ (m n : Nat), n0 ≤ n → n + m = P.count → P.sizeCostAux g m n = m := by
  intro m
  induction m with
  | zero => intro n _ _; rfl
  | succ m ih =>
      intro n hn0 h
      rw [Pack.sizeCostAux, hg n hn0 (by omega), distanceCost_true, ih (n + 1) (by omega) (by omega)]
      omega

/-- Every view sized: the cost is the number of views from `n` on. -/
theorem Pack.sizeCost_const (P : Pack α) {g : Nat → Bool} (n0 : Nat)
    (hg : ∀ n, n0 ≤ n → n < P.count → g n = true) (n : Nat) (hn0 : n0 ≤ n) (hn : n ≤ P.count) :
    P.sizeCost g n = P.count - n := by
  obtain ⟨m, hm⟩ : ∃ m, P.count - n = m := ⟨_, rfl⟩
  rw [show P.sizeCost g n = P.sizeCostAux g (P.count - n) n from rfl, hm, P.sizeCostAux_const n0 hg m n hn0 (by omega)]

/-- A view that is not sized contributes its full size to the cost. -/
theorem Pack.sizeCostAux_ge (P : Pack α) (g : Nat → Bool) (k : Nat) : ∀ (m n : Nat), n ≤ k → k < n + m →
    distanceCost (g k) (P.sizeAt k) 0 ≤ P.sizeCostAux g m n := by
  intro m
  induction m with
  | zero => intro n h1 h2; omega
  | succ m ih =>
      intro n h1 h2
      rw [Pack.sizeCostAux]
      by_cases hk : n = k
      · subst hk; omega
      · exact Nat.le_trans (ih (n + 1) (by omega) (by omega)) (Nat.le_add_left _ _)

/-- Whether the view with index `n` models `sized_range<maybe-const<Const, V>>`
(`false` outside the pack). -/
def Pack.sizedCostAt (vs : List ViewType) (c : Bool) (n : Nat) : Bool :=
  ViewType.at vs n (fun V => V.sizedAt c)

/-- [range.concat.iterator]/34, /35: the number of steps of `operator-(x, default_sentinel)`
for an iterator in view `nx` at offset `px`: the distance from the iterator to
the end of its view plus, for each later view, the cost of
`ranges::distance` on that view. -/
def Pack.diffDefaultCost (P : Pack α) (c : Bool) (vs : List ViewType) (f : IterTypeFacts) (nx px : Nat) : Nat :=
  distanceCost (ViewType.at vs nx f.sizedSentinelFor) (P.sizeAt nx) px + P.sizeCost (Pack.sizedCostAt vs c) (nx + 1)

/-- Under the `requires`-clause the cost of `x - default_sentinel` is one step
for the distance in the current view plus one step per later view: a constant
depending only on the number of views, not on the number of elements. -/
theorem Pack.diffDefaultCost_of_requires (P : Pack α) (c : Bool) (vs : List ViewType) (f : IterTypeFacts)
    (hvs : vs.length = P.count) (nx px : Nat) (hn : nx < P.count)
    (h : diffDefaultRequires c f vs = true) :
    P.diffDefaultCost c vs f nx px = 1 + (P.count - (nx + 1)) := by
  simp only [diffDefaultRequires, List.all_eq_true, Bool.and_eq_true] at h
  have hg : ∀ n, 1 ≤ n → n < P.count → Pack.sizedCostAt vs c n = true := by
    intro n hn0 hn'
    have hn'' : n < vs.length := by rw [hvs]; exact hn'
    show ViewType.at vs n (fun V => V.sizedAt c) = true
    rw [ViewType.at_eq _ hn'']
    exact h.2 vs[n] (List.mem_drop_one_of_lt vs n hn'' hn0)
  show distanceCost (ViewType.at vs nx f.sizedSentinelFor) (P.sizeAt nx) px + P.sizeCost (Pack.sizedCostAt vs c) (nx + 1) = _
  have h1 : distanceCost (ViewType.at vs nx f.sizedSentinelFor) (P.sizeAt nx) px = 1 := by
    have hn' : nx < vs.length := by rw [hvs]; exact hn
    rw [ViewType.at_eq _ hn', h.1 vs[nx] (List.getElem_mem hn'), distanceCost_true]
  rw [h1, P.sizeCost_const 1 hg (nx + 1) (by omega) (by omega)]

/-- If a later view is not a `sized_range`, the cost of `x - default_sentinel`
is at least the number of elements of that view: the `requires`-clause is what
makes the operator constant time in the number of elements. -/
theorem Pack.diffDefaultCost_ge_of_notSized (P : Pack α) (c : Bool) (vs : List ViewType) (f : IterTypeFacts)
    (hvs : vs.length = P.count) {nx k : Nat} (hk : nx < k) (hk' : k < P.count)
    (hnot : (vs[k]).sizedAt c = false) :
    P.sizeAt k ≤ P.diffDefaultCost c vs f nx 0 := by
  have h1 : nx + 1 ≤ P.count := by omega
  have hkm : k < (nx + 1) + (P.count - (nx + 1)) := by omega
  have hk'' : k < vs.length := by rw [hvs]; exact hk'
  have hg : Pack.sizedCostAt vs c k = false := by
    show ViewType.at vs k (fun V => V.sizedAt c) = false
    rw [ViewType.at_eq _ hk'', hnot]
  have hge := P.sizeCostAux_ge (Pack.sizedCostAt vs c) k
    (P.count - (nx + 1)) (nx + 1) (by omega) hkm
  rw [hg, distanceCost_false, Nat.sub_zero] at hge
  show distanceCost (ViewType.at vs nx f.sizedSentinelFor) (P.sizeAt nx) 0 + P.sizeCost (Pack.sizedCostAt vs c) (nx + 1) ≥ _
  exact Nat.le_trans hge (Nat.le_add_left _ _)

/-! ### `noexcept` of `iter_move` ([range.concat.iterator]/38, /39, /40) -/

/-- [range.concat.iterator]/40: the exception specification of `iter_move`:
`true` iff for every view `ranges::iter_move` is nothrow invocable on a const
iterator and the rvalue reference of the view converts nothrow to
`concat-rvalue-reference-t<maybe-const<Const, Views>...>`. -/
def iterMoveNoexcept (f : IterTypeFacts) (vs : List ViewType) : Bool :=
  vs.all fun V => f.nothrowIterMove V && f.nothrowConvert V

theorem iterMoveNoexcept_eq (f : IterTypeFacts) (vs : List ViewType) :
    iterMoveNoexcept f vs = true ↔ ∀ V ∈ vs, f.nothrowIterMove V = true ∧ f.nothrowConvert V = true := by
  simp [iterMoveNoexcept, List.all_eq_true, Bool.and_eq_true]

/-- `iter_move` is noexcept for a single view exactly when both conditions hold
for it. -/
theorem iterMoveNoexcept_singleton (f : IterTypeFacts) (V : ViewType) :
    iterMoveNoexcept f [V] = (f.nothrowIterMove V && f.nothrowConvert V) := by
  simp [iterMoveNoexcept]

/-- The exception specification is inherited by sub-packs. -/
theorem iterMoveNoexcept_of_sublist (f : IterTypeFacts) {vs ws : List ViewType} (h : ws ⊆ vs)
    (hv : iterMoveNoexcept f vs = true) : iterMoveNoexcept f ws = true :=
  (iterMoveNoexcept_eq f ws).2 fun V hV => (iterMoveNoexcept_eq f vs).1 hv V (h hV)

/-- [range.concat.iterator]/43 (unnumbered last paragraph): the expression in the
`requires`-clause of `iter_swap`:
`swappable_with<iter_reference_t<iterator>, iter_reference_t<iterator>>` and
`indirectly_swappable<iterator_t<maybe-const<Const, Views>>>` for every view. -/
def iterSwapRequires (f : IterTypeFacts) (swappableRef : Bool) (vs : List ViewType) : Bool :=
  swappableRef && vs.all fun V => f.indirectlySwappable V

theorem iterSwapRequires_eq (f : IterTypeFacts) {b : Bool} {vs : List ViewType} :
    iterSwapRequires f b vs = true ↔ b = true ∧ ∀ V ∈ vs, f.indirectlySwappable V = true := by
  simp [iterSwapRequires, List.all_eq_true, Bool.and_eq_true]

/-- [range.concat.iterator]/43: the exception specification of `iter_swap`:
`noexcept(ranges::swap(*x, *y))` and `noexcept(ranges::iter_swap(its, its))` for
every view. -/
def iterSwapNoexcept (f : IterTypeFacts) (swapRefsNoexcept : Bool) (vs : List ViewType) : Bool :=
  swapRefsNoexcept && vs.all fun V => f.nothrowIterSwap V

theorem iterSwapNoexcept_eq (f : IterTypeFacts) {b : Bool} {vs : List ViewType} :
    iterSwapNoexcept f b vs = true ↔ b = true ∧ ∀ V ∈ vs, f.nothrowIterSwap V = true := by
  simp [iterSwapNoexcept, List.all_eq_true, Bool.and_eq_true]

/-- `iter_swap` is noexcept and enabled for a single view exactly when all
three per-view conditions hold. -/
theorem iterSwap_singleton (f : IterTypeFacts) {b : Bool} (V : ViewType) :
    iterSwapNoexcept f b [V] = (b && f.nothrowIterSwap V) ∧
      iterSwapRequires f b [V] = (b && f.indirectlySwappable V) := by
  simp [iterSwapNoexcept, iterSwapRequires]

/-! ### `iter_swap` ([range.concat.iterator]/41, /42, /43) -/

/-- `ranges::iter_swap(it1, it2)` on two iterators of the same view: the
elements at the two offsets are exchanged. -/
def Under.swapAt [Inhabited α] (u : Under α) (px py : Nat) : Under α :=
  u.setElem px (u.elems.getD py default) |>.setElem py (u.elems.getD px default)

/-- `ranges::iter_swap(it1, it2)` on two iterators of the same view exchanges
the two elements. -/
theorem Under.swapAt_read [Inhabited α] (u : Under α) (px py : Nat) (hpx : px < u.size)
    (hpy : py < u.size) :
    (u.swapAt px py).read px = u.read py ∧ (u.swapAt px py).read py = u.read px := by
  have hpx' : px < u.elems.length := hpx
  have hpy' : py < u.elems.length := hpy
  simp only [Under.swapAt, Under.setElem, Under.read, List.getElem?_set, List.length_set, List.getD_eq_getElem _ _ hpx',
    List.getD_eq_getElem _ _ hpy']
  by_cases h : px = py
  · subst h
    simp [hpx']
  · simp [hpx', hpy']
    intro h'
    exact absurd h'.symm h

/-- [range.concat.iterator]/42: the effect of `iter_swap(x, y)` on the pack:
`ranges::iter_swap(it1, it2)` when `x` and `y` hold iterators of the same view
(`is_same_v<decltype(it1), decltype(it2)>`) and `ranges::swap(*x, *y)` (the
function `Pack.swapAt`) otherwise. -/
def Pack.iterSwap [Inhabited α] (P : Pack α) (nx px ny py : Nat) : Pack α :=
  if nx = ny then
    { views := P.views.set nx ((P.views.getD nx default).swapAt px py)
      notEmpty := by
        intro h
        have hl := congrArg List.length h
        simp only [List.length_set, List.length_nil] at hl
        have hc := P.count_pos
        rw [count] at hc
        omega }
  else P.swapAt nx px ny py

/-- Different alternatives: the effect is `ranges::swap(*x, *y)`. -/
theorem Pack.iterSwap_of_ne [Inhabited α] (P : Pack α) (nx px ny py : Nat) (h : nx ≠ ny) :
    P.iterSwap nx px ny py = P.swapAt nx px ny py := by simp [Pack.iterSwap, h]

/-- Same alternative: only that view changes, by `ranges::iter_swap` on it. -/
theorem Pack.iterSwap_same [Inhabited α] (P : Pack α) (nx px py : Nat) :
    (P.iterSwap nx px nx py).views = P.views.set nx ((P.views.getD nx default).swapAt px py) := by
  simp [Pack.iterSwap]

/-- [range.concat.iterator]/42: `iter_swap(x, y)` with both iterators in the same
view exchanges the two elements and leaves every other element unchanged. -/
theorem Pack.iterSwap_same_view [Inhabited α] (P : Pack α) (nx px py : Nat) (hnx : nx < P.count)
    (hpx : px < P.sizeAt nx) (hpy : py < P.sizeAt nx) :
    (P.iterSwap nx px nx py).readAt nx px = P.readAt nx py ∧
      (P.iterSwap nx px nx py).readAt nx py = P.readAt nx px ∧
      ∀ n p, n ≠ nx → (P.iterSwap nx px nx py).readAt n p = P.readAt n p := by
  have hpx' : px < (P.views[nx] : Under α).elems.length := by
    have h := hpx
    rw [P.sizeAt_eq nx hnx] at h; exact h
  have hpy' : py < (P.views[nx] : Under α).elems.length := by
    have h := hpy
    rw [P.sizeAt_eq nx hnx] at h; exact h
  have hswap := (P.views[nx] : Under α).swapAt_read px py hpx' hpy'
  have hread : ∀ p, ((P.views.getD nx default : Under α).swapAt px py).read p =
      (P.views.getD nx default).read p ∨ p = px ∨ p = py := by
    intro p
    simp only [Under.swapAt, Under.setElem, Under.read]
    by_cases h : p = px
    · exact Or.inr (Or.inl h)
    · by_cases h' : p = py
      · exact Or.inr (Or.inr h')
      · left
        rw [List.getElem?_set_ne (Ne.symm h'), List.getElem?_set_ne (Ne.symm h)]
  have hnx' : nx < P.views.length := hnx
  simp only [Pack.readAt, Pack.iterSwap_same, List.getD_eq_getElem _ _ hnx']
  have hget : (P.views.set nx (P.views[nx].swapAt px py))[nx]? = some (P.views[nx].swapAt px py) :=
    List.getElem?_set_self (by simpa using hnx')
  constructor
  · rw [hget, List.getElem?_eq_getElem hnx']
    exact hswap.1
  · constructor
    · rw [hget, List.getElem?_eq_getElem hnx']
      exact hswap.2
    · intro n p hn
      rw [List.getElem?_set_ne (Ne.symm hn)]

/-- When `x` and `y` hold iterators of different views, the effect is
`ranges::swap(*x, *y)`: each view gets the other view's element at the
respective offset. -/
theorem Pack.swapAt_diff_view [Inhabited α] (P : Pack α) (nx px ny py : Nat) (hne : nx ≠ ny)
    (hnx : nx < P.count) (hny : ny < P.count) :
    (P.swapAt nx px ny py).views[nx]? =
        some ((P.views.getD nx default).setElem px ((P.views.getD ny default).elems.getD py default)) ∧
      (P.swapAt nx px ny py).views[ny]? =
        some ((P.views.getD ny default).setElem py ((P.views.getD nx default).elems.getD px default)) := by
  have hl : P.views.length = P.count := rfl
  have h1 : ¬ (nx = ny ∧ nx < P.views.length) := fun h => hne h.1
  have h2 : ¬ (ny = nx ∧ ny < P.views.length) := fun h => hne h.1.symm
  have hnx' : nx < P.views.length := by rw [hl]; exact hnx
  have hny' : ny < P.views.length := by rw [hl]; exact hny
  rw [Pack.swapAt_views, List.getElem?_set_set, List.getElem?_set_set]
  rw [ite_eq_right h1, ite_eq_left ⟨rfl, hnx'⟩, ite_eq_right h2, ite_eq_left ⟨rfl, hny'⟩]
  constructor <;> rfl

end CppStd.Ranges.Part05

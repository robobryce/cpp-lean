/-
A concrete `span::iterator` ([span.iterators]/1, /2).

The draft leaves the type `span::iterator` implementation-defined and requires
it to model `contiguous_iterator`, to meet the Cpp17RandomAccessIterator
requirements and the constexpr-iterator requirements, with value type
`value_type` and reference type `reference`. This file constructs such a type:
an iterator is a position (an integer offset, so that positions before `begin()`
and at `end()` are representable) together with the span it refers to. The
navigation operators are the ones of [random.access.iterators]; their laws are
proved, and `begin()`/`end()` ([span.iterators]/4, /5) and element access
([span.elem]) are shown to be consistent with the model of `Containers.Part10.Span`.
The `Lang` oracle of the unit is instantiated for the concrete type, so the
requirements of [span.iterators]/1 hold for it as a theorem.
-/
import CppStd.Containers.Part10.Span

namespace CppStd.Containers.Part10

/-- [span.iterators]/1: the implementation-defined `span::iterator`. A position
is an integer offset into the span: random access iterators support `+`, `-`,
comparison and `[]` with offsets of `difference_type`, which may be negative
before `begin()` (where dereferencing has undefined behaviour). -/
structure Span.Iterator (ET : QualType) (extent : Nat) where
  /-- The span whose elements the iterator refers to. -/
  span : Span ET extent
  /-- The offset of the position from `span.data()`. -/
  pos : Int
  deriving Repr

/-- [span.iterators]/1: `value_type` of `span::iterator` is `span::value_type`. -/
def Span.Iterator.valueType (ET : QualType) : QualType := Span.ValueType ET

/-- [span.iterators]/1: the reference type of `span::iterator` is `span::reference`. -/
def Span.Iterator.reference (ET : QualType) : QualType := Span.Reference ET

/-- The address the iterator refers to: `to_address(it)` is
`span.data() + it.pos` for a position at or after `begin()`. -/
def Span.Iterator.addr (it : Span.Iterator ET extent) : Addr := it.span.data.add it.pos.toNat

/-- An iterator is in range if its position is in `[0, size()]` (positions at
`end()` are in range but not dereferenceable). -/
def Span.Iterator.InRange (it : Span.Iterator ET extent) : Prop := 0 ≤ it.pos ∧ it.pos ≤ it.span.size

/-- An iterator is dereferenceable if its position is in `[0, size())`. -/
def Span.Iterator.Derefable (it : Span.Iterator ET extent) : Prop := 0 ≤ it.pos ∧ it.pos < it.span.size

/-- Dereferencing reads the memory at the iterator's address. -/
def Span.Iterator.deref (m : Mem α) (it : Span.Iterator ET extent) : Option α := m.deref it.addr

/-- `*it` is `it.span[it.pos]` for an in-range iterator. -/
theorem Span.Iterator.deref_eq_get {m : Mem α} {it : Span.Iterator ET extent} :
    it.deref m = it.span.get m it.pos.toNat := rfl

/-- `operator*` on a dereferenceable iterator of a valid span reads an element. -/
theorem Span.Iterator.deref_isSome {m : Mem α} {it : Span.Iterator ET extent} (hv : it.span.ValidIn m)
    (h : it.Derefable) : (it.deref m).isSome := by
  have hk : it.pos.toNat < it.span.size :=
    (Int.toNat_lt h.1).mpr h.2
  exact Span.get_isSome hv hk

/-- `operator++`: the next position. -/
def Span.Iterator.next (it : Span.Iterator ET extent) : Span.Iterator ET extent := ⟨it.span, it.pos + 1⟩

/-- `operator--`: the previous position. -/
def Span.Iterator.prev (it : Span.Iterator ET extent) : Span.Iterator ET extent := ⟨it.span, it.pos - 1⟩

/-- `operator+(iterator, difference_type n)` and `operator+=`. -/
def Span.Iterator.advance (n : Int) (it : Span.Iterator ET extent) : Span.Iterator ET extent :=
  ⟨it.span, it.pos + n⟩

/-- `operator-(iterator, difference_type n)` and `operator-=`. -/
def Span.Iterator.retreat (n : Int) (it : Span.Iterator ET extent) : Span.Iterator ET extent :=
  it.advance (-n)

/-- `operator-(iterator, iterator)`: the difference of two positions. -/
def Span.Iterator.difference (a b : Span.Iterator ET extent) : Int := b.pos - a.pos

/-- `it[n]`: the iterator advanced by `n`. -/
def Span.Iterator.at (n : Int) (it : Span.Iterator ET extent) : Span.Iterator ET extent := it.advance n

/-- `operator<`, `operator>`, `operator<=`, `operator>=` and `operator==`. -/
def Span.Iterator.lt (a b : Span.Iterator ET extent) : Prop := a.pos < b.pos
def Span.Iterator.le (a b : Span.Iterator ET extent) : Prop := a.pos ≤ b.pos
def Span.Iterator.eq (a b : Span.Iterator ET extent) : Prop := a.pos = b.pos

instance instDecidableLtSpanIterator (a b : Span.Iterator ET extent) : Decidable (a.lt b) := by
  unfold Span.Iterator.lt; infer_instance
instance instDecidableLeSpanIterator (a b : Span.Iterator ET extent) : Decidable (a.le b) := by
  unfold Span.Iterator.le; infer_instance
instance instDecidableEqPropSpanIterator (a b : Span.Iterator ET extent) : Decidable (a.eq b) := by
  unfold Span.Iterator.eq; infer_instance

/-! ### Laws of the random access operations ([random.access.iterators]) -/

/-- Two iterators with the same span and position are equal. -/
theorem Span.Iterator.ext {a b : Span.Iterator ET extent} (h₁ : a.span = b.span) (h₂ : a.pos = b.pos) :
    a = b := by
  cases a with | mk sa pa => cases b with | mk _ pb =>
    cases h₁; cases h₂; rfl

theorem Span.Iterator.advance_zero (it : Span.Iterator ET extent) : it.advance 0 = it :=
  Span.Iterator.ext rfl (Int.add_zero _)

theorem Span.Iterator.advance_add (m n : Int) (it : Span.Iterator ET extent) :
    (it.advance m).advance n = it.advance (m + n) :=
  Span.Iterator.ext rfl (Int.add_assoc _ _ _)

theorem Span.Iterator.advance_comm (m n : Int) (it : Span.Iterator ET extent) :
    (it.advance m).advance n = (it.advance n).advance m := by
  rw [Span.Iterator.advance_add, Span.Iterator.advance_add, Int.add_comm]

/-- The next position is one step forward. -/
theorem Span.Iterator.next_eq_advance (it : Span.Iterator ET extent) : it.next = it.advance 1 := rfl

/-- The previous position is one step backward. -/
theorem Span.Iterator.prev_eq_retreat (it : Span.Iterator ET extent) : it.prev = it.retreat 1 := rfl

/-- `a - a` is zero. -/
theorem Span.Iterator.difference_self (a : Span.Iterator ET extent) : a.difference a = 0 :=
  Int.sub_self _

/-- Differences add. -/
theorem Span.Iterator.difference_add (a b c : Span.Iterator ET extent) :
    a.difference b + b.difference c = a.difference c := by
  simp only [Span.Iterator.difference]; omega

/-- `a - b` is the negation of `b - a`. -/
theorem Span.Iterator.difference_symm (a b : Span.Iterator ET extent) :
    a.difference b = -(b.difference a) := by
  simp only [Span.Iterator.difference]; omega

/-- The difference of a position and the same position advanced by `n` is `n`. -/
theorem Span.Iterator.difference_advance (n : Int) (a : Span.Iterator ET extent) :
    a.difference (a.advance n) = n := by
  simp only [Span.Iterator.advance, Span.Iterator.difference]; omega

/-- `b - a` is the offset taking `a` to `b`. -/
theorem Span.Iterator.advance_difference {a b : Span.Iterator ET extent} (hspan : a.span = b.span) :
    a.advance (a.difference b) = b := by
  refine Span.Iterator.ext hspan ?_
  simp only [Span.Iterator.advance, Span.Iterator.difference]
  omega

/-- Conversely, `b - a` is the only such offset. -/
theorem Span.Iterator.difference_unique {a b : Span.Iterator ET extent}
    (n : Int) (h : a.advance n = b) : a.difference b = n := by
  rw [← h, Span.Iterator.difference_advance]

/-- `++` then `--` (and `--` then `++`) return to the same position
([bidirectional.iterators] and [forward.iterators]). -/
theorem Span.Iterator.prev_next (it : Span.Iterator ET extent) : it.next.prev = it :=
  Span.Iterator.ext rfl (by simp only [Span.Iterator.next, Span.Iterator.prev]; omega)

theorem Span.Iterator.next_prev (it : Span.Iterator ET extent) : it.prev.next = it :=
  Span.Iterator.ext rfl (by simp only [Span.Iterator.next, Span.Iterator.prev]; omega)

/-- `*it++` reads the element at the original position: dereferencing depends on
the position only. -/
theorem Span.Iterator.deref_next (m : Mem α) (it : Span.Iterator ET extent) :
    it.next.deref m = (it.advance 1).deref m := rfl

theorem Span.Iterator.deref_at (m : Mem α) (n : Int) (it : Span.Iterator ET extent) :
    (it.at n).deref m = (it.advance n).deref m := rfl

theorem Span.Iterator.lt_iff (a b : Span.Iterator ET extent) : a.lt b ↔ a.pos < b.pos := Iff.rfl
theorem Span.Iterator.le_iff (a b : Span.Iterator ET extent) : a.le b ↔ a.pos ≤ b.pos := Iff.rfl
theorem Span.Iterator.eq_iff (a b : Span.Iterator ET extent) : a.eq b ↔ a.pos = b.pos := Iff.rfl

theorem Span.Iterator.lt_irrefl (a : Span.Iterator ET extent) : ¬ a.lt a := by
  simp only [Span.Iterator.lt]; omega

theorem Span.Iterator.lt_trans {a b c : Span.Iterator ET extent} (h₁ : a.lt b) (h₂ : b.lt c) : a.lt c := by
  simp only [Span.Iterator.lt] at h₁ h₂ ⊢; omega

theorem Span.Iterator.lt_trichotomy (a b : Span.Iterator ET extent) : a.lt b ∨ a.eq b ∨ b.lt a := by
  simp only [Span.Iterator.lt, Span.Iterator.eq]; omega

theorem Span.Iterator.lt_of_lt_of_le {a b c : Span.Iterator ET extent} (h₁ : a.lt b) (h₂ : b.le c) :
    a.lt c := by
  simp only [Span.Iterator.lt, Span.Iterator.le] at h₁ h₂ ⊢; omega

theorem Span.Iterator.le_of_lt {a b : Span.Iterator ET extent} (h : a.lt b) : a.le b := by
  simp only [Span.Iterator.lt, Span.Iterator.le] at h ⊢; omega

theorem Span.Iterator.not_lt_iff_le (a b : Span.Iterator ET extent) : ¬ a.lt b ↔ b.le a := by
  simp only [Span.Iterator.lt, Span.Iterator.le]; omega

theorem Span.Iterator.lt_iff_difference_pos (a b : Span.Iterator ET extent) :
    a.lt b ↔ 0 < a.difference b := by
  simp only [Span.Iterator.lt, Span.Iterator.difference]; omega

theorem Span.Iterator.eq_iff_difference_zero (a b : Span.Iterator ET extent) :
    a.eq b ↔ a.difference b = 0 := by
  simp only [Span.Iterator.eq, Span.Iterator.difference]; omega

/-- `a < b` iff `a + 1 <= b`. -/
theorem Span.Iterator.lt_iff_add_one_le (a b : Span.Iterator ET extent) :
    a.lt b ↔ (a.advance 1).le b := by
  simp only [Span.Iterator.lt, Span.Iterator.le, Span.Iterator.advance]; omega

/-- `a + n < b + n` iff `a < b`: order is translation invariant. -/
theorem Span.Iterator.lt_add_iff (a b : Span.Iterator ET extent) (n : Int) :
    (a.advance n).lt (b.advance n) ↔ a.lt b := by
  simp only [Span.Iterator.lt, Span.Iterator.advance]; omega

/-! ### `begin()` and `end()` ([span.iterators]/4, /5) -/

/-- [span.iterators]/4: `begin()` is an iterator to the first element. -/
def Span.iterBegin (s : Span ET extent) : Span.Iterator ET extent := ⟨s, 0⟩

/-- [span.iterators]/5: `end()` is the past-the-end iterator. -/
def Span.iterEnd (s : Span ET extent) : Span.Iterator ET extent := ⟨s, s.size⟩

theorem Span.toNat_zero : Int.toNat 0 = 0 := rfl

theorem Span.iterBegin_addr (s : Span ET extent) : (Span.iterBegin s).addr = Span.begin s := by
  simp only [Span.iterBegin, Span.Iterator.addr, Span.toNat_zero, Addr.add_zero, Span.begin]
theorem Span.iterEnd_addr (s : Span ET extent) : (Span.iterEnd s).addr = Span.end s := by
  simp only [Span.iterEnd, Span.Iterator.addr, Int.toNat_natCast, Span.end, Span.begin]

/-- [span.iterators]/4: if `empty()` is true, `begin() == end()`. -/
theorem Span.iterBegin_eq_iterEnd_of_empty {s : Span ET extent} (h : s.empty = true) :
    Span.iterBegin s = Span.iterEnd s := by
  have h0 : s.size = 0 := by
    simp only [Span.empty, beq_iff_eq] at h
    exact h
  simp only [Span.iterBegin, Span.iterEnd, h0, Int.ofNat_zero]

/-- ... and only then. -/
theorem Span.empty_of_iterBegin_eq_iterEnd {s : Span ET extent} (h : Span.iterBegin s = Span.iterEnd s) :
    s.empty = true := by
  have h0 : (s.size : Int) = 0 := (Span.Iterator.mk.injEq _ _ _ _ ▸ h).2.symm
  have h1 : s.size = 0 := Int.ofNat_eq_zero.mp h0
  simp only [Span.empty, beq_iff_eq]
  exact h1

theorem Span.iterBegin_eq_iterEnd_iff (s : Span ET extent) :
    Span.iterBegin s = Span.iterEnd s ↔ s.empty = true :=
  ⟨Span.empty_of_iterBegin_eq_iterEnd, Span.iterBegin_eq_iterEnd_of_empty⟩

/-- The number of steps from `begin()` to `end()` is `size()`. -/
theorem Span.iterDifference_begin_end (s : Span ET extent) :
    (Span.iterBegin s).difference (Span.iterEnd s) = s.size := by
  simp only [Span.iterBegin, Span.iterEnd, Span.Iterator.difference, Int.sub_zero]

/-- Every index of the span is reached from `begin()` by `advance`. -/
theorem Span.iterAdvance_begin (s : Span ET extent) (k : Nat) :
    (Span.iterBegin s).advance k = ⟨s, k⟩ := by
  simp only [Span.iterBegin, Span.Iterator.advance, Int.zero_add]

/-- [span.iterators]/1 with [span.elem]/1: `*(begin() + k)` is `s[k]`. -/
theorem Span.Iterator.deref_begin_add {m : Mem α} (s : Span ET extent) (k : Nat) :
    ((Span.iterBegin s).advance k).deref m = s.get m k := by
  simp only [Span.iterBegin, Span.Iterator.advance, Span.Iterator.deref, Span.Iterator.addr,
    Int.zero_add, Int.toNat_natCast, Span.get, Span.get_eq_derefAdd, Mem.derefAdd]

/-- [span.elem]/3 with [span.iterators]/4: `front()` is `*begin()`. -/
theorem Span.Iterator.front_eq_deref_begin (m : Mem α) (s : Span ET extent) :
    (Span.iterBegin s).deref m = s.front m := by
  simp only [Span.iterBegin, Span.Iterator.deref, Span.Iterator.addr, Span.toNat_zero,
    Addr.add_zero, Span.front, Span.data]

/-- [span.elem]/4 with [span.iterators]/4, /5: `back()` is `*(end() - 1)`
(when the span is non-empty, as its hard precondition requires). -/
theorem Span.Iterator.back_eq_deref_end_retreat (s : Span ET extent) (h : 0 < s.size) (m : Mem α) :
    ((Span.iterEnd s).retreat 1).deref m = s.back m := by
  simp only [Span.iterEnd, Span.Iterator.retreat, Span.Iterator.advance, Span.Iterator.deref,
    Span.Iterator.addr, Span.back, Span.data]
  rw [← Int.sub_eq_add_neg]
  have h1 : ((s.size - 1 : Nat) : Int) = (s.size : Int) - 1 := by omega
  rw [← h1, Int.toNat_natCast]
  rfl

/-- The in-range positions of a span are exactly the offsets in `[0, size()]`. -/
theorem Span.Iterator.inRange_iff {s : Span ET extent} {it : Span.Iterator ET extent}
    (hspan : it.span = s) : it.InRange ↔ (0 ≤ it.pos ∧ it.pos.toNat ≤ s.size) := by
  subst hspan
  constructor
  · intro h
    exact ⟨h.1, Int.toNat_le.mpr h.2⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, Int.toNat_le.mp h⟩

/-- The dereferenceable positions of a span are exactly the valid indices. -/
theorem Span.Iterator.derefable_iff {s : Span ET extent} {it : Span.Iterator ET extent}
    (hspan : it.span = s) : it.Derefable ↔ (0 ≤ it.pos ∧ it.pos.toNat < s.size) := by
  subst hspan
  constructor
  · intro h
    exact ⟨h.1, (Int.toNat_lt h.1).mpr h.2⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, (Int.toNat_lt h0).mp h⟩

/-! ### The `reverse_iterator`s `rbegin()` and `rend()` ([span.iterators]/6, /7) -/

/-- [reverse.iterators]: the reverse iterator of `base` refers to the position
`size() - base.pos`. -/
def Span.Iterator.reverse (it : Span.Iterator ET extent) : Span.Iterator ET extent :=
  ⟨it.span, it.span.size - it.pos⟩

/-- `rbegin()` is the reverse iterator of `end()`. -/
def Span.iterRbegin (s : Span ET extent) : Span.Iterator ET extent := (Span.iterEnd s).reverse

/-- `rend()` is the reverse iterator of `begin()`. -/
def Span.iterRend (s : Span ET extent) : Span.Iterator ET extent := (Span.iterBegin s).reverse

theorem Span.iterRbegin_pos (s : Span ET extent) : (Span.iterRbegin s).pos = 0 := by
  simp only [Span.iterRbegin, Span.Iterator.reverse, Span.iterEnd, Int.sub_self]

theorem Span.iterRend_pos (s : Span ET extent) : (Span.iterRend s).pos = s.size := by
  simp only [Span.iterRend, Span.Iterator.reverse, Span.iterBegin, Int.sub_zero]

/-- Reversing twice gives the base iterator. -/
theorem Span.Iterator.reverse_reverse (it : Span.Iterator ET extent) :
    it.reverse.reverse = it :=
  Span.Iterator.ext rfl (by simp only [Span.Iterator.reverse]; omega)

/-- `++` on a reverse iterator is `--` on the base. -/
theorem Span.Iterator.reverse_next (it : Span.Iterator ET extent) :
    it.reverse.prev = it.next.reverse :=
  Span.Iterator.ext rfl (by simp only [Span.Iterator.reverse, Span.Iterator.prev, Span.Iterator.next]; omega)

/-- `begin()` reversed is `rend()`; `end()` reversed is `rbegin()`. -/
theorem Span.Iterator.iterBegin_reverse (s : Span ET extent) :
    (Span.iterBegin s).reverse = Span.iterRend s := rfl

theorem Span.Iterator.iterEnd_reverse (s : Span ET extent) :
    (Span.iterEnd s).reverse = Span.iterRbegin s := rfl

/-! ### The requirements of [span.iterators]/1 hold for the concrete type -/

instance instDecidableEqSpanIterator (ET : QualType) (extent : Nat) : DecidableEq (Span.Iterator ET extent) :=
  fun ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ =>
    if hr : s₁.rep = s₂.rep then
      if hp : p₁ = p₂ then isTrue (by rw [Span.eq_of_rep_eq hr, hp])
      else isFalse (fun he => hp (Span.Iterator.mk.injEq _ _ _ _ ▸ he).2)
    else isFalse (fun he => hr (congrArg (fun i : Span.Iterator ET extent => i.span.rep) he))

/-- The language oracle of this unit, instantiated with the facts about the
concrete `span::iterator` type: it models `contiguous_iterator`, meets the
Cpp17RandomAccessIterator requirements, is a constexpr iterator, has value type
`value_type` and reference type `reference`; all facts about other types are
left at their defaults. -/
def Span.iteratorLang (ET : QualType) (extent : Nat) : Lang (Span.Iterator ET extent) where
  iterReference := fun _ => ET
  satisfiesContiguousIterator := fun _ => true
  modelsContiguousIterator := fun _ => true
  satisfiesSizedSentinelFor := fun _ _ => true
  modelsSizedSentinelFor := fun _ _ => true
  convertibleToSizeT := fun _ => false
  rangeReference := fun _ => ET
  satisfiesContiguousRange := fun _ => false
  satisfiesSizedRange := fun _ => false
  satisfiesBorrowedRange := fun _ => false
  modelsContiguousRange := fun _ => false
  modelsSizedRange := fun _ => false
  modelsBorrowedRange := fun _ => false
  removeCvrefIsSpan := fun _ => false
  removeCvrefIsArray := fun _ => false
  isArray := fun _ => false
  valueType := fun _ => Span.ValueType ET
  constexprWrapperLike := fun _ => false
  staticValue := fun _ => 0
  convertibleToSizeTFrom := fun _ => false
  modelsRandomAccessIterator := fun _ => true
  isConstexprIterator := fun _ => true
  isAbstract := fun _ => false
  sizeof := fun _ => 1
  sizeof_pos := fun _ => by decide
  extentsConstructible := fun _ _ _ _ => false
  extentsConvertible := fun _ _ _ _ => false

/-- [span.iterators]/1: the concrete iterator satisfies `Span.IteratorReq`. -/
theorem Span.iterator_req (ET : QualType) (extent : Nat) (It : Span.Iterator ET extent) :
    Span.IteratorReq (Span.iteratorLang ET extent) It ET :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [span.iterators]/2: the container iterator requirements apply. -/
theorem Span.meetsContainerIteratorReqs (ET : QualType) (extent : Nat) (It : Span.Iterator ET extent) :
    Span.MeetsContainerIteratorReqs (Span.iteratorLang ET extent) It ET :=
  Span.iterator_req ET extent It

/-- A contiguous iterator's `to_address` is the address of the element it refers
to ([iterator.concept.contiguous]): `to_address(it + n) == to_address(it) + n`
for nonnegative offsets. -/
theorem Span.Iterator.addr_advance (n : Nat) (it : Span.Iterator ET extent) (h : 0 ≤ it.pos) :
    (it.advance n).addr = it.addr.add n := by
  simp only [Span.Iterator.addr, Span.Iterator.advance, Addr.add]
  rw [Int.toNat_add h (Int.natCast_nonneg n), Int.toNat_natCast]
  cases it.span.data <;> simp only [Option.map_some, Option.map_none, Nat.add_assoc]

/-- `to_address(begin())` is `data()`. -/
theorem Span.Iterator.addr_begin (s : Span ET extent) : (Span.iterBegin s).addr = s.data :=
  Span.iterBegin_addr s

/-- The iterator operations are `constexpr` in the sense of
[iterator.requirements.general]: navigation and comparison do not read the
memory; only dereferencing does, and `*it` is a function of the memory and the
position alone. -/
theorem Span.Iterator.deref_congr {m : Mem α} {a b : Span.Iterator ET extent} (hab : a = b) :
    a.deref m = b.deref m := by rw [hab]

theorem Span.Iterator.advance_congr {a b : Span.Iterator ET extent} (hab : a = b) (n : Int) :
    a.advance n = b.advance n := by rw [hab]

end CppStd.Containers.Part10

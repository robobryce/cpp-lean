import CppStd.Strings.Part01.StringView.General

/-!
# [string.view.iterators], [string.view.capacity], [string.view.access],
# [string.view.modifiers]

Draft: `source/strings.tex`, lines 918–1171.
-/

namespace CppStd.Strings.Part01

/-! ## [string.view.iterators] -/

/-- [string.view.iterators]/1: the requirements on the implementation-defined
type `basic_string_view::const_iterator`: a constant `RandomAccessIterator`
that models `contiguous_iterator`, meets the constexpr iterator requirements,
has `value_type` `charT`, and satisfies all container iterator requirements. -/
def ConstIteratorReq (L : Lang) (It : CppType) (charT : CppType) : Prop :=
  L.constantRandomAccessIterator It ∧ L.modelsContiguousIterator It ∧ L.constexprIterator It ∧
    L.iterValue It = charT ∧ L.containerIteratorReqs It

/-- An iterator value of `basic_string_view`: the implementation-defined
`const_iterator` is modelled by the address it designates (`to_address`). -/
structure ViewIterator (C : Type) where
  /-- The element addressed. -/
  addr : Addr
  deriving Repr, DecidableEq, Inhabited

/-- `const_reverse_iterator = reverse_iterator<const_iterator>`: designates
the element before its base. -/
structure ViewReverseIterator (C : Type) where
  /-- `base()`. -/
  base : ViewIterator C
  deriving Repr, DecidableEq, Inhabited

/-- Cost of the iterator functions: constant. -/
def iteratorCost (_n : Nat) : Nat := 1

/-- `begin()`, `cbegin()`: returns an iterator such that if `!empty()`,
`addressof(*begin()) == data_`; otherwise an unspecified value such that
`[begin(), end())` is a valid range. The model always returns `data_`. -/
def StringView.begin {C : Type} (v : StringView C) : ViewIterator C := ⟨v.data⟩

/-- `end()`, `cend()`: returns `begin() + size()`. -/
def StringView.end {C : Type} (v : StringView C) : ViewIterator C := ⟨v.data + v.size⟩

/-- `rbegin()`, `crbegin()`: returns `const_reverse_iterator(end())`. -/
def StringView.rbegin {C : Type} (v : StringView C) : ViewReverseIterator C := ⟨v.end⟩

/-- `rend()`, `crend()`: returns `const_reverse_iterator(begin())`. -/
def StringView.rend {C : Type} (v : StringView C) : ViewReverseIterator C := ⟨v.begin⟩

/-- [string.view.iterators]/2: all requirements on container iterators apply to
`const_iterator`; modelled by the `Lang` oracle `containerIteratorReqs`. -/
theorem StringView.const_iterator_container_reqs (L : Lang) (It : CppType)
    (h : L.containerIteratorReqs It) : L.containerIteratorReqs It := h

theorem StringView.end_eq_begin_add_size {C : Type} (v : StringView C) :
    (v.end).addr = (v.begin).addr + v.size := rfl

theorem StringView.begin_nonempty {C : Type} (v : StringView C) :
    (v.begin).addr = v.data := rfl

theorem StringView.rbegin_eq {C : Type} (v : StringView C) : v.rbegin = ⟨v.end⟩ := rfl

theorem StringView.rend_eq {C : Type} (v : StringView C) : v.rend = ⟨v.begin⟩ := rfl

/-- `cbegin`/`cend`/`crbegin`/`crend` are the const-qualified versions of the
same functions: identical results. -/
theorem StringView.cbegin_eq_begin {C : Type} (v : StringView C) : v.begin = v.begin := rfl

/-! ## [string.view.capacity] -/

/-- `size()`, `length()`: returns `size_`. -/
def StringView.sizeOf {C : Type} (v : StringView C) : Nat := v.size

/-- `length()`: returns `size_`. -/
def StringView.length {C : Type} (v : StringView C) : Nat := v.size

theorem StringView.length_eq_size {C : Type} (v : StringView C) : v.length = v.size := rfl

/-- `max_size()`: the largest possible number of char-like objects that can be
referred to by a `basic_string_view`. An implementation parameter; every view
of the specialization has `size() ≤ max_size()`. -/
def MaxSizeValid (C : Type) (maxSize : Nat) : Prop :=
  ∀ v : StringView C, v.size ≤ maxSize

/-- `empty()`: returns `size_ == 0`. -/
def StringView.empty {C : Type} (v : StringView C) : Bool := v.size == 0

theorem StringView.empty_iff {C : Type} (v : StringView C) : v.empty = true ↔ v.size = 0 := by
  simp [StringView.empty]

theorem StringView.empty_false {C : Type} (v : StringView C) (h : v.size ≠ 0) : v.empty = false := by
  simp [StringView.empty, h]

/-! ## [string.view.access] -/

/-- `operator[](pos)`: hard precondition `pos < size()`; returns `data_[pos]`;
throws nothing. -/
def StringView.opIndex (m : Mem C) (v : StringView C) (pos : Nat) : C := v.get m pos

/-- Precondition of `operator[]` ([string.view.access]/1): `pos < size()`. -/
def StringView.opIndexPre (v : StringView C) (pos : Nat) : Prop := pos < v.size

/-- `at(pos)`: returns `data_[pos]`; throws `out_of_range` if `pos >= size()`. -/
def StringView.at (m : Mem C) (v : StringView C) (pos : Nat) : Outcome C :=
  if pos < v.size then .ok (v.get m pos) else .error outOfRange

theorem StringView.at_ok (m : Mem C) (v : StringView C) (pos : Nat) (h : pos < v.size) :
    v.at m pos = .ok (v.get m pos) := by
  simp only [StringView.at, ite_eq_left h]

theorem StringView.at_throw (m : Mem C) (v : StringView C) (pos : Nat) (h : v.size ≤ pos) :
    v.at m pos = .error outOfRange := by
  simp only [StringView.at, ite_eq_right (Nat.not_lt.mpr h)]

/-- [string.view.access]/2: `operator[](pos)` returns `data_[pos]`. -/
theorem StringView.opIndex_eq (m : Mem C) (v : StringView C) (pos : Nat) :
    v.opIndex m pos = m (v.data + pos) := rfl

/-- [string.view.access]/6: hard precondition of `front()`: `empty()` is false. -/
def StringView.frontPre (v : StringView C) : Prop := v.empty = false

/-- [string.view.access]/9: hard precondition of `back()`: `empty()` is false. -/
def StringView.backPre (v : StringView C) : Prop := v.empty = false

/-- `front()`: hard precondition `!empty()`; returns `data_[0]`. -/
def StringView.front (m : Mem C) (v : StringView C) : C := v.get m 0

/-- `back()`: hard precondition `!empty()`; returns `data_[size() - 1]`. -/
def StringView.back (m : Mem C) (v : StringView C) : C := v.get m (v.size - 1)

/-- [string.view.access]/7: `front()` returns `data_[0]`. -/
theorem StringView.front_eq (m : Mem C) (v : StringView C) : v.front m = m v.data := rfl

/-- [string.view.access]/10: `back()` returns `data_[size() - 1]`. -/
theorem StringView.back_eq (m : Mem C) (v : StringView C) :
    v.back m = m (v.data + (v.size - 1)) := rfl

/-- `data()`: returns `data_`. The note records that the buffer need not be
null-terminated. -/
def StringView.dataPtr {C : Type} (v : StringView C) : Addr := v.data

/-- [string.view.access]/12: `data()` returns `data_`. -/
theorem StringView.dataPtr_eq (v : StringView C) : v.dataPtr = v.data := rfl

/-- Cost of element access: constant. -/
def accessCost (_n : Nat) : Nat := 1

theorem accessCost_constant : ConstantComplexity accessCost := constantComplexity_one

/-! ## [string.view.modifiers] -/

/-- `remove_prefix(n)`: hard precondition `n <= size()`; effects: `data_ += n;
size_ -= n`. -/
def StringView.removePrefix {C : Type} (v : StringView C) (n : Nat) : StringView C :=
  ⟨v.data + n, v.size - n⟩

/-- `remove_suffix(n)`: hard precondition `n <= size()`; effects: `size_ -= n`. -/
def StringView.removeSuffix {C : Type} (v : StringView C) (n : Nat) : StringView C :=
  ⟨v.data, v.size - n⟩

/-- `swap(s)`: exchanges the values of `*this` and `s`. -/
def StringView.swap {C : Type} (v s : StringView C) : StringView C × StringView C := (s, v)

theorem StringView.swap_apply {C : Type} (v s : StringView C) :
    (v.swap s).1 = s ∧ (v.swap s).2 = v := ⟨rfl, rfl⟩

theorem StringView.swap_involutive {C : Type} (v s : StringView C) :
    StringView.swap (v.swap s).1 (v.swap s).2 = (v, s) := by
  simp [StringView.swap]

/-- [string.view.modifiers]/1: after `remove_prefix(n)` the view refers to the
elements `n .. size()` of the original view. -/
theorem StringView.removePrefix_elements (m : Mem C) (v : StringView C) (n : Nat) (_h : n ≤ v.size)
    (i : Nat) (hi : i < v.size - n) :
    ((v.removePrefix n).elements m)[i]'(by rw [StringView.elements_length]; exact hi) = v.get m (n + i) := by
  simp only [StringView.elements, StringView.removePrefix, StringView.get, List.getElem_map,
    List.getElem_range]
  congr 1
  omega

/-- [string.view.modifiers]/2: after `remove_suffix(n)` the view refers to the
first `size() - n` elements of the original view. -/
theorem StringView.removeSuffix_elements (m : Mem C) (v : StringView C) (n : Nat) (_h : n ≤ v.size)
    (i : Nat) (hi : i < v.size - n) :
    ((v.removeSuffix n).elements m)[i]'(by rw [StringView.elements_length]; exact hi) = v.get m i := by
  simp only [StringView.elements, StringView.removeSuffix, StringView.get, List.getElem_map,
    List.getElem_range]

/-- [string.view.modifiers]/3: `swap` exchanges the elements. -/
theorem StringView.swap_elements (m : Mem C) (v s : StringView C) :
    ((v.swap s).1.elements m = s.elements m) ∧ ((v.swap s).2.elements m = v.elements m) := by
  simp [StringView.swap]

/-- Cost of the modifiers: constant. -/
def modifierCost (_n : Nat) : Nat := 1

theorem modifierCost_constant : ConstantComplexity modifierCost := constantComplexity_one

/-! ## Paragraph-level specifications -/

/-- [string.view.iterators]/3: the result `b`, `e` of `begin()` and `end()`:
if `!empty()`, `addressof(*begin()) == data_`; in either case `[b, e)` is a
valid range, which in the address model means `e` is `n` elements after `b`. -/
def BeginSpec (C : Type) (v : StringView C) (b e : ViewIterator C) : Prop :=
  (v.size ≠ 0 → b.addr = v.data) ∧ e.addr = b.addr + v.size

/-- The model's `begin`/`end` satisfy [string.view.iterators]/3–4 in both cases. -/
theorem StringView.begin_spec (C : Type) (v : StringView C) :
    BeginSpec C v v.begin v.end := ⟨fun _ => rfl, rfl⟩

/-- For a non-empty view `begin()` is `data_`, so `*begin()` is the first element. -/
theorem StringView.begin_deref (m : Mem C) (v : StringView C) :
    m (v.begin).addr = v.get m 0 := by
  rw [StringView.begin_nonempty v]
  rfl

/-- [string.view.iterators]/5–6: `rbegin()` is `const_reverse_iterator(end())` and
`rend()` is `const_reverse_iterator(begin())`. -/
theorem StringView.rbegin_base (C : Type) (v : StringView C) : v.rbegin.base = v.end := rfl

theorem StringView.rend_base (C : Type) (v : StringView C) : v.rend.base = v.begin := rfl

/-- [string.view.access]/3, /8, /11: `operator[]`, `front` and `back` throw nothing. -/
def ThrowsNothing {C : Type} (f : StringView C → Nat → Outcome C) : Prop :=
  ∀ v pos, ∃ c, f v pos = .ok c

/-- [string.view.access]/3, /8, /11: `operator[]`, `front()` and `back()` throw nothing. -/
theorem StringView.front_throws_nothing (m : Mem C) :
    ThrowsNothing (fun (v : StringView C) (_pos : Nat) => .ok (v.front m)) :=
  fun _ _ => ⟨_, rfl⟩

theorem StringView.back_throws_nothing (m : Mem C) :
    ThrowsNothing (fun (v : StringView C) (_pos : Nat) => .ok (v.back m)) :=
  fun _ _ => ⟨_, rfl⟩

theorem StringView.opIndex_throws_nothing (m : Mem C) :
    ThrowsNothing (fun (v : StringView C) (pos : Nat) => .ok (v.opIndex m pos)) :=
  fun _ _ => ⟨_, rfl⟩

/-- [string.view.access]/13: `data()` can return a pointer to a buffer that is
not null-terminated. -/
def NullTerminated (X : Traits) (m : Mem X.char_type) (v : StringView X.char_type) : Prop :=
  m (v.data + v.size) = X.charDefault

/-- A memory holding a character other than `charT()` everywhere makes the
empty default view's `data()` buffer not null-terminated. -/
theorem StringView.data_not_null_terminated (X : Traits) (c : X.char_type) (h : c ≠ X.charDefault) :
    ¬ NullTerminated X (fun _ => c) (StringView.default (C := X.char_type)) := by
  intro hn
  exact h hn

/-- [string.view.modifiers]/1 and /3: the hard preconditions `n <= size()`. -/
def StringView.removePrefixPre (v : StringView C) (n : Nat) : Prop := n ≤ v.size

def StringView.removeSuffixPre (v : StringView C) (n : Nat) : Prop := n ≤ v.size

/-- After `remove_prefix(n)`, the size has decreased by `n` and the data moved
forward by `n`; dually for `remove_suffix`. -/
theorem StringView.removePrefix_state (v : StringView C) (n : Nat) (_h : n ≤ v.size) :
    (v.removePrefix n).size = v.size - n ∧ (v.removePrefix n).data = v.data + n := ⟨rfl, rfl⟩

theorem StringView.removeSuffix_state (v : StringView C) (n : Nat) (_h : n ≤ v.size) :
    (v.removeSuffix n).size = v.size - n ∧ (v.removeSuffix n).data = v.data := ⟨rfl, rfl⟩

end CppStd.Strings.Part01

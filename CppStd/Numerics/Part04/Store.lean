import CppStd.Numerics.Part04.Members

/-!
# Array objects: [valarray.access], [valarray.range], [valarray.sub] and
the reference templates `slice_array`, `gslice_array`, `mask_array`,
`indirect_array`

The parts of [numarray] that speak about object identity — references to
elements, absence of aliasing, iterator and reference validity, and the
"reference semantics" of the four helper templates — are stated over a
store of array objects.
-/

namespace CppStd.Numerics.Part04

/-- Identity of a `valarray` object. -/
abbrev ArrayId := Nat

/-- A live `valarray<T>` object: its value, and a counter of how many times
its storage has been re-established by `resize` ([valarray.members]/16),
which is what references and iterators into it are tied to. -/
structure ArrayObject (T : Type) where
  value : Valarray T
  generation : Nat

/-- The array objects within their lifetime. -/
structure Store (T : Type) where
  objs : ArrayId → Option (ArrayObject T)

/-- [valarray.access]/5, [valarray.range]/2: a reference to an element of
an array, or an iterator into it, as returned by `operator[]`, `begin` or
`end`: the array, the storage generation it was obtained from, and a
position (`0 ≤ pos ≤ size`; `size` only for the past-the-end iterator). -/
structure Position where
  array : ArrayId
  generation : Nat
  pos : Nat
  deriving Repr, DecidableEq

namespace Store
variable {T : Type}

/-- Replace (or remove) the object with identity `a`. -/
def set (s : Store T) (a : ArrayId) (o : Option (ArrayObject T)) : Store T :=
  ⟨fun i => if i = a then o else s.objs i⟩

/-- [valarray.range]/2: Supporting lemma for the preceding declaration (`set_same`). -/
@[simp] theorem set_same (s : Store T) (a : ArrayId) (o : Option (ArrayObject T)) :
    (s.set a o).objs a = o := by simp [set]

/-- [valarray.range]/2: Supporting lemma for the preceding declaration (`set_other`). -/
theorem set_other (s : Store T) (a b : ArrayId) (o : Option (ArrayObject T)) (h : b ≠ a) :
    (s.set a o).objs b = s.objs b := by simp [set, h]

/-- The current value of array `a`, if it is within its lifetime. -/
def value? (s : Store T) (a : ArrayId) : Option (Valarray T) := (s.objs a).map (·.value)

/-- Give array `a` a new value without re-establishing its storage (all
operations other than `resize`). -/
def write (s : Store T) (a : ArrayId) (v : Valarray T) : Store T :=
  s.set a ((s.objs a).map (fun o => { o with value := v }))

/-- [valarray.cons]: a constructor starts the lifetime of a new array object
`a` with the constructed value. -/
def construct (s : Store T) (a : ArrayId) (v : Valarray T) : Store T :=
  s.set a (some ⟨v, 0⟩)

/-- [valarray.cons]/11 `~valarray()`: the destructor is applied to every
element of `*this` (the second component lists the destroyed elements);
the lifetime of the array ends. Whether the memory is returned is left to
the implementation and not modelled. -/
def destroy (s : Store T) (a : ArrayId) : Store T × List T :=
  (s.set a none, match s.objs a with | some o => o.value.elems | none => [])

/-- [valarray.cons]/11: the destructor is applied to each of the `size()`
elements. -/
theorem destroy_count (s : Store T) (a : ArrayId) (o : ArrayObject T) (h : s.objs a = some o) :
    (s.destroy a).2.length = o.value.size := by simp [destroy, h, Valarray.size]

/-- [valarray.members]/16 `resize(sz, c)` on an object: new value, and all
pointers and references to elements in the array are invalidated (the
generation changes). -/
def resize (s : Store T) (a : ArrayId) (sz : Nat) (c : T) : Store T :=
  s.set a ((s.objs a).map (fun o => ⟨o.value.resize sz c, o.generation + 1⟩))

/-- [valarray.assign]/1 copy assignment on objects: if the length of `v`
is not equal to the length of `*this`, resizes `*this` to make the two
arrays the same length, as if by calling `resize(v.size())` (which
invalidates references, [valarray.members]/16), before performing the
assignment. -/
def copyAssign (E : ElementType T) (s : Store T) (a : ArrayId) (v : Valarray T) : Store T :=
  match s.objs a with
  | none => s
  | some o =>
    if o.value.copyAssignResizes v then (s.resize a v.size E.valueInit).write a v
    else s.write a v

/-- [valarray.assign]/1–2: after copy assignment the array has the value of
the argument. -/
theorem value?_copyAssign (E : ElementType T) (s : Store T) (a : ArrayId) (v : Valarray T)
    (o : ArrayObject T) (h : s.objs a = some o) :
    (s.copyAssign E a v).value? a = some v := by
  unfold copyAssign
  simp only [h]
  split <;> simp [write, resize, value?, h]

/-! ## [valarray.access] -/

/-- [valarray.access]/5, [valarray.range]/2: a reference or iterator is
valid until `resize(size_t, T)` is called for that array or until the
lifetime of that array ends, whichever happens first. -/
def Valid (s : Store T) (r : Position) : Prop :=
  ∃ o, s.objs r.array = some o ∧ o.generation = r.generation

/-- [valarray.access]/1–2 `operator[](size_t n)` on an object.
*Hardened preconditions*: `n < size()`. *Returns*: a reference to the
corresponding element. -/
def subscript (hardened : Bool) (s : Store T) (a : ArrayId) (n : Nat) : Outcome Position :=
  match s.objs a with
  | none => .undefined
  | some o => Outcome.hardExpects hardened (n < o.value.size) (.ok ⟨a, o.generation, n⟩)

/-- Read through a valid reference. -/
def read (s : Store T) (r : Position) : Option T :=
  (s.objs r.array).bind (fun o => if o.generation = r.generation then o.value.get? r.pos else none)

/-- Assign through a reference (`a[i] = q`). -/
def assignThrough (s : Store T) (r : Position) (q : T) : Store T :=
  s.set r.array ((s.objs r.array).map (fun o =>
    if o.generation = r.generation then { o with value := ⟨o.value.elems.set r.pos q⟩ } else o))

/-- [valarray.access]/2: the reference returned by `operator[]` is valid
when returned. -/
theorem subscript_valid (hardened : Bool) (s : Store T) (a : ArrayId) (n : Nat) (r : Position)
    (h : s.subscript hardened a n = .ok r) : s.Valid r := by
  unfold subscript at h
  split at h
  · cases h
  · rename_i o ho
    unfold Outcome.hardExpects at h
    split at h
    · cases h; exact ⟨o, ho, rfl⟩
    · split at h <;> cases h

/-- [valarray.access]/2 note: `(a[i] = q, a[i]) == q` for any non-constant
array `a`, any `q` and any `i` less than the length of `a`. -/
theorem read_assignThrough (hardened : Bool) (s : Store T) (a : ArrayId) (i : Nat) (q : T)
    (r : Position) (h : s.subscript hardened a i = .ok r) :
    (s.assignThrough r q).read r = some q := by
  unfold subscript at h
  split at h
  · cases h
  · rename_i o ho
    unfold Outcome.hardExpects at h
    split at h
    · rename_i hlt
      cases h
      have hlt' : i < o.value.elems.length := of_decide_eq_true hlt
      replace hlt' : i < o.value.elems.length := hlt'
      simp [read, assignThrough, ho, Valarray.get?, hlt']
    · split at h <;> cases h

/-- [valarray.access]/5: a reference stays valid across every operation
that only changes the value of the array. -/
theorem valid_write (s : Store T) (a : ArrayId) (v : Valarray T) (r : Position)
    (h : s.Valid r) : (s.write a v).Valid r := by
  obtain ⟨o, ho, hg⟩ := h
  by_cases hra : r.array = a
  · refine ⟨{ o with value := v }, ?_, hg⟩
    subst hra; simp [write, ho]
  · exact ⟨o, by simp [write, set, hra, ho], hg⟩

/-- [valarray.access]/5, [valarray.range]/2, [valarray.members]/16: after
`resize` is called for the array, references and iterators into it are no
longer valid. -/
theorem not_valid_resize (s : Store T) (sz : Nat) (c : T) (r : Position)
    (h : s.Valid r) : ¬ (s.resize r.array sz c).Valid r := by
  obtain ⟨o, ho, hg⟩ := h
  rintro ⟨o', ho', hg'⟩
  simp [resize, ho] at ho'
  subst ho'
  simp at hg'
  omega

/-- [valarray.access]/5, [valarray.range]/2: after the lifetime of the
array ends, references and iterators into it are no longer valid. -/
theorem not_valid_destroy (s : Store T) (r : Position) :
    ¬ ((s.destroy r.array).1).Valid r := by
  rintro ⟨o, ho, _⟩
  simp [destroy] at ho

/-- [valarray.access]/5: operations on a different array do not affect
validity. -/
theorem valid_resize_other (s : Store T) (a : ArrayId) (sz : Nat) (c : T) (r : Position)
    (hne : r.array ≠ a) (h : s.Valid r) : (s.resize a sz c).Valid r := by
  obtain ⟨o, ho, hg⟩ := h
  exact ⟨o, by simp [resize, set, hne, ho], hg⟩

/-- [valarray.access]/3–4: the addresses of array elements, in units of
`sizeof(T)`. The implementation chooses where arrays live; the draft
constrains the choice by contiguity (/3) and absence of aliasing (/4). -/
structure Addresses (s : Store T) where
  /-- `addressof(a[i])` -/
  addr : ArrayId → Nat → Nat
  /-- [valarray.access]/3: `addressof(a[i + j]) == addressof(a[i]) + j`
  for all `i`, `j` such that `i + j < a.size()`. -/
  contiguous : ∀ a o, s.objs a = some o → ∀ i j, i + j < o.value.size →
    addr a (i + j) = addr a i + j
  /-- [valarray.access]/4, [valarray.syn]/2 (freedom from aliasing):
  `addressof(a[i]) != addressof(b[j])` for any two
  arrays `a` and `b` and any `i < a.size()`, `j < b.size()`. -/
  noAlias : ∀ a b oa ob, a ≠ b → s.objs a = some oa → s.objs b = some ob →
    ∀ i j, i < oa.value.size → j < ob.value.size → addr a i ≠ addr b j

/-- [valarray.access]/3: every element address is determined by the address
of element 0. -/
theorem Addresses.addr_eq {s : Store T} (A : Addresses s) (a : ArrayId) (o : ArrayObject T)
    (h : s.objs a = some o) (i : Nat) (hi : i < o.value.size) : A.addr a i = A.addr a 0 + i := by
  have := A.contiguous a o h 0 i (by omega)
  simpa using this

/-- [valarray.access]/3–4: element addresses are injective over all live
arrays: distinct elements (of the same or different arrays) never share an
address. -/
theorem Addresses.injective {s : Store T} (A : Addresses s) (a b : ArrayId)
    (oa ob : ArrayObject T) (ha : s.objs a = some oa) (hb : s.objs b = some ob)
    (i j : Nat) (hi : i < oa.value.size) (hj : j < ob.value.size)
    (h : A.addr a i = A.addr b j) : a = b ∧ i = j := by
  by_cases hab : a = b
  · subst hab
    rw [ha] at hb; cases hb
    rw [A.addr_eq a oa ha i hi, A.addr_eq a oa ha j hj] at h
    exact ⟨rfl, by omega⟩
  · exact absurd h (A.noAlias a b oa ob hab ha hb i j hi hj)

/-! ## [valarray.range] -/

/-- [valarray.range]/3 `begin()`: an iterator referencing the first value
in the array. -/
def begin (s : Store T) (a : ArrayId) : Option Position :=
  (s.objs a).map (fun o => ⟨a, o.generation, 0⟩)

/-- [valarray.range]/4 `end()`: an iterator referencing one past the last
value in the array. -/
def «end» (s : Store T) (a : ArrayId) : Option Position :=
  (s.objs a).map (fun o => ⟨a, o.generation, o.value.size⟩)

/-- [valarray.range]/2: the iterators returned by `begin` and `end` are
valid when returned (and by `valid_write`, `not_valid_resize`,
`not_valid_destroy` exactly until `resize` or the end of lifetime). -/
theorem begin_valid (s : Store T) (a : ArrayId) (r : Position) (h : s.begin a = some r) :
    s.Valid r := by
  simp only [begin, Option.map_eq_some_iff] at h
  obtain ⟨o, ho, rfl⟩ := h
  exact ⟨o, ho, rfl⟩

/-- [valarray.range]/2 for `end`. -/
theorem end_valid (s : Store T) (a : ArrayId) (r : Position) (h : s.end a = some r) :
    s.Valid r := by
  simp only [«end», Option.map_eq_some_iff] at h
  obtain ⟨o, ho, rfl⟩ := h
  exact ⟨o, ho, rfl⟩

end Store

/-- [valarray.range]/1: the random-access operations of `iterator` and
`const_iterator` ([random.access.iterators]): `it + n`. -/
def Position.advance (it : Position) (n : Int) : Position :=
  { it with pos := ((it.pos : Int) + n).toNat }

/-- [valarray.range]/1: `b - a` for two iterators into the same array. -/
def Position.distance (a b : Position) : Int := (b.pos : Int) - (a.pos : Int)

/-- [valarray.range]/1 ([random.access.iterators]): `a + (b - a) == b`. -/
theorem Position.advance_distance (a b : Position) (ha : a.array = b.array)
    (hg : a.generation = b.generation) : a.advance (a.distance b) = b := by
  cases a; cases b
  simp only [advance, distance] at *
  subst ha hg
  congr 1
  omega

/-- [valarray.range]/1: which of the two iterator types. -/
inductive IteratorKind where
  | iterator
  | constIterator
  deriving Repr, DecidableEq

/-- [valarray.range]/1: the iterator requirements named by the draft
(owned by [random.access.iterators] and [iterator.concept.contiguous]). -/
structure IteratorRequirements where
  /-- Meets *Cpp17RandomAccessIterator*. -/
  randomAccess : Bool
  /-- Mutable (as opposed to constant) iterator. -/
  «mutable» : Bool
  /-- Models `contiguous_iterator`. -/
  contiguous : Bool
  /-- `value_type`, given the template parameter `T`. -/
  valueType : CppType → CppType
  /-- `reference` is `T&` (`false`) or `const T&` (`true`). -/
  referenceToConst : Bool

/-- [valarray.range]/1: `iterator` is a mutable random access, contiguous
iterator with `value_type` `T` and `reference` `T&`; `const_iterator` is a
constant one with `reference` `const T&`. -/
def IteratorKind.requirements : IteratorKind → IteratorRequirements
  | .iterator => ⟨true, true, true, id, false⟩
  | .constIterator => ⟨true, false, true, id, true⟩

namespace Store
variable {T : Type}

/-- [valarray.range]/3–4, /1: `end() - begin()` is the length of the array
and dereferencing `begin() + i` reads element `i` (contiguity). -/
theorem begin_end_distance (s : Store T) (a : ArrayId) (o : ArrayObject T)
    (h : s.objs a = some o) :
    ∃ b e, s.begin a = some b ∧ s.end a = some e ∧ b.distance e = o.value.size ∧
      ∀ i : Nat, s.read (b.advance i) = o.value.get? i := by
  refine ⟨_, _, by simp [begin, h]; rfl, by simp [«end», h]; rfl, by simp [Position.distance], ?_⟩
  intro i
  simp [read, Position.advance, h]

end Store

end CppStd.Numerics.Part04

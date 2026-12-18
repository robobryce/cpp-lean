import CppStd.Iostreams.Part03.Prelude

/-!
# [streambuf.reqts] Stream buffer requirements
-/

namespace CppStd.Iostreams.Part03

/-! ## Pointers into `charT` arrays -/

/-- Identity of a `charT` array object ([intro.object], [dcl.array]). -/
abbrev ArrayId := Nat

/-- A value of type `charT*` ([dcl.ptr]): either a null pointer or a pointer
to an element of an array object, given by the array's identity and the
element's index. -/
inductive Ptr where
  /-- A null pointer value ([expr.const], [conv.ptr]). -/
  | null
  /-- Pointer to element `idx` of the array object `arr`. -/
  | of (arr : ArrayId) (idx : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Ptr
/-- The array object designated by the pointer (`0` for a null pointer). -/
def arr : Ptr → ArrayId
  | of a _ => a
  | null => 0

/-- The index of the designated element (`0` for a null pointer). -/
def idx : Ptr → Nat
  | of _ i => i
  | null => 0

/-- Whether the pointer is null. -/
def isNull : Ptr → Bool
  | null => true
  | _ => false

/-- Whether the pointer is non-null. -/
def isSome (p : Ptr) : Bool := !p.isNull

/-- Two non-null pointers into the same array object ([expr.eq]). -/
def sameArray (p q : Ptr) : Bool := p.isSome && q.isSome && decide (p.arr = q.arr)

/-- Pointer ordering `p < q`: both non-null, same array, strictly smaller
index ([expr.rel]). -/
def lt (p q : Ptr) : Bool := p.sameArray q && decide (p.idx < q.idx)

/-- Pointer ordering `p <= q`. -/
def le (p q : Ptr) : Bool := p.sameArray q && decide (p.idx ≤ q.idx)

/-- Pointer ordering `p >= q`. -/
def ge (p q : Ptr) : Bool := q.le p

/-- The difference `q - p` ([expr.add]) as a `ptrdiff_t`; `0` if the pointers
are not into the same array. -/
def diff (p q : Ptr) : Int := if p.sameArray q then (q.idx : Int) - p.idx else 0

/-- Pointer arithmetic `p + n` ([expr.add]). The result is clamped to the
start of the array: a result outside the array is undefined behavior and is
not modelled. A null pointer stays null. -/
def shift : Ptr → Int → Ptr
  | .null, _ => .null
  | .of a i, n => .of a ((i : Int) + n).toNat

/-- `p[-1]`, i.e. `p + (-1)`: the element just before `p`. -/
def pred (p : Ptr) : Ptr := p.shift (-1)

/-- `p + 1`. -/
def succ (p : Ptr) : Ptr := p.shift 1

theorem isSome_eq_not_null (p : Ptr) : p.isSome = !p.isNull := rfl

theorem eq_null_of_isNull (p : Ptr) (h : p.isNull = true) : p = Ptr.null := by
  cases p with
  | null => rfl
  | of a i => simp [isNull] at h

theorem isSome_eq_false_of_isNull (p : Ptr) (h : p.isNull = true) : p.isSome = false := by
  simp [isSome, h]

theorem sameArray_iff (p q : Ptr) :
    p.sameArray q = true ↔ p.isSome = true ∧ q.isSome = true ∧ p.arr = q.arr := by
  simp only [sameArray, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem sameArray_refl (p : Ptr) (h : p.isSome = true) : p.sameArray p = true :=
  sameArray_iff p p |>.mpr ⟨h, h, rfl⟩

theorem sameArray_comm (p q : Ptr) : p.sameArray q = q.sameArray p := by
  cases p <;> cases q <;> simp [sameArray, isSome, isNull, eq_comm]

theorem sameArray_null (p q : Ptr) (h : q.isNull = true) : p.sameArray q = false := by
  simp [sameArray, isSome, h]

theorem lt_iff (p q : Ptr) :
    p.lt q = true ↔ p.isSome = true ∧ q.isSome = true ∧ p.arr = q.arr ∧ p.idx < q.idx := by
  simp only [lt, Bool.and_eq_true, sameArray_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨a, b, c⟩, d⟩

theorem le_iff (p q : Ptr) :
    p.le q = true ↔ p.isSome = true ∧ q.isSome = true ∧ p.arr = q.arr ∧ p.idx ≤ q.idx := by
  simp only [le, Bool.and_eq_true, sameArray_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨a, b, c⟩, d⟩

theorem lt_of_lt_of_le {p q r : Ptr} (h₁ : p.lt q = true) (h₂ : q.le r = true) : p.lt r = true := by
  rw [lt_iff] at h₁; rw [le_iff] at h₂
  rw [lt_iff]
  exact ⟨h₁.1, h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, Nat.lt_of_lt_of_le h₁.2.2.2 h₂.2.2.2⟩

theorem not_lt_self (p : Ptr) : p.lt p = false := by
  cases p <;> simp [lt, sameArray, isSome, isNull]

theorem lt_of_le_ne {p q : Ptr} (h : p.le q = true) (hne : p ≠ q) : p.lt q = true := by
  obtain ⟨a, b, c, d⟩ := le_iff p q |>.mp h
  cases p with
  | null => simp [isSome, isNull] at a
  | of x i =>
    cases q with
    | null => simp [isSome, isNull] at b
    | of y j =>
      simp only [arr] at c
      simp only [idx] at d
      rw [lt_iff]
      exact ⟨a, b, c, Nat.lt_of_le_of_ne d (fun h => hne (by rw [c]; exact congrArg _ h))⟩

/-- `[p, q)` is a *valid range*: both null, or non-null into the same array
with `q` reachable from `p` by increments. -/
def ValidRange (p q : Ptr) : Prop :=
  (p.isNull = true ∧ q.isNull = true) ∨ (p.sameArray q = true ∧ p.idx ≤ q.idx)

theorem validRange_refl (p : Ptr) : ValidRange p p := by
  cases p with
  | null => exact Or.inl ⟨rfl, rfl⟩
  | of a i => exact Or.inr ⟨sameArray_refl _ rfl, Nat.le_refl _⟩

theorem validRange_of_le (p q : Ptr) (h : p.le q = true) : ValidRange p q := by
  obtain ⟨h1, h2, h3, h4⟩ := le_iff p q |>.mp h
  exact Or.inr ⟨sameArray_iff p q |>.mpr ⟨h1, h2, h3⟩, h4⟩

theorem validRange_antisymm (p q : Ptr) (h : ValidRange p q) (h' : ValidRange q p) : p = q := by
  rcases h with ⟨h1, h2⟩ | ⟨hs, hle⟩
  · cases p <;> cases q <;> simp_all [isNull]
  · rcases h' with ⟨h1, h2⟩ | ⟨hs', hle'⟩
    · obtain ⟨_, _, _⟩ := sameArray_iff p q |>.mp hs
      cases p <;> cases q <;> simp_all [isNull, isSome]
    · obtain ⟨_, _, harr⟩ := sameArray_iff p q |>.mp hs
      obtain ⟨_, _, harr'⟩ := sameArray_iff q p |>.mp hs'
      cases p <;> cases q <;>
        simp_all [isNull, isSome, arr, idx, harr, harr'] <;> omega

/-- A valid range with non-null pointers gives a non-strict pointer ordering. -/
theorem le_of_validRange (p q : Ptr) (h : ValidRange p q) (hp : p.isSome = true) : p.le q = true := by
  rcases h with ⟨h1, _⟩ | ⟨hs, hle⟩
  · rw [isSome_eq_not_null, Bool.not_eq_true'] at hp
    rw [hp] at h1; exact absurd h1 (by simp)
  · obtain ⟨h1, h2, h3⟩ := sameArray_iff p q |>.mp hs
    exact le_iff p q |>.mpr ⟨h1, h2, h3, hle⟩

/-- A null pointer shifted stays null; a non-null pointer shifts its index. -/
theorem shift_null (n : Int) : (Ptr.null : Ptr).shift n = Ptr.null := rfl

theorem shift_of (a : ArrayId) (i : Nat) (n : Int) :
    (Ptr.of a i : Ptr).shift n = Ptr.of a ((i : Int) + n).toNat := rfl

theorem pred_of (a : ArrayId) (i : Nat) : (Ptr.of a i : Ptr).pred = Ptr.of a (i - 1) := by
  rw [pred, shift_of]; simp; omega

theorem pred_idx (p : Ptr) (h : p.isSome = true) : p.pred.idx = p.idx - 1 := by
  cases p with
  | null => simp [isSome, isNull] at h
  | of a i => rw [pred_of]; rfl

theorem succ_idx (p : Ptr) (h : p.isSome = true) : p.succ.idx = p.idx + 1 := by
  cases p with
  | null => simp [isSome, isNull] at h
  | of a i => rw [succ, shift_of]; simp [idx]

theorem pred_arr (p : Ptr) (h : p.isSome = true) : p.pred.arr = p.arr := by
  cases p with
  | null => simp [isSome, isNull] at h
  | of a i => rw [pred_of]; rfl

end Ptr

open Ptr

/-! ## [streambuf.reqts]/1: constraints on the controlled sequences -/

/-- The constraints that a stream buffer can impose on the sequences it
controls ([streambuf.reqts]/1). Which of them a given derived class imposes
is part of that class' specification, not of `basic_streambuf`. -/
inductive Constraint where
  /-- The controlled input sequence can be not readable. -/
  | inputNotReadable
  /-- The controlled output sequence can be not writable. -/
  | outputNotWritable
  /-- The controlled sequences can be associated with the contents of other
  representations for character sequences, such as external files. -/
  | associatedWithOtherRepresentation
  /-- The controlled sequences can support operations *directly* to or from
  associated sequences. -/
  | directOperations
  /-- The controlled sequences can impose limitations on how the program can
  read characters from a sequence, write characters to a sequence, put
  characters back into an input sequence, or alter the stream position. -/
  | operationLimits
  deriving Repr, DecidableEq, Inhabited

/-! ## [streambuf.reqts]/2: sequences and their three pointers -/

/-- A *sequence* ([streambuf.reqts]/2): characterized by three pointers which,
if non-null, all point into the same `charT` array object; the array object
represents, at any moment, a (sub)sequence of characters from the sequence. -/
structure Sequence where
  /-- The *beginning pointer*: lowest element address in the array (`xbeg`). -/
  xbeg : Ptr
  /-- The *next pointer*: next element address that is a current candidate for
  reading or writing (`xnext`). -/
  xnext : Ptr
  /-- The *end pointer*: first element address beyond the end of the array
  (`xend`). -/
  xend : Ptr
  deriving Repr, DecidableEq, Inhabited

namespace Sequence
/-- A sequence whose three pointers are all null: no controlled characters. -/
def null : Sequence := ⟨.null, .null, .null⟩

/-- `[streambuf.reqts]/3`, first bullet: if the next pointer is non-null, the
beginning and end pointers are non-null pointers into the same array;
otherwise they are null. -/
def wellFormed (s : Sequence) : Bool :=
  (!s.xnext.isSome && s.xbeg.isNull && s.xend.isNull) ||
    (s.xnext.isSome && s.xbeg.sameArray s.xnext && s.xend.sameArray s.xnext)

/-- The beginning pointer is the lowest address and the end pointer the first
address beyond the array ([streambuf.reqts]/2), so `[xbeg, xnext)` and
`[xnext, xend)` are valid ranges. -/
def ordered (s : Sequence) : Prop := ValidRange s.xbeg s.xnext ∧ ValidRange s.xnext s.xend

/-- A sequence whose pointers satisfy both the "shall" of
[streambuf.reqts]/3 and the ordering implied by the pointer definitions of
[streambuf.reqts]/2. -/
def Valid (s : Sequence) : Prop := s.wellFormed = true ∧ s.ordered

theorem null_wellFormed : Sequence.null.wellFormed = true := by decide

theorem null_ordered : Sequence.null.ordered := ⟨validRange_refl _, validRange_refl _⟩

theorem null_valid : Sequence.null.Valid := ⟨null_wellFormed, null_ordered⟩

theorem wellFormed_of_null_next (s : Sequence) (h : s.xnext.isNull = true)
    (hb : s.xbeg = Ptr.null) (he : s.xend = Ptr.null) : s.wellFormed = true := by
  simp only [wellFormed, Ptr.isSome]
  rw [h]
  simp [hb, he, Ptr.isNull]

theorem wellFormed_iff (s : Sequence) : s.wellFormed = true ↔
    (s.xnext.isNull = true ∧ s.xbeg = Ptr.null ∧ s.xend = Ptr.null) ∨
    (s.xnext.isSome = true ∧ s.xbeg.sameArray s.xnext = true ∧ s.xend.sameArray s.xnext = true) := by
  obtain ⟨xb, xn, xe⟩ := s
  cases xn with
  | null => cases xb <;> cases xe <;> simp [wellFormed, Ptr.isNull, Ptr.isSome, Ptr.sameArray]
  | of a i => cases xb <;> cases xe <;> simp [wellFormed, Ptr.isNull, Ptr.isSome, Ptr.sameArray]

/-- If the next pointer is non-null, a well-formed sequence has all three
pointers into one array. -/
theorem sameArray_of_wellFormed (s : Sequence) (h : s.wellFormed = true)
    (hn : s.xnext.isSome = true) :
    s.xbeg.sameArray s.xnext = true ∧ s.xend.sameArray s.xnext = true := by
  rcases wellFormed_iff s |>.mp h with ⟨h1, _, _⟩ | ⟨_, hb, he⟩
  · rw [Ptr.isSome_eq_not_null, Bool.not_eq_true'] at hn
    rw [hn] at h1; exact absurd h1 (by simp)
  · exact ⟨hb, he⟩

/-- If the next pointer is null, a well-formed sequence has null beginning and
end pointers. -/
theorem null_of_wellFormed (s : Sequence) (h : s.wellFormed = true)
    (hn : s.xnext.isNull = true) : s.xbeg = Ptr.null ∧ s.xend = Ptr.null := by
  rcases wellFormed_iff s |>.mp h with ⟨_, hb, he⟩ | ⟨h1, _, _⟩
  · exact ⟨hb, he⟩
  · rw [Ptr.isSome_eq_not_null, Bool.not_eq_true'] at h1
    rw [h1] at hn; exact absurd hn (by simp)

/-- In a valid sequence with a non-null next pointer, the end pointer is
non-null and in the same array as the next pointer. -/
theorem ordered_le_xend (s : Sequence) (h : s.ordered) (hn : s.xnext.isSome = true) :
    s.xnext.le s.xend = true := by
  obtain ⟨_, h2⟩ := h
  rcases h2 with ⟨h1, _⟩ | ⟨hs, hle⟩
  · rw [Ptr.isSome_eq_not_null, Bool.not_eq_true'] at hn
    rw [hn] at h1; exact absurd h1 (by simp)
  · obtain ⟨h1', h2', h3'⟩ := Ptr.sameArray_iff s.xnext s.xend |>.mp hs
    exact Ptr.le_iff s.xnext s.xend |>.mpr ⟨h1', h2', h3', hle⟩

end Sequence

/-! ## The array objects and their contents -/

/-- The contents of the `charT` array objects that a stream buffer's pointers
designate, as a function from array identity to the array's elements. -/
def Store (charT : Type) := ArrayId → List charT

instance : Inhabited (Store charT) := ⟨fun _ => []⟩

namespace Store
variable {charT : Type} [Inhabited charT]

/-- Number of elements of an array object. -/
def length (st : Store charT) (a : ArrayId) : Nat := (st a).length

/-- `*p` when it has a defined value. -/
def read? (st : Store charT) (p : Ptr) : Option charT := (st p.arr)[p.idx]?

/-- Whether `*p` has a defined value. -/
def defined (st : Store charT) (p : Ptr) : Bool := (st.read? p).isSome

/-- `*p`. When `*p` does not have a defined value the result is
`inferInstance` and carries no meaning ([streambuf.reqts]/3 requires a
defined value wherever the library dereferences a pointer). -/
def read (st : Store charT) (p : Ptr) : charT := (st.read? p).getD default

/-- The effect of assigning to `*p`: the element at `p` becomes `c`. An
assignment outside the array leaves the store unchanged (such an assignment
is undefined behavior and is not modelled). -/
def write (st : Store charT) (p : Ptr) (c : charT) : Store charT :=
  fun a => if a = p.arr ∧ p.idx < (st a).length then (st a).set p.idx c else st a

/-- Whether every element of `[xbeg, xend)` of the sequence exists in the
array object: `xend` is at most one past the array's last element, and all
three pointers designate the same array. -/
def coversSeq (st : Store charT) (s : Sequence) : Prop :=
  s.xend.isNull = true ∨
    (s.xend.idx ≤ st.length s.xend.arr ∧ s.xbeg.arr = s.xend.arr ∧ s.xnext.arr = s.xend.arr)

/-- The characters in `[p, q)`: a (possibly empty) sequence of `charT`
values, empty if `p` is null. -/
def chars : Store charT → Ptr → Ptr → List charT
  | _, .null, _ => []
  | st, .of a i, q => ((st a).drop i).take (q.idx - i)

theorem defined_iff (st : Store charT) (p : Ptr) :
    st.defined p = true ↔ p.idx < st.length p.arr := by
  cases p with
  | null => simp [defined, read?, length]
  | of a i =>
    simp only [defined, read?, length, Ptr.arr, Ptr.idx]
    cases h : (st a)[i]? with
    | none =>
      have h' := List.getElem?_eq_none_iff.mp h
      simp [h']
    | some c =>
      obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp h
      simp [hp]

theorem chars_length (st : Store charT) (p q : Ptr) (hp : p.isSome = true)
    (h : q.idx ≤ st.length p.arr) : (st.chars p q).length = q.idx - p.idx := by
  cases p with
  | null => simp [Ptr.isSome, Ptr.isNull] at hp
  | of a i =>
    simp only [chars, Ptr.arr, List.length_take, List.length_drop, length] at h ⊢
    have hle : q.idx - i ≤ (st a).length - i := Nat.sub_le_sub_right h _
    rw [Nat.min_eq_left hle, Ptr.idx]

/-- A non-empty character range starts at a defined element strictly before
its end. -/
theorem chars_nonempty (st : Store charT) (p q : Ptr) (h : 0 < (st.chars p q).length) :
    p.isSome = true ∧ p.idx < q.idx ∧ p.idx < st.length p.arr := by
  cases p with
  | null => simp [chars] at h
  | of a i =>
    simp only [chars, Ptr.isNull, Ptr.arr, Ptr.idx, List.length_take, List.length_drop, length] at h
    have h1 : 0 < q.idx - i := Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)
    have h2 : 0 < (st a).length - i := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
    simp only [Ptr.isSome, Ptr.isNull, Ptr.arr, Ptr.idx, length]
    exact ⟨rfl, by omega, by omega⟩

/-- The first character of a non-empty range is `*p`; the rest is the range
starting at `p + 1`. -/
theorem chars_cons (st : Store charT) (p q : Ptr) (hp : p.isSome = true) (hlen : p.idx < st.length p.arr)
    (hlt : p.idx < q.idx) : st.chars p q = st.read p :: st.chars p.succ q := by
  cases p with
  | null => simp [isSome, isNull] at hp
  | of a i =>
    cases q with
    | null => simp [idx] at hlt
    | of b j =>
      simp only [succ, shift_of, chars, read, read?, arr, idx, List.length_take, List.length_drop, length]
        at hlen hlt ⊢
      have h1 : i < (st a).length := hlen
      have h3 : 0 < j - i := Nat.sub_pos_of_lt hlt
      rw [List.drop_eq_getElem_cons h1, List.take_cons h3, List.getElem?_eq_getElem h1,
        Option.getD_some]
      have h4 : j - i - 1 = j - (i + 1) := by omega
      have h5 : ((i : Int) + 1).toNat = i + 1 := by omega
      rw [h4, h5]

theorem read_write_self (st : Store charT) (p : Ptr) (c : charT) (h : p.idx < st.length p.arr) :
    (st.write p c).read p = c := by
  simp only [read, read?, write, length]
  rw [if_pos ⟨trivial, h⟩, List.getElem?_set, if_pos rfl, if_pos (show p.idx < (st p.arr).length from h)]
  rfl

theorem read_write_other (st : Store charT) (p q : Ptr) (c : charT) (h : q.arr ≠ p.arr) :
    (st.write p c).read q = st.read q := by
  simp only [read, read?, write]
  rw [if_neg (fun hc => h hc.1)]

theorem write_in_range (st : Store charT) (a : ArrayId) (i : Nat) (c : charT)
    (h : i < (st a).length) : st.write (.of a i) c a = (st a).set i c := by
  simp [write, h, Ptr.arr, Ptr.idx]

end Store

export Store (read? defined read write chars)

/-! ## [streambuf.reqts]/3: write, putback and read positions -/

/-- [streambuf.reqts]/3, second bullet: for an output sequence, a *write
position* is available when the next pointer is non-null and precedes the end
pointer; `*xnext` is then assignable as the next element to write. -/
def Sequence.writePositionAvailable (s : Sequence) : Bool :=
  s.xnext.isSome && s.xnext.lt s.xend

/-- [streambuf.reqts]/3, third bullet: for an input sequence, a *putback
position* is available when the next pointer is non-null and follows the
beginning pointer; `xnext[-1]` is then the next element to store a character
that is put back. -/
def Sequence.putbackPositionAvailable (s : Sequence) : Bool :=
  s.xnext.isSome && s.xbeg.lt s.xnext

/-- [streambuf.reqts]/3, fourth bullet: for an input sequence, a *read
position* is available when the next pointer is non-null and precedes the end
pointer; `*xnext` is then the next element to read. -/
def Sequence.readPositionAvailable (s : Sequence) : Bool :=
  s.xnext.isSome && s.xnext.lt s.xend

namespace Sequence
theorem readPosition_eq_writePosition (s : Sequence) :
    s.readPositionAvailable = s.writePositionAvailable := rfl

/-- A read (write) position is available exactly when the next pointer is
non-null, in the same array as the end pointer, and strictly before it. -/
theorem readPositionAvailable_iff (s : Sequence) :
    s.readPositionAvailable = true ↔
      s.xnext.isSome = true ∧ s.xend.isSome = true ∧ s.xnext.arr = s.xend.arr ∧ s.xnext.idx < s.xend.idx := by
  simp only [readPositionAvailable, Bool.and_eq_true]
  rw [Ptr.lt_iff]
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨h1, h3, h4.1, h4.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h1, h2, h3, h4⟩

/-- A putback position is available exactly when the next pointer is non-null,
in the same array as the beginning pointer, and strictly after it. -/
theorem putbackPositionAvailable_iff (s : Sequence) :
    s.putbackPositionAvailable = true ↔
      s.xnext.isSome = true ∧ s.xbeg.isSome = true ∧ s.xnext.arr = s.xbeg.arr ∧ s.xbeg.idx < s.xnext.idx := by
  simp only [putbackPositionAvailable, Bool.and_eq_true]
  rw [Ptr.lt_iff]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    exact ⟨h1, h2, h4.1.symm, h4.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h1, h3.symm, h4⟩

/-- No position of any kind is available when the next pointer is null. -/
theorem not_readPosition_of_null (s : Sequence) (h : s.xnext.isNull = true) :
    s.readPositionAvailable = false := by
  simp [readPositionAvailable, Ptr.isSome, h]

theorem not_putbackPosition_of_null (s : Sequence) (h : s.xnext.isNull = true) :
    s.putbackPositionAvailable = false := by
  simp [putbackPositionAvailable, Ptr.isSome, h]

/-- When a valid sequence has no read position, either the next pointer is
null or it has reached the end pointer. -/
theorem le_xend_or_null (s : Sequence) (h : s.Valid)
    (hn : s.readPositionAvailable = false) : s.xnext.le s.xend = true ∨ s.xnext.isNull = true := by
  cases hx : s.xnext.isSome with
  | false =>
    have hx' : s.xnext.isNull = true := by
      cases hb : s.xnext.isNull with
      | true => rfl
      | false => rw [Ptr.isSome, hb] at hx; simp at hx
    exact Or.inr hx'
  | true =>
    left
    exact ordered_le_xend s h.2 hx

end Sequence

/-- [streambuf.reqts]/3: the semantic constraints that shall *always* apply to
any set of three pointers for a sequence, for a given store of array
contents. -/
def SequenceConstraints (st : Store charT) (s : Sequence) : Prop :=
  s.wellFormed = true ∧
  (s.writePositionAvailable = true → st.defined s.xnext = true) ∧
  (s.putbackPositionAvailable = true → st.defined s.xnext.pred = true) ∧
  (s.readPositionAvailable = true → st.defined s.xnext = true)

/-- [streambuf.reqts]/3: a violation of the pointer constraints is not a
diagnosable rule of the program text; the stream buffer is required to keep
the invariants, so a program that observes a violation has undefined
behavior. -/
def sequenceConstraintsRequirement (s : Sequence) : CppStd.Requirement :=
  ⟨s.wellFormed = true, .illFormedNDR⟩

namespace Sequence

/-- If the sequence is valid and its array covers `[xbeg, xend)` then the
defined-value parts of [streambuf.reqts]/3 follow from the pointer part
alone: every element that the library may read, assign or compare has a
defined value. -/
theorem constraints_of_covers {charT : Type} [Inhabited charT] (st : Store charT) (s : Sequence)
    (hv : s.Valid) (hc : st.coversSeq s) : SequenceConstraints st s := by
  refine ⟨hv.1, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← readPosition_eq_writePosition s] at h
    obtain ⟨h1, h2, h3, h4⟩ := (readPositionAvailable_iff s).mp h
    rw [Store.defined_iff, h3]
    rcases hc with h' | ⟨hlen, _, _⟩
    · simp [Ptr.isSome, h'] at h2
    · omega
  · obtain ⟨h1, h2, h3, h4⟩ := (putbackPositionAvailable_iff s).mp h
    have hxe : s.xend.isSome = true :=
      (Ptr.sameArray_iff s.xend s.xnext |>.mp (sameArray_of_wellFormed s hv.1 h1).2).1
    have hle : s.xnext.le s.xend = true := ordered_le_xend s hv.2 h1
    obtain ⟨_, _, hae, hnle⟩ := Ptr.le_iff s.xnext s.xend |>.mp hle
    rw [Store.defined_iff, Ptr.pred_idx s.xnext h1, Ptr.pred_arr s.xnext h1, h3]
    rcases hc with h' | ⟨hlen, hbe, _⟩
    · simp [Ptr.isSome, h'] at hxe
    · rw [hbe]; omega
  · obtain ⟨h1, h2, h3, h4⟩ := (readPositionAvailable_iff s).mp h
    rw [Store.defined_iff, h3]
    rcases hc with h' | ⟨hlen, _, _⟩
    · simp [Ptr.isSome, h'] at h2
    · omega

end Sequence

end CppStd.Iostreams.Part03

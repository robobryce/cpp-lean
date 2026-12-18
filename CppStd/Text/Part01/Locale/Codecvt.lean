import CppStd.Core
import CppStd.Text.Part01.Locale.Syn

/-!
# [locale.codecvt.general]–[locale.codecvt.byname]: `codecvt_base` and the
class template `codecvt<internT, externT, stateT>`

Draft: `source/text.tex`, subclauses [locale.codecvt.general], [locale.codecvt.members],
[locale.codecvt.virtuals] and [locale.codecvt.byname].

Pointers are modelled by counts: a source range `[from, from_end)` is the
list of its (at most `(from_end - from)`) elements, a destination range
`[to, to_end)` its capacity `(to_end - to)`; `from_next` and `to_next`
become the number of consumed source elements and of produced destination
elements. `internT` and `externT` values are `Char`s; whether they are the
same type is recorded by a flag. The conversion state is a value of the
parameter type `stateT`.
-/

namespace CppStd.Text.Part01

/-- [locale.codecvt.general]/1: `codecvt_base::result`. -/
inductive CodecvtResult where
  /-- `codecvt_base::ok` -/
  | ok
  /-- The third enumerator of `codecvt_base::result` (neither `ok`, `error`
  nor `noconv`): not all source characters were converted or more destination
  elements were needed (Table [locale.codecvt.inout]). -/
  | incomplete
  /-- `codecvt_base::error` -/
  | error
  /-- `codecvt_base::noconv` -/
  | noconv
  deriving Repr, DecidableEq, Inhabited

/-- [locale.codecvt.virtuals]/2–5: the outcome of a conversion: the result
value, the number of source elements consumed (`from_next - from`), the
number of destination elements produced (`to_next - to`), the state after
the call, and the destination elements written (`none` when the contents of
the destination are unspecified). -/
structure CodecvtOutcome (stateT : Type) where
  /-- The returned `result`. -/
  result : CodecvtResult
  /-- `from_next - from`. -/
  consumed : Nat
  /-- `to_next - to`. -/
  produced : Nat
  /-- The value of `state` after the call. -/
  state : stateT
  /-- The destination elements written, when specified. -/
  dest : Option (List Char)
  deriving Repr

/-- [locale.codecvt.general]/1, [locale.codecvt.members]/1–7: the class
`codecvt<internT, externT, stateT>`: a record of its virtual functions.
`sameType` records whether `internT` and `externT` are the same type. -/
structure Codecvt (stateT : Type) where
  /-- Whether `internT` and `externT` are the same type. -/
  sameType : Bool
  /-- `do_out(state, from, from_end, to, to_end)`: `src` is the source
  range, `cap` the capacity of the destination range. -/
  doOut : stateT → List Char → Nat → CodecvtOutcome stateT
  /-- `do_in(state, from, from_end, to, to_end)` -/
  doIn : stateT → List Char → Nat → CodecvtOutcome stateT
  /-- `do_unshift(state, to, to_end)` -/
  doUnshift : stateT → Nat → CodecvtOutcome stateT
  /-- `do_encoding()` -/
  doEncoding : Int
  /-- `do_always_noconv()` -/
  doAlwaysNoconv : Bool
  /-- `do_length(state, from, from_end, max)` -/
  doLength : stateT → List Char → Nat → Nat × stateT
  /-- `do_max_length()` -/
  doMaxLength : Int

instance [Inhabited stateT] : Inhabited (Codecvt stateT) :=
  ⟨false, fun s _ _ => ⟨.ok, 0, 0, s, none⟩, fun s _ _ => ⟨.ok, 0, 0, s, none⟩, fun s _ => ⟨.ok, 0, 0, s, none⟩,
    0, false, fun _ _ _ => (0, default), 0⟩

namespace Codecvt

/-! ### [locale.codecvt.members]: the public members -/

/-- [locale.codecvt.members]/1: `out(state, from, from_end, from_next, to, to_end, to_next)`
returns `do_out(...)`. -/
def out (cv : Codecvt stateT) (s : stateT) (src : List Char) (cap : Nat) : CodecvtOutcome stateT :=
  cv.doOut s src cap

/-- [locale.codecvt.members]/2: `unshift(state, to, to_end, to_next)`. -/
def unshift (cv : Codecvt stateT) (s : stateT) (cap : Nat) : CodecvtOutcome stateT :=
  cv.doUnshift s cap

/-- [locale.codecvt.members]/3: `in(state, from, from_end, from_next, to, to_end, to_next)`. -/
def «in» (cv : Codecvt stateT) (s : stateT) (src : List Char) (cap : Nat) : CodecvtOutcome stateT :=
  cv.doIn s src cap

/-- [locale.codecvt.members]/4: `encoding()` returns `do_encoding()`. -/
def encoding (cv : Codecvt stateT) : Int := cv.doEncoding

/-- [locale.codecvt.members]/5: `always_noconv()` returns `do_always_noconv()`. -/
def alwaysNoconv (cv : Codecvt stateT) : Bool := cv.doAlwaysNoconv

/-- [locale.codecvt.members]/6: `length(state, from, from_end, max)`: the
count and the updated state. -/
def length (cv : Codecvt stateT) (s : stateT) (src : List Char) (max : Nat) : Nat × stateT :=
  cv.doLength s src max

/-- [locale.codecvt.members]/7: `max_length()` returns `do_max_length()`. -/
def maxLength (cv : Codecvt stateT) : Int := cv.doMaxLength

/-- [locale.codecvt.members]/1–7: every member returns its virtual function's
result. -/
theorem members_forward (cv : Codecvt stateT) (s : stateT) (src : List Char) (cap max : Nat) :
    cv.out s src cap = cv.doOut s src cap ∧ cv.unshift s cap = cv.doUnshift s cap ∧
    cv.«in» s src cap = cv.doIn s src cap ∧ cv.encoding = cv.doEncoding ∧
    cv.alwaysNoconv = cv.doAlwaysNoconv ∧ cv.length s src max = cv.doLength s src max ∧
    cv.maxLength = cv.doMaxLength := by
  simp [out, unshift, «in», encoding, alwaysNoconv, length, maxLength]

/-! ### [locale.codecvt.virtuals]/1–6: the specification of `do_out`/`do_in` -/

/-- [locale.codecvt.virtuals]/1–6: what the draft requires of `do_out` and
`do_in`. Preconditions on the pointers hold by construction (the ranges are
the list and the capacity); the precondition on `state` belongs to the
caller. -/
structure Conforms (cv : Codecvt stateT) (needsMoreSource : stateT → Prop) : Prop where
  /-- [locale.codecvt.virtuals]/2 (Effects): no more than `(from_end - from)`
  source elements are converted and no more than `(to_end - to)` destination
  elements are stored. -/
  bounds : ∀ s src cap r, r ∈ [cv.doOut s src cap, cv.doIn s src cap] →
      r.consumed ≤ src.length ∧ r.produced ≤ cap
  /-- [locale.codecvt.virtuals]/3: if `noconv` is returned, `internT` and
  `externT` are the same type, `to_next == to`, the value of `state` is
  unchanged and the destination is not modified. -/
  noconv : ∀ s src cap r, r ∈ [cv.doOut s src cap, cv.doIn s src cap] → r.result = .noconv →
      cv.sameType = true ∧ r.produced = 0 ∧ r.state = s ∧ r.dest = none
  /-- [locale.codecvt.virtuals]/4, Table [locale.codecvt.inout]: `ok` means
  the conversion completed: every source element was converted. -/
  ok_complete : ∀ s src cap r, r ∈ [cv.doOut s src cap, cv.doIn s src cap] → r.result = .ok →
      r.consumed = src.length
  /-- Table [locale.codecvt.inout]: The third result means not all source characters
  were converted. -/
  incomplete_incomplete : ∀ s src cap r, r ∈ [cv.doOut s src cap, cv.doIn s src cap] → r.result = .incomplete →
      r.consumed < src.length
  /-- Table [locale.codecvt.inout] and the paragraph after it: the third result
  with `from_next == from_end` (all source consumed) arises because the
  destination could not absorb more elements or more source is needed before
  another destination element can be produced (`needsMoreSource`). -/
  incomplete_at_end : ∀ s src cap r, r ∈ [cv.doOut s src cap, cv.doIn s src cap] →
      r.result = .incomplete → r.consumed = src.length →
      (r.produced = cap ∨ needsMoreSource r.state)
  /-- [locale.codecvt.virtuals]/3: the conversion stops at a character it
  cannot convert (`error`), i.e. the unconverted rest starts with such a
  character or the destination is exhausted. -/
  error_stops : ∀ s src cap r, r ∈ [cv.doOut s src cap, cv.doIn s src cap] → r.result = .error →
      r.consumed < src.length
  /-- [locale.codecvt.virtuals]/4: the property a `codecvt` facet used by
  `basic_filebuf` shall have: translating one internal character at a time
  works whenever the whole range converts with `ok`; and likewise for `do_in`
  with a destination of one element. -/
  filebuf : (∀ s src cap, src ≠ [] → (cv.doOut s src cap).result = .ok →
      (cv.doOut s [src.head!] cap).result = .ok) ∧
    (∀ s src cap, cap ≠ 0 → (cv.doIn s src cap).result = .ok → (cv.doIn s src 1).result = .ok)

end Codecvt

/-! ### [locale.codecvt.virtuals]/6–8: `do_unshift`, `do_encoding`, `do_always_noconv` -/

/-- [locale.codecvt.virtuals]/6, Table [locale.codecvt.unshift]: what the
draft requires of `do_unshift(state, to, to_end)`: it stores no more than
`(to_end - to)` destination elements, leaves `to_next` one beyond the last
element stored, and the result has the meaning of the table (the `error` row has no
specified meaning beyond "an unspecified error has occurred"). -/
structure UnshiftSpec (cv : Codecvt stateT) : Prop where
  /-- No more than `(to_end - to)` destination elements are stored. -/
  bound : ∀ s cap r, (cv.doUnshift s cap) = r → r.produced ≤ cap
  /-- `ok`: completed the sequence. -/
  ok : ∀ s cap, (cv.doUnshift s cap).result = .ok → (cv.doUnshift s cap).dest ≠ none
  /-- The third result (`incomplete`): space for more than `(to_end - to)` destination elements was
  needed to terminate the sequence. -/
  needsMoreSpace : ∀ s cap, (cv.doUnshift s cap).result = .incomplete → (cv.doUnshift s cap).produced = cap
  /-- `noconv`: no termination is needed for this `state_type`. -/
  noconv : ∀ s cap, (cv.doUnshift s cap).result = .noconv → (cv.doUnshift s cap).produced = 0

/-- [locale.codecvt.virtuals]/7: the meaning of `do_encoding()`: `-1` if the
encoding of the `externT` sequence is state-dependent, else the constant
number of `externT` characters needed to produce an internal character, or
`0` if this number is not a constant. -/
def EncodingMeaning (stateDependent : Bool) (constantCount : Option Nat) (e : Int) : Prop :=
  if stateDependent then e = -1
  else match constantCount with
    | some n => e = n
    | none => e = 0

/-- [locale.codecvt.virtuals]/8: `do_always_noconv()` returns `true` if
`do_in()` and `do_out()` return `noconv` for all valid argument values. -/
def AlwaysNoconvMeaning (cv : Codecvt stateT) : Prop :=
  cv.doAlwaysNoconv = true ↔ ∀ s src cap, (cv.doOut s src cap).result = .noconv ∧ (cv.doIn s src cap).result = .noconv

/-- [locale.codecvt.virtuals]/9–10: the meaning of `do_length(state, from,
from_end, max)`: it returns `(from_next - from)` for the largest
`from_next <= from_end` such that `[from, from_next)` represents `max` or
fewer valid complete characters of type `internT`; its effect on `state` is
as if `do_in` had been called with a buffer of at least `max` elements. -/
structure LengthSpec (cv : Codecvt stateT) (complete : List Char → Nat → Prop) : Prop where
  /-- The prefix `[0, n)` of `src` represents `max` or fewer complete
  characters, `n <= (from_end - from)`. -/
  prefix_valid : ∀ s src max, (cv.doLength s src max).1 ≤ src.length ∧
      complete (src.take (cv.doLength s src max).1) (cv.doLength s src max).1
  /-- Largest such `from_next`: any longer prefix does not represent `max` or
  fewer complete characters. -/
  largest : ∀ s src max n, (cv.doLength s src max).1 < n → n ≤ src.length →
      ¬ complete (src.take n) max
  /-- [locale.codecvt.virtuals]/9 (Effects): the effect on `state` is that of
  `do_in(state, from, from_end, from, to, to + max, to)` for a buffer of at
  least `max` elements: the same elements are consumed and the same state
  results. -/
  state_effect : ∀ s src max, cv.doLength s src max = ((cv.doIn s src max).consumed, (cv.doIn s src max).state)

/-- [locale.codecvt.virtuals]/11: `do_max_length()` is the maximum value
that `do_length(state, from, from_end, 1)` can return for any valid range
and state. -/
def MaxLengthMeaning (cv : Codecvt stateT) : Prop :=
  (∀ s src, ((cv.doLength s src 1).1 : Int) ≤ cv.doMaxLength) ∧
    (cv.doMaxLength ≤ 0 ∨ ∃ s src, ((cv.doLength s src 1).1 : Int) = cv.doMaxLength)

/-! ### The specializations on `mbstate_t` -/

/-- [locale.codecvt.general]/3: `codecvt<char, char, mbstate_t>` implements a
degenerate conversion: it does not convert at all. -/
def codecvtCharChar : Codecvt Unit where
  sameType := true
  doOut := fun s src cap => { result := .noconv, consumed := min src.length cap, produced := 0, state := s, dest := none }
  doIn := fun s src cap => { result := .noconv, consumed := min src.length cap, produced := 0, state := s, dest := none }
  doUnshift := fun s _ => { result := .noconv, consumed := 0, produced := 0, state := s, dest := none }
  doEncoding := 1
  doAlwaysNoconv := true
  doLength := fun s src max => (min max src.length, s)
  doMaxLength := 1

/-- [locale.codecvt.general]/3, [locale.codecvt.virtuals]/3: the degenerate
conversion returns `noconv`, leaves the state unchanged and writes nothing. -/
theorem codecvtCharChar_noconv (s : Unit) (src : List Char) (cap : Nat) :
    codecvtCharChar.doOut s src cap = ⟨.noconv, min src.length cap, 0, s, none⟩ ∧
    codecvtCharChar.doIn s src cap = ⟨.noconv, min src.length cap, 0, s, none⟩ := ⟨rfl, rfl⟩

/-- [locale.codecvt.virtuals]/8: `codecvt<char, char, mbstate_t>` returns
`true` for `always_noconv()`. -/
theorem codecvtCharChar_alwaysNoconv : AlwaysNoconvMeaning codecvtCharChar := by
  simp [AlwaysNoconvMeaning, codecvtCharChar]

/-- [locale.codecvt.virtuals]/9: `codecvt<char, char, mbstate_t>` returns the
lesser of `max` and `(from_end - from)`. -/
theorem codecvtCharChar_length (s : Unit) (src : List Char) (max : Nat) :
    (codecvtCharChar.doLength s src max).1 = min max src.length := rfl

/-- [locale.codecvt.virtuals]/11: `codecvt<char, char, mbstate_t>::do_max_length()`
returns 1. -/
theorem codecvtCharChar_maxLength : codecvtCharChar.doMaxLength = 1 := rfl

/-- [locale.codecvt.virtuals]/7: the encoding of `codecvt<char, char, mbstate_t>`
is the constant 1 (one `externT` character per internal character). -/
theorem codecvtCharChar_encoding : EncodingMeaning false (some 1) codecvtCharChar.doEncoding := by
  simp [EncodingMeaning, codecvtCharChar]

/-- [locale.codecvt.virtuals]/1–4: the degenerate conversion conforms. -/
theorem codecvtCharChar_mem {s : Unit} {src : List Char} {cap : Nat} {r : CodecvtOutcome Unit}
    (hr : r ∈ [codecvtCharChar.doOut s src cap, codecvtCharChar.doIn s src cap]) :
    r = { result := .noconv, consumed := min src.length cap, produced := 0, state := s, dest := none } := by
  simp only [codecvtCharChar, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h <;> exact h

/-- [locale.codecvt.virtuals]/1–4: the degenerate conversion conforms. -/
theorem codecvtCharChar_conforms : Codecvt.Conforms codecvtCharChar (fun _ => False) :=
  { bounds := by
      intro s src cap r hr; rw [codecvtCharChar_mem hr]; simp only; omega
    noconv := by
      intro s src cap r hr _; rw [codecvtCharChar_mem hr]; simp [codecvtCharChar]
    ok_complete := by
      intro s src cap r hr hr'; rw [codecvtCharChar_mem hr] at hr'; simp at hr'
    incomplete_incomplete := by
      intro s src cap r hr hr'; rw [codecvtCharChar_mem hr] at hr'; simp at hr'
    incomplete_at_end := by
      intro s src cap r hr hr' _; rw [codecvtCharChar_mem hr] at hr'; simp at hr'
    error_stops := by
      intro s src cap r hr hr'; rw [codecvtCharChar_mem hr] at hr'; simp at hr'
    filebuf := ⟨by intro s src cap _ h; simp [codecvtCharChar] at h, by intro s src cap _ h; simp [codecvtCharChar] at h⟩ }

/-- [locale.codecvt.virtuals]/6: `do_unshift` of the degenerate conversion
needs no termination. -/
theorem codecvtCharChar_unshift : UnshiftSpec codecvtCharChar :=
  { bound := by
      intro s cap r hr; simp [codecvtCharChar] at hr; subst r; simp
    ok := by intro s cap h; simp [codecvtCharChar] at h
    needsMoreSpace := by intro s cap h; simp [codecvtCharChar] at h
    noconv := by intro s cap h; simp [codecvtCharChar] }

/-- [locale.codecvt.virtuals]/9–10: the length of the degenerate conversion
satisfies the specification: a prefix represents `max` or fewer complete
characters iff it has at most `max` elements (each `char` is one character). -/
theorem codecvtCharChar_lengthSpec : LengthSpec codecvtCharChar (fun p k => p.length ≤ k) :=
  { prefix_valid := by
      intro s src max; simp [codecvtCharChar, Nat.min_comm]; omega
    largest := by
      intro s src max n h hn; simp [codecvtCharChar] at h; simp; omega
    state_effect := by intro s src max; simp only [codecvtCharChar]; rw [Nat.min_comm max src.length] }

/-- [locale.codecvt.virtuals]/11: the maximum length of the degenerate
conversion is 1. -/
theorem codecvtCharChar_maxLengthMeaning : MaxLengthMeaning codecvtCharChar := by
  refine ⟨fun _ _ => by simp [codecvtCharChar]; omega, Or.inr ⟨(), ['a'], by simp [codecvtCharChar]⟩⟩

/-! ### [locale.codecvt.byname] -/

/-- [locale.codecvt.byname], [locale.facet]/5: a `codecvt_byname` facet
constructed with the name `name` implements the virtual function semantics
of the `codecvt` facet of `locale(name)`; `semantics` maps a name to that
facet. -/
def codecvtByName (semantics : String → Codecvt stateT) (name : String) : Codecvt stateT :=
  semantics name

/-- [locale.facet]/5: a `codecvt_byname` facet conforms whenever the named
facet does. -/
theorem codecvtByName_conforms {semantics : String → Codecvt stateT} {name : String}
    {needsMoreSource : stateT → Prop} (h : Codecvt.Conforms (semantics name) needsMoreSource) :
    Codecvt.Conforms (codecvtByName semantics name) needsMoreSource := h

end CppStd.Text.Part01

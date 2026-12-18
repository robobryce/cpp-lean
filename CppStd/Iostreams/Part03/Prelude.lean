import CppStd.Core

/-!
# Parameters owned by other subclauses

The unit [iostreams-03] ([stream.buffers] to [print.syn]) uses several
entities that the draft defines elsewhere. They are collected here as explicit
parameters (structures whose fields carry the draft's constraints) or as
minimal local definitions, each with a docstring naming the owning subclause.
-/

namespace CppStd.Iostreams.Part03

/-! ## Character traits ([char.traits.require]) -/

/-- The part of a `char_traits<charT>` specialization that `basic_streambuf`
relies on ([char.traits.require], Table [char.traits.req]). The draft requires
that no expression in the character traits requirements exits via an
exception, so every member is a total function. -/
structure CharTraits (charT : Type) where
  /-- `X::int_type`. -/
  int_type : Type
  /-- `X::off_type` ([iostreams.limits.pos]). -/
  off_type : Type
  /-- `X::pos_type` ([iostreams.limits.pos]). -/
  pos_type : Type
  /-- `X::eof()`. -/
  eof : int_type
  /-- `X::eq(c, d)`: whether `c` is to be treated as equal to `d`. -/
  eq : charT → charT → Bool
  /-- `X::eq_int_type(e, f)`. -/
  eq_int_type : int_type → int_type → Bool
  /-- `X::to_int_type(c)`. -/
  to_int_type : charT → int_type
  /-- `X::to_char_type(e)`. -/
  to_char_type : int_type → charT
  /-- `X::not_eof(e)`. -/
  not_eof : int_type → int_type
  /-- The conversion `pos_type(off_type)` of [iostreams.limits.pos] used in
  `pos_type(off_type(-1))`. -/
  pos_of_off : off_type → pos_type
  /-- The value `off_type(-1)`. -/
  off_neg_one : off_type
  /-- Table [char.traits.req], `eq_int_type`: `X::eq(c, d)` equals
  `X::eq_int_type(X::to_int_type(c), X::to_int_type(d))`. -/
  eq_int_type_to_int (c d : charT) :
    eq_int_type (to_int_type c) (to_int_type d) = eq c d
  /-- Table [char.traits.req], `to_char_type`: `to_char_type(to_int_type(c))`
  is `c`. -/
  to_char_of_to_int (c : charT) : to_char_type (to_int_type c) = c
  /-- Table [char.traits.req], `eq_int_type`: two copies of `eof()` compare
  equal. -/
  eq_int_type_eof : eq_int_type eof eof = true
  /-- Table [char.traits.req], `eq_int_type`: a copy of `eof()` and a value
  `to_int_type(c)` compare unequal. -/
  eq_int_type_eof_to_int (c : charT) : eq_int_type (to_int_type c) eof = false
  /-- Table [char.traits.req], `not_eof`: the result is never `eof()`. -/
  not_eof_ne_eof (e : int_type) : eq_int_type (not_eof e) eof = false
  /-- Table [char.traits.req], `not_eof`: returns `e` when `e` is not `eof()`. -/
  not_eof_of_ne (e : int_type) (h : eq_int_type e eof = false) : not_eof e = e

namespace CharTraits
variable {charT : Type} (tr : CharTraits charT)

/-- Whether `e` is a copy of `traits::eof()`. -/
def IsEof (e : tr.int_type) : Bool := tr.eq_int_type e tr.eof

/-- `traits::eof()` indicates failure; this is "some value other than
`traits::eof()`". -/
def IsNotEof (e : tr.int_type) : Bool := !tr.IsEof e

/-- `pos_type(off_type(-1))`: the failure position returned by the default
`seekoff` and `seekpos`. -/
def failPos : tr.pos_type := tr.pos_of_off tr.off_neg_one

theorem isEof_to_int_type (c : charT) : tr.IsEof (tr.to_int_type c) = false :=
  tr.eq_int_type_eof_to_int c

theorem isEof_refl : tr.IsEof tr.eof = true := tr.eq_int_type_eof

theorem not_eof_not_eof (e : tr.int_type) : tr.IsEof (tr.not_eof e) = false :=
  tr.not_eof_ne_eof e

/-- `not_eof(e)` is `e` whenever `e` is not `eof()`. -/
theorem not_eof_of_not_eof {e : tr.int_type} (h : tr.IsEof e = false) :
    tr.not_eof e = e := tr.not_eof_of_ne e h

end CharTraits

/-- `char_traits<char>` ([char.traits.specializations.char]) specialized
just far enough to run the draft's member functions on `char`: `int_type` is
the integer type with `EOF == -1`, `to_int_type(c)` is the code of `c`. -/
def charTraits : CharTraits Char where
  int_type := Int
  off_type := Int
  pos_type := Int
  eof := -1
  eq := fun c d => decide (c = d)
  eq_int_type := fun e f => decide (e = f)
  to_int_type := fun c => c.toNat
  to_char_type := fun e => Char.ofNat e.toNat
  not_eof := fun e => if e = -1 then 0 else e
  pos_of_off := id
  off_neg_one := -1
  eq_int_type_to_int := by
    intro c d
    rw [decide_eq_decide]
    constructor
    · intro h; exact Char.toNat_inj.mp (Int.ofNat_inj.mp h)
    · intro h; rw [h]
  to_char_of_to_int := fun c => Char.ofNat_toNat c
  eq_int_type_eof := by decide
  eq_int_type_eof_to_int := by
    intro c
    rw [decide_eq_false_iff_not]
    omega
  not_eof_ne_eof := by
    intro e
    rw [decide_eq_false_iff_not]
    split <;> omega
  not_eof_of_ne := by
    intro e h
    rw [decide_eq_false_iff_not] at h
    split
    · exfalso; omega
    · rfl

/-! ## Library types used in signatures -/

/-- `std::streamsize` ([stream.types]): an implementation-defined signed
integer (type) used for character counts. -/
abbrev Streamsize := Int

/-- `ios_base::seekdir` ([ios.seekdir]): an enumerated type with the three
values `beg`, `cur`, `end`. -/
inductive SeekDir where
  | beg | cur | end
  deriving Repr, DecidableEq, Inhabited

/-- `ios_base::openmode` ([ios.openmode]): a bitmask type with the elements
`app`, `ate`, `binary`, `in`, `noreplace`, `out`, `trunc`. A value of a
bitmask type is a set of elements ([bitmask.types]), modelled as one `Bool`
per element. -/
structure OpenMode where
  hasApp : Bool := false
  hasAte : Bool := false
  hasBinary : Bool := false
  hasIn : Bool := false
  hasNoreplace : Bool := false
  hasOut : Bool := false
  hasTrunc : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace OpenMode
/-- `ios_base::app`. -/
def app : OpenMode := { hasApp := true }
/-- `ios_base::ate`. -/
def ate : OpenMode := { hasAte := true }
/-- `ios_base::binary`. -/
def binary : OpenMode := { hasBinary := true }
/-- `ios_base::in`. -/
def iosIn : OpenMode := { hasIn := true }
/-- `ios_base::noreplace`. -/
def noreplace : OpenMode := { hasNoreplace := true }
/-- `ios_base::out`. -/
def iosOut : OpenMode := { hasOut := true }
/-- `ios_base::trunc`. -/
def trunc : OpenMode := { hasTrunc := true }

/-- `operator|` of a bitmask type: union of the element sets. -/
def union (a b : OpenMode) : OpenMode :=
  ⟨a.hasApp || b.hasApp, a.hasAte || b.hasAte, a.hasBinary || b.hasBinary,
    a.hasIn || b.hasIn, a.hasNoreplace || b.hasNoreplace, a.hasOut || b.hasOut,
    a.hasTrunc || b.hasTrunc⟩

instance : Union OpenMode := ⟨union⟩

/-- The default argument `ios_base::in | ios_base::out` of `pubseekoff`,
`pubseekpos`, `seekoff` and `seekpos`. -/
def inOrOut : OpenMode := OpenMode.union OpenMode.iosIn OpenMode.iosOut

@[simp] theorem inOrOut_eq : inOrOut = { hasIn := true, hasOut := true } := rfl

/-- `which & ios_base::in` ([bitmask.types]): membership of `in`. -/
def hasIn' (a : OpenMode) : Bool := a.hasIn
/-- `which & ios_base::out`: membership of `out`. -/
def hasOut' (a : OpenMode) : Bool := a.hasOut

/-- True if the set is non-empty (`which != 0`). -/
def nonEmpty (a : OpenMode) : Bool :=
  a.hasApp || a.hasAte || a.hasBinary || a.hasIn || a.hasNoreplace || a.hasOut || a.hasTrunc

theorem union_comm (a b : OpenMode) : a ∪ b = b ∪ a := by
  simp [Union.union, union, Bool.or_comm]
theorem union_assoc (a b c : OpenMode) : (a ∪ b) ∪ c = a ∪ (b ∪ c) := by
  simp [Union.union, union, Bool.or_assoc]
/-- [bitmask.types]: `or` with an element tests membership. -/
theorem hasIn_union (a : OpenMode) : (a ∪ OpenMode.iosIn).hasIn = true := by
  simp [Union.union, union, iosIn]
theorem hasOut_union (a : OpenMode) : (a ∪ OpenMode.iosOut).hasOut = true := by
  simp [Union.union, union, iosOut]
/-- `in | out` contains both `in` and `out` and nothing else. -/
theorem inOrOut_members : inOrOut = OpenMode.iosIn ∪ OpenMode.iosOut := rfl
end OpenMode

/-- The outcome of a library function call that may exit via an exception
([res.on.exception.fulfillment]): either it returns a value or an exception
propagates out of it. The exception object itself is not modelled here. -/
inductive Outcome (α : Type) where
  /-- The call returned `a`. -/
  | returns (a : α)
  /-- The call exited via an exception. -/
  | throws
  deriving DecidableEq

namespace Outcome
/-- Map a function over a returned value. -/
def map (f : α → β) : Outcome α → Outcome β
  | returns a => returns (f a)
  | throws => throws

@[simp] theorem map_map (f : α → β) (g : β → γ) (o : Outcome α) :
    map g (map f o) = map (g ∘ f) o := by cases o <;> rfl

/-- Value returned, if any. -/
def get? : Outcome α → Option α
  | returns a => some a
  | throws => none

/-- A call that "returns `v` to indicate failure" may also throw. -/
def failed (eqv : α → α → Bool) (v : α) : Outcome α → Bool
  | returns a => eqv a v
  | throws => true
end Outcome

/-! ## The locale parameter -/

/-- The type `std::locale` of [locale], left abstract: the unit only needs
that `getloc()` stores a copy of it and that two copies compare equal with
`locale::operator==` ([locale.ops]). `Locale` is a type parameter of the
model and `Locale.eq` below stands for `operator==`. -/
structure LocaleOps (Locale : Type) where
  /-- `operator==` of [locale.ops]. -/
  leq : Locale → Locale → Bool
  /-- Equality is reflexive ([locale.ops]: `x == x`). -/
  leq_refl (l : Locale) : leq l l = true

end CppStd.Iostreams.Part03

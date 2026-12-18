import CppStd.Core

/-!
# [stream.types] Types and [iostreams.limits.pos] Positioning type limitations

Draft: `source/iostreams.tex`, lines 83–158.
-/

namespace CppStd.Iostreams.Part01

/-! ## [stream.types] -/

/-- The implementation-defined types and sizes of [stream.types] and
[iostreams.limits.pos]. -/
structure IostreamsImpl (I : Implementation) where
  /-- [stream.types]/1: `streamoff` is a synonym for one of the signed basic
  integral types. -/
  streamoff : Fundamental
  streamoff_signed : streamoff.isSignedInteger = true
  /-- The maximum possible file size for the operating system (the quantity
  `streamoff` must be able to represent). -/
  maxFileSize : Nat
  /-- [stream.types]/1: of sufficient size to represent the maximum possible
  file size: `maxFileSize` is in the range of `streamoff`. -/
  streamoff_sufficient : maxFileSize < 2 ^ (I.width streamoff - 1)
  /-- [stream.types]/2: `streamsize` is a synonym for one of the signed basic
  integral types. -/
  streamsize : Fundamental
  streamsize_signed : streamsize.isSignedInteger = true

variable {I : Implementation} {X : IostreamsImpl I}

/-- A signed basic integral type is handled as signed by `Implementation`. -/
theorem Implementation.isSigned_of_isSignedInteger {t : Fundamental} (h : t.isSignedInteger = true) :
    I.isSigned t = true := by
  cases t with
  | signedChar | short | int | long | longLong | extSigned _ => rfl
  | _ => simp only [Fundamental.isSignedInteger.eq_def, Fundamental.isStandardSigned.eq_def] at h; exact absurd h (by simp)

/-- A non-negative value below `2^k` lies in the signed range of width
`k + 1` ([basic.fundamental]/1). -/
theorem Int.signed_range (k : Nat) {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ k) :
    -(2 ^ k) ≤ v ∧ v < 2 ^ k := by
  have h := Int.natCast_pow 2 k
  have h2 := Int.natCast_nonneg (2 ^ k)
  omega

/-- A non-negative value below `2^(N-1)`, where `N` is the width of a signed
integral type `t`, is a value of `t` ([basic.fundamental]/1). -/
theorem Implementation.representable_of_signed {t : Fundamental} (h : t.isSignedInteger = true)
    {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ (I.width t - 1)) : I.representable t v := by
  unfold Implementation.representable
  cases t with
  | signedChar | short | int | long | longLong | extSigned _ =>
    simp only [reduceCtorEq, ite_false]
    split
    · exact ⟨(Int.signed_range _ h0 h1).1, h1⟩
    · next hn => exact absurd rfl hn
  | _ => simp only [Fundamental.isSignedInteger.eq_def, Fundamental.isStandardSigned.eq_def] at h
         exact absurd h (by simp)

/-- [stream.types]/1: the maximum possible file size is a `streamoff` value. -/
theorem IostreamsImpl.maxFileSize_streamoff : I.representable X.streamoff (X.maxFileSize : Int) :=
  Implementation.representable_of_signed X.streamoff_signed (Int.natCast_nonneg _) (by
    have h1 : (X.maxFileSize : Int) < ((2 ^ (I.width X.streamoff - 1) : Nat) : Int) := by
      have := X.streamoff_sufficient
      omega
    rw [Int.natCast_pow] at h1
    exact h1)

/-- `streamoff` is a (possibly extended) standard signed integer type, hence
a synonym for a signed basic integral type ([basic.fundamental]/1–2). -/
theorem IostreamsImpl.streamoff_integral : (X.streamoff : CppType).isIntegral = true := by
  simp only [CppType.isIntegral, Fundamental.isIntegral, Bool.or_eq_true, X.streamoff_signed,
    or_true, true_or]

/-- `streamsize` is a signed basic integral type. -/
theorem IostreamsImpl.streamsize_integral : (X.streamsize : CppType).isIntegral = true := by
  simp only [CppType.isIntegral, Fundamental.isIntegral, Bool.or_eq_true, X.streamsize_signed,
    or_true, true_or]

/-- The values of `streamsize` ([stream.types]/2: used to represent the number
of characters transferred in an I/O operation, or the size of I/O buffers). -/
def StreamSize (I : Implementation) (X : IostreamsImpl I) : Type :=
  { n : Int // I.representable X.streamsize n }

/-- Any count in `[0, 2^(N-1))` is a `streamsize` value, where `N` is the
width of `streamsize`; so buffer sizes and character counts up to that bound
are representable. -/
theorem IostreamsImpl.streamsize_nonneg_representable {n : Nat}
    (h : n < 2 ^ (I.width X.streamsize - 1)) : I.representable X.streamsize (n : Int) :=
  Implementation.representable_of_signed X.streamsize_signed (Int.natCast_nonneg _) (by
    have h1 : (n : Int) < ((2 ^ (I.width X.streamsize - 1) : Nat) : Int) := by omega
    rw [Int.natCast_pow] at h1
    exact h1)

/-- [stream.types]/2: a character count `n` below the bound gives a
`streamsize` value. -/
def IostreamsImpl.toStreamSize {n : Nat} (h : n < 2 ^ (I.width X.streamsize - 1)) : StreamSize I X :=
  ⟨n, X.streamsize_nonneg_representable h⟩

/-! ## [iostreams.limits.pos] -/

/-- The members of a `char_traits` specialization that [input.output] relies
on ([char.traits], [char.traits.specializations]); the owning subclause is
[char.traits]. -/
structure Traits where
  /-- `traits::char_type` -/
  char_type : QualType
  /-- `traits::state_type` -/
  state_type : QualType
  /-- `traits::pos_type` -/
  pos_type : QualType
  /-- `traits::off_type` -/
  off_type : QualType

/-- Types owned by other subclauses that [iostreams.limits.pos] refers to. -/
structure TraitsEnv (I : Implementation) (X : IostreamsImpl I) where
  /-- `mbstate_t` ([support.runtime] and [char.traits.specializations]). -/
  mbstate_t : QualType
  /-- The class template `fpos<State>`, specialized on a state type. -/
  fpos : QualType → CppType
  /-- Distinct states give distinct `fpos` specializations. -/
  fpos_injective : ∀ a b, fpos a = fpos b → a = b

variable {I : Implementation} {X : IostreamsImpl I} (E : TraitsEnv I X)

/-- `streamoff` as a type. -/
def IostreamsImpl.streamoffTy : QualType := (X.streamoff : CppType)

/-- `streampos` ([iosfwd.syn]): `fpos<char_traits<char>::state_type>`, which
for `char` is `mbstate_t`. -/
def TraitsEnv.streampos : QualType := E.fpos E.mbstate_t

/-- [iostreams.limits.pos]/1: the positioning types are `streampos` and
`streamoff`. -/
def TraitsEnv.IsStandardPositioning (tr : Traits) : Prop :=
  tr.pos_type = E.streampos ∧ tr.off_type = X.streamoffTy

/-- [iostreams.limits.pos]/1: the classes of [input.output] behave as
described if `traits::pos_type` and `traits::off_type` are `streampos` and
`streamoff`; otherwise the behavior is implementation-defined (except as
noted). -/
def PositioningRule (standard : Bool) : BehaviorClass :=
  if standard then BehaviorClass.defined else BehaviorClass.implementationDefined

/-- With the standard positioning types the behavior is as described. -/
theorem PositioningRule_standard : PositioningRule true = BehaviorClass.defined := by
  simp [PositioningRule]

/-- With other positioning types the behavior is implementation-defined. -/
theorem PositioningRule_other : PositioningRule false = BehaviorClass.implementationDefined := by
  simp [PositioningRule]

/-- [iostreams.limits.pos]/1: the behavior class for a class of [input.output]
instantiated with traits `tr` is `PositioningRule true` if the positioning
types are the standard ones and `PositioningRule false` otherwise. -/
def positioningBehavior (_tr : Traits) (standard : Bool) : BehaviorClass := PositioningRule standard

/-- The class of [input.output] instantiated with standard positioning types
behaves as described. -/
theorem positioningBehavior_of_standard (tr : Traits) ( _h : E.IsStandardPositioning tr) :
    positioningBehavior tr true = BehaviorClass.defined := PositioningRule_standard

/-- The class of [input.output] with non-standard positioning types has
implementation-defined behavior. -/
theorem positioningBehavior_of_not_standard (tr : Traits) ( _h : ¬ E.IsStandardPositioning tr) :
    positioningBehavior tr false = BehaviorClass.implementationDefined := PositioningRule_other

/-- The character types with a `char_traits` specialization defined in
[char.traits.specializations]. -/
def charTraitsSpecializations : List Fundamental :=
  [Fundamental.char, .char8T, .char16T, .char32T, .wcharT]

#guard charTraitsSpecializations.length = 5
#guard charTraitsSpecializations.Nodup

/-- The `traits` of a `char_traits` specialization ([iostreams.limits.pos]/2):
`state_type` is `mbstate_t`, `pos_type` is `fpos<mbstate_t>`, `off_type` is
`streamoff`. -/
def TraitsEnv.charTraits (ch : Fundamental) : Traits where
  char_type := (ch : CppType)
  state_type := E.mbstate_t
  pos_type := E.fpos E.mbstate_t
  off_type := X.streamoffTy

/-- For each `char_traits` specialization, the positioning types are the
standard ones, so the classes of [input.output] behave as described when
instantiated with them ([iostreams.limits.pos]/2 and /1). -/
theorem TraitsEnv.charTraits_standard {ch : Fundamental} :
    E.IsStandardPositioning (E.charTraits ch) := ⟨rfl, rfl⟩

/-- [iostreams.limits.pos]/2, restated for the five specializations: with
their traits the behavior is as described. -/
theorem charTraitsSpecializations_standard (E : TraitsEnv I X) :
    ∀ ch ∈ charTraitsSpecializations,
      positioningBehavior (E.charTraits ch) true = BehaviorClass.defined := by
  intro ch _
  exact positioningBehavior_of_standard E _ (E.charTraits_standard (ch := ch))

/-- [iostreams.limits.pos]/2: `char_traits<charT>::char_type` is `charT`. -/
theorem TraitsEnv.charTraits_char_type (ch : Fundamental) :
    (E.charTraits ch).char_type = (ch : CppType) := rfl

/-! ## [iostreams.limits.pos]/3: `charT` -/

/-- The set of types a template parameter named `charT` represents
([iostreams.limits.pos]/3): `char`, `wchar_t`, and the other
implementation-defined character container types ([defns.character.container])
that meet the requirements for a character on which any of the iostream
components can be instantiated. -/
structure CharacterContainerTypes where
  /-- Membership in the set. -/
  isContainer : Fundamental → Bool
  /-- `char` is in the set. -/
  char_mem : isContainer Fundamental.char = true
  /-- `wchar_t` is in the set. -/
  wchar_mem : isContainer Fundamental.wcharT = true
  /-- The property of meeting the requirements for a character on which any
  of the iostream components can be instantiated ([char.traits],
  [ios.base] requirements on character containers). -/
  meetsRequirements : Fundamental → Prop
  /-- Every member other than `char` and `wchar_t` is an implementation-defined
  character container type meeting the requirements. -/
  other_member : ∀ t, isContainer t = true → t ≠ Fundamental.char →
    t ≠ Fundamental.wcharT → meetsRequirements t

/-- A type is a valid `charT` iff it is in the set of [iostreams.limits.pos]/3. -/
def CharacterContainerTypes.ValidCharT (C : CharacterContainerTypes) (t : Fundamental) : Prop :=
  C.isContainer t = true

theorem CharacterContainerTypes.char_valid (C : CharacterContainerTypes) :
    C.ValidCharT Fundamental.char := C.char_mem

theorem CharacterContainerTypes.wchar_valid (C : CharacterContainerTypes) :
    C.ValidCharT Fundamental.wcharT := C.wchar_mem

/-- Every valid `charT` is `char`, `wchar_t`, or an implementation-defined
character container type meeting the requirements. -/
theorem CharacterContainerTypes.valid_cases (C : CharacterContainerTypes) (t : Fundamental)
    (h : C.ValidCharT t) : t = Fundamental.char ∨ t = Fundamental.wcharT ∨
      C.meetsRequirements t := by
  by_cases h₁ : t = Fundamental.char
  · exact Or.inl h₁
  by_cases h₂ : t = Fundamental.wcharT
  · exact Or.inr (Or.inl h₂)
  · exact Or.inr (Or.inr (C.other_member t h h₁ h₂))

/-- A template parameter named `charT` of a class of [input.output] is a
member of the set. -/
def CharTConstraint (C : CharacterContainerTypes) (ch : Fundamental) : Prop := C.ValidCharT ch

/-- [iostream.forward.overview]/6 (note): the program is ill-formed if
`traits::char_type` is not the same type as `charT`. -/
def CharTypeMatchesCharT (tr : Traits) (ch : Fundamental) : Prop :=
  tr.char_type = (ch : CppType)

/-- Translation-time status of a program that instantiates a class of
[input.output] with `charT` and `traits` ([iostream.forward.overview]/6):
well-formed if `traits::char_type` is `charT`, ill-formed otherwise. -/
def CharTypeRule (isMatch : Bool) : Conformance :=
  if isMatch then Conformance.wellFormed else Conformance.illFormed

theorem CharTypeRule_matching : CharTypeRule true = Conformance.wellFormed := by
  simp [CharTypeRule]

theorem CharTypeRule_mismatch : CharTypeRule false = Conformance.illFormed := by
  simp [CharTypeRule]

/-- With the `char_traits` specializations, `char_type` is `charT`, so such
instantiations are well-formed. -/
theorem TraitsEnv.charTraits_charTypeMatches (E : TraitsEnv I X) (ch : Fundamental) :
    CharTypeMatchesCharT (E.charTraits ch) ch := E.charTraits_char_type ch

theorem CharTypeRule_wellFormed :
    CharTypeRule true = Conformance.wellFormed := CharTypeRule_matching

end CppStd.Iostreams.Part01

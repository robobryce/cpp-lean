import CppStd.Iostreams.Part09.Cvt

/-!
# Overload resolution of `Source`, object identity, allocation and complexity

This module adds what the member definitions of `Path.lean` and
`PathMore.lean` leave implicit: the type-level condition under which a
`Source` overload participates in overload resolution ([fs.path.req]/2) and
the conversion its value type undergoes (/3); a model of path *objects* with
identity, so that "the same object", "left in a valid but unspecified state"
and "a valid implementation is `swap(p)`" can be stated for the constructors
([fs.path.construct]/2-3), the locale constructor (/6) and the assignments
([fs.path.assign]/3, /5); and a cost model for the constant-time `swap`
([fs.path.modifiers]/6).
-/

namespace CppStd.Iostreams.Part09

open GenPath

/-! ## Which `Source` types participate, [fs.path.req]/2 -/

/-- The candidate types for a template parameter named `Source`, at the type
level ([fs.path.req]/1-2). -/
inductive SourceType where
  /-- `path` itself. -/
  | path
  /-- A specialization of `basic_string<EcharT, traits, Allocator>`. -/
  | basicString (ech : CppStd.Fundamental)
  /-- A specialization of `basic_string_view<EcharT, traits>`. -/
  | basicStringView (ech : CppStd.Fundamental)
  /-- A type meeting the InputIterator requirements, with the possibly const
  value type `iterator_traits<Source>::value_type`. -/
  | inputIterator (valueType : CppStd.QualType)
  /-- A character array that after array-to-pointer decay results in a
  pointer to the start of an NTCTS. -/
  | charArray (ech : CppStd.Fundamental)
  /-- Any other type. -/
  | other (t : CppStd.QualType)

/-- An encoded character type ([fs.req]): `char`, `wchar_t`, `char8_t`,
`char16_t` or `char32_t`, possibly const. -/
def isEncodedCharType (t : CppStd.QualType) : Bool :=
  match t.ty with
  | .fundamental .char => true
  | .fundamental .wcharT => true
  | .fundamental .char8T => true
  | .fundamental .char16T => true
  | .fundamental .char32T => true
  | _ => false

/-- Whether a `SourceType` is a specialization of `basic_string` or of
`basic_string_view`. -/
def isStringSpecialization : SourceType → Bool
  | .basicString _ => true
  | .basicStringView _ => true
  | _ => false

/-- Whether `iterator_traits<decay_t<Source>>::value_type` is valid and denotes
a possibly const encoded character type: so for an iterator whose value type
is an encoded character type, and for a character array (whose decay gives a
pointer to an encoded character type). -/
def hasEncodedValueType : SourceType → Bool
  | .inputIterator vt => isEncodedCharType vt
  | .charArray ech => isEncodedCharType (.unqual (.fundamental ech))
  | _ => false

/-- [fs.path.req]/2: a function taking a template parameter named `Source`
participates in overload resolution only if `Source` denotes a type other than
`path` and either is a specialization of `basic_string` or `basic_string_view`,
or has an encoded character value type. -/
def participatesInOverloadResolution : SourceType → Bool
  | .path => false
  | .basicString _ => true
  | .basicStringView _ => true
  | .inputIterator vt => isEncodedCharType vt
  | .charArray ech => isEncodedCharType (.unqual (.fundamental ech))
  | .other _ => false

/-- `Source = path` never participates ([fs.path.req]/2). -/
theorem participates_path : participatesInOverloadResolution .path = false := rfl

/-- Every specialization of `basic_string` and `basic_string_view`
participates. -/
theorem participates_string (ech : CppStd.Fundamental) :
    participatesInOverloadResolution (.basicString ech) = true ∧
      participatesInOverloadResolution (.basicStringView ech) = true := ⟨rfl, rfl⟩

/-- An iterator over `const char` participates. -/
theorem participates_const_char_iterator :
    participatesInOverloadResolution (.inputIterator (.mk { const := true } (.fundamental .char))) = true := rfl

/-- An iterator over an encoded character type participates. -/
theorem participates_iterator_iff (vt : CppStd.QualType) :
    participatesInOverloadResolution (.inputIterator vt) = true ↔ isEncodedCharType vt = true := Iff.rfl

/-- An iterator whose value type is not an encoded character type (here
`int`) does not participate. -/
theorem not_participates_int_iterator :
    participatesInOverloadResolution (.inputIterator (.unqual (.fundamental .int))) = false := rfl

/-- An iterator over a class type does not participate. -/
theorem not_participates_class_iterator (id : CppStd.EntityId) :
    participatesInOverloadResolution (.inputIterator (.unqual (.class_ id))) = false := rfl

/-- A character array participates; an array of `int` does not. -/
theorem participates_charArray :
    participatesInOverloadResolution (.charArray .char) = true ∧
      participatesInOverloadResolution (.charArray .int) = false := ⟨rfl, rfl⟩

/-- Participation is equivalent to the disjunction of the two clauses of
[fs.path.req]/2, for types other than `path`. -/
theorem participates_iff (t : SourceType) (h : t ≠ .path) :
    participatesInOverloadResolution t = true ↔ isStringSpecialization t = true ∨ hasEncodedValueType t = true := by
  cases t with
  | path => exact absurd rfl h
  | basicString _ => simp [participatesInOverloadResolution, isStringSpecialization]
  | basicStringView _ => simp [participatesInOverloadResolution, isStringSpecialization]
  | inputIterator vt => simp [participatesInOverloadResolution, hasEncodedValueType, isStringSpecialization]
  | charArray ech => simp [participatesInOverloadResolution, hasEncodedValueType, isStringSpecialization]
  | other _ => simp [participatesInOverloadResolution, isStringSpecialization, hasEncodedValueType]

/-- The value type of a `Source` of the character-sequence model
(`PathMore.lean`) at the type level. -/
def Source.typeOf (ech : CppStd.Fundamental) : Source → SourceType
  | ⟨.string, _⟩ => .basicString ech
  | ⟨.stringView, _⟩ => .basicStringView ech
  | ⟨.inputIterator, _⟩ => .inputIterator (.unqual (.fundamental ech))
  | ⟨.charArray, _⟩ => .charArray ech

/-- [fs.path.req]/2: the character-sequence model's `participates` predicate
agrees with the type-level condition for every encoded character type, for a
valid (non-null) `Source`. -/
theorem Source.participates_iff_type (ech : CppStd.Fundamental) (s : Source) (h : s.isValid = true)
    (he : isEncodedCharType (.unqual (.fundamental ech)) = true) :
    s.participates = true ↔ participatesInOverloadResolution (s.typeOf ech) = true := by
  have hs : s.chars.isSome = true := by simpa [Source.isValid] using h
  cases s with
  | mk kind chars =>
  cases kind with
  | string => simp [Source.participates, Source.typeOf, participatesInOverloadResolution, hs]
  | stringView => simp [Source.participates, Source.typeOf, participatesInOverloadResolution]
  | inputIterator =>
    simp [Source.participates, Source.typeOf, participatesInOverloadResolution, he, Source.encodesChar]
  | charArray =>
    simp [Source.participates, Source.typeOf, participatesInOverloadResolution, he, Source.encodesChar]

/-! ## Conversion of a `Source` argument, [fs.path.req]/3 -/

/-- [fs.path.req]/3: the value type of the `Source` determines, by the table of
[fs.path.type.cvt]/2, whether its effective range is converted to
`path::value_type` and its encoding. -/
def Source.needsConversion (os : PathOS) (ech : CppStd.Fundamental) (s : Source) : Bool :=
  GenPath.needsConversion os (valueTypeOf ech)

/-- [fs.path.req]/3: the effective range of a `Source` after the conversion of
its value type and encoding, when the target encoding has a representation
for every character of the range ([fs.path.type.cvt]/3). -/
def Source.convertedRange (os : PathOS) (e : Encoder) (ech : CppStd.Fundamental) (s : Source) :
    Option (List Char) :=
  os.encodedAs e (valueTypeOf ech) s.effectiveRange

/-- On POSIX (`value_type` is `char`) a `char` `Source` is not converted
([fs.path.type.cvt]/2 note). -/
theorem posix_char_source_not_converted (s : Source) : Source.needsConversion posix .char s = false := by
  simp only [Source.needsConversion, GenPath.needsConversion]
  rw [posix_valueType]
  rfl

/-- On Windows (`value_type` is `wchar_t`) a `wchar_t` `Source` is not
converted. -/
theorem windows_wchar_source_not_converted (s : Source) : Source.needsConversion windows .wcharT s = false := by
  simp only [Source.needsConversion, GenPath.needsConversion]
  rw [windows_valueType]
  rfl

/-- On Windows a `char` `Source` is converted to the native wide encoding. -/
theorem windows_char_source_converted (s : Source) : Source.needsConversion windows .char s = true := by
  simp only [Source.needsConversion, GenPath.needsConversion]
  rw [windows_valueType]
  rfl

/-- An unconverted `Source` yields its effective range unchanged. -/
theorem Source.convertedRange_self (os : PathOS) (e : Encoder) (ech : CppStd.Fundamental) (s : Source)
    (h : valueTypeOf ech = valueTypeOf os.valueType) : Source.convertedRange os e ech s = some s.effectiveRange := by
  simp [Source.convertedRange, PathOS.encodedAs, GenPath.needsConversion, h]

/-- A `Source` of the path's own value type is constructed without conversion
([fs.path.construct]/4, [fs.path.req]/3). -/
theorem PathOS.ofSource_unconverted (os : PathOS) (e : Encoder) (ech : CppStd.Fundamental) (s : Source)
    (h : valueTypeOf ech = valueTypeOf os.valueType) :
    (Source.convertedRange os e ech s).map (fun r => os.ofFormat r .auto_format) = some (os.ofSource s .auto_format) := by
  rw [Source.convertedRange_self os e ech s h, Option.map_some]
  rfl

/-! ## Path objects with identity, [fs.path.construct]/2-3 -/

/-- The path objects of a program state: object `i` holds `objects i`; `count`
is the identity of the next object to be constructed, so the objects of the
state are the indices below `count`. -/
structure PathState (os : PathOS) where
  /-- The value held by each object. -/
  objects : Nat → GenPath
  /-- The number of objects constructed so far. -/
  count : Nat
  deriving Inhabited

/-- The value held by object `i` ([fs.class.path]: a path contains a
pathname). -/
def PathState.get (st : PathState os) (i : Nat) : GenPath := st.objects i

/-- A state in which `i` denotes an object. -/
def PathState.hasObject (st : PathState os) (i : Nat) : Prop := i < st.count

/-- Two states agreeing on every object and on the number of objects are the
same state. -/
theorem PathState.ext (st st' : PathState os) (h : ∀ i, st.get i = st'.get i)
    (hc : st.count = st'.count) : st = st' := by
  cases st; cases st'
  simp only [PathState.mk.injEq]
  exact ⟨funext h, hc⟩

/-- Store a value in object `i`. -/
def PathState.set (st : PathState os) (i : Nat) (g : GenPath) : PathState os :=
  { st with objects := fun j => if j = i then g else st.objects j }

/-- Reading after storing yields the stored value. -/
theorem PathState.get_set (st : PathState os) (i : Nat) (g : GenPath) : (st.set i g).get i = g := by
  simp [PathState.set, PathState.get]

/-- Storing in object `i` leaves the other objects unchanged. -/
theorem PathState.get_set_ne (st : PathState os) {i j : Nat} (g : GenPath) (h : i ≠ j) :
    (st.set i g).get j = st.get j := by
  rw [PathState.set, PathState.get]
  simp only
  rw [if_neg (fun hj => h hj.symm)]
  rfl

/-- Storing does not change the number of objects. -/
theorem PathState.count_set (st : PathState os) (i : Nat) (g : GenPath) :
    (st.set i g).count = st.count := rfl

/-- Constructing a path with value `g`: the new object's identity, and the
new state. -/
def PathState.construct (st : PathState os) (g : GenPath) : Nat × PathState os :=
  (st.count, { st with objects := fun j => if j = st.count then g else st.objects j, count := st.count + 1 })

/-- A constructed object denotes its value. -/
theorem PathState.construct_get (st : PathState os) (g : GenPath) :
    (st.construct g).2.get (st.construct g).1 = g := by
  simp [PathState.construct, PathState.get]

/-- Construction leaves the existing objects unchanged. -/
theorem PathState.construct_get_old (st : PathState os) (g : GenPath) {i : Nat} (h : i < st.count) :
    (st.construct g).2.get i = st.get i := by
  simp [PathState.construct, PathState.get]
  omega

/-- The new object's identity is not that of an existing object. -/
theorem PathState.construct_ne (st : PathState os) (g : GenPath) {i : Nat} (h : i < st.count) :
    (st.construct g).1 ≠ i := by
  simp only [PathState.construct]
  omega

/-- The number of objects grows by one per construction. -/
theorem PathState.count_construct (st : PathState os) (g : GenPath) :
    (st.construct g).2.count = st.count + 1 := rfl

/-- A path object is valid when its pathname is well-formed: its filenames
are non-empty, free of separators and permitted, and its root-name is one
of the operating system's ([fs.path.generic]); a moved-from path is left in
a valid but unspecified state ([fs.path.construct]/3). -/
def PathObjectValid (os : PathOS) (g : GenPath) : Prop := g.Wf os

/-- The empty path is valid on every operating system. -/
theorem default_valid (os : PathOS) : PathObjectValid os PathOS.default := default_Wf os

/-- `path(const path& p)` ([fs.path.construct]/2, first form): constructs an
object with the same pathname in the native and generic formats as `p`. -/
def PathState.constructCopy (st : PathState os) (src : Nat) : Nat × PathState os :=
  st.construct (st.get src)

/-- The copy has the same native pathname as the original. -/
theorem PathState.constructCopy_native (st : PathState os) (src : Nat) :
    os.N ((st.constructCopy src).2.get (st.constructCopy src).1) = os.N (st.get src) := by
  rw [PathState.constructCopy, PathState.construct_get]

/-- The copy has the same generic pathname as the original. -/
theorem PathState.constructCopy_generic (st : PathState os) (src : Nat) :
    ((st.constructCopy src).2.get (st.constructCopy src).1).text = (st.get src).text := by
  rw [PathState.constructCopy, PathState.construct_get]

/-- The original is unchanged by the copy constructor. -/
theorem PathState.constructCopy_src (st : PathState os) (src : Nat) (h : st.hasObject src) :
    (st.constructCopy src).2.get src = st.get src := PathState.construct_get_old st _ (by simpa [PathState.hasObject] using h)

/-- `path(path&& p) noexcept` ([fs.path.construct]/2, second form): the new
object gets the original value of `p`, and `p` is left in a valid but
unspecified state `u`. -/
def PathState.constructMove (st : PathState os) (src : Nat) (u : GenPath) : Nat × PathState os :=
  let r := st.construct (st.get src)
  (r.1, r.2.set src u)

/-- The new object has the original value of `p` ([fs.path.construct]/2). -/
theorem PathState.constructMove_dst (st : PathState os) (src : Nat) (u : GenPath)
    (h : st.hasObject src) :
    (st.constructMove src u).2.get (st.constructMove src u).1 = st.get src := by
  have hne := PathState.construct_ne st (st.get src) (by simpa [PathState.hasObject] using h)
  simp only [PathState.constructMove]
  rw [PathState.get_set_ne _ _ hne.symm, PathState.construct_get]

/-- The new object has the original native pathname of `p`. -/
theorem PathState.constructMove_dst_native (st : PathState os) (src : Nat) (u : GenPath)
    (h : st.hasObject src) :
    os.N ((st.constructMove src u).2.get (st.constructMove src u).1) = os.N (st.get src) := by
  rw [PathState.constructMove_dst st src u h]

/-- `p` is left in the state `u`: when `u` is valid this is a valid but
unspecified state ([fs.path.construct]/3). -/
theorem PathState.constructMove_src (st : PathState os) (src : Nat) (u : GenPath) :
    (st.constructMove src u).2.get src = u := PathState.get_set _ _ _

/-- The moved-from state is unspecified: any valid value may be the result. -/
theorem PathState.constructMove_src_unspecified (st : PathState os) (src : Nat) :
    ∀ u, PathObjectValid os u → (st.constructMove src u).2.get src = u ∧ PathObjectValid os u :=
  fun u hu => ⟨PathState.get_set _ _ _, hu⟩

/-- `path(string_type&& source, format fmt)` ([fs.path.construct]/3): the path
is constructed from the original value of `source`, which is left in a valid
but unspecified state; for a `string_type` every character sequence is a
valid value, so the state is simply some sequence. -/
def PathState.constructMoveSource (st : PathState os) (s s' : List Char) (fmt : PathFormat) :
    Nat × PathState os × List Char :=
  let r := st.construct (os.ofFormat s fmt)
  (r.1, r.2, s')

/-- The constructed path is that of the original value of `source`. -/
theorem PathState.constructMoveSource_dst (st : PathState os) (s s' : List Char) (fmt : PathFormat) :
    (PathState.constructMoveSource st s s' fmt).2.1.get (PathState.constructMoveSource st s' s fmt).1 =
      os.ofFormat s fmt := PathState.construct_get _ _

/-- The constructed path depends only on the original value of `source`, not
on the state `source` is left in. -/
theorem PathState.constructMoveSource_indep (st : PathState os) (s s' s'' : List Char) (fmt : PathFormat) :
    (PathState.constructMoveSource st s s' fmt).2.1 = (PathState.constructMoveSource st s s'' fmt).2.1 ∧
      (PathState.constructMoveSource st s s' fmt).1 = (PathState.constructMoveSource st s s'' fmt).1 :=
  ⟨rfl, rfl⟩

/-- The moved-from `source` holds the unspecified value `s'`. -/
theorem PathState.constructMoveSource_src (st : PathState os) (s s' : List Char) (fmt : PathFormat) :
    (PathState.constructMoveSource st s s' fmt).2.2 = s' := rfl

/-! ## Move assignment and the moved-from source, [fs.path.assign]/3, /5 -/

/-- `operator=(path&& p)` ([fs.path.assign]/3): if `*this` and `p` are the same
object, has no effect; otherwise the pathnames of `*this` become those of
`p` and `p` is left in the valid but unspecified state `u`. -/
def PathState.assignMove (st : PathState os) (dst src : Nat) (u : GenPath) : PathState os :=
  if dst = src then st else (st.set dst (st.get src)).set src u

/-- Self-assignment has no effect ([fs.path.assign]/3). -/
theorem PathState.assignMove_self (st : PathState os) (i : Nat) (u : GenPath) :
    st.assignMove i i u = st := by
  simp [PathState.assignMove]

/-- Otherwise the pathnames of `*this` are those of `p`. -/
theorem PathState.assignMove_dst (st : PathState os) {dst src : Nat} (h : dst ≠ src) (u : GenPath) :
    (st.assignMove dst src u).get dst = st.get src := by
  simp only [PathState.assignMove, if_neg h]
  rw [PathState.get_set_ne _ _ h.symm, PathState.get_set]

/-- `p` is left in the state `u`: when `u` is valid, a valid but unspecified
state. -/
theorem PathState.assignMove_src (st : PathState os) {dst src : Nat} (h : dst ≠ src) (u : GenPath) :
    (st.assignMove dst src u).get src = u := by
  simp only [PathState.assignMove, if_neg h, PathState.get_set]

/-- Other objects are unchanged. -/
theorem PathState.assignMove_other (st : PathState os) {dst src k : Nat} (h : dst ≠ src) (hk1 : k ≠ dst)
    (hk2 : k ≠ src) (u : GenPath) : (st.assignMove dst src u).get k = st.get k := by
  simp only [PathState.assignMove, if_neg h]
  rw [PathState.get_set_ne _ _ (fun h' => hk2 h'.symm), PathState.get_set_ne _ _ (fun h' => hk1 h'.symm)]

/-- "A valid implementation is `swap(p)`" (note of [fs.path.assign]/3): swapping
the two objects is the move assignment in which `p` is left in the previous
value of `*this`; it is a valid implementation when that value is valid. -/
def PathState.assignMoveViaSwap (st : PathState os) (dst src : Nat) : PathState os :=
  (st.set dst (st.get src)).set src (st.get dst)

/-- Swapping is the move assignment with `u` the old value of `*this`. -/
theorem PathState.assignMoveViaSwap_eq (st : PathState os) (dst src : Nat) (h : dst ≠ src) :
    st.assignMoveViaSwap dst src = st.assignMove dst src (st.get dst) := by
  simp only [assignMoveViaSwap, assignMove, if_neg h]

/-- Under the side condition that the old value of `*this` is valid, the
swap implementation leaves `p` in a valid but unspecified state. -/
theorem PathState.assignMoveViaSwap_valid (st : PathState os) (dst src : Nat) (h : dst ≠ src)
    (hv : PathObjectValid os (st.get dst)) :
    st.assignMoveViaSwap dst src = st.assignMove dst src (st.get dst) ∧ PathObjectValid os (st.get dst) :=
  ⟨assignMoveViaSwap_eq st dst src h, hv⟩

/-! ## `operator=(string_type&& source)`, [fs.path.assign]/5 -/

/-- [fs.path.assign]/5: sets the pathname in the detected format of `source`
to the original value of `source`; `source` is left in a valid but
unspecified state. The result depends on `s` only. -/
def PathState.assignMoveSource (st : PathState os) (dst : Nat) (s s' : List Char) : PathState os × List Char :=
  (st.set dst (os.ofFormat s .auto_format), s')

/-- The assigned pathname is that of the original value of `source`
([fs.path.assign]/5). -/
theorem PathState.assignMoveSource_dst (st : PathState os) (dst : Nat) (s s' : List Char) :
    (st.assignMoveSource dst s s').1.get dst = os.ofFormat s .auto_format := PathState.get_set _ _ _

/-- The assignment does not depend on the state `source` is left in. -/
theorem PathState.assignMoveSource_indep (st : PathState os) (dst : Nat) (s s' s'' : List Char) :
    (st.assignMoveSource dst s s').1 = (st.assignMoveSource dst s s'').1 := rfl

/-- The moved-from `source` holds the unspecified value `s'`. -/
theorem PathState.assignMoveSource_src (st : PathState os) (dst : Nat) (s s' : List Char) :
    (st.assignMoveSource dst s s').2 = s' := rfl

/-- The native pathname after the assignment is `N` of the detected-format
value. -/
theorem PathState.assignMoveSource_native (st : PathState os) (dst : Nat) (s s' : List Char) :
    os.N ((st.assignMoveSource dst s s').1.get dst) = os.N (os.ofFormat s .auto_format) := by
  rw [PathState.assignMoveSource_dst]

/-! ## The locale constructor, [fs.path.construct]/6 -/

/-- The facet of a `std::locale` used by the locale constructor: the
`codecvt<wchar_t, char, mbstate_t>` facet converts an extern `char` sequence
to the intern `wchar_t` encoding. -/
structure Locale where
  /-- The `codecvt<wchar_t, char, mbstate_t>` facet. -/
  codecvt : Encoder

instance : Inhabited Encoder := ⟨{ encode := fun _ => some [] }⟩

instance : Inhabited Locale := ⟨{ codecvt := default }⟩

/-- [fs.path.construct]/6: let `s` be the effective range of `source` after
converting the encoding: if `value_type` is `wchar_t`, by the `codecvt` facet
of `loc` alone; otherwise by the facet and then by a second conversion to
the current ordinary encoding. The result is `none` when the target encoding
has no representation for a source character ([fs.path.type.cvt]/3). -/
def PathOS.ofSourceLocale (os : PathOS) (loc : Locale) (w : Encoder) (s : List Char)
    (fmt : PathFormat) : Option GenPath :=
  match os.valueType with
  | .wcharT => (loc.codecvt.converts s).map (fun r => os.ofFormat r fmt)
  | _ => ((loc.codecvt.converts s).bind w.converts).map (fun r => os.ofFormat r fmt)

/-- [fs.path.construct]/6 Mandates: the value type of `Source` and
`InputIterator` is `char`. -/
def LocaleCtorMandate (ech : CppStd.Fundamental) : Prop := ech = .char

/-- On POSIX (`value_type` is `char`) the conversion is in two steps. -/
theorem posix_ofSourceLocale (loc : Locale) (w : Encoder) (s : List Char) (fmt : PathFormat) :
    posix.ofSourceLocale loc w s fmt = ((loc.codecvt.converts s).bind w.converts).map (fun r => posix.ofFormat r fmt) := rfl

/-- On Windows (`value_type` is `wchar_t`) the conversion is by the facet alone. -/
theorem windows_ofSourceLocale (loc : Locale) (w : Encoder) (s : List Char) (fmt : PathFormat) :
    windows.ofSourceLocale loc w s fmt = (loc.codecvt.converts s).map (fun r => windows.ofFormat r fmt) := rfl

/-- The example of [fs.path.construct]/6, Windows: an ISO/IEC 8859-1 string is
converted to a UTF-16 pathname; all characters of Latin-1 have a Unicode
representation, so the path is constructed. -/
theorem windows_latin1_example (w : Encoder) (s : List Char) (h : ∀ c ∈ s, c.toNat < 256)
    (fmt : PathFormat) :
    windows.ofSourceLocale { codecvt := latin1 } w s fmt = some (windows.ofFormat s fmt) := by
  rw [windows_ofSourceLocale, latin1_converts s h, Option.map_some]

/-- The example of [fs.path.construct]/6, POSIX: with the native wide encoding
and the current ordinary encoding UTF-8 (which represents every character),
all characters of Latin-1 are converted and the path is constructed. -/
theorem posix_latin1_example_utf8 (w : Encoder) (hw : w.Total) (s : List Char)
    (h : ∀ c ∈ s, c.toNat < 256) (fmt : PathFormat) :
    ∃ t, posix.ofSourceLocale { codecvt := latin1 } w s fmt = some (posix.ofFormat t fmt) := by
  rw [posix_ofSourceLocale, latin1_converts s h, Option.bind_some]
  have hs : (w.converts s).isSome = true := Encoder.converts_isSome_iff w s |>.mpr (fun c _ => hw c)
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨t, by rw [ht, Option.map_some]⟩

/-- For another native ordinary encoding (here ASCII) some characters may
have no representation, and the result is unspecified: the path is not
constructed ([fs.path.type.cvt]/3). -/
theorem posix_latin1_example_ascii (c : Char) (h : 128 ≤ c.toNat) (h2 : c.toNat < 256) (fmt : PathFormat) :
    posix.ofSourceLocale { codecvt := latin1 } asciiOrdinary [c] fmt = none := by
  rw [posix_ofSourceLocale, latin1_converts [c] (fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h2
    · cases hd)]
  have hnone : asciiOrdinary.encode c = none := by
    have h' : ¬ (c.toNat < 128) := by omega
    simp only [asciiOrdinary, h', ite_false]
  have hn2 : asciiOrdinary.converts [c] = none := by
    rw [Encoder.converts_cons, hnone, Option.bind_none]
  rw [Option.bind_some, hn2, Option.map_none]

/-! ## Complexity of `swap`, [fs.path.modifiers]/6 -/

/-- A cost model for the modifiers: the number of pathname characters a
`path` value would have to copy to be stored in another object. -/
def GenPath.copyCost (g : GenPath) : Nat :=
  g.rootName.length + (g.names.map (fun n => n.length)).sum + 1

/-- Copy assignment stores the pathname of `p` in `*this`: its cost is that
of copying the pathname. -/
def assignCopyCost (g h : GenPath) : Nat := GenPath.copyCost h

/-- `swap` exchanges the stored representations of the two objects and copies
no pathname element. -/
def swapCost (g h : GenPath) : Nat := 0

/-- A cost is constant ([structure.specifications]: "Constant time") when it
is bounded independently of the operands. -/
def ConstantCost (cost : GenPath → GenPath → Nat) : Prop := ∃ c, ∀ g h, cost g h ≤ c

/-- [fs.path.modifiers]/6 Complexity: constant time. -/
theorem swap_constantCost : ConstantCost swapCost := ⟨0, fun _ _ => Nat.le_refl _⟩

/-- Swapping is never more expensive than copying a pathname. -/
theorem swapCost_le_assignCopy (g h : GenPath) : swapCost g h ≤ assignCopyCost g h :=
  Nat.zero_le _

/-- The cost of copying a path of `n` one-character filenames is `n + 1`. -/
theorem copyCost_replicate (n : Nat) :
    GenPath.copyCost ⟨[], false, List.replicate n ['a'], false⟩ = n + 1 := by
  simp only [GenPath.copyCost]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons]
    simp only [List.length_nil, List.length_cons] at ih ⊢
    omega

/-- Copying a pathname is not constant-time on the paths of this model: the
cost grows with the length of the pathname. -/
theorem assignCopy_not_constantCost : ¬ ConstantCost assignCopyCost := by
  rintro ⟨c, hc⟩
  have h1 := hc PathOS.default ⟨[], false, List.replicate (c + 1) ['a'], false⟩
  rw [assignCopyCost, copyCost_replicate] at h1
  omega

/-- The state-level `swap(lhs, rhs)`: the two objects exchange their values. -/
def PathState.swap (st : PathState os) (a b : Nat) : PathState os :=
  (st.set a (st.get b)).set b (st.get a)

/-- `lhs.swap(rhs)`: `lhs` holds the former value of `rhs`. -/
theorem PathState.swap_get_left (st : PathState os) (a b : Nat) (h : a ≠ b) :
    (st.swap a b).get a = st.get b := by
  rw [PathState.swap, PathState.get_set_ne _ _ (fun h' => h h'.symm), PathState.get_set]

/-- `lhs.swap(rhs)`: `rhs` holds the former value of `lhs`. -/
theorem PathState.swap_get_right (st : PathState os) (a b : Nat) (h : a ≠ b) :
    (st.swap a b).get b = st.get a := by
  rw [PathState.swap, PathState.get_set]

/-- Any other object is unchanged by `swap`. -/
theorem PathState.swap_get_other (st : PathState os) (a b i : Nat) (h1 : i ≠ a) (h2 : i ≠ b) :
    (st.swap a b).get i = st.get i := by
  rw [PathState.swap, PathState.get_set_ne _ _ (fun h' => h2 h'.symm), PathState.get_set_ne _ _ (fun h' => h1 h'.symm)]

/-- Swapping twice restores the state: "Swaps the contents (in all formats)
of the two paths" ([fs.path.modifiers]/6). -/
theorem PathState.swap_swap (st : PathState os) (a b : Nat) (h : a ≠ b) : (st.swap a b).swap a b = st := by
  refine PathState.ext _ _ (fun i => ?_) rfl
  have h1 : (st.swap a b).get b = st.get a := swap_get_right st a b h
  have h2 : (st.swap a b).get a = st.get b := swap_get_left st a b h
  show (((st.swap a b).set a ((st.swap a b).get b)).set b ((st.swap a b).get a)).get i = st.get i
  rw [h1, h2]
  by_cases hi : i = a
  · subst hi; rw [PathState.get_set_ne _ _ (fun h' => h h'.symm), PathState.get_set]
  · by_cases hi' : i = b
    · subst hi'; rw [PathState.get_set]
    · rw [PathState.get_set_ne _ _ (fun h' => hi' h'.symm), PathState.get_set_ne _ _ (fun h' => hi h'.symm),
        swap_get_other st a b i hi hi']

end CppStd.Iostreams.Part09

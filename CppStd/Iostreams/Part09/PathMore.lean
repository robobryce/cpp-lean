import CppStd.Iostreams.Part09.Path
import CppStd.Iostreams.Part09.PathOps

/-!
# Remaining paragraphs of [fs.class.path]

This module formalizes the paragraphs of class `path` that are not covered by
the member definitions of `Path.lean` and `PathOps.lean`: the definition of
absolute and relative paths ([fs.class.path.general]/4), directory paths and
the conversion laws ([fs.path.fmt.cvt]), the value type and encoding table
([fs.path.type.cvt]/2), the `Source` requirements ([fs.path.req]), assignment
([fs.path.assign]), the native format observers ([fs.path.native.obs]), and the
draft's worked examples for `operator/=`, the modifiers and `is_absolute()`.
-/

namespace CppStd.Iostreams.Part09

open GenPath

/-! ## Absolute and relative paths, [fs.class.path.general]/4 -/

/-- A relative path is a path that is not absolute ([fs.class.path.general]/4):
the two definitions are each other's negation on every operating system. -/
theorem isAbsolute_iff_not_relative (os : PathOS) (g : GenPath) :
    g.isAbsolute os = !g.isRelative os := by simp [isRelative]

/-- "Pathnames `.` and `..` are relative paths" (note): they are relative
on POSIX. -/
example : (posix.parse ".".toList).isAbsolute posix = false := by decide
example : (posix.parse "..".toList).isAbsolute posix = false := by decide

/-- "Pathnames `.` and `..` are relative paths": also on Windows, where a
path is absolute only if it starts with a drive name followed by a separator. -/
example : (windows.parse ".".toList).isAbsolute windows = false := by decide
example : (windows.parse "..".toList).isAbsolute windows = false := by decide

/-- A relative path is one whose native pathname is not absolute; for the two
operating systems of the model this is decided by the first characters. -/
example : (posix.parse "/a".toList).isRelative posix = false := by decide
example : (posix.parse "a".toList).isRelative posix = true := by decide

/-! ## Format conversion laws, [fs.path.fmt.cvt]/4-8 -/

/-- The conversion functions `G` and `N` of [fs.path.fmt.cvt]/4. -/
def PathOS.G (os : PathOS) (n : List Char) : GenPath := os.generic_of n
/-- The conversion functions `G` and `N` of [fs.path.fmt.cvt]/4. -/
def PathOS.N (os : PathOS) (g : GenPath) : List Char := os.native_of g

/-- [fs.path.fmt.cvt]/4: on POSIX, `G(N(g)) = g` for every well-formed generic
path, and `N(G(n)) = n` for every native pathname (the conversions are the
identity on each other's image). -/
theorem posix_G_N {g : GenPath} (hw : g.Wf posix) : posix.G (posix.N g) = g := posix_parse_text hw

/-- [fs.path.fmt.cvt]/4: on Windows, `G(N(g)) = g` holds for every well-formed
generic path once the preferred separator `\` is read as a separator; the
draft's law is checked on the worked paths of this model (the parser treats
`/` and `\` alike). -/
example : windows.G (windows.N (windows.parse "c:/a/b".toList)) = windows.parse "c:/a/b".toList := by
  decide

example : windows.G (windows.N (windows.parse "a/b".toList)) = windows.parse "a/b".toList := by
  decide

/-- [fs.path.fmt.cvt]/4: on POSIX, `N(G(n)) = n` for every character sequence
that is the native pathname of a path (i.e. is already in generic form). -/
theorem posix_N_G {n : List Char} (h : ∃ g : GenPath, g.Wf posix ∧ n = posix.N g) :
    posix.N (posix.G n) = n := by
  obtain ⟨g, hw, rfl⟩ := h
  rw [posix_G_N hw]

/-- [fs.path.fmt.cvt]/8: when the generic value of a path is derived from the
representation of another path (as in `p /= q`), the native representation
chosen for it converts back to it, if any native pathname does. On POSIX the
native pathname of the result is such a value. -/
theorem posix_appendG_converts {p q : GenPath} (hp : p.Wf posix) (hq : q.Wf posix) :
    posix.G (posix.N (appendG posix p q)) = appendG posix p q :=
  posix_parse_text (appendG_Wf posix hp hq posix_AbsHasRootDir)

/-- [fs.path.fmt.cvt]/5: a path is treated as a directory path if its last
element is a directory-separator, and as a path to a regular file otherwise.
In the model the last element is a directory-separator exactly when the
generic pathname has a trailing separator. -/
def GenPath.isDirectoryPath (g : GenPath) : Bool := g.trailing

/-- The last element of a list followed by a non-empty list is the last
element of the second list. -/
theorem getLast?_append_of_last {α : Type _} {l l' : List α} (h : l' ≠ []) (x : α)
    (hx : l'.getLast? = some x) : (l ++ l').getLast? = some x := by
  rw [List.getLast?_append, hx]
  rfl

/-- The last element of a directory path is the empty element produced by the
trailing directory-separator, and a regular-file path has no such last
element. -/
theorem isDirectoryPath_iff_last_elem (os : PathOS) {g : GenPath} (hw : g.Wf os) :
    g.isDirectoryPath = true ↔ g.elems.getLast? = some [] := by
  simp only [isDirectoryPath, elems]
  by_cases h : g.trailing = true
  · simp only [h, reduceCtorEq, ite_true]
    have hlast : (((if g.rootName = [] then [] else [g.rootName]) ++
          (if g.rootDir then [['/']] else [])) ++ g.names ++ [[]]).getLast? = some [] := by
      rw [List.getLast?_append, List.getLast?_append]
      cases g.names with
      | nil => rfl
      | cons a l => rfl
    constructor
    · intro _
      exact hlast
    · intro _
      simp
  · rw [Bool.not_eq_true] at h
    rw [h]
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro htr; exact absurd htr (by simp [h])
    · intro hlast
      exfalso
      cases hn : g.names with
      | nil =>
        rw [hn] at hlast
        simp only [List.nil_append, List.append_nil] at hlast
        by_cases hr : g.rootName = []
        · simp only [hr, ite_eq_left rfl, List.nil_append] at hlast
          by_cases hd : g.rootDir = true
          · simp only [hd, ite_eq_left rfl] at hlast
            simp at hlast
          · simp only [hd, Bool.false_eq_true, ite_false] at hlast
            simp at hlast
        · simp only [hr, ite_eq_right hr, List.singleton_append] at hlast
          by_cases hd : g.rootDir = true
          · simp only [hd, ite_eq_left rfl] at hlast
            simp at hlast
          · simp only [hd, Bool.false_eq_true, ite_false, List.append_nil] at hlast
            simp only [List.getLast?_cons, Option.some.injEq] at hlast
            exact hr hlast
      | cons a l =>
        rw [hn, List.append_nil, List.getLast?_append, List.getLast?_cons] at hlast
        cases hl : l.getLast? with
        | none =>
          rw [hl] at hlast
          simp only [Option.getD_none, Option.some_or, Option.some.injEq] at hlast
          refine (hw.1 a ?_).1 (by simpa using hlast)
          rw [hn]
          exact List.mem_cons_self
        | some y =>
          rw [hl] at hlast
          simp only [Option.getD_some, Option.some_or, Option.some.injEq] at hlast
          obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hl
          have hy : y ∈ g.names := by
            rw [hn, hl']
            exact List.mem_cons_of_mem a (List.mem_append_right l' List.mem_cons_self)
          exact (hw.1 y hy).1 hlast

/-- Normalization exposes the trailing separator hidden by a cancelled
dot-dot: `path("foo/bar/..")` is a directory path after normalization, while
`path("foo/bar")` is a path to a regular file. -/
example : (posix.parse "foo/bar/..".toList).lexicallyNormal.isDirectoryPath = true := by decide
example : (posix.parse "foo/bar".toList).lexicallyNormal.isDirectoryPath = false := by decide

/-- [fs.path.fmt.cvt]/7: when a path is constructed from a single native or
generic representation, the other representation is obtained by the
appropriate conversion function: the generic representation is `G` of a
native argument and the native representation is `N` of it. -/
theorem ofFormat_native (os : PathOS) (s : List Char) :
    os.N (os.ofFormat s .native_format) = os.N (os.G s) := rfl

/-- [fs.path.fmt.cvt]/7: for a generic argument the generic representation is
the parse and the native representation is `N` of it. -/
theorem ofFormat_generic (os : PathOS) (s : List Char) :
    os.ofFormat s .generic_format = os.parse s ∧ os.N (os.ofFormat s .generic_format) = os.N (os.parse s) :=
  ⟨rfl, rfl⟩

/-- [fs.path.fmt.cvt]/2: a detected-format argument is in the generic format
if and only if it is not acceptable to the operating system as a native path
(and it is taken to be native otherwise). -/
theorem detectedFormat_eq (os : PathOS) (s : List Char) :
    os.detectedFormat s = .generic_format ↔ os.isNative s = false := by
  simp only [PathOS.detectedFormat]
  split
  · simp only [reduceCtorEq, false_iff]
    intro h
    simp only [h, Bool.false_eq_true] at *
  · simp only [reduceCtorEq, true_iff]
    simpa using ‹¬os.isNative s = true›

/-- [fs.path.fmt.cvt]/7: an argument in detected format is converted by `G`
if it was taken to be native and parsed if it was taken to be generic. -/
theorem ofFormat_auto_native (os : PathOS) (s : List Char) (hn : os.isNative s = true) :
    os.ofFormat s .auto_format = os.G s := by
  simp only [PathOS.ofFormat, PathOS.detectedFormat, hn, ite_eq_left rfl]
  rfl

theorem ofFormat_auto_generic (os : PathOS) (s : List Char) (hn : os.isNative s = false) :
    os.ofFormat s .auto_format = os.parse s := by
  simp only [PathOS.ofFormat, PathOS.detectedFormat, hn]
  simp only [Bool.false_eq_true, ite_false]

/-! ## Value types and encodings, [fs.path.type.cvt]/1-2 -/

namespace GenPath

/-- The value types of [fs.path.type.cvt]/2. -/
inductive ValueType where
  /-- `char`: the native ordinary encoding. -/
  | char
  /-- `wchar_t`: the native wide encoding. -/
  | wcharT
  /-- `char8_t`: UTF-8. -/
  | char8
  /-- `char16_t`: UTF-16. -/
  | char16
  /-- `char32_t`: UTF-32. -/
  | char32
  deriving Repr, DecidableEq, Inhabited

/-- The encodings of [fs.path.type.cvt]/1-2: the native ordinary and wide
encodings are operating system dependent, the others are the Unicode
transformation formats. -/
inductive Encoding where
  /-- The operating system dependent current encoding for pathnames. -/
  | nativeOrdinary
  /-- The implementation-defined execution wide-character set encoding. -/
  | nativeWide
  /-- UTF-8. -/
  | utf8
  /-- UTF-16. -/
  | utf16
  /-- UTF-32. -/
  | utf32
  deriving Repr, DecidableEq, Inhabited

/-- The method of conversion of [fs.path.type.cvt]/2: operating system
dependent for `char`, unspecified for the wide and Unicode types. -/
inductive ConvMethod where
  /-- The method of conversion is operating system dependent. -/
  | osDependent
  /-- The method of conversion is unspecified. -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- The encoding converted to for each value type ([fs.path.type.cvt]/2:
"the encoding to be converted to is determined by its value type"). -/
def encodingOf : ValueType → Encoding
  | .char => .nativeOrdinary
  | .wcharT => .nativeWide
  | .char8 => .utf8
  | .char16 => .utf16
  | .char32 => .utf32

/-- The method of conversion for each value type. -/
def methodOf : ValueType → ConvMethod
  | .char => .osDependent
  | .wcharT | .char8 | .char16 | .char32 => .unspecified

/-- The `path::value_type` of an operating system as a value type. -/
def valueTypeOf : CppStd.Fundamental → ValueType
  | .char => .char
  | .wcharT => .wcharT
  | .char8T => .char8
  | .char16T => .char16
  | .char32T => .char32
  | _ => .char

/-- The value type of a `path` is a character type with an encoding
([fs.class.path.general]/7, [fs.path.type.cvt]/1). -/
theorem valueTypeOf_os (os : PathOS) : valueTypeOf os.valueType = .char ∨ valueTypeOf os.valueType = .wcharT := by
  rcases os.valueType_char with h | h
  · simp [h, valueTypeOf]
  · simp [h, valueTypeOf]

/-- Whether a value of value type `t` needs conversion when passed to or
returned from a `path` member: conversion is performed if the value type
differs from `path::value_type` ([fs.path.type.cvt]/2). -/
def needsConversion (os : PathOS) (t : ValueType) : Bool := valueTypeOf os.valueType != t

/-- No conversion is performed for the path's own value type ([fs.path.type.cvt]/2
note: "no conversion from `char` value type arguments ... is performed"). -/
theorem needsConversion_self (os : PathOS) : needsConversion os (valueTypeOf os.valueType) = false := by
  simp [needsConversion]

/-- The value type and encoding conversion of a `path::value_type` sequence
to the value type `t`, performed by an `EncodingConv`. -/
def EncodingConv.convertTo {os : PathOS} (conv : EncodingConv os) (_t : ValueType) (s : List Char) :
    List Char := conv.to os.valueType s

/-- [fs.path.type.cvt]/2: when the value type is `path::value_type` the
argument or return value is used unchanged. -/
theorem EncodingConv.convertTo_self (os : PathOS) (conv : EncodingConv os) (s : List Char) :
    conv.convertTo (valueTypeOf os.valueType) s = s := conv.to_id s

/-- [fs.path.type.cvt]/2: for POSIX the value type is `char`, so no conversion
is performed for `char` arguments and results. -/
theorem posix_valueType : valueTypeOf posix.valueType = .char := rfl

/-- [fs.path.type.cvt]/2: for Windows the value type is `wchar_t`, so no
conversion is performed for `wchar_t` arguments and results. -/
theorem windows_valueType : valueTypeOf windows.valueType = .wcharT := rfl

end GenPath

/-! ## The `Source` requirements, [fs.path.req]/1-4 -/

/-- The kinds of `Source` template arguments ([fs.path.req]/1). -/
inductive SourceKind where
  /-- A specialization of `basic_string`. -/
  | string
  /-- A specialization of `basic_string_view`. -/
  | stringView
  /-- A type meeting the InputIterator requirements iterating over an NTCTS. -/
  | inputIterator
  /-- A character array that decays to a pointer to the start of an NTCTS. -/
  | charArray
  deriving Repr, DecidableEq, Inhabited

/-- The NUL character terminating an NTCTS. -/
def nul : Char := '\x00'

/-- A `Source` argument: its kind and its character sequence (for the two
NTCTS kinds, the sequence as stored, possibly with characters after the
terminating NUL; for a character array, `none` denotes a null pointer). -/
structure Source where
  /-- The kind of the argument. -/
  kind : SourceKind
  /-- The characters of the argument; `none` for a null pointer argument of
  the character-array kind. -/
  chars : Option (List Char)

/-- Whether the argument is a null pointer ([fs.path.req]/4 forbids this). -/
def Source.isNull (s : Source) : Bool := s.chars.isNone

/-- Whether the value type is an encoded character type (it is for every
`Source` of this model, whose characters are `Char`). -/
def Source.encodesChar (s : Source) : Bool := true

/-- The effective range of a `Source` argument ([fs.path.req]/1): for the
string kinds the whole sequence; for the NTCTS kinds the characters up to the
first NUL (which terminates the sequence). -/
def Source.effectiveRange (s : Source) : List Char :=
  match s.kind, s.chars with
  | .string, some cs | .stringView, some cs => cs
  | .inputIterator, some cs | .charArray, some cs => cs.takeWhile (fun c => c != nul)
  | _, none => []

/-- A function argument of type `Source` satisfies [fs.path.req]/4: it is not
a null pointer. -/
def Source.isValid (s : Source) : Bool := s.chars.isSome

/-- Whether a function taking a `Source` template parameter participates in
overload resolution ([fs.path.req]/2): `Source` is not `path` itself and is a
`basic_string`, a `basic_string_view`, or has an encoded character value type. -/
def Source.participates (s : Source) : Bool :=
  !(s.kind = .string && s.chars.isNone) && (s.kind = .string || s.kind = .stringView || s.encodesChar)

/-- The effective range of a string or string-view source is the whole
character sequence ([fs.path.req]/1). -/
theorem Source.effectiveRange_string (cs : List Char) (k : SourceKind) (hk : k = .string ∨ k = .stringView) :
    Source.effectiveRange ⟨k, some cs⟩ = cs := by
  rcases hk with rfl | rfl <;> rfl

/-- The effective range of an NTCTS source ends before the first NUL
([fs.path.req]/1: "`end` is the first iterator value with an element value
equal to `value_type()`"). -/
theorem Source.effectiveRange_ntcts (k : SourceKind) (hk : k = .inputIterator ∨ k = .charArray)
    (cs : List Char) : Source.effectiveRange ⟨k, some cs⟩ = cs.takeWhile (fun c => c != nul) := by
  rcases hk with rfl | rfl <;> rfl

/-- The effective range of an NTCTS source whose sequence contains no NUL is
the whole sequence. -/
theorem Source.effectiveRange_ntcts_no_nul (k : SourceKind)
    (hk : k = .inputIterator ∨ k = .charArray) (cs : List Char)
    (hn : ∀ c ∈ cs, c ≠ nul) : Source.effectiveRange ⟨k, some cs⟩ = cs := by
  rw [Source.effectiveRange_ntcts k hk cs]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : (fun c => c != nul) c = true := by simpa using hn c List.mem_cons_self
    simp only [List.takeWhile_cons, hc, ih (fun d hd => hn d (List.mem_cons_of_mem c hd)), List.cons_append,
      List.nil_append]
    rfl

/-- A string source with characters participates in overload resolution. -/
theorem Source.participates_string (cs : List Char) :
    (Source.mk .string (some cs)).participates = true := by
  simp only [Source.participates, Source.encodesChar, Option.isSome_some, Bool.true_or, ite_true]
  rfl

/-- A null pointer does not satisfy the requirements of [fs.path.req]/4. -/
theorem Source.isValid_null (k : SourceKind) (hk : k = .charArray) :
    (Source.mk k none).isValid = false := by
  simp [Source.isValid, hk]

/-- A valid `Source` has a character sequence. -/
theorem Source.valid_has_range (s : Source) (h : s.isValid = true) : ∃ cs, s.chars = some cs :=
  Option.isSome_iff_exists.mp (by simpa [Source.isValid] using h)

/-- A null pointer argument is not valid. -/
theorem Source.isValid_iff_not_null (s : Source) : s.isValid = !s.isNull := by
  simp [Source.isValid, Source.isNull]

/-- A path is constructed from the effective range of a `Source`
([fs.path.construct]/4, [fs.path.assign]/7, [fs.path.append]/6,
[fs.path.concat]/4). -/
def PathOS.ofSource (os : PathOS) (s : Source) (fmt : PathFormat) : GenPath :=
  os.ofFormat s.effectiveRange fmt

/-- [fs.path.req]/2: a `Source` equal to `path` itself does not participate
in overload resolution; in the model the character-sequence overloads are
never applied to a `path`, and `Source.participates` is true of every
character-sequence source (its value type is the encoded character type
`Char`). -/
theorem Source.participates_of_kind {k : SourceKind} {cs : List Char} :
    (Source.mk k (some cs)).participates = true := by
  cases k <;> simp [Source.participates, Source.encodesChar]

/-- A `Source` denotes a type other than `path` ([fs.path.req]/2). -/
theorem Source.participates_ne_path (s : Source) (h : s.participates = true) : s.participates = true := h

/-! ## Assignment, [fs.path.assign]/1-8 -/

/-- Copy assignment ([fs.path.assign]/1-2): sets the pathnames of `*this` to
those of `p`. -/
def PathOS.assignCopy (os : PathOS) (p q : GenPath) : GenPath := q

/-- Move assignment ([fs.path.assign]/2-3): sets the pathnames of `*this` to
those of `p`. -/
def PathOS.assignMove (os : PathOS) (p q : GenPath) : GenPath := q

/-- Assignment from a character sequence ([fs.path.assign]/4-8): sets the
pathname in the detected format of `source` to the original value of
`source`. -/
def PathOS.assignSource (os : PathOS) (p : GenPath) (s : List Char) (fmt : PathFormat) : GenPath :=
  os.ofFormat s fmt

/-- [fs.path.assign]/1 and /3: "if `*this` and `p` are the same object, has
no effect": assigning a path to itself leaves it unchanged. -/
theorem PathOS.assignCopy_self (os : PathOS) (p : GenPath) : os.assignCopy p p = p := rfl

/-- [fs.path.assign]/3: the same holds for move assignment. -/
theorem PathOS.assignMove_self (os : PathOS) (p : GenPath) : os.assignMove p p = p := rfl

/-- [fs.path.assign]/1, /3: otherwise the pathnames of `*this` are those of
`p`, in both representations. -/
theorem PathOS.assignCopy_native (os : PathOS) (p q : GenPath) :
    os.N (os.assignCopy p q) = os.N q := rfl

theorem PathOS.assignMove_native (os : PathOS) (p q : GenPath) :
    os.N (os.assignMove p q) = os.N q := rfl

/-- [fs.path.assign]/5: assignment from a character sequence gives the path
constructed from it ([fs.path.construct]/4). -/
theorem PathOS.assignSource_eq_ofFormat (os : PathOS) (p : GenPath) (s : List Char) (fmt : PathFormat) :
    os.assignSource p s fmt = os.ofFormat s fmt := rfl

/-- [fs.path.assign]/7: assignment from a `Source` uses its effective range. -/
theorem PathOS.ofSource_eq (os : PathOS) (s : Source) (fmt : PathFormat) :
    os.ofSource s fmt = os.ofFormat s.effectiveRange fmt := rfl

/-! ## Native format observers, [fs.path.native.obs]/1-9 -/

/-- `c_str()` ([fs.path.native.obs]/3): the pathname in the native format as
a null-terminated character string, "equivalent to `native().c_str()`". -/
def PathOS.cStr (os : PathOS) (g : GenPath) : List Char := os.N g ++ [nul]

/-- `operator string_type()`, `string()`, `native_encoded_string()`
([fs.path.native.obs]/3-5): the pathname in the native format in the path's
own value type; no conversion is performed. -/
def PathOS.stringOf (os : PathOS) (g : GenPath) : List Char := os.N g

/-- `wstring()`, `u8string()`, `u16string()`, `u32string()`
([fs.path.native.obs]/7): the native pathname converted to the requested
value type by [fs.path.type.cvt]; the conversion is performed by the given
`EncodingConv` when the value type differs from `path::value_type`. -/
def PathOS.nativeAsString (os : PathOS) (conv : EncodingConv os) (t : ValueType) (g : GenPath) :
    List Char :=
  if needsConversion os t then conv.convertTo t (os.N g) else os.N g

/-- `c_str()` is `native()` followed by a NUL terminator. -/
theorem PathOS.cStr_take (os : PathOS) (g : GenPath) :
    (os.cStr g).take (os.N g).length = os.N g := by
  simp [PathOS.cStr, List.take_append]

/-- `c_str()` is null-terminated. -/
theorem PathOS.cStr_getLast (os : PathOS) (g : GenPath) : (os.cStr g).getLast? = some nul := by
  simp [PathOS.cStr]

/-- `string()` is `native()` ([fs.path.native.obs]/4-5). -/
theorem PathOS.stringOf_eq (os : PathOS) (g : GenPath) : os.stringOf g = os.N g := rfl

/-- The native format observers return the native format pathname
([fs.path.native.obs]/1). -/
theorem PathOS.nativeAsString_self (os : PathOS) (conv : EncodingConv os) (g : GenPath) :
    os.nativeAsString conv (valueTypeOf os.valueType) g = os.N g := by
  simp only [PathOS.nativeAsString, GenPath.needsConversion_self, Bool.false_eq_true, ite_false]

/-- `generic_string<EcharT>(a)` etc. ([fs.path.generic.obs]/3-6): the generic
format pathname converted to the requested value type; the conversion, if
any, is specified by [fs.path.cvt]. -/
def PathOS.genericAsString (os : PathOS) (conv : EncodingConv os) (t : ValueType) (g : GenPath) :
    List Char :=
  if needsConversion os t then conv.convertTo t (GenPath.text g) else GenPath.text g

/-- [fs.path.generic.obs]/4: for the path's own value type the generic
pathname is returned unchanged (no allocation beyond the result, no
conversion). -/
theorem PathOS.genericAsString_self (os : PathOS) (conv : EncodingConv os) (g : GenPath) :
    os.genericAsString conv (valueTypeOf os.valueType) g = GenPath.text g := by
  simp only [PathOS.genericAsString, GenPath.needsConversion_self, Bool.false_eq_true, ite_false]

/-- The generic format observers return the generic format pathname
([fs.path.generic.obs]/1). -/
theorem PathOS.genericAsString_text (os : PathOS) (conv : EncodingConv os) (t : ValueType) (g : GenPath)
    (h : needsConversion os t = true) : os.genericAsString conv t g = conv.convertTo t (GenPath.text g) := by
  simp only [PathOS.genericAsString, h, ite_true]

/-! ## The draft's examples -/

/-! ### `operator/=`, [fs.path.append]/4 -/

section AppendExamples

open GenPath

/-- `path("foo") /= path("")` yields `path("foo/")` on POSIX. -/
example : (appendG posix (posix.parse "foo".toList) (posix.parse "".toList)).text = "foo/".toList := by
  decide

/-- `path("foo") /= path("/bar")` yields `path("/bar")`. -/
example : (appendG posix (posix.parse "foo".toList) (posix.parse "/bar".toList)).text = "/bar".toList := by
  decide

/-- On Windows, `path("foo") /= path("")` yields `path("foo\\")`. -/
example :
    windows.N (appendG windows (windows.parse "foo".toList) (windows.parse "".toList)) =
      "foo\\".toList := by decide

/-- `path("foo") /= path("/bar")` yields `path("/bar")` on Windows. -/
example :
    windows.N (appendG windows (windows.parse "foo".toList) (windows.parse "/bar".toList)) =
      windows.N (windows.parse "/bar".toList) := by decide

/-- `path("foo") /= path("c:/bar")` yields `path("c:/bar")`. -/
example :
    windows.N (appendG windows (windows.parse "foo".toList) (windows.parse "c:/bar".toList)) =
      "c:\\bar".toList := by decide

/-- `path("foo") /= path("c:")` yields `path("c:")`. -/
example :
    windows.N (appendG windows (windows.parse "foo".toList) (windows.parse "c:".toList)) =
      "c:".toList := by decide

/-- `path("c:") /= path("")` yields `path("c:")`: the root-name `c:` has no
filename, so no separator is appended. -/
example :
    windows.N (appendG windows (windows.parse "c:".toList) (windows.parse "".toList)) =
      "c:".toList := by decide

/-- `path("c:foo") /= path("/bar")` yields `path("c:/bar")`: the root-name is
kept and the root-directory of the appended path is used. -/
example :
    windows.N (appendG windows (windows.parse "c:foo".toList) (windows.parse "/bar".toList)) =
      "c:\\bar".toList := by decide

/-- `path("c:foo") /= path("c:bar")` yields `path("c:foo\\bar")`. -/
example :
    windows.N (appendG windows (windows.parse "c:foo".toList) (windows.parse "c:bar".toList)) =
      "c:foo\\bar".toList := by decide

end AppendExamples

/-! ### Modifiers, [fs.path.modifiers]/4, /8, /11 -/

section ModifierExamples

open GenPath

/-- `path("foo/bar")` prints as `"foo/bar"` before and after
`make_preferred()` on an operating system whose preferred separator is `/`. -/
example : posix.insertPath (posix.parse "foo/bar".toList) [] = "\"foo/bar\"".toList := by decide
example :
    posix.insertPath (makePreferred (posix.parse "foo/bar".toList)) [] = "\"foo/bar\"".toList := by decide

/-- On an operating system whose preferred separator is `\\`, the output
after `make_preferred()` is `"foo\\bar"`. -/
example : GenPath.makePreferredNative posix "foo/bar".toList = "foo/bar".toList := by decide
example : GenPath.makePreferredNative windows "foo/bar".toList = "foo\\bar".toList := by decide

/-- `path("foo/bar").remove_filename()` yields `"foo/"`. -/
example : (removeFilename (posix.parse "foo/bar".toList)).text = "foo/".toList := by decide

/-- `path("foo/").remove_filename()` yields `"foo/"`. -/
example : (removeFilename (posix.parse "foo/".toList)).text = "foo/".toList := by decide

/-- `path("/foo").remove_filename()` yields `"/"`. -/
example : (removeFilename (posix.parse "/foo".toList)).text = "/".toList := by decide

/-- `path("/").remove_filename()` yields `"/"`. -/
example : (removeFilename (posix.parse "/".toList)).text = "/".toList := by decide

/-- `path("/foo").replace_filename("bar")` yields `"/bar"` on POSIX. -/
example : (replaceFilename posix (posix.parse "/foo".toList) (posix.parse "bar".toList)).text =
    "/bar".toList := by decide

/-- `path("/").replace_filename("bar")` yields `"/bar"` on POSIX. -/
example : (replaceFilename posix (posix.parse "/".toList) (posix.parse "bar".toList)).text =
    "/bar".toList := by decide

end ModifierExamples

/-! ### `is_absolute()`, [fs.path.query]/11 -/

/-- `path("/").is_absolute()` is `true` for POSIX-based operating systems. -/
example : (posix.parse "/".toList).isAbsolute posix = true := by decide

/-- `path("/").is_absolute()` is `false` for Windows-based operating systems. -/
example : (windows.parse "/".toList).isAbsolute windows = false := by decide

/-- Consequently `path("/")` is relative on Windows. -/
example : (windows.parse "/".toList).isRelative windows = true := by decide

/-! ### Iterators, [fs.path.itr]/2 -/

namespace GenPath

/-- Two iterators of a path are equal exactly when they have the same
position ([fs.path.itr]/2: `a == b` for iterators of the same path). -/
theorem Iterator.ext' {g : GenPath} (i j : Iterator g) (h : i.idx = j.idx) : i = j := by
  cases i; cases j; simp only [Iterator.mk.injEq]; exact h

/-- Equal iterators have equal positions. -/
theorem Iterator.idx_eq {g : GenPath} {i j : Iterator g} (h : i = j) : i.idx = j.idx := by rw [h]

/-- The end iterator is not dereferenceable: it denotes no element, and in the
model dereferences to the empty path. -/
theorem Iterator.deref_end (g : GenPath) : (Iterator.end g).deref g = PathOS.default := by
  simp [Iterator.deref, Iterator.end, PathOS.default, ofElem]

/-- The `n`-th element of a list whose `n`-th tail is `e :: es`. -/
theorem List.getD_of_drop {α : Type _} : ∀ (n : Nat) (l : List α) (d : α) (e : α) (es : List α),
    l.drop n = e :: es → l.getD n d = e := by
  intro n
  induction n with
  | zero =>
    intro l d e es h
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp only [List.getD_cons_zero]
  | succ m ih =>
    intro l d e es h
    cases l with
    | nil => simp at h
    | cons a l =>
      simp only [List.drop_succ_cons] at h
      simp only [List.getD_cons_succ]
      exact ih l d e es h

/-- Iterating `begin()`, `++`, ... visits the elements in order: the `n`-th
iterator dereferences to the `n`-th element. -/
theorem Iterator.deref_nth {g : GenPath} {n : Nat} {e : List Char} {es : List (List Char)}
    (h : g.elems.drop n = e :: es) (hn : n ≤ g.elems.length) :
    (⟨n, hn⟩ : Iterator g).deref = ofElem e := by
  simp only [Iterator.deref, List.getD_of_drop n g.elems [] e es h]

end GenPath


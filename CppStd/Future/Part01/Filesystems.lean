import CppStd.Future.Part01.Format

/-!
# [depr.filesystems], [depr.fs.path.factory], [depr.fs.path.obs]
-/

namespace CppStd.Future.Part01

/-- `path::value_type` possibilities ([fs.path.generic]). -/
inductive PathValueType where
  /-- `char` -/
  | char
  /-- `wchar_t` -/
  | wchar_t
  /-- `char16_t` -/
  | char16_t
  /-- `char32_t` -/
  | char32_t
  deriving Repr, DecidableEq, Inhabited

/-- Possible values of the current native narrow or wide encoding
([fs.path.type.cvt]). -/
inductive NativeEncoding where
  /-- UTF-8 (narrow) / UTF-16 (wide). -/
  | utf8OrUtf16
  /-- Any other encoding. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- An encoding conversion, as performed by the implementation (how
Unicode encoding conversions are performed is unspecified). -/
structure PathConversion where
  /-- Convert a UTF-8 sequence to `path::string_type`. -/
  toStringType : List Nat → List Nat
  /-- Convert a UTF-8 sequence to `u32string`. -/
  toU32 : List Nat → List Nat

/-- [depr.fs.path.factory]/1: the header `<filesystem>` additions. -/
def u8pathSignatures : List String :=
  ["template<class Source> path u8path(const Source& source);",
   "template<class InputIterator> path u8path(InputIterator first, InputIterator last);"]
#guard u8pathSignatures.length = 2

/-- The value type of `Source` / `InputIterator` ([depr.fs.path.factory]/2
Mandates: `char` or `char8_t`). -/
inductive SourceValueType where
  | char | char8 | other
  deriving Repr, DecidableEq, Inhabited

/-- Mandates: satisfied only for `char` and `char8_t`. -/
def SourceValueType.mandates (v : SourceValueType) : Bool :=
  match v with
  | .char | .char8 => true
  | .other => false

#guard SourceValueType.char.mandates = true
#guard SourceValueType.char8.mandates = true
#guard SourceValueType.other.mandates = false

/-- A source sequence: the UTF-8 encoded ([depr.fs.path.factory]/3 Expects)
code units, together with the proof obligation that `Source` meets
[fs.path.req] (hypothesis of `u8path`). -/
structure Utf8Source where
  /-- The code units. -/
  units : List Nat
  /-- Expects: the sequence is UTF-8 encoded. -/
  encoded : Bool

/-- The argument format conversion ([fs.path.fmt.cvt]) applies to the
arguments of `u8path` ([depr.fs.path.factory]/5 Remarks). -/
def argumentFormatConversion (s : Utf8Source) : List Nat := s.units

/-- A `std::filesystem::path`. -/
structure Path where
  /-- The native-encoded sequence of the path. -/
  native : List Nat

/-- [depr.fs.path.factory]/3 Returns, case 1: if `path::value_type` is `char`
and the native narrow encoding is UTF-8, return `path(source)` (no
conversion). -/
def u8pathReturnNarrow (src : Utf8Source) : Path := ⟨argumentFormatConversion src⟩

/-- Case 2: if `path::value_type` is `wchar_t` with native wide encoding
UTF-16, or `char16_t`/`char32_t`, convert to a `path::string_type` temporary
and return `path(tmp)`. -/
def u8pathReturnStringType (conv : PathConversion) (src : Utf8Source) : Path :=
  ⟨conv.toStringType (argumentFormatConversion src)⟩

/-- Case 3: otherwise, convert to a `u32string` temporary and return
`path(tmp)`. -/
def u8pathReturnU32 (conv : PathConversion) (src : Utf8Source) : Path :=
  ⟨conv.toU32 (argumentFormatConversion src)⟩

/-- The full `u8path` function, as specified by [depr.fs.path.factory]/3. -/
def u8path (vt : PathValueType) (narrow wide : NativeEncoding) (conv : PathConversion)
    (src : Utf8Source) : Path :=
  if vt = .char ∧ narrow = .utf8OrUtf16 then u8pathReturnNarrow src
  else if (vt = .wchar_t ∧ wide = .utf8OrUtf16) ∨ vt = .char16_t ∨ vt = .char32_t then
    u8pathReturnStringType conv src
  else u8pathReturnU32 conv src

/-- POSIX with the narrow encoding set to UTF-8: no encoding or type
conversion occurs ([depr.fs.path.factory]/6 Example). -/
theorem u8path_posix_utf8 (conv : PathConversion) (src : Utf8Source) :
    u8path .char .utf8OrUtf16 .other conv src = ⟨src.units⟩ := by
  simp [u8path, u8pathReturnNarrow, argumentFormatConversion]

/-- Windows: a conversion from UTF-8 to UTF-16 (string type) occurs. -/
theorem u8path_windows (conv : PathConversion) (src : Utf8Source) :
    u8path .wchar_t .other .utf8OrUtf16 conv src = ⟨conv.toStringType src.units⟩ := by
  simp [u8path, u8pathReturnStringType, argumentFormatConversion]

/-- POSIX with the native narrow encoding not set to UTF-8: a conversion to
UTF-32 occurs (`path::value_type` is `char`, narrow encoding is not UTF-8). -/
theorem u8path_posix_nonUtf8 (conv : PathConversion) (src : Utf8Source) :
    u8path .char .other .other conv src = ⟨conv.toU32 src.units⟩ := by
  simp [u8path, u8pathReturnU32, argumentFormatConversion]

/-- A `char16_t`/`char32_t` path value type always goes through
`path::string_type`. -/
theorem u8path_char16 (conv : PathConversion) (n w : NativeEncoding) (src : Utf8Source) :
    u8path .char16_t n w conv src = ⟨conv.toStringType src.units⟩ := by
  simp [u8path, u8pathReturnStringType, argumentFormatConversion]

/-- A `char8_t` source meets the Mandates clause. -/
theorem u8path_mandates_char8 : SourceValueType.char8.mandates = true := rfl

/-- Note ([depr.fs.path.factory]/7): passing a `std::u8string` to `path`'s
constructor is preferred. -/
def preferredConstruction : String := "path(u8string)"

/-! ## [depr.fs.path.obs] Deprecated filesystem path format observers -/

/-- [depr.fs.path.obs]/1: members declared in addition to
[fs.path.member]. -/
def pathObserverSignatures : List String := ["std::string string() const", "std::string generic_string() const"]
#guard pathObserverSignatures.length = 2

/-- The exposition-only native-encoded strings of a path. -/
structure PathNativeStrings where
  /-- `native_encoded_string()`. -/
  native_encoded_string : List Nat
  /-- `generic_native_encoded_string()`. -/
  generic_native_encoded_string : List Nat

/-- [depr.fs.path.obs]/2 Returns: `native_encoded_string()`. -/
def PathNativeStrings.string (native : PathNativeStrings) : List Nat := native.native_encoded_string

/-- [depr.fs.path.obs]/3 Returns: `generic_native_encoded_string()`. -/
def PathNativeStrings.generic_string (native : PathNativeStrings) : List Nat :=
  native.generic_native_encoded_string

/-- Both observers return the exposition-only strings, as specified. -/
theorem PathNativeStrings.string_spec (n : PathNativeStrings) : n.string = n.native_encoded_string := rfl
theorem PathNativeStrings.generic_string_spec (n : PathNativeStrings) : n.generic_string = n.generic_native_encoded_string := rfl

/-- The declaration `std::string string() const;`. -/
def pathStringSig : String := "std::string string() const"
#guard pathStringSig = pathObserverSignatures[0]!

/-- A path whose native and generic encodings coincide. -/
def sameStrings (native : List Nat) : PathNativeStrings := ⟨native, native⟩

/-- For such a path, both observers agree. -/
theorem PathNativeStrings.string_eq_generic (native : List Nat) :
    (sameStrings native).string = (sameStrings native).generic_string := rfl

/-- A path with different native and generic forms (separator differences:
a backslash natively, a slash in the generic form). -/
def windowsStylePath : PathNativeStrings := ⟨[92], [47]⟩

example : windowsStylePath.string = [92] := rfl
example : windowsStylePath.generic_string = [47] := rfl

end CppStd.Future.Part01

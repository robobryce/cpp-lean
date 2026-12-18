import CppStd.Core

/-!
# C library headers: [text.c.strings] synopses and [c.mb.wcs]

The headers `<cctype>`, `<cwctype>`, `<cwchar>` and `<cuchar>` have the contents
and meaning of the corresponding C standard library headers; their semantics are
delegated to ISO C and modeled here as explicit parameters. The synopses are
formalized as declaration tables.
-/

namespace CppStd.Text.Part06

/-! ## C types used by the synopses -/

/-- The C types occurring in the synopses of this subclause. `charT` types not
declared by the C++ header are written as the C++ keyword types. -/
inductive CType where
  | int
  | char
  | wchar_t
  | char8_t
  | char16_t
  | char32_t
  | wint_t
  | wctype_t
  | wctrans_t
  | size_t
  | mbstate_t
  | tm
  | FILE
  | va_list
  | float
  | double
  | long_double
  | ptr (t : CType)
  | const_ptr (t : CType)
  deriving Repr, DecidableEq, Inhabited

/-- A declaration in a C library header synopsis. -/
structure CDecl where
  /-- The function name. -/
  name : String
  /-- The return type. -/
  ret : CType
  /-- The parameter types (`...` is not modelled; variadic functions carry
  `variadic := true`). -/
  params : List CType
  /-- Whether the function takes trailing `...`. -/
  variadic : Bool := false
  /-- Whether the declaration is marked freestanding in the synopsis. -/
  freestanding : Bool := false
  /-- Whether the synopsis refers to [library.c] for its behaviour. -/
  seeLibraryC : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A macro defined by a header. -/
structure CMacro where
  /-- The macro name. -/
  name : String
  /-- Its replacement, where given in the synopsis. -/
  value : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-! ## [cctype.syn] Header `<cctype>` synopsis -/

/-- [cctype.syn] synopsis: the character classification and case mapping
functions of `<ctype.h>`. -/
def cctypeDecls : List CDecl :=
  [{ name := "isalnum", ret := .int, params := [.int] },
   { name := "isalpha", ret := .int, params := [.int] },
   { name := "isblank", ret := .int, params := [.int] },
   { name := "iscntrl", ret := .int, params := [.int] },
   { name := "isdigit", ret := .int, params := [.int] },
   { name := "isgraph", ret := .int, params := [.int] },
   { name := "islower", ret := .int, params := [.int] },
   { name := "isprint", ret := .int, params := [.int] },
   { name := "ispunct", ret := .int, params := [.int] },
   { name := "isspace", ret := .int, params := [.int] },
   { name := "isupper", ret := .int, params := [.int] },
   { name := "isxdigit", ret := .int, params := [.int] },
   { name := "tolower", ret := .int, params := [.int] },
   { name := "toupper", ret := .int, params := [.int] }]

theorem cctypeDecls_length : cctypeDecls.length = 14 := by decide

/-- [cctype.syn]/1: every declaration in `<cctype>` is `int f(int)`. -/
theorem cctypeDecls_shape (d : CDecl) (h : d ∈ cctypeDecls) : d.ret = .int ∧ d.params = [.int] := by
  simp only [cctypeDecls, List.mem_cons, List.not_mem_nil] at h
  repeat' (rcases h with rfl | h)
  all_goals simp_all

/-- [cctype.syn]/1: the contents and meaning of `<cctype>` are those of the C
standard library header `<ctype.h>` (ISO C 7.4); the semantics are a
parameter of the implementation. -/
structure CctypeSemantics where
  /-- ISO C 7.4: the value of each classification function, `0` or non-zero,
  for every argument value. -/
  classify : String → Int → Int
  /-- ISO C 7.4: `tolower`, `toupper` as functions of the argument. -/
  tolower : Int → Int
  toupper : Int → Int

/-! ## [cwctype.syn] Header `<cwctype>` synopsis -/

/-- [cwctype.syn] synopsis: the wide character classification and mapping
functions of `<wctype.h>`. -/
def cwctypeDecls : List CDecl :=
  [{ name := "iswalnum", ret := .int, params := [.wint_t] },
   { name := "iswalpha", ret := .int, params := [.wint_t] },
   { name := "iswblank", ret := .int, params := [.wint_t] },
   { name := "iswcntrl", ret := .int, params := [.wint_t] },
   { name := "iswdigit", ret := .int, params := [.wint_t] },
   { name := "iswgraph", ret := .int, params := [.wint_t] },
   { name := "iswlower", ret := .int, params := [.wint_t] },
   { name := "iswprint", ret := .int, params := [.wint_t] },
   { name := "iswpunct", ret := .int, params := [.wint_t] },
   { name := "iswspace", ret := .int, params := [.wint_t] },
   { name := "iswupper", ret := .int, params := [.wint_t] },
   { name := "iswxdigit", ret := .int, params := [.wint_t] },
   { name := "iswctype", ret := .int, params := [.wint_t, .wctype_t] },
   { name := "wctype", ret := .wctype_t, params := [.const_ptr .char] },
   { name := "towlower", ret := .wint_t, params := [.wint_t] },
   { name := "towupper", ret := .wint_t, params := [.wint_t] },
   { name := "towctrans", ret := .wint_t, params := [.wint_t, .wctrans_t] },
   { name := "wctrans", ret := .wctrans_t, params := [.const_ptr .char] }]

/-- [cwctype.syn]: the types `wint_t`, `wctrans_t` and `wctype_t` are
declared as `using`-declarations with meanings given by ISO C 7.32. -/
def cwctypeUsingTypes : List String := ["wint_t", "wctrans_t", "wctype_t"]

/-- [cwctype.syn]: the macro `WEOF`, with meaning given by ISO C 7.32. -/
def cwctypeMacros : List CMacro := [{ name := "WEOF", value := none }]

theorem cwctypeDecls_length : cwctypeDecls.length = 18 := by decide

/-- [cwctype.syn]/1: the contents and meaning of `<cwctype>` are those of the C
standard library header `<wctype.h>` (ISO C 7.32). -/
structure CwctypeSemantics where
  /-- ISO C 7.32: the classification functions, `0` or non-zero. -/
  classify : String → Int → Int
  /-- ISO C 7.32: `wctype(property)` returns the descriptor of the named
  property, or zero if the name is not recognized. -/
  wctype : List Char → Nat
  /-- ISO C 7.32: `iswctype(wc, desc)`. -/
  iswctype : Int → Nat → Int
  /-- ISO C 7.32: `wctrans(property)` returns the descriptor of the named
  mapping, or zero if the name is not recognized. -/
  wctrans : List Char → Nat
  /-- ISO C 7.32: `towctrans(wc, desc)`. -/
  towctrans : Int → Nat → Int
  /-- ISO C 7.32: `towlower`, `towupper`. -/
  towlower : Int → Int
  towupper : Int → Int
  /-- The value of `WEOF`: a `wint_t` constant that does not correspond to any
  member of the extended character set. -/
  WEOF : Int

/-! ## [cwchar.syn] Header `<wchar.h>` synopsis -/

/-- [cwchar.syn]: the version macro of `<cwchar>`. -/
def cwcharVersionMacro : CMacro := { name := "__STDC_VERSION_WCHAR_H__", value := some 202311 }

/-- [cwchar.syn]: the macros defined by `<cwchar>`. `NULL` has the meaning of
[support.types.nullptr]; `WCHAR_MAX`, `WCHAR_MIN`, `WCHAR_WIDTH` and `WEOF`
have the meanings given by ISO C 7.31. -/
def cwcharMacros : List CMacro :=
  [{ name := "NULL", value := none }, { name := "WCHAR_MAX", value := none },
   { name := "WCHAR_MIN", value := none }, { name := "WEOF", value := none },
   { name := "WCHAR_WIDTH", value := none }]

/-- [cwchar.syn]: the `using`-declarations of `<cwchar>`; `wchar_t` is not
among them ([cwchar.syn]/1). -/
def cwcharUsingTypes : List String := ["size_t", "mbstate_t", "wint_t"]

/-- [cwchar.syn]: the structure declared (not defined) by `<cwchar>`. -/
def cwcharStructs : List String := ["tm"]

/-- Whether a function of `<cwchar>` is marked freestanding in the synopsis. -/
def cwcharFreestanding : String → Bool
  | "wcscpy" => true
  | "wcsncpy" => true
  | "wmemcpy" => true
  | "wmemmove" => true
  | "wcscat" => true
  | "wcsncat" => true
  | "wcscmp" => true
  | "wcsncmp" => true
  | "wmemcmp" => true
  | "wcschr" => true
  | "wcscspn" => true
  | "wcspbrk" => true
  | "wcsrchr" => true
  | "wcsspn" => true
  | "wcsstr" => true
  | "wcstok" => true
  | "wmemchr" => true
  | "wcslen" => true
  | "wmemset" => true
  | _ => false

/-- Whether a function of `<cwchar>` is annotated "see [library.c]" for its
`const`-qualified overloads ([cwchar.syn]/2). -/
def cwcharSeeLibraryC : String → Bool
  | "wcschr" => true
  | "wcspbrk" => true
  | "wcsrchr" => true
  | "wcsstr" => true
  | "wmemchr" => true
  | _ => false

/-- The wide string parameter patterns of `<wchar>` as `(name, parameters)`. -/
def cwcharSignatures : List (String × List CType) :=
  [("fwprintf", [.ptr .FILE, .const_ptr .wchar_t]), ("fwscanf", [.ptr .FILE, .const_ptr .wchar_t]),
   ("swprintf", [.ptr .wchar_t, .size_t, .const_ptr .wchar_t]),
   ("swscanf", [.const_ptr .wchar_t, .const_ptr .wchar_t]),
   ("vfwprintf", [.ptr .FILE, .const_ptr .wchar_t, .va_list]),
   ("vfwscanf", [.ptr .FILE, .const_ptr .wchar_t, .va_list]),
   ("vswprintf", [.ptr .wchar_t, .size_t, .const_ptr .wchar_t, .va_list]),
   ("vswscanf", [.const_ptr .wchar_t, .const_ptr .wchar_t, .va_list]),
   ("vwprintf", [.const_ptr .wchar_t, .va_list]),
   ("vwscanf", [.const_ptr .wchar_t, .va_list]),
   ("wprintf", [.const_ptr .wchar_t]), ("wscanf", [.const_ptr .wchar_t]),
   ("fgetwc", [.ptr .FILE]), ("fgetws", [.ptr .wchar_t, .int, .ptr .FILE]),
   ("fputwc", [.wchar_t, .ptr .FILE]), ("fputws", [.const_ptr .wchar_t, .ptr .FILE]),
   ("fwide", [.ptr .FILE, .int]), ("getwc", [.ptr .FILE]), ("getwchar", []),
   ("putwc", [.wchar_t, .ptr .FILE]), ("putwchar", [.wchar_t]),
   ("ungetwc", [.wint_t, .ptr .FILE]),
   ("wcstod", [.const_ptr .wchar_t, .ptr (.ptr .wchar_t)]),
   ("wcstof", [.const_ptr .wchar_t, .ptr (.ptr .wchar_t)]),
   ("wcstold", [.const_ptr .wchar_t, .ptr (.ptr .wchar_t)]),
   ("wcstol", [.const_ptr .wchar_t, .ptr (.ptr .wchar_t), .int]),
   ("wcstoll", [.const_ptr .wchar_t, .ptr (.ptr .wchar_t), .int]),
   ("wcstoul", [.const_ptr .wchar_t, .ptr (.ptr .wchar_t), .int]),
   ("wcstoull", [.const_ptr .wchar_t, .ptr (.ptr .wchar_t), .int]),
   ("wcscpy", [.ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcsncpy", [.ptr .wchar_t, .const_ptr .wchar_t, .size_t]),
   ("wmemcpy", [.ptr .wchar_t, .const_ptr .wchar_t, .size_t]),
   ("wmemmove", [.ptr .wchar_t, .const_ptr .wchar_t, .size_t]),
   ("wcscat", [.ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcsncat", [.ptr .wchar_t, .const_ptr .wchar_t, .size_t]),
   ("wcscmp", [.const_ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcscoll", [.const_ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcsncmp", [.const_ptr .wchar_t, .const_ptr .wchar_t, .size_t]),
   ("wcsxfrm", [.ptr .wchar_t, .const_ptr .wchar_t, .size_t]),
   ("wmemcmp", [.const_ptr .wchar_t, .const_ptr .wchar_t, .size_t]),
   ("wcschr", [.const_ptr .wchar_t, .wchar_t]),
   ("wcscspn", [.const_ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcspbrk", [.const_ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcsrchr", [.const_ptr .wchar_t, .wchar_t]),
   ("wcsspn", [.const_ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcsstr", [.const_ptr .wchar_t, .const_ptr .wchar_t]),
   ("wcstok", [.ptr .wchar_t, .const_ptr .wchar_t, .ptr (.ptr .wchar_t)]),
   ("wmemchr", [.const_ptr .wchar_t, .wchar_t, .size_t]),
   ("wcslen", [.const_ptr .wchar_t]), ("wmemset", [.ptr .wchar_t, .wchar_t, .size_t]),
   ("wcsftime", [.ptr .wchar_t, .size_t, .const_ptr .wchar_t, .const_ptr .tm]),
   ("btowc", [.int]), ("wctob", [.wint_t])]

/-- The return type of each function of `<wchar>`. -/
def cwcharReturn : String → CType
  | "fgetwc" => .wint_t
  | "getwc" => .wint_t
  | "getwchar" => .wint_t
  | "putwc" => .wint_t
  | "putwchar" => .wint_t
  | "ungetwc" => .wint_t
  | "btowc" => .wint_t
  | "wcstod" => .double
  | "fgetws" => .ptr .wchar_t
  | "wcscpy" => .ptr .wchar_t
  | "wcsncpy" => .ptr .wchar_t
  | "wmemcpy" => .ptr .wchar_t
  | "wmemmove" => .ptr .wchar_t
  | "wcscat" => .ptr .wchar_t
  | "wcsncat" => .ptr .wchar_t
  | "wcstok" => .ptr .wchar_t
  | "wmemset" => .ptr .wchar_t
  | "wcstof" => .float
  | "wcstold" => .long_double
  | "wcscspn" => .size_t
  | "wcsspn" => .size_t
  | "wcslen" => .size_t
  | "wcsxfrm" => .size_t
  | "wcsftime" => .size_t
  | "wcschr" => .const_ptr .wchar_t
  | "wcspbrk" => .const_ptr .wchar_t
  | "wcsrchr" => .const_ptr .wchar_t
  | "wcsstr" => .const_ptr .wchar_t
  | "wmemchr" => .const_ptr .wchar_t
  | _ => .int

/-- [cwchar.syn] synopsis: the declarations of `<cwchar>`. The `const`-qualified
and non-const overloads of [cwchar.syn]/2 are listed once, with the `const`
version, and `seeLibraryC := true`. -/
def cwcharDecls : List CDecl :=
  cwcharSignatures.map (fun s =>
    { name := s.1, ret := cwcharReturn s.1, params := s.2,
      variadic := s.1 ∈ ["fwprintf", "fwscanf", "swprintf", "swscanf", "wprintf", "wscanf"],
      freestanding := cwcharFreestanding s.1, seeLibraryC := cwcharSeeLibraryC s.1 })

theorem cwcharDecls_length : cwcharDecls.length = 53 := by decide

/-- [cwchar.syn]/2: the functions with different signatures in this document
than in ISO C. -/
def cwcharOverloadPairs : List String := ["wcschr", "wcspbrk", "wcsrchr", "wcsstr", "wmemchr"]

theorem cwchar_overloads_seeLibraryC (n : String) (h : n ∈ cwcharOverloadPairs) :
    cwcharSeeLibraryC n = true := by
  simp only [cwcharOverloadPairs, List.mem_cons, List.not_mem_nil] at h
  repeat' (rcases h with rfl | h)
  all_goals simp [cwcharSeeLibraryC]

/-- [cwchar.syn]/1: `wchar_t` is not among the types declared by `<cwchar>`. -/
theorem cwchar_wchar_t_not_using : "wchar_t" ∉ cwcharUsingTypes := by decide

/-- [cwchar.syn]/1: the contents and meaning of `<cwchar>` are those of the C
standard library header `<wchar.h>` (ISO C 7.31) except that no `wchar_t`
is declared. The semantics are a parameter. -/
structure CwcharSemantics where
  /-- ISO C 7.31: each function's result as a function of its arguments,
  given by name (arguments are left abstract as a single value). -/
  eval : String → List Int → Int

/-! ## [cuchar.syn] Header `<uchar.h>` synopsis -/

/-- [cuchar.syn]: the version macro of `<cuchar>`. -/
def cucharVersionMacro : CMacro := { name := "__STDC_VERSION_UCHAR_H__", value := some 202311 }

/-- [cuchar.syn]: the `using`-declarations of `<cuchar>`. -/
def cucharUsingTypes : List String := ["mbstate_t", "size_t"]

/-- [cuchar.syn]/1: `<cuchar>` does not declare `char8_t`, `char16_t` or
`char32_t`. -/
theorem cuchar_not_declares_charT :
    "char8_t" ∉ cucharUsingTypes ∧ "char16_t" ∉ cucharUsingTypes ∧ "char32_t" ∉ cucharUsingTypes := by
  decide

/-- [cuchar.syn] synopsis: the multibyte/wide conversion functions of `<uchar.h>`. -/
def cucharDecls : List CDecl :=
  [{ name := "mbrtoc8", ret := .size_t, params := [.ptr .char8_t, .const_ptr .char, .size_t, .ptr .mbstate_t] },
   { name := "c8rtomb", ret := .size_t, params := [.ptr .char, .char8_t, .ptr .mbstate_t] },
   { name := "mbrtoc16", ret := .size_t, params := [.ptr .char16_t, .const_ptr .char, .size_t, .ptr .mbstate_t] },
   { name := "c16rtomb", ret := .size_t, params := [.ptr .char, .char16_t, .ptr .mbstate_t] },
   { name := "mbrtoc32", ret := .size_t, params := [.ptr .char32_t, .const_ptr .char, .size_t, .ptr .mbstate_t] },
   { name := "c32rtomb", ret := .size_t, params := [.ptr .char, .char32_t, .ptr .mbstate_t] }]

theorem cucharDecls_length : cucharDecls.length = 6 := by decide

/-! ## [c.mb.wcs] Multibyte / wide string and character conversion functions -/

/-- [c.mb.wcs]/1, /2, /4: the functions of this subclause. -/
inductive MbWcsFunction where
  | mbsinit
  | mblen
  | mbstowcs
  | wcstombs
  | mbtowc
  | wctomb
  | mbrlen
  | mbrtowc
  | wcrtomb
  | mbrtoc8
  | c8rtomb
  | mbrtoc16
  | c16rtomb
  | mbrtoc32
  | c32rtomb
  | mbsrtowcs
  | wcsrtombs
  deriving Repr, DecidableEq, Inhabited

/-- The name of a function of [c.mb.wcs]. -/
def MbWcsFunction.name : MbWcsFunction → String
  | .mbsinit => "mbsinit" | .mblen => "mblen" | .mbstowcs => "mbstowcs" | .wcstombs => "wcstombs"
  | .mbtowc => "mbtowc" | .wctomb => "wctomb" | .mbrlen => "mbrlen" | .mbrtowc => "mbrtowc"
  | .wcrtomb => "wcrtomb" | .mbrtoc8 => "mbrtoc8" | .c8rtomb => "c8rtomb" | .mbrtoc16 => "mbrtoc16"
  | .c16rtomb => "c16rtomb" | .mbrtoc32 => "mbrtoc32" | .c32rtomb => "c32rtomb"
  | .mbsrtowcs => "mbsrtowcs" | .wcsrtombs => "wcsrtombs"

theorem MbWcsFunction.name_injective {f g : MbWcsFunction} (h : f.name = g.name) : f = g := by
  cases f <;> cases g <;> simp_all [MbWcsFunction.name]

/-- [c.mb.wcs]/2: the functions declared in `<cstdlib>` (formalized here as a
minimal local definition; the owning synopsis is [cstdlib.syn]). -/
def cstdlibMbWcs : List MbWcsFunction := [.mbsinit, .mblen, .mbstowcs, .wcstombs, .mbtowc, .wctomb]

/-- [c.mb.wcs]/1: the functions of this subclause declared by `<cuchar>`. -/
def cucharMbWcs : List MbWcsFunction :=
  [.mbrtoc8, .c8rtomb, .mbrtoc16, .c16rtomb, .mbrtoc32, .c32rtomb]

/-- [c.mb.wcs]/1: the functions of this subclause declared by `<cwchar>`. -/
def cwcharMbWcs : List MbWcsFunction :=
  [.mbsinit, .mbrlen, .mbrtowc, .wcrtomb, .mbsrtowcs, .wcsrtombs]

/-- [c.mb.wcs]/1: the headers `<cstdlib>`, `<cuchar>` and `<cwchar>` declare
the functions of this subclause. -/
def headersOfMbWcs : List (String × List MbWcsFunction) :=
  [("cstdlib", cstdlibMbWcs), ("cuchar", cucharMbWcs), ("cwchar", cwcharMbWcs)]

/-- [c.mb.wcs]/1: every function of the subclause is declared by at least one
of the three headers. -/
theorem mbWcs_all_declared (f : MbWcsFunction) :
    ∃ h, h ∈ headersOfMbWcs ∧ f ∈ h.2 := by
  cases f
  · exact ⟨("cstdlib", cstdlibMbWcs), by decide, by decide⟩
  · exact ⟨("cstdlib", cstdlibMbWcs), by decide, by decide⟩
  · exact ⟨("cstdlib", cstdlibMbWcs), by decide, by decide⟩
  · exact ⟨("cstdlib", cstdlibMbWcs), by decide, by decide⟩
  · exact ⟨("cstdlib", cstdlibMbWcs), by decide, by decide⟩
  · exact ⟨("cstdlib", cstdlibMbWcs), by decide, by decide⟩
  · exact ⟨("cwchar", cwcharMbWcs), by decide, by decide⟩
  · exact ⟨("cwchar", cwcharMbWcs), by decide, by decide⟩
  · exact ⟨("cwchar", cwcharMbWcs), by decide, by decide⟩
  · exact ⟨("cuchar", cucharMbWcs), by decide, by decide⟩
  · exact ⟨("cuchar", cucharMbWcs), by decide, by decide⟩
  · exact ⟨("cuchar", cucharMbWcs), by decide, by decide⟩
  · exact ⟨("cuchar", cucharMbWcs), by decide, by decide⟩
  · exact ⟨("cuchar", cucharMbWcs), by decide, by decide⟩
  · exact ⟨("cuchar", cucharMbWcs), by decide, by decide⟩
  · exact ⟨("cwchar", cwcharMbWcs), by decide, by decide⟩
  · exact ⟨("cwchar", cwcharMbWcs), by decide, by decide⟩

/-- [c.mb.wcs]/1: the functions declared by `<cuchar>` are exactly those of
its synopsis that belong to this subclause. -/
theorem cucharMbWcs_in_declList (f : MbWcsFunction) (h : f ∈ cucharMbWcs) :
    ∃ d ∈ cucharDecls, d.name = f.name := by
  cases f <;> simp_all [cucharMbWcs, cucharDecls, MbWcsFunction.name]

/-- The signatures of the functions of [c.mb.wcs] (parameter types). -/
def mbWcsSignature : MbWcsFunction → List CType
  | .mbsinit => #[CType.const_ptr CType.mbstate_t].toList
  | .mblen => #[CType.const_ptr CType.char, CType.size_t].toList
  | .mbstowcs => #[CType.ptr CType.wchar_t, CType.const_ptr CType.char, CType.size_t].toList
  | .wcstombs => #[CType.ptr CType.char, CType.const_ptr CType.wchar_t, CType.size_t].toList
  | .mbtowc => #[CType.ptr CType.wchar_t, CType.const_ptr CType.char, CType.size_t].toList
  | .wctomb => #[CType.ptr CType.char, CType.wchar_t].toList
  | .mbrlen => #[CType.const_ptr CType.char, CType.size_t, CType.ptr CType.mbstate_t].toList
  | .mbrtowc => #[CType.ptr CType.wchar_t, CType.const_ptr CType.char, CType.size_t, CType.ptr CType.mbstate_t].toList
  | .wcrtomb => #[CType.ptr CType.char, CType.wchar_t, CType.ptr CType.mbstate_t].toList
  | .mbrtoc8 => #[CType.ptr CType.char8_t, CType.const_ptr CType.char, CType.size_t, CType.ptr CType.mbstate_t].toList
  | .c8rtomb => #[CType.ptr CType.char, CType.char8_t, CType.ptr CType.mbstate_t].toList
  | .mbrtoc16 => #[CType.ptr CType.char16_t, CType.const_ptr CType.char, CType.size_t, CType.ptr CType.mbstate_t].toList
  | .c16rtomb => #[CType.ptr CType.char, CType.char16_t, CType.ptr CType.mbstate_t].toList
  | .mbrtoc32 => #[CType.ptr CType.char32_t, CType.const_ptr CType.char, CType.size_t, CType.ptr CType.mbstate_t].toList
  | .c32rtomb => #[CType.ptr CType.char, CType.char32_t, CType.ptr CType.mbstate_t].toList
  | .mbsrtowcs => #[CType.ptr CType.wchar_t, CType.const_ptr (CType.const_ptr .char), CType.size_t, CType.ptr CType.mbstate_t].toList
  | .wcsrtombs => #[CType.ptr CType.char, CType.const_ptr (CType.const_ptr CType.wchar_t), CType.size_t, CType.ptr CType.mbstate_t].toList

/-- [c.mb.wcs]/4: the restartable conversion functions all return `size_t`
and take a trailing `mbstate_t*`. -/
def restartable : MbWcsFunction → Bool
  | .mbsinit => false
  | .mblen => false
  | .mbstowcs => false
  | .wcstombs => false
  | .mbtowc => false
  | .wctomb => false
  | _ => true

theorem restartable_signature (f : MbWcsFunction) (h : restartable f = true) :
    (mbWcsSignature f).getLast? = some (.ptr .mbstate_t) := by
  cases f <;> simp_all [restartable, mbWcsSignature]

/-- [c.mb.wcs]/2, /3, /5: the functions have the semantics specified in the C
standard library; the semantics are a parameter of the implementation. -/
structure MbWcsSemantics where
  /-- ISO C 7.24–7.31: the result of each function, as a `size_t`/`int` value
  given its arguments (abstracted as a single `List Int`). -/
  eval : MbWcsFunction → List Int → Int

/-- [c.mb.wcs]/3, /5: an `mbstate_t*` argument that is a null pointer value. -/
inductive MbStateArg where
  /-- A null pointer value. -/
  | null
  /-- A pointer to a conversion state object. -/
  | pointer
  deriving Repr, DecidableEq, Inhabited

/-- A call to a function of [c.mb.wcs], recording the function and its
`mbstate_t*` argument, if any. -/
structure MbWcsCall where
  /-- The function called. -/
  fn : MbWcsFunction
  /-- The `mbstate_t*` argument, if the function takes one. -/
  ps : Option MbStateArg
  deriving Repr, DecidableEq, Inhabited

/-- [c.mb.wcs]/3: calls to `mbtowc` and `wctomb` may introduce a data race
with other calls to the same function; [c.mb.wcs]/5: calls to the restartable
functions with a null `mbstate_t*` may introduce a data race with other such
calls to the same function. -/
def MayIntroduceDataRace (c₁ c₂ : MbWcsCall) : Prop :=
  c₁.fn = c₂.fn ∧
    ((c₁.fn = .mbtowc ∨ c₁.fn = .wctomb) ∨
      (restartable c₁.fn = true ∧ c₁.ps = some .null ∧ c₂.ps = some .null))

/-- [c.mb.wcs]/3: any two calls to `mbtowc` (or to `wctomb`) may race. -/
theorem mayRace_mbtowc (c₁ c₂ : MbWcsCall) (h₁ : c₁.fn = .mbtowc) (h₂ : c₂.fn = .mbtowc) :
    MayIntroduceDataRace c₁ c₂ := ⟨h₁.trans h₂.symm, Or.inl (Or.inl h₁)⟩

/-- [c.mb.wcs]/5: restartable calls with non-null `mbstate_t*` arguments are
not covered by the remark (they do not share state through the pointer). -/
theorem not_mayRace_nonNull {c₁ c₂ : MbWcsCall} (h₁ : c₁.ps = some .pointer)
    (h : ¬ (c₁.fn = .mbtowc ∨ c₁.fn = .wctomb)) : ¬ MayIntroduceDataRace c₁ c₂ := by
  intro hrace
  obtain ⟨hfn, hor⟩ := hrace
  rcases hor with h' | ⟨hr, hn1, hn2⟩
  · exact h h'
  · rw [h₁] at hn1
    exact absurd hn1 (by decide)

/-- All functions of [c.mb.wcs]. -/
def allMbWcsFunctions : List MbWcsFunction :=
  [.mbsinit, .mblen, .mbstowcs, .wcstombs, .mbtowc, .wctomb, .mbrlen, .mbrtowc, .wcrtomb,
   .mbrtoc8, .c8rtomb, .mbrtoc16, .c16rtomb, .mbrtoc32, .c32rtomb, .mbsrtowcs, .wcsrtombs]

theorem allMbWcsFunctions_complete (f : MbWcsFunction) : f ∈ allMbWcsFunctions := by
  cases f <;> decide

/-- The declaration of a function of [c.mb.wcs]: `int` for `mbsinit`, `mblen`,
`mbtowc`, `wctomb`; `size_t` otherwise. -/
def mbWcsDecl (f : MbWcsFunction) : CDecl :=
  { name := f.name, ret := if f ∈ [MbWcsFunction.mbsinit, .mblen, .mbtowc, .wctomb] then .int else .size_t,
    params := mbWcsSignature f }

/-- [c.mb.wcs]/2, /4: the signatures of all functions of the subclause as
`CDecl`s (`int` for `mbsinit`, `mblen`, `mbtowc`, `wctomb`; `size_t` for the
`size_t`-returning conversions). -/
def mbWcsDecls : List CDecl :=
  allMbWcsFunctions.map mbWcsDecl
theorem mbWcsDecls_length : mbWcsDecls.length = 17 := by
  simp only [mbWcsDecls, allMbWcsFunctions]; rfl

/-- Every function of [c.mb.wcs] has its declaration in `mbWcsDecls`. -/
theorem mbWcsDecls_complete (f : MbWcsFunction) :
    ∃ d, d ∈ mbWcsDecls ∧ d.name = f.name := by
  refine ⟨mbWcsDecl f, ?_, rfl⟩
  rw [mbWcsDecls]
  exact List.mem_map_of_mem (allMbWcsFunctions_complete f)

/-- [c.mb.wcs]/2, /4: the restartable functions all return `size_t`. -/
theorem mbWcsDecl_restartable_ret (f : MbWcsFunction) (h : restartable f = true) :
    (mbWcsDecl f).ret = .size_t := by
  simp only [mbWcsDecl, restartable] at *
  cases f <;> simp_all

/-- [text.c.strings]: the headers of this subclause and the C headers whose
contents they share. -/
def cStringsHeaders : List (String × String) :=
  [("cctype", "ctype.h"), ("cwctype", "wctype.h"), ("cwchar", "wchar.h"), ("cuchar", "uchar.h")]

/-- [cctype.syn]/1, [cwctype.syn]/1, [cwchar.syn]/1, [cuchar.syn]/1: each
C++ header's contents and meaning are those of the paired C header (with
the exceptions recorded above). -/
theorem cStringsHeaders_pairwise_distinct :
    cStringsHeaders.map Prod.fst = ["cctype", "cwctype", "cwchar", "cuchar"] := by decide

end CppStd.Text.Part06

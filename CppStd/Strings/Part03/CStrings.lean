import CppStd.Strings.Part03.Basic

/-!
# [c.strings] / [cstring.syn] Header `<cstring>` synopsis
-/

namespace CppStd.Strings.Part03

/-- Whether a declaration in the synopsis is available in a freestanding
implementation ([implementation.compliance]). -/
inductive Linkage where
  /-- Marked `// freestanding` in the synopsis. -/
  | freestanding
  /-- Not marked: hosted only. -/
  | hosted
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of the `<cstring>` synopsis. -/
structure CDeclaration where
  /-- e.g. `"memcpy"`. -/
  name : String
  /-- Freestanding availability. -/
  linkage : Linkage
  /-- Carries a `// see \ref{library.c}` annotation (the C signature is
  retained). -/
  seeLibraryC : Bool
  deriving Repr, DecidableEq

/-- The contents of namespace `std` in `<cstring>` ([cstring.syn]). -/
def cstringSynopsis : List CDeclaration :=
  [ { name := "memcpy", linkage := .freestanding, seeLibraryC := false }
  , { name := "memccpy", linkage := .freestanding, seeLibraryC := false }
  , { name := "memmove", linkage := .freestanding, seeLibraryC := false }
  , { name := "strcpy", linkage := .freestanding, seeLibraryC := false }
  , { name := "strncpy", linkage := .freestanding, seeLibraryC := false }
  , { name := "strdup", linkage := .hosted, seeLibraryC := false }
  , { name := "strndup", linkage := .hosted, seeLibraryC := false }
  , { name := "strcat", linkage := .freestanding, seeLibraryC := false }
  , { name := "strncat", linkage := .freestanding, seeLibraryC := false }
  , { name := "memcmp", linkage := .freestanding, seeLibraryC := false }
  , { name := "strcmp", linkage := .freestanding, seeLibraryC := false }
  , { name := "strcoll", linkage := .hosted, seeLibraryC := false }
  , { name := "strncmp", linkage := .freestanding, seeLibraryC := false }
  , { name := "strxfrm", linkage := .hosted, seeLibraryC := false }
  , { name := "memchr", linkage := .freestanding, seeLibraryC := true }
  , { name := "memchr", linkage := .freestanding, seeLibraryC := true }
  , { name := "strchr", linkage := .freestanding, seeLibraryC := true }
  , { name := "strchr", linkage := .freestanding, seeLibraryC := true }
  , { name := "strcspn", linkage := .freestanding, seeLibraryC := false }
  , { name := "strpbrk", linkage := .freestanding, seeLibraryC := true }
  , { name := "strpbrk", linkage := .freestanding, seeLibraryC := true }
  , { name := "strrchr", linkage := .freestanding, seeLibraryC := true }
  , { name := "strrchr", linkage := .freestanding, seeLibraryC := true }
  , { name := "strspn", linkage := .freestanding, seeLibraryC := false }
  , { name := "strstr", linkage := .freestanding, seeLibraryC := true }
  , { name := "strstr", linkage := .freestanding, seeLibraryC := true }
  , { name := "strtok", linkage := .hosted, seeLibraryC := false }
  , { name := "memset", linkage := .freestanding, seeLibraryC := false }
  , { name := "memset_explicit", linkage := .freestanding, seeLibraryC := false }
  , { name := "strerror", linkage := .hosted, seeLibraryC := false }
  , { name := "strlen", linkage := .freestanding, seeLibraryC := false } ]

/-- The `std::size_t` alias of the synopsis. -/
def cstringSizeT : String := "size_t"

/-- The macro `__STDC_VERSION_STRING_H__` has the value `202311L`. -/
def STDC_VERSION_STRING_H : Nat := 202311

/-- The macro `NULL` ([support.types.nullptr]). -/
def NULL_macro : String := "NULL"

#guard cstringSynopsis.length = 31
#guard (cstringSynopsis.filter (fun d => d.linkage == .freestanding)).length = 25
#guard (cstringSynopsis.filter (fun d => d.linkage == .hosted)).map CDeclaration.name =
  ["strdup", "strndup", "strcoll", "strxfrm", "strtok", "strerror"]
#guard (cstringSynopsis.filter (fun d => d.seeLibraryC)).map CDeclaration.name =
  ["memchr", "memchr", "strchr", "strchr", "strpbrk", "strpbrk", "strrchr", "strrchr", "strstr", "strstr"]

/-- [cstring.syn]/2: "The contents and meaning of the header `<cstring>` are
the same as the C standard library header `<string.h>`." -/
def cstringSameAsCHeader : Prop := cstringSynopsis.length = 31

/-- [cstring.syn]/3: "The functions `strerror` and `strtok` are not required
to avoid data races" ([res.on.data.races]). -/
def notRequiredToAvoidDataRaces (name : String) : Bool := name == "strerror" || name == "strtok"

theorem notRequiredToAvoidDataRaces_iff (name : String) :
    notRequiredToAvoidDataRaces name = true ↔ name = "strerror" ∨ name = "strtok" := by
  simp [notRequiredToAvoidDataRaces]

/-- [support.signal]: a function that may be called from a signal handler. -/
def SignalSafe (name : String) : Prop := name = "memcpy" ∨ name = "memmove"

/-- [cstring.syn]/4: `memcpy` and `memmove` are signal-safe. -/
theorem memcpy_memmove_signal_safe : SignalSafe "memcpy" ∧ SignalSafe "memmove" := ⟨Or.inl rfl, Or.inr rfl⟩

/-- [intro.object]: each of `memcpy`/`memmove` implicitly creates objects
in the destination region of storage immediately prior to copying the
sequence of characters, and returns a pointer to a suitable created
object, if any, otherwise the value of the first parameter. -/
inductive ImplicitObjectResult where
  /-- Returns a pointer to a suitable created object. -/
  | created (ptr : Nat)
  /-- Returns the value of the first parameter. -/
  | firstParameter (ptr : Nat)
  deriving Repr, DecidableEq

/-- The creation step happens immediately prior to copying. -/
structure CopyStep where
  /-- Objects created in the destination region first. -/
  createObjects : Bool
  /-- Then the sequence of characters is copied. -/
  copyCharacters : Bool
  deriving Repr, DecidableEq

/-- `[intro.object]` order: creation precedes copying. -/
def CopyStep.valid (c : CopyStep) : Prop := c.createObjects = true ∧ c.copyCharacters = true

/-- The returned pointer of `memcpy`/`memmove`. -/
def copyReturn (suitable : Option Nat) (first : Nat) : ImplicitObjectResult :=
  match suitable with
  | some p => .created p
  | none => .firstParameter first

theorem copyReturn_created (p first : Nat) : copyReturn (some p) first = .created p := rfl
theorem copyReturn_first (first : Nat) : copyReturn none first = .firstParameter first := rfl

/-- [cstring.syn]/5 (note): `strchr`, `strpbrk`, `strrchr`, `strstr` and
`memchr` have different signatures in this document than in the C standard
library (two overloads each instead of one) but the same behavior
([library.c]). -/
def differentlyDeclared : List String := ["strchr", "strpbrk", "strrchr", "strstr", "memchr"]

theorem differentlyDeclared_count (name : String)
    (h : name ∈ differentlyDeclared) :
    (cstringSynopsis.filter (fun d => d.name == name)).length = 2 := by
  simp only [differentlyDeclared, List.mem_cons] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | h <;> first
  | simp at h
  | simp [cstringSynopsis]

/-- Every declaration annotated `see \ref{library.c}` is one of them. -/
theorem seeLibraryC_mem (d : CDeclaration) (h : d ∈ cstringSynopsis) (hc : d.seeLibraryC = true) :
    d.name ∈ (cstringSynopsis.filter (fun d => d.seeLibraryC)).map CDeclaration.name :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨h, hc⟩)

#guard ((cstringSynopsis.filter (fun d => d.seeLibraryC)).map CDeclaration.name).all
  (fun n => differentlyDeclared.contains n)
#guard differentlyDeclared.length = 5

end CppStd.Strings.Part03

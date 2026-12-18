import CppStd.Core

/-!
# C standard library headers as parameters ([support.c.headers], [library.c])

Several headers of this clause are specified as "the same as" a C standard
library header, up to listed exceptions. The C standard library is an
external standard, so each such header is a parameter: the set of declarations
it provides, together with the meaning of each. The draft's rules about the
`<c…>` header are then predicates on that parameter.
-/

namespace CppStd.Support.Part01

/-- Kind of a declaration a header makes. -/
inductive CDeclKind where
  | type /- `typedef` or `using` -/ | macro | function
  deriving Repr, DecidableEq, Inhabited

/-- A declaration (by spelling) in a header. -/
structure CDecl where
  kind : CDeclKind
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- A C standard library header: the declarations it contains and the meaning
(object type, macro replacement, function semantics) of each. Declarations not
contained have no meaning. -/
structure CHeader (μ : Type) where
  decls : List CDecl
  meaning : CDecl → Option μ
  /-- Only contained declarations have a meaning. -/
  meaning_dom : ∀ d, (meaning d).isSome → d ∈ decls

/-- The header declares a type with this name. -/
def CHeader.declaresType (h : CHeader μ) (n : String) : Prop := ⟨.type, n⟩ ∈ h.decls
/-- The header defines a macro with this name. -/
def CHeader.definesMacro (h : CHeader μ) (n : String) : Prop := ⟨.macro, n⟩ ∈ h.decls
/-- The header declares a function with this name. -/
def CHeader.declaresFunction (h : CHeader μ) (n : String) : Prop := ⟨.function, n⟩ ∈ h.decls

namespace CDecl

def ofTypes (ns : List String) : List CDecl := ns.map (⟨.type, ·⟩)
def ofMacros (ns : List String) : List CDecl := ns.map (⟨.macro, ·⟩)
def ofFunctions (ns : List String) : List CDecl := ns.map (⟨.function, ·⟩)

end CDecl

/-- `h₂` has the same contents as `h₁` minus the removed declarations, plus
`added`: "contents and meaning are the same ... except that ..." ([cstddef.syn]/1,
[cstdlib.syn]/1, [climits.syn]/1, [cfloat.syn]/1, [cstdint.syn]/2). -/
def CHeader.sameExcept (h₁ h₂ : CHeader μ) (removedTypes removedMacros : List String)
    (added : List CDecl) : Prop :=
  (∀ n, h₂.declaresType n ↔ (h₁.declaresType n ∧ n ∉ removedTypes) ∨ ⟨.type, n⟩ ∈ added) ∧
  (∀ n, h₂.definesMacro n ↔ (h₁.definesMacro n ∧ n ∉ removedMacros) ∨ ⟨.macro, n⟩ ∈ added) ∧
  (∀ n, h₂.declaresFunction n ↔ h₁.declaresFunction n ∨ ⟨.function, n⟩ ∈ added)

/-- The two headers give the same meaning to every shared declaration
("and meaning"). -/
def CHeader.sameMeaning (h₁ h₂ : CHeader μ) (except : List String) : Prop :=
  ∀ d, d ∈ h₁.decls → d ∈ h₂.decls → d.name ∉ except → h₁.meaning d = h₂.meaning d

theorem CDecl.mem_ofTypes {ns : List String} {n : String} :
    ⟨.type, n⟩ ∈ CDecl.ofTypes ns ↔ n ∈ ns := by simp [CDecl.ofTypes]
theorem CDecl.mem_ofMacros {ns : List String} {n : String} :
    ⟨.macro, n⟩ ∈ CDecl.ofMacros ns ↔ n ∈ ns := by simp [CDecl.ofMacros]
theorem CDecl.mem_ofFunctions {ns : List String} {n : String} :
    ⟨.function, n⟩ ∈ CDecl.ofFunctions ns ↔ n ∈ ns := by simp [CDecl.ofFunctions]

/-- Kind of a class member ([class.mem]). -/
inductive MemberKind where
  | nonStaticData | staticData | memberFunction
  deriving Repr, DecidableEq, Inhabited

/-- A `member-designator` of a class type ([expr.unary.unary],
[support.types.layout]/1): the member it names and its kind. -/
structure MemberDesignator where
  name : String
  kind : MemberKind
  deriving Repr, DecidableEq, Inhabited

/-- Semantics of the C `offsetof(type, member-designator)` macro (ISO C
7.19): byte offset of `member` within an object of `type`, or none if the
argument is not valid for the C macro. -/
def COffsetofSem := CppType → MemberDesignator → Option Int

/-- The C headers this clause refers to ([support.c.headers]): ISO C 7.19
`<stddef.h>`, 7.24 `<stdlib.h>`, 5.3.5.3.2 `<limits.h>`, 5.3.5.3.3
`<float.h>` and 7.22 `<stdint.h>`, each with the ISO C properties the draft
relies on. -/
structure CStandardLibrary where
  /-- ISO C 7.19 `<stddef.h>`. -/
  stddef_h : CHeader Unit
  /-- ISO C 7.24 `<stdlib.h>`. -/
  stdlib_h : CHeader Unit
  /-- ISO C 5.3.5.3.2 `<limits.h>`. -/
  limits_h : CHeader Unit
  /-- ISO C 5.3.5.3.3 `<float.h>`. -/
  float_h : CHeader Unit
  /-- ISO C 7.22 `<stdint.h>`. -/
  stdint_h : CHeader Unit
  /-- ISO C 7.19: `<stddef.h>` declares `ptrdiff_t`, `size_t`, `wchar_t`,
  `max_align_t`, `nullptr_t` and defines the macros `NULL`, `offsetof` and
  `unreachable`. -/
  stddef_types : ∀ n ∈ ["ptrdiff_t", "size_t", "wchar_t", "max_align_t", "nullptr_t"],
      stddef_h.declaresType n
  stddef_macros : ∀ n ∈ ["NULL", "offsetof", "unreachable"], stddef_h.definesMacro n
  /-- ISO C 7.22 `<stdint.h>` declares `intptr_t`, `uintptr_t` (optional in C,
  mandatory here, see [cstdint.syn]/2). -/
  stdint_declares : stdint_h.declaresType "intptr_t" ∧ stdint_h.declaresType "uintptr_t"
  /-- Meaning of the C `offsetof(type, member-designator)` macro (ISO C 7.19). -/
  offsetof : COffsetofSem

end CppStd.Support.Part01

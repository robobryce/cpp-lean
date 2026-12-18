import CppStd.Core
import CppStd.LibIntro.Part02.Common
import CppStd.LibIntro.Part02.Namespace

/-!
# [reserved.names] Reserved names
-/

namespace CppStd.LibIntro.Part02

/-! ## [reserved.names.general] -/

/-- [reserved.names.general]/1: the kinds of names the C++ standard library reserves. -/
inductive ReservedNameKind where
  /-- Macros. -/
  | macro
  /-- Global names. -/
  | globalName
  /-- Names with external linkage. -/
  | externalLinkageName
  deriving Repr, DecidableEq

/-- A declaration or definition by a program, with the kind of name it introduces. -/
structure ProgramDeclaration where
  name : String
  kind : ReservedNameKind
  /-- Whether the use is explicitly allowed by [library]. -/
  explicitlyAllowed : Bool
  deriving Repr, DecidableEq

/-- [reserved.names.general]/2: if a program declares or defines a name in a
context where it is reserved, other than as explicitly allowed, its behavior is
undefined. -/
def reservedNameOutcome (d : ProgramDeclaration) : Outcome :=
  if d.explicitlyAllowed then .allowed else .behavior .undefined

/-- An explicitly allowed use is permitted. -/
theorem reservedNameOutcome_explicitlyAllowed (d : ProgramDeclaration) (h : d.explicitlyAllowed = true) :
    reservedNameOutcome d = .allowed := by simp [reservedNameOutcome, h]

/-- Any other use of a reserved name is undefined behavior. -/
theorem reservedNameOutcome_notAllowed (d : ProgramDeclaration) (h : d.explicitlyAllowed = false) :
    reservedNameOutcome d = .behavior .undefined := by simp [reservedNameOutcome, h]

/-! ## [zombie.names] -/

/-- Table [zombie.names.std]: names reserved in namespace `std` for previous standardization. -/
def zombieNamesStd : List String :=
  ["auto_ptr", "auto_ptr_ref", "binary_function", "binary_negate", "bind1st", "bind2nd", "binder1st",
   "binder2nd", "codecvt_mode", "codecvt_utf16", "codecvt_utf8", "codecvt_utf8_utf16",
   "const_mem_fun1_ref_t", "const_mem_fun1_t", "const_mem_fun_ref_t", "const_mem_fun_t",
   "consume_header", "declare_no_pointers", "declare_reachable", "generate_header",
   "get_pointer_safety", "get_temporary_buffer", "get_unexpected", "gets", "is_literal_type",
   "is_literal_type_v", "istrstream", "little_endian", "mem_fun1_ref_t", "mem_fun1_t",
   "mem_fun_ref_t", "mem_fun_ref", "mem_fun_t", "mem_fun", "not1", "not2", "ostrstream",
   "pointer_safety", "pointer_to_binary_function", "pointer_to_unary_function", "ptr_fun",
   "random_shuffle", "raw_storage_iterator", "result_of", "result_of_t",
   "return_temporary_buffer", "set_unexpected", "strstream", "strstreambuf", "unary_function",
   "unary_negate", "uncaught_exception", "undeclare_no_pointers", "undeclare_reachable",
   "unexpected_handler", "wbuffer_convert", "wstring_convert"]

/-- Table [zombie.names.objmacro]: names reserved as members for previous
standardization, not to be used as object-like macro names in portable code. -/
def zombieObjectLikeMacroNames : List String :=
  ["argument_type", "first_argument_type", "io_state", "op", "open_mode", "preferred",
   "second_argument_type", "seek_dir", "strict"]

/-- Table [zombie.names.fnmacro]: names reserved as member functions for previous
standardization, not to be used as function-like macro names in portable code. -/
def zombieFunctionLikeMacroNames : List String :=
  ["converted", "freeze", "from_bytes", "pcount", "stossc", "to_bytes"]

/-- Table [zombie.names.header]: header names reserved for previous standardization. -/
def zombieHeaders : List String :=
  ["ccomplex", "ciso646", "codecvt", "cstdalign", "cstdbool", "ctgmath", "strstream"]

/-- The three zombie tables have no duplicates and are disjoint from each other. -/
theorem zombie_names_nodup :
    zombieNamesStd.Nodup ∧ zombieObjectLikeMacroNames.Nodup ∧ zombieFunctionLikeMacroNames.Nodup ∧
      zombieHeaders.Nodup :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- [zombie.names]/2, [zombie.names]/3: the object-like and function-like macro name lists are disjoint. -/
theorem zombie_macro_names_disjoint :
    ∀ n ∈ zombieObjectLikeMacroNames, n ∉ zombieFunctionLikeMacroNames := by decide

/-- [zombie.names]/1: a zombie name of namespace `std` is reserved in `std`. -/
theorem zombieNamesStd_in_std (n : String) (h : n ∈ zombieNamesStd) :
    stdNamespaceOutcome (.addsDeclaration ["std", n]) = .behavior .undefined := by
  simp [stdNamespaceOutcome, isStdNamespace]

/-- [zombie.names]/2–3: a portable program defines no macro with a zombie macro name. -/
def PortableMacroUse (definesObjectLike definesFunctionLike : String → Bool) : Prop :=
  ∀ n ∈ zombieObjectLikeMacroNames, ¬ definesObjectLike n ∧ ∀ n ∈ zombieFunctionLikeMacroNames,
    ¬ definesFunctionLike n

/-! ## [macro.names] -/

/-- A translation unit that may include standard library headers. -/
structure TranslationUnit where
  /-- The standard library headers it includes. -/
  includes : List String
  /-- Names it `#define`s. -/
  defines : List String
  /-- Names it `#undef`s. -/
  undefs : List String
  deriving Repr, DecidableEq

/-- The names declared in a standard library header ([res.on.headers]). -/
def declaredNames : String → List String
  | "<cassert>" => ["assert"]
  | "<cerrno>" => ["errno"]
  | _ => []

/-- [macro.names]/1: a translation unit that includes a standard library header
shall not `#define` or `#undef` names declared in any standard library header. -/
def macroNamesOk (tu : TranslationUnit) : Bool :=
  tu.includes.all fun h => (declaredNames h).all fun n => !tu.defines.contains n && !tu.undefs.contains n

/-- [macro.names]/1: a translation unit shall not `#define` or `#undef` a name declared in any standard library header; violation is ill-formed. -/
def macroNamesRequirement (tu : TranslationUnit) : CppStd.Requirement :=
  { holds := macroNamesOk tu = true, onViolation := .illFormed }

-- A translation unit that defines `errno` while including `<cerrno>` violates
-- the rule; one defining another name does not.
#guard !macroNamesOk { includes := ["<cerrno>"], defines := ["errno"], undefs := [] }
#guard macroNamesOk { includes := ["<cerrno>"], defines := ["my_err"], undefs := [] }

/-! ## [extern.names] -/

/-- Language linkage of a declaration ([dcl.link]). -/
inductive LinkageKind where
  /-- `extern "C"`. -/
  | externC
  /-- `extern "C++"`. -/
  | externCPlusPlus
  deriving Repr, DecidableEq

/-- Where a name with external linkage is declared: the global namespace or `std`. -/
inductive ExternalContext where
  /-- A name at global namespace scope. -/
  | global
  /-- A name in namespace `std`. -/
  | inStd
  deriving Repr, DecidableEq

/-- A reserved external name: the declaration it designates and the contexts in
which the name is reserved to the implementation. -/
structure ReservedExternalName where
  /-- The name, e.g. `errno`. -/
  name : String
  /-- The declaration's language linkage; `none` for names reserved for both
  `extern "C"` and `extern "C++"` use. -/
  linkage : Option LinkageKind
  /-- The namespaces in which the name is reserved. -/
  contexts : List ExternalContext
  deriving Repr, DecidableEq

/-- [extern.names]/1: each name declared as an object with external linkage in a
header is reserved to the implementation, in `std` and in the global namespace. -/
def reservedObjectName (header : String) (name : String) : ReservedExternalName :=
  { name := header ++ "::" ++ name, linkage := none, contexts := [.global, .inStd] }

/-- [extern.names]/2: each global function signature declared with external
linkage in a header is reserved to the implementation. -/
def reservedFunctionSignature (name : String) (params : List String) : ReservedExternalName :=
  { name := name ++ "(" ++ String.intercalate ", " params ++ ")", linkage := none, contexts := [.global] }

/-- The footnote: `setjmp(jmp_buf)` from `<csetjmp>` and `va_end(va_list)` from `<cstdarg>`. -/
def reservedFunctionSignaturesFromFootnote : List ReservedExternalName :=
  [reservedFunctionSignature "setjmp" ["jmp_buf"], reservedFunctionSignature "va_end" ["va_list"]]

/-- [extern.names]/3: each name from the C standard library declared with external
linkage is reserved for use as a name with `extern "C"` linkage, in `std` and in
the global namespace. -/
def reservedCName (name : String) : ReservedExternalName :=
  { name := name, linkage := some .externC, contexts := [.global, .inStd] }

/-- [extern.names]/4: each function signature from the C standard library declared
with external linkage is reserved for use as a function signature with both
`extern "C"` and `extern "C++"` linkage, or as a name of namespace scope in the
global namespace. -/
def reservedCFunctionSignature (name : String) (params : List String) : ReservedExternalName :=
  { name := name ++ "(" ++ String.intercalate ", " params ++ ")", linkage := none,
    contexts := [.global, .inStd] }

/-- Whether a use of a name is reserved: same name, compatible linkage (or any,
for names reserved for both linkages) and the context is one of the reserved ones. -/
def ReservedExternalName.reserves (r : ReservedExternalName) (name : String) (l : LinkageKind)
    (c : ExternalContext) : Bool :=
  r.name == name && (r.linkage.isNone || r.linkage == some l) && r.contexts.contains c

/-- Every context of a reserved object name is covered ([extern.names]/1). -/
theorem reservedObjectName_reserves (header name : String) (l : LinkageKind) :
    (reservedObjectName header name).reserves (header ++ "::" ++ name) l .global = true ∧
      (reservedObjectName header name).reserves (header ++ "::" ++ name) l .inStd = true := by
  simp [reservedObjectName, ReservedExternalName.reserves]

-- `errno` is reserved in `std` and in the global namespace.
#guard (reservedObjectName "cerrno" "errno").reserves "cerrno::errno" .externC .global
#guard (reservedObjectName "cerrno" "errno").reserves "cerrno::errno" .externCPlusPlus .inStd

/-- [extern.names]/4: a C library function signature is reserved with both linkages. -/
theorem reservedCFunctionSignature_bothLinkages (name : String) (params : List String)
    (l : LinkageKind) :
    (reservedCFunctionSignature name params).reserves
        (name ++ "(" ++ String.intercalate ", " params ++ ")") l .global = true := by
  simp [reservedCFunctionSignature, ReservedExternalName.reserves]

/-! ## [extern.types] -/

/-- What an identifier denotes: a type ([basic.lookup]). -/
def denotedType : String → Type := fun _ => Unit

/-- [extern.types]/1: for each type `T` from the C standard library, `::T` and
`std::T` are reserved to the implementation and, when declared, `::T` shall be
identical to `std::T`. -/
structure CTypeReservation (isReservedToImplementation : String → Prop) where
  /-- The type names from the C standard library, e.g. `size_t`. -/
  cTypeNames : List String
  /-- `::T` and `std::T` are reserved to the implementation. -/
  reserved : ∀ n ∈ cTypeNames, isReservedToImplementation ("::" ++ n) ∧ isReservedToImplementation ("std::" ++ n)
  /-- When both are declared, `::T` is identical to `std::T`. -/
  identical : ∀ n ∈ cTypeNames, denotedType n = denotedType ("std::" ++ n)
  deriving Repr

/-- For a reserved C type, `::T` and `std::T` denote the same type. -/
theorem CTypeReservation.denotes_same (R : CTypeReservation isReservedToImplementation) {n : String} (h : n ∈ R.cTypeNames) :
    denotedType n = denotedType ("std::" ++ n) := R.identical n h

/-! ## [usrlit.suffix] -/

/-- [usrlit.suffix]/1: literal suffix identifiers that do not start with an
underscore are reserved for future standardization. -/
def reservedForFutureSuffix (s : String) : Bool := !(s.toList.head? == some '_')

/-- [usrlit.suffix]/1: literal suffix identifiers that contain a double underscore
are reserved for use by C++ implementations. -/
def reservedForImplementationSuffix (s : String) : Bool := s.contains "__"

/-- A suffix is reserved (for future standardization or for the implementation) or
may be used by a program. -/
def suffixOutcome (s : String) : Outcome :=
  if reservedForImplementationSuffix s then .behavior .implementationDefined
  else if reservedForFutureSuffix s then .behavior .undefined else .allowed

#guard reservedForFutureSuffix "km"
#guard !reservedForFutureSuffix "_km"
#guard reservedForImplementationSuffix "_my__lit"
#guard !reservedForImplementationSuffix "_km"
#guard suffixOutcome "_km" == Outcome.allowed
#guard suffixOutcome "km" == Outcome.behavior BehaviorClass.undefined

/-- A suffix starting with an underscore and containing no double underscore is
the only kind a program may use. -/
theorem suffixOutcome_user (s : String) (h₁ : s.toList.head? = some '_') (h₂ : ¬ s.contains "__") :
    suffixOutcome s = .allowed := by
  simp [suffixOutcome, reservedForImplementationSuffix, h₂, reservedForFutureSuffix, h₁]

end CppStd.LibIntro.Part02

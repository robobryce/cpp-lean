import CppStd.Declarations.Part04.Link

/-!
# [dcl.link] paragraph 9: language linkage is part of a function type

Paragraph 9 says that in a linkage specification the specified language linkage
applies to the *function types* of all function declarators, and that the
language linkage of a function type is part of the type: "pointer to C
function" and "pointer to C++ function" are different types, so indirection
through a pointer to C function refers to a C function. The core type model
`CppStd.CppType` records the parameter and return types of a function type but
not its language linkage (`Link.lean` can therefore only *state* this as the
identity `indirectionKeepsLinkage`). This module adds a type model that does
carry the language linkage of function types and derives the statements of the
paragraph and of its example from it.

## The model

`LType` is a type together with the language linkage of every function type in
it:

* `LType.fn r ps v ne l`: function type with return type `r`, parameter types
  `ps`, variadic `v`, `noexcept ne` and language linkage `l`;
* `LType.ptr p`: pointer to `p` (the linkage of a pointed-to function type is
  part of the pointee);
* `LType.other t`: any other core type.
-/

namespace CppStd.Declarations.Part04

/-- A type together with the language linkage of its function types
([dcl.link]/9). -/
inductive LType where
  /-- Function type with language linkage. -/
  | fn (ret : CppType) (params : List CppType) (variadic : Bool) (noexcept : Bool)
      (linkage : LanguageLinkage)
  /-- Pointer type; the pointee keeps the language linkage of its function
  types. -/
  | ptr (pointee : LType)
  /-- Any other core type. -/
  | other (t : CppType)
  deriving Inhabited

/-- The core type, with the language linkage of function types erased. -/
def LType.plain : LType → CppType
  | .fn r ps v ne _ => .function (QualType.unqual r) (ps.map QualType.unqual) v {} none ne
  | .ptr p => .pointer (QualType.unqual p.plain)
  | .other t => t

/-- The language linkage of a function type, if the type is a function type. -/
def LType.functionLinkage : LType → Option LanguageLinkage
  | .fn _ _ _ _ l => some l
  | _ => none

/-- The type of the lvalue designated by `*p`, for `p` of type `t`: for a
pointer, the pointee. -/
def indirection : LType → Option LType
  | .ptr p => some p
  | _ => none

/-! ## Paragraph 9: distinct types -/

/-- [dcl.link]/9: function types that differ only in language linkage are
different types. -/
theorem LType.fn_linkage_inj {r : CppType} {ps : List CppType} {v ne : Bool}
    {l l' : LanguageLinkage} (h : LType.fn r ps v ne l = LType.fn r ps v ne l') : l = l' := by
  injection h with _ _ _ _ h

/-- The core type model does not distinguish them: the language linkage is not
part of `CppStd.CppType`. -/
theorem LType.plain_forgets_linkage (r : CppType) (ps : List CppType) (v ne : Bool) :
    (LType.fn r ps v ne .c).plain = (LType.fn r ps v ne .cpp).plain := rfl

/-- "Pointer to C function" and "pointer to C++ function" are different types
as well. -/
theorem LType.ptr_c_ne_cpp : LType.ptr (.fn r ps v ne .c) ≠ LType.ptr (.fn r ps v ne .cpp) := by
  intro h
  injection h with h
  exact absurd (LType.fn_linkage_inj h) (by decide)

/-! ## Paragraph 9: indirection through a pointer to a C function -/

/-- [dcl.link]/9 note: indirection through a pointer to a function of language
linkage `l` yields an lvalue of that function type; the function it refers to
has language linkage `l`. -/
theorem indirection_ptr_functionLinkage (t : LType) :
    (indirection (.ptr t)).bind LType.functionLinkage = t.functionLinkage := rfl

/-- Indirection through a pointer to C function refers to a C function. -/
theorem indirection_ptr_c (r : CppType) (ps : List CppType) (v ne : Bool) :
    (indirection (LType.ptr (LType.fn r ps v ne .c))).bind LType.functionLinkage = some .c := rfl

/-- A pointer to a C++ function never yields a C function by indirection. -/
theorem indirection_cpp_not_c (r : CppType) (ps : List CppType) (v ne : Bool) :
    (indirection (LType.ptr (LType.fn r ps v ne .cpp))).bind LType.functionLinkage ≠ some .c := by
  simp only [indirection, LType.functionLinkage]
  intro h
  injection h
  contradiction

/-- Indirection through a pointer to a function type with linkage `l` yields a
type with linkage `l`; in particular `*p` is not of function type when `p`
is not a pointer to function. -/
theorem indirection_nonptr (t : CppType) : indirection (LType.other t) = none := rfl

/-! ## Paragraph 8: the linkage specification applies to function types -/

/-- Apply the language linkage `l` of a linkage specification to a declarator's
type: every function type of the declarator (the top-level one, and those
reached through pointers, as in `void (*pf)(int)`) gets `l`; types reached
through typedef-names (`.other`, e.g. `FUNC`) keep the linkage of their
typedef. -/
def setFunctionLinkage (l : LanguageLinkage) : LType → LType
  | .fn r ps v ne _ => .fn r ps v ne l
  | .ptr p => .ptr (setFunctionLinkage l p)
  | t => t

theorem setFunctionLinkage_other (l : LanguageLinkage) (t : CppType) : setFunctionLinkage l (.other t) = .other t :=
  rfl

/-- A function type gets the specified linkage; other types are unchanged. -/
theorem setFunctionLinkage_fn' (l : LanguageLinkage) (r ps v ne l') :
    setFunctionLinkage l (.fn r ps v ne l') = .fn r ps v ne l := rfl

theorem setFunctionLinkage_ptr (l : LanguageLinkage) (p : LType) :
    setFunctionLinkage l (.ptr p) = .ptr (setFunctionLinkage l p) := rfl

theorem setFunctionLinkage_idem (l : LanguageLinkage) (t : LType) :
    setFunctionLinkage l (setFunctionLinkage l t) = setFunctionLinkage l t := by
  induction t with
  | fn => rfl
  | ptr p ih => simp [setFunctionLinkage_ptr, ih]
  | other => rfl

/-- The linkage of the function type of every function declarator in the
specification is the specified one. -/
theorem setFunctionLinkage_functionDeclarator (l : LanguageLinkage) (r ps v ne) :
    (setFunctionLinkage l (.fn r ps v ne .cpp)).functionLinkage = some l := rfl

/-- [dcl.link]/8 note: the innermost linkage specification determines the
language linkage. -/
def innermostSpec (specs : List LanguageLinkage) : LanguageLinkage :=
  specs.foldl (fun _ l => l) .cpp

theorem innermostSpec_append (specs : List LanguageLinkage) (l : LanguageLinkage) :
    innermostSpec (specs ++ [l]) = l := by
  simp [innermostSpec, List.foldl_append]

theorem innermostSpec_nil : innermostSpec [] = .cpp := rfl

theorem innermostSpec_cons (l l' : LanguageLinkage) (specs : List LanguageLinkage) :
    innermostSpec (l :: specs ++ [l']) = l' := innermostSpec_append _ _

/-! ## The example of [dcl.link]/9 -/

namespace FnTypeExamples

/-- `void(int)` with language linkage `l`. -/
def voidInt (l : LanguageLinkage) : LType :=
  .fn (CppType.fundamental .void) [CppType.fundamental .int] false false l

/-- `void()` with language linkage `l`. -/
def voidFn (l : LanguageLinkage) : LType := .fn (CppType.fundamental .void) [] false false l

/-- `FUNC`: `extern "C" typedef void FUNC();` -/
def FUNC : LType := voidFn .c

/-- `FUNC*`: pointer to C function. -/
def FUNCPtr : LType := .ptr FUNC

/-- `void(*)(int)`: the type of the parameter declarator `pf` of `f1`, under
`extern "C"` ([dcl.link]/8: the language linkage applies to the function types
of all function declarators, including the parameter's). -/
def pfType : LType := setFunctionLinkage .c (LType.ptr (voidInt .cpp))

/-- `pf` is a pointer to a C function: `*pf` refers to a C function. -/
theorem pf_isPointerToCFunction : indirection pfType = some (voidInt .c) := rfl

theorem pf_indirection_isCFunction : (indirection pfType).bind LType.functionLinkage = some .c := rfl

/-- `f1`'s own type, `void (void(*)(int))`, has C language linkage. -/
def f1Type : LType :=
  setFunctionLinkage .c (LType.fn (CppType.fundamental .void) [(LType.ptr (voidInt .cpp)).plain]
    false false .cpp)

theorem f1_typeLinkage : f1Type.functionLinkage = some .c := rfl

/-- `f1`'s parameter declarator, as written, has a C++ function type; the
linkage specification changes it. -/
theorem f1_param_beforeSpec : (indirection (LType.ptr (voidInt .cpp))).bind LType.functionLinkage = some .cpp :=
  rfl

theorem f1_param_afterSpec :
    (indirection (setFunctionLinkage .c (LType.ptr (voidInt .cpp)))).bind LType.functionLinkage = some .c :=
  indirection_ptr_c _ _ _ _

/-- `FUNC f2;`: `f2` has C++ language linkage (default) and its type has C
language linkage. -/
theorem f2_entityLinkage : entityLinkage .cpp .external = some .cpp := by decide

theorem f2_typeLinkage : FUNC.functionLinkage = some .c := rfl

/-- `extern "C" FUNC f3;`: `f3` and its type have C language linkage. -/
theorem f3_entityLinkage : entityLinkage .c .external = some .c := by decide

theorem f3_typeLinkage : (setFunctionLinkage .c FUNC).functionLinkage = some .c := rfl

/-- `void (*pf2)(FUNC*)`: the variable has C++ language linkage; its type is
"pointer to C++ function that takes one parameter of type pointer to C
function". -/
def pf2Type : LType :=
  LType.fn (CppType.fundamental .void) [(LType.ptr FUNC).plain] false false .cpp

theorem pf2_isCppFunctionType : pf2Type.functionLinkage = some .cpp := rfl

theorem pf2_param_pointsToCFunction :
    (indirection (LType.ptr FUNC)).bind LType.functionLinkage = some .c :=
  indirection_ptr_c _ _ _ _

/-- A linkage specification does not change the linkage of function types nested
in parameters: `pf2` declared inside `extern "C"` still takes a parameter of
type "pointer to C function"; only its own type becomes a C function type. -/
theorem pf2_inCBlock_keepsParam : setFunctionLinkage .c pf2Type =
    LType.fn (CppType.fundamental .void) [(LType.ptr FUNC).plain] false false .c := rfl

/-- The innermost specification wins: `extern "C" { extern "C++" FUNC f; }` has
a function type with C++ language linkage. -/
theorem innermost_cpp : innermostSpec [.c, .cpp] = .cpp := rfl

end FnTypeExamples

end CppStd.Declarations.Part04

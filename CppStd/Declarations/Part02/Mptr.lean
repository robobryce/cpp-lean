import CppStd.Declarations.Part02.Ref

/-!
# [dcl.mptr]: Pointers to members

Component names of a ptr-operator (/1), the pointer-to-member declarator
(/2), what a pointer to member shall not point to (/3) and the notes (/4).
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.mptr]/1: component names -/

/-- [dcl.mptr]/1: the component names of a ptr-operator are those of its
nested-name-specifier, if any. -/
def componentNames : PtrOperator → List String
  | .star _ _ | .amp _ | .ampamp _ => []
  | .member n _ _ => n.names

/-- The component names of a pointer-to-member operator are the names of its
nested-name-specifier. -/
example : componentNames (.member ⟨["X", "Y"], ⟨1⟩⟩ {} []) = ["X", "Y"] := by decide
example : componentNames (.star {} []) = [] := by decide

/-! ## [dcl.mptr]/2: the pointer-to-member declarator -/

/-- [dcl.mptr]/2: in a declaration `T D` where `D` has the form
`nested-name-specifier * attribute-specifier-seq opt cv-qualifier-seq opt D1`
and the nested-name-specifier designates a class, the type of the declarator-id
in `D` is "derived-declarator-type-list cv-qualifier-seq pointer to member of
class nested-name-specifier of type `T`", where the type in `T D1` is
"derived-declarator-type-list `T`". -/
theorem typeOf_member (n : NestedNameSpecifier) (cv : CV) (a : AttrSeq) (d : Declarator) (T : QualType) :
    typeOf (.op (.member n cv a) d) T = typeOf d (QualType.mk cv (CppType.memberPointer n.cls T)) := by
  simp [typeOf]

/-- [dcl.mptr]/2: the optional attribute-specifier-seq appertains to the
pointer-to-member. -/
theorem attrs_appertain_to_member (n : NestedNameSpecifier) (cv : CV) (attrs : AttrSeq) (d : Declarator) :
    (Declarator.op (.member n cv attrs) d).attrSeqs = attrs :: d.attrSeqs := by
  simp [Declarator.attrSeqs, PtrOperator.attrs]

/-- [dcl.mptr]/2: the nested-name-specifier shall designate a class, and
shall not designate an anonymous union. -/
def memberDeclarator_wf (designatesClass : Bool) (isAnonymousUnion : Bool) : Bool :=
  designatesClass && !isAnonymousUnion

/-- The cv-qualifiers of the ptr-operator apply to the pointer to member, not
to the member type. -/
theorem typeOf_member_cv (cv : CV) (T : QualType) :
    typeOf (.op (.member ⟨["X"], ⟨1⟩⟩ cv []) (.id "pm" false [])) T =
      typeOf (.id "pm" false []) (QualType.mk cv (CppType.memberPointer ⟨1⟩ T)) := by
  simp [typeOf]

/-- The cv-qualifiers of the pointer to member itself are those of the
ptr-operator. -/
theorem typeOf_member_cv_qualifiers (cv : CV) (T : QualType) (h : T.ty.isReference = false) :
    typeOf (.op (.member ⟨["X"], ⟨1⟩⟩ cv []) (.id "pm" false [])) T =
      QualType.mk cv (CppType.memberPointer ⟨1⟩ T) := by
  cases T with
  | mk c t =>
    cases t <;> simp [typeOf, dropCVOnReference, QualType.ty, h, CppType.isReference, QualType.removeCV]

namespace Ex

/-- `struct X { void f(int); int a; };` -/
def X : EntityId := ⟨1⟩
/-- `struct Y;` -/
def Y : EntityId := ⟨2⟩
/-- `int`. -/
def mIntT : QualType := .unqual (.fundamental .int)
/-- `double`. -/
def mDoubleT : QualType := .unqual (.fundamental .double)
/-- `char`. -/
def mCharT : QualType := .unqual (.fundamental .char)
/-- `void(int)`. -/
def mVoidInt : QualType :=
  QualType.unqual (CppType.function (QualType.unqual (CppType.fundamental .void))
    [mIntT] false {} none false)

/-- `int X::* pmi = &X::a;` : pointer to member of `X` of type `int`. -/
def pmi : Declarator := .op (.member ⟨["X"], X⟩ {} []) (.id "pmi" false [])
/-- `void (X::* pmf)(int) = &X::f;` : pointer to member of `X` of type
`void(int)`. -/
def pmf : Declarator :=
  .function (.paren (.op (.member ⟨["X"], X⟩ {} []) (.id "pmf" false [])))
    (.params [{ type := mIntT }]) {} none false [] none
/-- `double X::* pmd;` -/
def pmd : Declarator := .op (.member ⟨["X"], X⟩ {} []) (.id "pmd" false [])
/-- `char Y::* pmc;` -/
def pmc : Declarator := .op (.member ⟨["Y"], Y⟩ {} []) (.id "pmc" false [])

/-- `pmi` is a pointer to a member of `X` of type `int`. -/
example : typeOf pmi mIntT == .unqual (.memberPointer X mIntT) := by decide
/-- `pmf` is a pointer to member of `X` of type `void(int)`. -/
example : typeOf pmf (.unqual (.fundamental .void)) == .unqual (.memberPointer X mVoidInt) := by
  decide
/-- `pmd` is a pointer to a member of `X` of type `double`. -/
example : typeOf pmd mDoubleT == .unqual (.memberPointer X mDoubleT) := by decide
/-- `pmc` is a pointer to a member of `Y` of type `char`. -/
example : typeOf pmc mCharT == .unqual (.memberPointer Y mCharT) := by decide

/-- The member type of a pointer-to-member type. -/
def memberTypeOf : CppType → Option QualType
  | .memberPointer _ m => some m
  | _ => none

/-- `obj.*pmi = 7;` assigns to an `int` member of `obj`: the member designated
by `pmi` has type `int`, which is a modifiable object type. -/
example : (memberTypeOf (typeOf pmi mIntT).ty).map isModifiableLvalue = some true := by
  decide

/-- `(obj.*pmf)(7);` calls a function member of `obj` with an `int` argument:
the member designated by `pmf` has function type taking one `int` parameter. -/
example : memberTypeOf (typeOf pmf (.unqual (.fundamental .void))).ty == some mVoidInt := by
  decide

end Ex

/-! ## [dcl.mptr]/3: restrictions -/

/-- [dcl.mptr]/3: a pointer to member shall not point to a static member of a
class, a member with reference type, or `cv void`. -/
def memberPointerTarget_wf (isStaticMember : Bool) (T : QualType) : Bool :=
  !isStaticMember && !T.ty.isReference && !T.ty.isVoid

/-- A pointer to member of type `int` to a non-static data member is
well-formed. -/
example : memberPointerTarget_wf false (Ex.mIntT) = true := by decide
/-- A pointer to a static member is ill-formed. -/
example : memberPointerTarget_wf true (Ex.mIntT) = false := by decide
/-- A pointer to a member of reference type is ill-formed. -/
example : memberPointerTarget_wf false (.unqual (.reference .lvalue (Ex.mIntT))) = false := by decide
/-- A pointer to member of type `cv void` is ill-formed. -/
example : memberPointerTarget_wf false (.mk CV.c (.fundamental .void)) = false := by decide
/-- A pointer to member of function type is well-formed. -/
example : memberPointerTarget_wf false (Ex.mVoidInt) = true := by decide

/-! ## [dcl.mptr]/4 (note) -/

/-- The type "pointer to member" is distinct from the type "pointer": a
pointer to member is declared only by the pointer-to-member declarator syntax. -/
theorem memberPointer_ne_pointer (cls : EntityId) (T : QualType) :
    (CppType.memberPointer cls T) ≠ CppType.pointer T := by
  intro h
  injection h

/-- Pointers to member of distinct classes have distinct types. -/
theorem memberPointer_injective (cls cls' : EntityId) (T T' : QualType)
    (h : CppType.memberPointer cls T = CppType.memberPointer cls' T') : cls = cls' ∧ T = T' := by
  injection h with h1 h2
  exact ⟨h1, h2⟩

/-- A pointer to member of `X` of type `int` and a pointer to member of `Y`
of type `int` are of distinct types. -/
example : (CppType.memberPointer Ex.X (Ex.mIntT)) ≠ (CppType.memberPointer Ex.Y (Ex.mIntT)) := by
  intro h
  have := (memberPointer_injective _ _ _ _ h).1
  simp [Ex.X, Ex.Y] at this

/-- There is no "reference-to-member" type in C++: no reference type has a
pointer-to-member declarator, and `&`/`&&` never form one. -/
def isReferenceToMember (_t : CppType) : Bool := false

/-- No reference type is a reference-to-member; the references of the
language are only lvalue and rvalue references. -/
example : isReferenceToMember (CppType.reference .lvalue (Ex.mIntT)) = false ∧
    isReferenceToMember (CppType.reference .rvalue (Ex.mIntT)) = false := by decide

/-- The type "pointer to member" is not a pointer type. -/
theorem memberPointer_not_pointer (cls : EntityId) (T : QualType) :
    (CppType.memberPointer cls T).isPointer = false := by
  cases T with
  | mk c t => cases t <;> rfl

end CppStd.Declarations.Part02

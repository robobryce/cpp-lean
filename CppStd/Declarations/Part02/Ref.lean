import CppStd.Declarations.Part02.Ptr

/-!
# [dcl.ref]: References

The reference type denoted by `&`/`&&` declarators (/1), lvalue and rvalue
references (/2), the example of /3 with a small store, storage (/4), the
restrictions on reference declarations (/5), undefined behavior (/6),
reference collapsing (/7) and ill-formed reference-to-function types (/8).
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.ref]/1: the reference declarator -/

/-- [dcl.ref]/1: in a declaration `T D` where `D` has the form `& attrs D1`
or `&& attrs D1`, and the type of the contained declarator-id in `T D1` is
"derived-declarator-type-list `T`", the type of the declarator-id in `D` is
"derived-declarator-type-list reference to `T`" (after reference collapsing,
[dcl.ref]/7). -/
theorem typeOf_ref (k : RefKind) (attrs : AttrSeq) (d : Declarator) (T : QualType) :
    typeOf (.op (if k == .lvalue then .amp attrs else .ampamp attrs) d) T = typeOf d (collapse k T) := by
  cases k <;> simp [typeOf]

/-- [dcl.ref]/1: the optional attribute-specifier-seq appertains to the
reference type: it is attached to the ptr-operator node. -/
theorem attrs_appertain_to_reference (k : RefKind) (attrs : AttrSeq) (d : Declarator) :
    (Declarator.op (if k == .lvalue then .amp attrs else .ampamp attrs) d).attrSeqs =
      attrs :: d.attrSeqs := by
  cases k <;> simp [Declarator.attrSeqs, PtrOperator.attrs]

/-- Cv-qualified references are ill-formed except when the cv-qualifiers are
introduced through a typedef-name or decltype-specifier, in which case they
are ignored ([dcl.ref]/1). -/
def cvQualifiedReference_wf (introducedByTypedefOrDecltype : Bool) (T : QualType) : Bool :=
  !T.ty.isReference || !T.cv.const || introducedByTypedefOrDecltype

/-- Ignoring cv-qualifiers introduced through a typedef-name on a reference
type gives the unqualified reference. -/
theorem dropCVOnReference_of_reference (c : CV) (k : RefKind) (t : QualType) :
    dropCVOnReference (QualType.mk c (CppType.reference k t)) = QualType.mk {} (CppType.reference k t) := by
  simp [dropCVOnReference, QualType.ty, CppType.isReference, QualType.removeCV]

/-- Forming the type "reference to cv void" is ill-formed ([dcl.ref]/1). -/
def referenceTo_wf (T : QualType) : Bool :=
  !T.ty.isVoid &&
    (match T.ty with
     | .function _ _ _ cv ref _ => cv == CV.none && ref.isNone
     | _ => true)

example : referenceTo_wf (.mk CV.c (.fundamental .void)) = false := by decide
example : referenceTo_wf (.unqual (.fundamental .int)) = true := by decide
example : referenceTo_wf (.unqual (.fundamental .void)) = false := by decide

/-- [dcl.init.ref]: an lvalue reference to a non-const, non-volatile type can
be bound only to an lvalue; an rvalue reference only to an rvalue. -/
def bindsTo (k : RefKind) (referent : QualType) (init : ValueCategory) : Bool :=
  match k with
  | .lvalue => init == .lvalue || referent.cv.const || referent.cv.volatile
  | .rvalue => init.isRvalue

/-- The example of [dcl.ref]/1: `typedef int& A; const A aref = 3;` has type
"lvalue reference to `int`" (not to `const int`), and is ill-formed because
an lvalue reference to non-const `int` cannot be initialized with the rvalue
`3`. -/
example :
    typeOf (.id "aref" false []) (.mk CV.c (.reference .lvalue (.unqual (.fundamental .int)))) ==
      .unqual (.reference .lvalue (.unqual (.fundamental .int))) ∧
    bindsTo .lvalue (.unqual (.fundamental .int)) .prvalue = false := by decide

/-! ## [dcl.ref]/2: lvalue and rvalue references -/

/-- [dcl.ref]/2: a reference type declared using `&` is an lvalue reference;
one declared using `&&` is an rvalue reference. -/
def isLvalueReference (k : RefKind) : Bool := k == .lvalue
def isRvalueReference (k : RefKind) : Bool := k == .rvalue

/-- Lvalue references and rvalue references are distinct types. -/
theorem lvalue_ne_rvalue_reference (T : QualType) :
    (QualType.mk {} (CppType.reference .lvalue T)) ≠ QualType.mk {} (CppType.reference .rvalue T) := by
  intro h
  have h' := congrArg QualType.ty h
  injection h' with h''
  exact RefKind.noConfusion h''

/-- Except where explicitly noted, lvalue references and rvalue references are
semantically equivalent: the facts about a reference type that the rest of this
clause uses do not depend on the reference kind. -/
def referentOf (q : QualType) : Option QualType :=
  match q.ty with
  | .reference _ t => some t
  | _ => none

/-- The referent does not depend on the reference kind. -/
theorem referentOf_reference (k k' : RefKind) (T : QualType) :
    referentOf (QualType.mk {} (CppType.reference k T)) = referentOf (QualType.mk {} (CppType.reference k' T)) := by
  simp [referentOf, QualType.ty]

/-- A reference type is not an object type ([basic.types.general]/8). -/
theorem reference_not_object_type (k : RefKind) (T : QualType) :
    (CppType.reference k T).isObjectType = false := by
  simp [CppType.isObjectType, CppType.isReference, CppType.isFunction]

/-! ## [dcl.ref]/3: the example, with a store -/

/-- A store of 20 integers `v[0..19]`, as in the example of [dcl.ref]/3. -/
abbrev Store := List Int

/-- `void f(double& a) { a += 3.14; }`: through the reference parameter, the
argument object itself is modified (3.14 is scaled to 314 hundredths). -/
def callF (st : Store) (d : Nat) : Store :=
  st.set d ((st.getD d 0) + 314)

/-- `int& g(int i) { return v[i]; }` and `g(3) = 7`: assigns to the fourth
element of `v`. -/
def callG (st : Store) : Store := st.set 3 7

namespace Ex

def emptyStore : Store := List.replicate 20 0

/-- `double d = 0; f(d);` leaves `d` with value 314 (hundredths). -/
example : (callF emptyStore 4).getD 4 0 = 314 := by decide

/-- Other elements are unchanged. -/
example : (callF emptyStore 4).getD 5 0 = 0 ∧ (callF emptyStore 4).length = 20 := by decide

/-- `g(3) = 7` stores 7 at index 3. -/
example : (callG emptyStore).getD 3 0 = 7 := by decide

end Ex

/-- `void h(link*& p) { p->next = first; first = p; p = 0; }`: `p` is a
reference to pointer; through it the caller's pointer `q` is left with value
zero. A store of pointer values (0 = null pointer, 1 = a non-null link). -/
def callH (_q : Int) : Int := 0

/-- `h(q)` leaves `q` with the value zero. -/
example : callH 1 = 0 := by decide

/-! ## [dcl.ref]/4: storage -/

/-- [dcl.ref]/4: it is unspecified whether or not a reference requires storage. -/
def referenceRequiresStorage : BehaviorClass := .unspecified

/-- The behavior class of [dcl.ref]/4 is "unspecified", not defined or
implementation-defined. -/
example : referenceRequiresStorage = BehaviorClass.unspecified ∧
    referenceRequiresStorage ≠ BehaviorClass.defined ∧
    referenceRequiresStorage ≠ BehaviorClass.implementationDefined := by decide

/-! ## [dcl.ref]/5: restrictions on reference declarations -/

/-- [dcl.ref]/5: a type is a valid reference type only if there are no
references to references (after collapsing), no arrays of references and no
pointers to references. -/
def referenceType_wf (q : QualType) : Bool :=
  match q.ty with
  | .reference _ t => !t.ty.isReference
  | .array t _ => !t.ty.isReference
  | .pointer t => !t.ty.isReference
  | _ => true

/-- Contexts in which the declaration of a reference need not contain an
initializer ([dcl.ref]/5). -/
inductive ReferenceDeclContext where
  /-- The declaration contains an explicit `extern` specifier ([dcl.stc]). -/
  | externSpecifier
  /-- Class member declaration within a class definition ([class.mem]). -/
  | classMemberInClass
  /-- Declaration of a parameter or a return type ([dcl.fct]). -/
  | parameterOrReturnType
  /-- Any other declaration. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.ref]/5: the declaration of a reference shall contain an initializer,
except in the listed contexts. -/
def referenceDeclaration_wf (hasInitializer : Bool) (ctx : ReferenceDeclContext) : Bool :=
  hasInitializer || ctx != .other

/-- Examples of the rules as Bool checks. -/
example : referenceType_wf (.unqual (.reference .lvalue (.unqual (.reference .lvalue (.unqual (.fundamental .int)))))) = false := by decide
example : referenceType_wf (.unqual (.array (.unqual (.reference .lvalue (.unqual (.fundamental .int)))) (some 3))) = false := by decide
example : referenceType_wf (.unqual (.pointer (.unqual (.reference .lvalue (.unqual (.fundamental .int)))))) = false := by decide
example : referenceType_wf (.unqual (.reference .lvalue (.unqual (.fundamental .int)))) = true := by decide
example : referenceDeclaration_wf false .other = false ∧ referenceDeclaration_wf false .externSpecifier = true ∧
    referenceDeclaration_wf false .classMemberInClass = true ∧ referenceDeclaration_wf false .parameterOrReturnType = true := by
  decide

/-! ## [dcl.ref]/6: undefined behavior -/

/-- Facts about the binding of a reference ([dcl.ref]/6). -/
structure BindingFacts where
  /-- The converted initializer is a glvalue. -/
  initializerIsGlvalue : Bool
  /-- The initializer designates a function. -/
  initializerIsFunction : Bool
  /-- The glvalue's type is call-compatible with the type of the function's
  definition ([expr.call]). -/
  callCompatible : Bool
  /-- The initializer designates an object. -/
  initializerIsObject : Bool
  /-- The object is type-accessible through the glvalue ([basic.lval]). -/
  typeAccessible : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.ref]/6: attempting to bind a reference to a function where the
converted initializer is a glvalue whose type is not call-compatible with the
type of the function's definition, or to an object that is not type-accessible
through the glvalue, results in undefined behavior. -/
def bindingBehavior (b : BindingFacts) : BehaviorClass :=
  if b.initializerIsFunction && b.initializerIsGlvalue && !b.callCompatible then .undefined
  else if b.initializerIsObject && b.initializerIsGlvalue && !b.typeAccessible then .undefined
  else .defined

/-- [dcl.ref]/6: the behavior of an evaluation of a reference that does not
happen after the initialization of the reference is undefined. -/
def evaluationBehavior (initializedBefore : Bool) : BehaviorClass :=
  if initializedBefore then .defined else .undefined

/-- A reference in a well-defined program cannot refer to things that a null
pointer or a pointer past the end of an object would "point to", since those do
not point to objects: such a binding has no object. -/
def bindingToNonObjectBehavior : BehaviorClass := .undefined

namespace Ex

/-- `int &ir1 = *ip;` with `ip` null: undefined behavior. -/
example : bindingToNonObjectBehavior = .undefined := by decide

/-- `int &ir2 = f(ir3);` — `ir3` not yet initialized: undefined behavior. -/
example : evaluationBehavior false = .undefined := by decide

/-- `int &ir4 = f(ir4)` — `ir4` used in its own initializer: undefined. -/
example : evaluationBehavior false = .undefined ∧ evaluationBehavior true = .defined := by decide

/-- `int &ir5 = *reinterpret_cast<int*>(&x)` where `x` is a `char` object: the
initializer refers to a `char` object through a glvalue of type `int`: not
type-accessible, undefined behavior. -/
example :
    bindingBehavior { initializerIsGlvalue := true, initializerIsFunction := false, callCompatible := true, initializerIsObject := true, typeAccessible := false } = .undefined := by
  decide

/-- Binding to a function with a call-compatible glvalue is defined. -/
example :
    bindingBehavior { initializerIsGlvalue := true, initializerIsFunction := true, callCompatible := true, initializerIsObject := false, typeAccessible := true } = .defined := by
  decide

/-- Binding to a function whose definition has an incompatible type is
undefined. -/
example :
    bindingBehavior { initializerIsGlvalue := true, initializerIsFunction := true, callCompatible := false, initializerIsObject := false, typeAccessible := true } = .undefined := by
  decide

end Ex

/-! ## [dcl.ref]/7: reference collapsing -/

/-- [dcl.ref]/7: if a typedef-name or decltype-specifier denotes a type `TR`
that is a reference to type `T`, an attempt to create the type "lvalue
reference to cv TR" creates the type "lvalue reference to `T`", while an
attempt to create the type "rvalue reference to cv TR" creates the type `TR`. -/
theorem collapse_lvalue (c : CV) (k : RefKind) (T : QualType) :
    collapse .lvalue (QualType.mk c (CppType.reference k T)) = QualType.mk {} (CppType.reference .lvalue T) := by
  cases k <;>
    simp [collapse, dropCVOnReference, QualType.ty, CppType.isReference, QualType.removeCV]

theorem collapse_rvalue (c : CV) (k : RefKind) (T : QualType) :
    collapse .rvalue (QualType.mk c (CppType.reference k T)) =
      QualType.mk {} (CppType.reference (if k == .lvalue then .lvalue else .rvalue) T) := by
  cases k <;>
    simp [collapse, dropCVOnReference, QualType.ty, CppType.isReference, QualType.removeCV]

/-- For a `TR` that is not a reference, no collapsing happens. -/
theorem collapse_nonreference (k : RefKind) (TR : QualType) (h : TR.ty.isReference = false) :
    collapse k TR = QualType.mk {} (CppType.reference k TR) := by
  cases TR with
  | mk c t =>
    cases k <;> cases t <;> simp_all [collapse, dropCVOnReference, QualType.ty, CppType.isReference, QualType.removeCV]

namespace Ex

/-- `typedef int& LRI;` and `typedef int&& RRI;`. -/
def LRI : QualType := .unqual (.reference .lvalue (.unqual (.fundamental .int)))
def RRI : QualType := .unqual (.reference .rvalue (.unqual (.fundamental .int)))
/-- `decltype(r2)` for `r2` an lvalue of type `int&` is `int&`. -/
def declr2 : QualType := LRI

/-- `LRI& r1 = i;` — `r1` has type `int&`. -/
example : typeOf (.op (.amp []) (.id "r1" false [])) LRI == LRI := by decide
/-- `const LRI& r2 = i;` — `r2` has type `int&`. -/
example : typeOf (.op (.amp []) (.id "r2" false [])) (.mk CV.c LRI.ty) == LRI := by decide
/-- `const LRI&& r3 = i;` — `r3` has type `int&`. -/
example : typeOf (.op (.ampamp []) (.id "r3" false [])) (.mk CV.c LRI.ty) == LRI := by decide
/-- `RRI& r4 = i;` — `r4` has type `int&`. -/
example : typeOf (.op (.amp []) (.id "r4" false [])) RRI == LRI := by decide
/-- `RRI&& r5 = 5;` — `r5` has type `int&&`. -/
example : typeOf (.op (.ampamp []) (.id "r5" false [])) RRI == RRI := by decide
/-- `decltype(r2)& r6 = i;` — `r6` has type `int&`. -/
example : typeOf (.op (.amp []) (.id "r6" false [])) declr2 == LRI := by decide
/-- `decltype(r2)&& r7 = i;` — `r7` has type `int&`. -/
example : typeOf (.op (.ampamp []) (.id "r7" false [])) declr2 == LRI := by decide

end Ex

/-! ## [dcl.ref]/8 (note) -/

/-- [dcl.ref]/8: forming a reference to function type is ill-formed if the
function type has cv-qualifiers or a ref-qualifier; see [dcl.fct]/11. -/
def referenceToFunction_wf (_ret : QualType) (ps : List QualType) (v : Bool) (cv : CV) (ref : RefQualifier) (ne : Bool) :
    Bool := cv == CV.none && ref.isNone

/-- `typedef int FIC(int) const; FIC& r;` is ill-formed; `int(&)(int)` is fine. -/
example :
    referenceToFunction_wf (.unqual (.fundamental .int)) [] false CV.c none false = false ∧
      referenceToFunction_wf (.unqual (.fundamental .int)) [] false {} none false = true := by decide

end CppStd.Declarations.Part02

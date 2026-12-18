import CppStd.Templates.Part04.SpecGeneral

/-!
# [temp.inst] Implicit instantiation
-/

namespace CppStd.Templates.Part04

/-! ## /1: declared specializations -/

/-- [temp.inst]/1: the properties of a template specialization `E` that
exclude it from being a declared specialization on the strength of an
explicit instantiation declaration alone. Each is defined by another
subclause and is therefore an input. -/
structure SpecTraits where
  /-- `E` is an inline function ([dcl.inline]). -/
  inlineFunction : Bool := false
  /-- `E` is declared with a type deduced from its initializer or return
  value ([dcl.spec.auto]). -/
  deducedType : Bool := false
  /-- `E` is a potentially-constant variable ([expr.const.init]). -/
  potentiallyConstantVariable : Bool := false
  /-- `E` is a specialization of a templated class. -/
  ofTemplatedClass : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/1: the bulleted exclusions. -/
def SpecTraits.excluded (t : SpecTraits) : Bool :=
  t.inlineFunction || t.deducedType || t.potentiallyConstantVariable || t.ofTemplatedClass

/-- [temp.inst]/1: which declarations for `E` are reachable from the point
considered. -/
structure ReachableDecls where
  explicitInstDefinition : Bool := false
  explicitSpecDeclaration : Bool := false
  explicitInstDeclaration : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/1: a template specialization `E` is a *declared
specialization* if there is a reachable explicit instantiation definition or
explicit specialization declaration for `E`, or if there is a reachable
explicit instantiation declaration for `E` and `E` is none of the excluded
kinds. -/
def isDeclaredSpecialization (r : ReachableDecls) (t : SpecTraits) : Bool :=
  r.explicitInstDefinition || r.explicitSpecDeclaration ||
    (r.explicitInstDeclaration && !t.excluded)

/-- [temp.inst]/1: the declarations for `s` reachable from the point `p` of a
program. -/
def reachableDecls (R : Reachability) (occs : Occurrences) (s : SpecId) (p : Loc) :
    ReachableDecls where
  explicitInstDefinition :=
    (occsOf occs s (· == .explicitInst .definition)).any fun o => R.reach o.loc p
  explicitSpecDeclaration :=
    (occsOf occs s OccKind.isExplicitSpec).any fun o => R.reach o.loc p
  explicitInstDeclaration :=
    (occsOf occs s (· == .explicitInst .declaration)).any fun o => R.reach o.loc p

/-- [temp.inst]/1: whether `s` is a declared specialization at the point `p`
of a program. -/
def declaredAt (R : Reachability) (occs : Occurrences) (s : SpecId) (t : SpecTraits) (p : Loc) :
    Bool :=
  isDeclaredSpecialization (reachableDecls R occs s p) t

/-- [temp.inst]/1: an explicit instantiation definition or an explicit
specialization declaration makes any specialization a declared
specialization. -/
theorem declared_of_definition_or_spec (r : ReachableDecls) (t : SpecTraits)
    (h : r.explicitInstDefinition = true ∨ r.explicitSpecDeclaration = true) :
    isDeclaredSpecialization r t = true := by
  rcases h with h | h <;> simp [isDeclaredSpecialization, h]

/-- [temp.inst]/1 and /5 note: an inline function that is the subject only
of an explicit instantiation declaration is not a declared specialization;
likewise the other excluded kinds. -/
theorem not_declared_of_excluded (t : SpecTraits) (h : t.excluded = true) :
    isDeclaredSpecialization { explicitInstDeclaration := true } t = false := by
  simp [isDeclaredSpecialization, h]

/-- [temp.inst]/1: an ordinary (non-inline, non-deduced) function that is the
subject of an explicit instantiation declaration is a declared
specialization; an inline one is not. -/
example : isDeclaredSpecialization { explicitInstDeclaration := true } {} = true ∧
    isDeclaredSpecialization { explicitInstDeclaration := true } { inlineFunction := true }
      = false := by decide

/-- [temp.inst]/1: being a declared specialization depends on the point: an
`extern template` declaration only counts from where it is reachable. -/
example :
    let s : SpecId := ⟨⟨0⟩, [.type .int]⟩
    let occs : Occurrences := [⟨s, .explicitInst .declaration, ⟨0, 5⟩⟩]
    declaredAt .textual occs s {} ⟨0, 3⟩ = false ∧
    declaredAt .textual occs s {} ⟨0, 7⟩ = true ∧
    declaredAt .textual occs s {} ⟨1, 7⟩ = false := by decide

/-! ## /2, /4, /5, /7, /8, /9: when implicit instantiation happens -/

/-- [temp.inst]/8, /9: the facts about a use of a variable or function that
bear on whether "the existence of the definition affects the semantics of the
program". Each fact is determined by the cited subclause. -/
structure DefinitionNeed where
  /-- The variable or function is needed for constant evaluation by an
  expression ([expr.const.defns]). -/
  neededForConstantEvaluation : Bool := false
  /-- Constant evaluation of that expression is required. -/
  constantEvaluationRequired : Bool := false
  /-- Constant expression evaluation uses the definition. -/
  constantEvaluationUsesDefinition : Bool := false
  /-- The instantiation is necessary to determine the type of an expression
  in the program. -/
  neededToDetermineType : Bool := false
  /-- The variable or function is odr-used ([basic.def.odr]). -/
  odrUsed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/8, /9: the existence of a definition of a variable or
function is considered to affect the semantics of the program if it is
needed for constant evaluation by an expression, or if the instantiation is
necessary to determine the type of an expression. -/
def DefinitionNeed.affectsSemantics (n : DefinitionNeed) : Bool :=
  n.neededForConstantEvaluation || n.neededToDetermineType

/-- [temp.inst]/8: "even if constant evaluation of the expression is not
required or if constant expression evaluation does not use the
definition". -/
theorem affectsSemantics_constant (n : DefinitionNeed)
    (h : n.neededForConstantEvaluation = true) (req uses : Bool) :
    ({ n with constantEvaluationRequired := req,
              constantEvaluationUsesDefinition := uses }).affectsSemantics = true := by
  simp [DefinitionNeed.affectsSemantics, h]

/-- [temp.inst]/9: "even if the variable or function is not odr-used". -/
theorem affectsSemantics_type (n : DefinitionNeed) (h : n.neededToDetermineType = true)
    (odr : Bool) : ({ n with odrUsed := odr }).affectsSemantics = true := by
  simp [DefinitionNeed.affectsSemantics, h]

/-- [temp.inst]/8 example: in `g<false, int>(0)` the expression
`B ? f<T>() : 0` (operand of `decltype`) is not potentially
constant-evaluated, so `f<int>` is not needed; in `h<false, int>(0)` the
braced initializer makes `f<int>` needed for constant evaluation even though
`B` is `false` and the definition would not be used. -/
example : ({} : DefinitionNeed).affectsSemantics = false ∧
    ({ neededForConstantEvaluation := true, constantEvaluationRequired := true,
       constantEvaluationUsesDefinition := false } : DefinitionNeed).affectsSemantics = true := by
  decide

/-- [temp.inst]/9 example helper: the type of a variable declared as an
array of unknown bound is completed by its initializer ([dcl.array]), so the
definition is needed to determine the type of an expression naming it. -/
def definitionCompletesType : Ty → Bool
  | .array _ none => true
  | _ => false

/-- [temp.inst]/9 example: `static inline int arr[] = {1, 2, T::error};` —
`decltype(+X<int>::arr)` instantiates the definition (and is an error), while
with `int arr[3]` the type is complete and the unevaluated operand does not
odr-use `arr`, so the definition is not instantiated. -/
example :
    ({ neededToDetermineType := definitionCompletesType (.array .int none) } :
      DefinitionNeed).affectsSemantics = true ∧
    ({ neededToDetermineType := definitionCompletesType (.array .int (some 3)) } :
      DefinitionNeed).affectsSemantics = false := by decide

/-- [temp.inst]/2, /4, /5, /7: the kinds of specialization whose implicit
instantiation the paragraphs describe. -/
inductive ImplicitKind where
  /-- A class template specialization (/2). -/
  | classTemplateSpecialization
  /-- A specialization of a member of a templated class (/4). -/
  | memberOfTemplatedClass
  /-- A function template specialization (/5). -/
  | functionTemplateSpecialization
  /-- A function whose declaration was instantiated from a friend function
  definition (/5). -/
  | friendFunctionDefinition
  /-- A variable template specialization (/7). -/
  | variableTemplateSpecialization
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/2, /4, /5, /7: the context in which a specialization is
referenced. -/
structure ReferenceContext where
  /-- /2: the context requires a completely-defined object type; /4, /5, /7:
  the context requires the member, function or variable definition to
  exist. -/
  requiresDefinition : Bool := false
  /-- /2: the completeness of the class type affects the semantics of the
  program. -/
  completenessAffectsSemantics : Bool := false
  /-- /4, /5, /7: facts deciding whether the existence of the definition
  affects the semantics of the program (/8, /9). -/
  need : DefinitionNeed := {}
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/2, /4, /5, /7: the reference triggers implicit
instantiation, leaving aside whether the specialization is a declared
specialization. -/
def ReferenceContext.triggers (c : ReferenceContext) : ImplicitKind → Bool
  | .classTemplateSpecialization => c.requiresDefinition || c.completenessAffectsSemantics
  | _ => c.requiresDefinition || c.need.affectsSemantics

/-- [temp.inst]/2, /4, /5, /7: "Unless a ... specialization is a declared
specialization, [it] is implicitly instantiated when the specialization is
referenced in a context that requires [the definition] or if the existence of
the definition affects the semantics of the program." The sentence of /5
about functions instantiated from friend function definitions carries no
exception for declared specializations. -/
def implicitlyInstantiated (k : ImplicitKind) (declared : Bool) (c : ReferenceContext) : Bool :=
  match k with
  | .friendFunctionDefinition => c.triggers k
  | _ => !declared && c.triggers k

/-- [temp.inst]/2, /4, /5, /7: a declared specialization (other than a friend
function definition) is never implicitly instantiated. -/
theorem not_implicitlyInstantiated_of_declared (k : ImplicitKind) (c : ReferenceContext)
    (hk : k ≠ .friendFunctionDefinition) : implicitlyInstantiated k true c = false := by
  cases k <;> simp_all [implicitlyInstantiated]

/-- [temp.inst]/2–/7: a specialization that is merely named, in a context
that neither requires its definition nor is affected by it, is not implicitly
instantiated. -/
theorem not_implicitlyInstantiated_of_no_need (k : ImplicitKind) (declared : Bool) :
    implicitlyInstantiated k declared {} = false := by
  cases k <;> cases declared <;> rfl

/-- [temp.inst]/4: the initialization (and any associated side effects) of a
static data member does not occur unless the static data member is itself
used in a way that requires its definition to exist: the initialization
occurs exactly when the definition is implicitly instantiated because it is
required. -/
def staticDataMemberInitializationOccurs (declared : Bool) (requiresDefinition : Bool) : Bool :=
  implicitlyInstantiated .memberOfTemplatedClass declared
    { requiresDefinition := requiresDefinition }

/-- [temp.inst]/4: no initialization without a use requiring the
definition — in particular instantiating the enclosing class alone does not
initialize its static data members. -/
theorem staticDataMember_not_initialized (declared : Bool) :
    staticDataMemberInitializationOccurs declared false = false := by
  cases declared <;> rfl

/-- [temp.inst]/7: a default template argument for a variable template is
implicitly instantiated when the variable template is referenced in a context
that requires the value of the default argument: the argument list written
does not supply the parameter. `defaults` tells which parameters have a
default argument.
Returns the indices of the default template arguments instantiated. -/
def defaultTemplateArgsInstantiated (defaults : List Bool) (written : Nat) : List Nat :=
  (List.range defaults.length).filter fun i => decide (written ≤ i) && defaults.getD i false

/-- [temp.inst]/7: with `template<class T, class U = T*> U v;`, `v<int>`
instantiates the default argument for `U`; `v<int, long>` does not. -/
example : defaultTemplateArgsInstantiated [false, true] 1 = [1] ∧
    defaultTemplateArgsInstantiated [false, true] 2 = [] := by decide

/-- [term.incomplete.type] as used by [temp.inst]/2: completeness of a class
type. -/
inductive Completeness where
  | complete | incomplete
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/2: if the template selected for the specialization
([temp.spec.partial.match]) has been declared but not defined at the point of
instantiation ([temp.point]), the instantiation yields an incomplete class
type. -/
def classInstantiationYields (selectedTemplateDefined : Bool) : Completeness :=
  if selectedTemplateDefined then .complete else .incomplete

/-- [basic.def]/5 as used by the example of [temp.inst]/2: an object shall
not be defined to have an incomplete type. -/
def objectDefinitionConformance (c : Completeness) : Conformance :=
  diagnosable (c == .complete)

/-- [temp.inst]/2 example: `template<class T> class X; X<char> ch;` is an
error: incomplete type `X<char>`. -/
example : objectDefinitionConformance (classInstantiationYields false) = .illFormed ∧
    objectDefinitionConformance (classInstantiationYields true) = .wellFormed := by decide

/-- [temp.inst]/2 example: `f(p)` with `D<int>* p` (overloads `f(void*)`,
`f(B<int>*)`), `B<char>* q = pp`, and `delete ppp` each make the completeness
of the class type affect the semantics, so `D<int>`, `D<char>` and
`D<double>` are instantiated. -/
example : implicitlyInstantiated .classTemplateSpecialization false
    { completenessAffectsSemantics := true } = true := by decide

/-! ## /3: what instantiating a class template specialization instantiates -/

/-- [temp.inst]/3: the kinds of member of a class template the paragraph
enumerates. -/
inductive ClassMemberKind where
  | memberFunction (deleted : Bool)
  | memberClass
  | scopedEnumeration
  | unscopedEnumeration
  | staticDataMember
  | memberTemplate
  | friend_
  | anonymousUnion
  deriving Repr, DecidableEq, Inhabited

/-- Whether a declaration or a definition is instantiated. -/
inductive InstLevel where
  | declaration | definition
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/3: the implicit instantiation of a class template
specialization causes the implicit instantiation of the declarations, but not
of the definitions, of the non-deleted member functions, member classes,
scoped member enumerations, static data members, member templates and
friends; and of the definitions of deleted member functions, unscoped member
enumerations and member anonymous unions. -/
def memberInstLevel : ClassMemberKind → InstLevel
  | .memberFunction false => .declaration
  | .memberClass => .declaration
  | .scopedEnumeration => .declaration
  | .staticDataMember => .declaration
  | .memberTemplate => .declaration
  | .friend_ => .declaration
  | .memberFunction true => .definition
  | .unscopedEnumeration => .definition
  | .anonymousUnion => .definition

/-- [temp.inst]/3: exactly the three kinds of the second bullet have their
definitions instantiated. -/
theorem memberInstLevel_definition (k : ClassMemberKind) :
    memberInstLevel k = .definition ↔
      k = .memberFunction true ∨ k = .unscopedEnumeration ∨ k = .anonymousUnion := by
  rcases k with (_ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp [memberInstLevel]

/-- A member declaration of a class template: the entity it declares after
substitution is computed by `entity`; `isDefinition` tells whether the
declaration in the template is a definition. -/
structure MemberDecl (Key : Type) where
  kind : ClassMemberKind
  /-- The entity declared, as a function of the class template arguments
  (e.g. the partial specialization `Inner<T, Y>` of the example). -/
  entity : List TArg → Key
  isDefinition : Bool

/-- An instantiated member declaration. -/
structure InstantiatedDecl (Key : Type) where
  entity : Key
  /-- What was instantiated ([temp.inst]/3, first sentence). -/
  level : InstLevel
  /-- The declaration corresponds to a definition in the template. -/
  fromDefinition : Bool
  deriving Repr, DecidableEq

/-- [temp.inst]/3: the member declarations produced by the implicit
instantiation of a class template specialization with arguments `args`. A
definition is instantiated only for the kinds of the second bullet (and only
if the template has one). -/
def instantiateMembers {Key} (ms : List (MemberDecl Key)) (args : List TArg) :
    List (InstantiatedDecl Key) :=
  ms.map fun m =>
    { entity := m.entity args
      level := if m.isDefinition then memberInstLevel m.kind else .declaration
      fromDefinition := m.isDefinition }

/-- [temp.inst]/3: "for the purpose of determining whether an instantiated
redeclaration is valid according to [basic.def.odr] and [class.mem], an
instantiated declaration that corresponds to a definition in the template is
considered to be a definition." -/
def InstantiatedDecl.consideredDefinition {Key} (d : InstantiatedDecl Key) : Bool :=
  d.level == .definition || d.fromDefinition

/-- [basic.def.odr]/1, [class.mem] as used by [temp.inst]/3: no entity has
more than one (considered) definition among the declarations. -/
def redeclarationsValid {Key} [DecidableEq Key] (ds : List (InstantiatedDecl Key)) : Bool :=
  ds.all fun d =>
    (ds.filter fun d' => d'.entity == d.entity && d'.consideredDefinition).length ≤ 1

/-- [temp.inst]/3: the instantiation of the member declarations of a class
template specialization is valid when the redeclarations it produces are. -/
def classInstantiationConformance {Key} [DecidableEq Key] (ms : List (MemberDecl Key))
    (args : List TArg) : Conformance :=
  diagnosable (redeclarationsValid (instantiateMembers ms args))

/-- [temp.inst]/3: every member declaration of the template is instantiated
(as a declaration or a definition). -/
theorem instantiateMembers_length {Key} (ms : List (MemberDecl Key)) (args : List TArg) :
    (instantiateMembers ms args).length = ms.length := by
  simp [instantiateMembers]

/-- [temp.inst]/3: a member defined in the template is considered defined in
the instantiation, whatever its kind. -/
theorem consideredDefinition_of_isDefinition {Key} (m : MemberDecl Key) (args : List TArg)
    (h : m.isDefinition = true) :
    ∀ d ∈ instantiateMembers [m] args, d.consideredDefinition = true := by
  simp [instantiateMembers, InstantiatedDecl.consideredDefinition, h]

section Examples3

/-- [temp.inst]/3 example: `template<class T> struct C { void f() { T x; }
void g() = delete; };` — `C<void> c;` is OK since the definition of
`C<void>::f` is not instantiated, while the definition of the deleted `g`
is. -/
example :
    (instantiateMembers (Key := String)
      [⟨.memberFunction false, fun _ => "f", true⟩, ⟨.memberFunction true, fun _ => "g", true⟩]
      [.type .void]).map (·.level) = [.declaration, .definition] := by decide

/-- [temp.inst]/3 example: `template<> void C<int>::g() { }` is an error,
a redefinition of `C<int>::g`: the instantiated deleted definition together
with the explicit specialization's definition. -/
example :
    redeclarationsValid
      (instantiateMembers (Key := String)
        [⟨.memberFunction false, fun _ => "f", true⟩, ⟨.memberFunction true, fun _ => "g", true⟩]
        [.type .int] ++ [⟨"g", .definition, false⟩]) = false := by decide

/-- The members of `Outer<T, U>` in the example of [temp.inst]/3: the
partial specializations `Inner<T, Y>` (#1a, #1b) and `Inner<U, Y>` (#2),
identified by their argument lists after substitution; `Y` (parameter 2)
stays a parameter. -/
private def outerMembers : List (MemberDecl (List Ty)) :=
  [⟨.memberTemplate, fun σ => [(Ty.param 0).subst σ, .param 2], false⟩,
   ⟨.memberTemplate, fun σ => [(Ty.param 0).subst σ, .param 2], true⟩,
   ⟨.memberTemplate, fun σ => [(Ty.param 1).subst σ, .param 2], true⟩]

/-- [temp.inst]/3 example: `Outer<int, int> outer;` is an error at #2: #1b
and #2 both redeclare `Outer<int, int>::Inner<int, Y>` and both correspond to
definitions. With distinct arguments there is no clash. -/
example : classInstantiationConformance outerMembers [.type .int, .type .int] = .illFormed ∧
    classInstantiationConformance outerMembers [.type .int, .type .char] = .wellFormed := by
  decide

/-- [temp.inst]/3 example: `template<typename T> struct Friendly {
template<typename U> friend int f(U) { return sizeof(T); } };` — the friend
`f(U)` is the same entity for every `T`. `Friendly<char> fc;` alone is fine;
adding `Friendly<float> ff;` produces a second definition of `f(U)`. -/
example :
    let friendly : List (MemberDecl String) := [⟨.friend_, fun _ => "f(U)", true⟩]
    redeclarationsValid (instantiateMembers friendly [.type .char]) = true ∧
    redeclarationsValid (instantiateMembers friendly [.type .char] ++
      instantiateMembers friendly [.type .float]) = false := by decide

end Examples3

/-! ## /6: example — which instantiations a function body requires -/

/-- The uses of the example of [temp.inst]/6. -/
inductive ZUse where
  /-- `Z<int> a;` — an object of class type. -/
  | object (cls : SpecId)
  /-- `Z<char>* p;` — a pointer to the class type. -/
  | pointer (cls : SpecId)
  /-- `a.f()` / `p->g()` — a call of a member function, which requires the
  class to be complete (class member access, [expr.ref]) and the member
  definition to exist. -/
  | memberCall (cls : SpecId) (member : String)
  deriving Repr, DecidableEq

/-- Something implicitly instantiated in the example of [temp.inst]/6. -/
inductive ZInst where
  | class_ (cls : SpecId)
  | member (cls : SpecId) (member : String)
  deriving Repr, DecidableEq

/-- [temp.inst]/2, /4: the references a use makes, each with its context. -/
def ZUse.references : ZUse → List (ZInst × ImplicitKind × ReferenceContext)
  | .object c => [(.class_ c, .classTemplateSpecialization, { requiresDefinition := true })]
  | .pointer c => [(.class_ c, .classTemplateSpecialization, {})]
  | .memberCall c m =>
    [(.class_ c, .classTemplateSpecialization, { requiresDefinition := true }),
     (.member c m, .memberOfTemplatedClass, { requiresDefinition := true })]

/-- [temp.inst]/2, /4, /12: the implicit instantiations required by a
sequence of uses of specializations none of which is a declared
specialization — and, by /12, the only ones an implementation performs. -/
def requiredInstantiations (uses : List ZUse) : List ZInst :=
  ((uses.flatMap ZUse.references).filter fun (_, k, c) =>
    implicitlyInstantiated k false c).map (·.1) |>.eraseDups

/-- [temp.inst]/6 example: `Z<int> a; Z<char>* p; Z<double>* q; a.f();
p->g();` requires `Z<int>`, `Z<int>::f()`, `Z<char>` and `Z<char>::g()`;
nothing requires `Z<double>`, `Z<int>::g()` or `Z<char>::f()`. -/
example :
    let z (t : Ty) : SpecId := ⟨⟨0⟩, [.type t]⟩
    let r := requiredInstantiations
      [.object (z .int), .pointer (z .char), .pointer (z .double),
       .memberCall (z .int) "f", .memberCall (z .char) "g"]
    r = [.class_ (z .int), .member (z .int) "f", .class_ (z .char), .member (z .char) "g"] ∧
    ZInst.class_ (z .double) ∉ r ∧ ZInst.member (z .int) "g" ∉ r ∧
    ZInst.member (z .char) "f" ∉ r := by decide

/-! ## /10, /11, /12: what an implementation may and may not instantiate -/

/-- [temp.inst]/10, /12: whether an implementation performs an implicit
instantiation. -/
inductive InstantiationStatus where
  /-- The instantiation takes place. -/
  | required
  /-- It is unspecified whether the instantiation takes place. -/
  | unspecified
  /-- The implementation shall not perform the instantiation. -/
  | prohibited
  deriving Repr, DecidableEq, Inhabited

/-- The behaviour class of the choice an implementation has
([defns.unspecified]). -/
def InstantiationStatus.behavior : InstantiationStatus → BehaviorClass
  | .unspecified => .unspecified
  | _ => .defined

/-- [temp.inst]/10: if the function selected by overload resolution
([over.match]) can be determined without instantiating a class template
definition, it is unspecified whether that instantiation actually takes
place. -/
def classInstantiationInOverloadResolution (determinableWithout : Bool) : InstantiationStatus :=
  if determinableWithout then .unspecified else .required

/-- [temp.inst]/10 example: in `f(sr)` with `S<int>& sr` and overloads
`f(int)`, `f(S<int>&)`, `f(S<float>)`, the exact match is found without
instantiating either class: instantiation of `S<int>` and of `S<float>` is
allowed but not required. -/
example : classInstantiationInOverloadResolution true = .unspecified ∧
    (classInstantiationInOverloadResolution true).behavior = .unspecified := by decide

/-- [temp.inst]/11, /5: how a function template specialization is used. -/
inductive FunctionSpecUse where
  /-- Used in a way that involves overload resolution only (/11). -/
  | overloadResolution
  /-- Referenced in a context that requires a function definition to exist,
  or whose semantics the definition affects (/5). -/
  | needsDefinition
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/11: if a function template specialization is used in a way
that involves overload resolution, a declaration of the specialization is
implicitly instantiated ([temp.over]); a definition only under /5. -/
def functionSpecInstLevel : FunctionSpecUse → InstLevel
  | .overloadResolution => .declaration
  | .needsDefinition => .definition

/-- [temp.inst]/12: the constructs an implementation shall not implicitly
instantiate unless required, and virtual member functions. -/
inductive InstantiableConstruct where
  | functionTemplate
  | variableTemplate
  | memberTemplate
  | nonVirtualMemberFunction
  | virtualMemberFunction
  | memberClass
  | staticDataMember
  /-- A substatement of a constexpr if statement ([stmt.if]). -/
  | constexprIfSubstatement
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/12: an implementation shall not implicitly instantiate a
function template, a variable template, a member template, a non-virtual
member function, a member class or static data member of a templated class,
or a substatement of a constexpr if statement, unless such instantiation is
required; it is unspecified whether it implicitly instantiates a virtual
member function of a class template that would not otherwise be
instantiated. -/
def instantiationStatus (c : InstantiableConstruct) (required : Bool) : InstantiationStatus :=
  if required then .required
  else match c with
    | .virtualMemberFunction => .unspecified
    | _ => .prohibited

/-- [temp.inst]/12: an implementation's choice of what to instantiate
conforms if it performs every required instantiation and no prohibited
one. -/
def implementationChoiceConforms (c : InstantiableConstruct) (required : Bool)
    (instantiates : Bool) : Bool :=
  match instantiationStatus c required with
  | .required => instantiates
  | .unspecified => true
  | .prohibited => !instantiates

/-- [temp.inst]/12: only for virtual member functions do both choices
conform when instantiation is not required. -/
theorem both_choices_conform_iff (c : InstantiableConstruct) :
    (implementationChoiceConforms c false true = true ∧
     implementationChoiceConforms c false false = true) ↔ c = .virtualMemberFunction := by
  cases c <;> simp [implementationChoiceConforms, instantiationStatus]

/-- [temp.inst]/12 note: instantiating a generic lambda does not require
instantiating the substatements of a constexpr if statement within its
compound-statement unless the call operator template is instantiated. -/
example : instantiationStatus .constexprIfSubstatement false = .prohibited ∧
    instantiationStatus .constexprIfSubstatement true = .required := by decide

/-- [temp.inst]/12: the stages in the life of a default argument or default
member initializer that mentions a template specialization. -/
inductive DefaultUse where
  /-- The default argument / default member initializer is merely present;
  `neededForCorrectness` tells whether instantiation is needed to determine
  its correctness. -/
  | present (neededForCorrectness : Bool)
  /-- The default argument is used in a function call. -/
  | usedInCall
  /-- The default member initializer is used in a constructor definition or
  an aggregate initialization. -/
  | usedInConstructorOrAggregateInit
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/12: the use of a template specialization in a default
argument or default member initializer shall not cause the template to be
implicitly instantiated except where needed to determine the correctness of
the default argument or default member initializer; the use of the default
argument in a call, or of the default member initializer in a constructor
definition or aggregate initialization, causes the specializations in it to
be instantiated. -/
def defaultCausesInstantiation : DefaultUse → Bool
  | .present needed => needed
  | .usedInCall => true
  | .usedInConstructorOrAggregateInit => true

/-! ## /13–/16: separately instantiated constructs and default arguments -/

/-- [temp.inst]/13: the kinds of templated function `F` distinguished. -/
inductive TemplatedFunctionKind where
  /-- A member of a local class. -/
  | memberOfLocalClass
  /-- The function call operator of the closure type of a non-generic
  *lambda-expression*. -/
  | nonGenericLambdaCallOperator
  | other
  deriving Repr, DecidableEq, Inhabited

/-- When a separately instantiated construct ([temp.decls.general]) is
instantiated. -/
inductive ConstructInstantiationTime where
  /-- When the declaration of the function is instantiated (/13). -/
  | withDeclaration
  /-- Only when needed (/14, /16). -/
  | whenNeeded
  deriving Repr, DecidableEq, Inhabited

/-- [temp.inst]/13, /16: the separately instantiated constructs of a
templated function that is a member of a local class or the call operator of
a non-generic lambda are instantiated when the declaration of the function is
instantiated; other than that, they are instantiated only when needed
([except.spec], [dcl.contract.func]). -/
def separatelyInstantiatedConstructTime : TemplatedFunctionKind → ConstructInstantiationTime
  | .memberOfLocalClass | .nonGenericLambdaCallOperator => .withDeclaration
  | .other => .whenNeeded

/-- [temp.inst]/14, /16: the context "as if" in which a default argument or
other separately instantiated construct is instantiated. `Scope` and
`Access` are the notions of [basic.scope] and [class.access]. -/
structure InstantiationContext (Scope Access : Type) where
  /-- Scope in which dependent names are looked up. -/
  scope : Scope
  /-- Template parameters and their arguments. -/
  templateArgs : List TArg
  access : Access
  /-- Point at which the instantiation is done. -/
  point : Loc
  /-- Scope in which a closure type in the construct is declared
  ([expr.prim.lambda.closure]), which determines its associated
  namespaces. -/
  closureScope : Scope
  deriving Repr, DecidableEq

/-- The facts about a function template specialization that fix how its
default arguments are instantiated ([temp.inst]/14). -/
structure FunctionSpecInfo (Scope Access : Type) where
  scope : Scope
  templateArgs : List TArg
  access : Access
  deriving Repr, DecidableEq

/-- [temp.inst]/14: *default argument instantiation*: the dependent names are
looked up, the semantics constraints are checked, and templates used in the
default argument are instantiated as if the default argument had been an
initializer used in a function template specialization with the same scope,
the same template parameters and the same access as the function template `f`
used at that point — except that the scope in which a closure type is
declared remains as determined from the context of the definition of the
default argument. -/
def defaultArgumentInstantiationContext {Scope Access} (f : FunctionSpecInfo Scope Access)
    (pointOfUse : Loc) (defaultArgDefinitionScope : Scope) : InstantiationContext Scope Access :=
  { scope := f.scope, templateArgs := f.templateArgs, access := f.access,
    point := pointOfUse, closureScope := defaultArgDefinitionScope }

/-- [temp.inst]/16: when a separately instantiated construct of a
specialization is instantiated, lookup, checking and instantiation are done
as if as part of instantiating the declaration of the specialization at that
point; closure types have no special treatment here. -/
def separateConstructInstantiationContext {Scope Access} (f : FunctionSpecInfo Scope Access)
    (point : Loc) : InstantiationContext Scope Access :=
  { scope := f.scope, templateArgs := f.templateArgs, access := f.access,
    point := point, closureScope := f.scope }

/-- [temp.inst]/14: the two "as if" contexts agree except for the scope of
closure types. -/
theorem defaultArgumentContext_eq {Scope Access} (f : FunctionSpecInfo Scope Access) (p : Loc)
    (s : Scope) :
    { defaultArgumentInstantiationContext f p s with closureScope := f.scope } =
      separateConstructInstantiationContext f p := rfl

/-- [temp.inst]/13–/15, [temp.explicit]/13: how a templated function is
used. -/
inductive FunctionUse where
  /-- A call with the given number of explicit arguments. -/
  | call (nargs : Nat)
  /-- An explicit instantiation, which does not constitute a use of a
  default argument ([temp.explicit]/13). -/
  | explicitInstantiation
  deriving Repr, DecidableEq, Inhabited

/-- A parameter's default argument in a templated function: whether, for
given template arguments, its dependent names are found and its semantic
constraints hold. -/
structure DefaultArg where
  validFor : List TArg → Bool

/-- [temp.inst]/14, /15: the default arguments instantiated by a use: for a
call, those of the parameters for which no argument is supplied ("called in a
way that requires a default argument to be used"), each independently
(/15 note); for an explicit instantiation, none ([temp.explicit]/13).
Returns parameter indices. -/
def defaultArgsInstantiated (params : List (Option DefaultArg)) : FunctionUse → List Nat
  | .call nargs =>
    (List.range params.length).filter fun i =>
      decide (nargs ≤ i) && (params.getD i none).isSome
  | .explicitInstantiation => []

/-- [temp.inst]/14: the instantiated default arguments are used as the
arguments of `f`; the use is ill-formed if an instantiated default argument
is invalid. -/
def defaultArgUseConformance (params : List (Option DefaultArg)) (args : List TArg)
    (u : FunctionUse) : Conformance :=
  diagnosable <| (defaultArgsInstantiated params u).all fun i =>
    match params.getD i none with
    | some d => d.validFor args
    | none => true

/-- [temp.inst]/14: a call supplying every argument instantiates no default
argument. -/
theorem defaultArgsInstantiated_full (params : List (Option DefaultArg)) (n : Nat)
    (h : params.length ≤ n) : defaultArgsInstantiated params (.call n) = [] := by
  simp only [defaultArgsInstantiated, List.filter_eq_nil_iff, List.mem_range]
  intro i hi
  have : ¬ n ≤ i := by omega
  simp [this]

section Examples15
/-- [temp.inst]/15 example: `template<class T> void f(T x, T y = ydef(T()),
T z = zdef(T()));` with only `A zdef(A);` declared: `ydef` is never found,
`zdef(T())` is valid for `T = A` (entity 7). -/
private def fParams : List (Option DefaultArg) :=
  [none, some ⟨fun _ => false⟩, some ⟨fun σ => σ == [.type (.named ⟨7⟩)]⟩]

/-- [temp.inst]/15 example: `f(a, b, c)` — no default argument
instantiation; `f(a, b)` — default argument `z = zdef(T())` instantiated;
`f(a)` — error: `ydef` is not declared. -/
example :
    let a : List TArg := [.type (.named ⟨7⟩)]
    defaultArgsInstantiated fParams (.call 3) = [] ∧
    defaultArgsInstantiated fParams (.call 2) = [2] ∧
    defaultArgsInstantiated fParams (.call 1) = [1, 2] ∧
    defaultArgUseConformance fParams a (.call 3) = .wellFormed ∧
    defaultArgUseConformance fParams a (.call 2) = .wellFormed ∧
    defaultArgUseConformance fParams a (.call 1) = .illFormed := by decide
end Examples15

/-! ## /18: recursive instantiation -/

/-- [temp.inst]/18, [implimits]: the implementation-defined quantity that
limits the total depth of recursive instantiations. -/
structure InstantiationLimits where
  maxDepth : Nat
  deriving Repr, DecidableEq

/-- [temp.inst]/18: `completesWithin deps n x` — the instantiation of `x`,
which requires the instantiation of each element of `deps x` (possibly of
more than one template), has recursion depth at most `n`. -/
def completesWithin {α} (deps : α → List α) : Nat → α → Bool
  | 0, _ => false
  | n + 1, x => (deps x).all (completesWithin deps n)

/-- [temp.inst]/18: the instantiation of `x` stays within the
implementation's limit. -/
def withinLimit {α} (L : InstantiationLimits) (deps : α → List α) (x : α) : Bool :=
  completesWithin deps L.maxDepth x

/-- [temp.inst]/18: an infinite recursion in instantiation: an infinite
chain of instantiations each requiring the next. -/
def InfiniteRecursion {α} (deps : α → List α) (x : α) : Prop :=
  ∃ chain : Nat → α, chain 0 = x ∧ ∀ n, chain (n + 1) ∈ deps (chain n)

/-- [temp.inst]/18: "The result of an infinite recursion in instantiation is
undefined." -/
def recursionBehavior {α} (deps : α → List α) (x : α) [Decidable (InfiniteRecursion deps x)] :
    BehaviorClass :=
  if InfiniteRecursion deps x then .undefined else .defined

/-- [temp.inst]/18: a larger limit accepts at least as much. -/
theorem completesWithin_mono {α} (deps : α → List α) (n : Nat) (x : α) :
    completesWithin deps n x = true → completesWithin deps (n + 1) x = true := by
  induction n generalizing x with
  | zero => simp [completesWithin]
  | succ n ih =>
    intro h
    rw [completesWithin] at h ⊢
    rw [List.all_eq_true] at h ⊢
    intro y hy
    exact ih y (h y hy)

/-- [temp.inst]/18: an infinite recursion exceeds every limit, whatever the
implementation-defined quantity is. -/
theorem infiniteRecursion_exceeds {α} (deps : α → List α) (x : α)
    (h : InfiniteRecursion deps x) (L : InstantiationLimits) : withinLimit L deps x = false := by
  obtain ⟨chain, h0, hs⟩ := h
  have key : ∀ n k, completesWithin deps n (chain k) = false := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      simp only [completesWithin, List.all_eq_false]
      exact ⟨chain (k + 1), hs k, by simp [ih (k + 1)]⟩
  simpa [withinLimit, h0] using key L.maxDepth 0

/-- [temp.inst]/18 example: `template<class T> class X { X<T>* p; X<T*> a; };`
— identifying `X<T*…*>` with its number of `*`s, the member `a` makes the
instantiation of `X` at depth `n` require that at depth `n + 1`; the pointer
member `p` requires nothing ([temp.inst]/2). -/
def xDeps (n : Nat) : List Nat := [n + 1]

/-- [temp.inst]/18 example: the implicit instantiation of `X<T>` recurses
infinitely. -/
theorem x_infiniteRecursion (n : Nat) : InfiniteRecursion xDeps n :=
  ⟨fun k => n + k, rfl, fun k => by simp [xDeps]; omega⟩

/-- [temp.inst]/18 example: no implementation limit lets `X<int>` be
instantiated. -/
theorem x_exceeds (L : InstantiationLimits) : withinLimit L xDeps 0 = false :=
  infiniteRecursion_exceeds _ _ (x_infiniteRecursion 0) L

/-- [temp.inst]/18: a finite chain `C<3>` → `C<2>` → `C<1>` → `C<0>`
completes within depth 4 but not within depth 3. -/
example : completesWithin (fun n => if n = 0 then [] else [n - 1]) 4 3 = true ∧
    completesWithin (fun n => if n = 0 then [] else [n - 1]) 3 3 = false := by decide

/-! ## /19: constraints are not instantiated with the specialization -/

/-- A member of a class template with its (uninstantiated) associated
constraint: a *type-constraint* or *requires-clause*, of a type `C` owned by
[temp.constr]. -/
structure ConstrainedMember (C : Type) where
  name : String
  constraint : Option C
  deriving Repr, DecidableEq

/-- A member of a class template specialization: its constraint is still the
template's, paired with the arguments to substitute when satisfaction is
determined ([temp.constr.decl], [temp.constr.atomic]). -/
structure SpecializedMember (C : Type) where
  name : String
  constraint : Option (C × List TArg)
  deriving Repr, DecidableEq

/-- [temp.inst]/19: the *type-constraint*s and *requires-clause* of a
template specialization or member function are not instantiated along with
the specialization or function itself: instantiating the class keeps every
member and leaves each constraint unsubstituted. -/
def instantiateConstrainedMembers {C} (ms : List (ConstrainedMember C)) (args : List TArg) :
    List (SpecializedMember C) :=
  ms.map fun m => ⟨m.name, m.constraint.map fun c => (c, args)⟩

/-- [temp.inst]/19: substitution into the constraints is performed when
determining whether they are satisfied (during template argument deduction
and overload resolution): the members whose constraints are satisfied, given
the satisfaction judgement `sat` of [temp.constr.constr]. -/
def satisfiedMembers {C} (sat : C → List TArg → Bool) (ms : List (SpecializedMember C)) :
    List String :=
  (ms.filter fun m => match m.constraint with
    | some (c, args) => sat c args
    | none => true).map (·.name)

/-- [temp.inst]/19: every member is part of the specialization, whether or
not its constraints are satisfied. -/
theorem instantiateConstrainedMembers_names {C} (ms : List (ConstrainedMember C))
    (args : List TArg) :
    (instantiateConstrainedMembers ms args).map (·.name) = ms.map (·.name) := by
  simp [instantiateConstrainedMembers, Function.comp_def]

/-- [temp.inst]/19: the instantiated constraint is the template's own
constraint, not a substituted one. -/
theorem instantiateConstrainedMembers_constraint {C} (ms : List (ConstrainedMember C))
    (args : List TArg) (m : SpecializedMember C) (c : C) (a : List TArg)
    (hm : m ∈ instantiateConstrainedMembers ms args) (hc : m.constraint = some (c, a)) :
    a = args ∧ ∃ m' ∈ ms, m'.constraint = some c := by
  simp only [instantiateConstrainedMembers, List.mem_map] at hm
  obtain ⟨m', hm', rfl⟩ := hm
  cases h : m'.constraint with
  | none => simp [h] at hc
  | some c' =>
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    exact ⟨hc.2.symm, m', hm', by rw [h, hc.1]⟩

section Examples19
/-- The concepts of the example of [temp.inst]/19: `C = sizeof(T) > 2` and
`D = C<T> && sizeof(T) > 4`. -/
private inductive ExConcept where
  | C | D
  deriving DecidableEq

/-- `sizeof` for the two argument types of the example (`char`, `char[8]`),
per [expr.sizeof]. -/
private def exSizeof : List TArg → Nat
  | [.type (.array (.fund .char) (some n))] => n
  | _ => 1

/-- Satisfaction of the example's concepts. -/
private def exSat : ExConcept → List TArg → Bool
  | .C, a => exSizeof a > 2
  | .D, a => exSizeof a > 2 && exSizeof a > 4

/-- The two constrained constructors of `S`. -/
private def exCtors : List (ConstrainedMember ExConcept) :=
  [⟨"#1", some .C⟩, ⟨"#2", some .D⟩]

/-- [temp.inst]/19 example: when `S<char>` is instantiated both constructors
are part of the specialization; neither constraint is satisfied, so there is
no viable constructor for `s1` (and their presence suppresses the implicit
default constructor). For `S<char[8]>` both are satisfied (and #2 is chosen
as more constrained, [temp.constr.order]). -/
example :
    let c : List TArg := [.type .char]
    let c8 : List TArg := [.type (.array .char (some 8))]
    (instantiateConstrainedMembers exCtors c).map (·.name) = ["#1", "#2"] ∧
    satisfiedMembers exSat (instantiateConstrainedMembers exCtors c) = [] ∧
    satisfiedMembers exSat (instantiateConstrainedMembers exCtors c8) = ["#1", "#2"] := by
  decide
end Examples19

end CppStd.Templates.Part04

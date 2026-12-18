import CppStd.Basic.Part01.Pre

/-!
# [basic.def] Declarations and definitions
-/

namespace CppStd.Basic.Part01

/-! ## Declarations -/

/-- Why a declaration does not define the entities it declares ([basic.def]/2). -/
inductive NonDefinitionReason where
  /-- Declares a function without specifying its body [dcl.fct.def]. -/
  | functionWithoutBody
  /-- Contains `extern` [dcl.stc] or a `linkage-specification` [dcl.link] and
  neither an `initializer` nor a `function-body`. -/
  | externOrLinkageSpecWithoutInitializerOrBody
  /-- Declares a non-inline static data member in a class definition
  [class.mem, class.static]. -/
  | staticDataMemberInClass
  /-- Declares a static data member outside a class definition where it was
  defined within the class with `constexpr` [class.static.data] (deprecated). -/
  | constexprStaticDataMemberOutsideClass
  /-- An `elaborated-type-specifier` [class.name]. -/
  | elaboratedTypeSpecifier
  /-- An `opaque-enum-declaration` [dcl.enum]. -/
  | opaqueEnumDeclaration
  /-- A `template-parameter` [temp.param]. -/
  | templateParameter
  /-- A `parameter-declaration` in a function `declarator` that is not the
  `declarator` of a `function-definition` [dcl.fct]. -/
  | parameterDeclarationInNonDefinitionDeclarator
  /-- A `typedef` declaration [dcl.typedef]. -/
  | typedefDeclaration
  /-- An `alias-declaration` [dcl.typedef]. -/
  | aliasDeclaration
  /-- A `namespace-alias-definition` [namespace.alias]. -/
  | namespaceAliasDefinition
  /-- A `using-declaration` [namespace.udecl]. -/
  | usingDeclaration
  /-- A `deduction-guide` [temp.deduct.guide]. -/
  | deductionGuide
  /-- A `static_assert-declaration` [dcl.pre]. -/
  | staticAssertDeclaration
  /-- A `consteval-block-declaration`. -/
  | constevalBlockDeclaration
  /-- An `attribute-declaration` [dcl.pre]. -/
  | attributeDeclaration
  /-- An `empty-declaration` [dcl.pre]. -/
  | emptyDeclaration
  /-- A `template-declaration` whose `template-head` is not followed by a
  `concept-definition` or a `declaration` defining a function, class, variable
  or static data member [temp.pre]. -/
  | templateDeclarationWithoutDefinition
  /-- An explicit instantiation declaration [temp.explicit]. -/
  | explicitInstantiationDeclaration
  /-- An `explicit-specialization` whose `declaration` is not a definition
  [temp.expl.spec]. -/
  | explicitSpecializationNotDefinition
  deriving Repr, DecidableEq, Inhabited

/-- A declaration as seen by [basic.pre], [basic.def] and [basic.scope]: its
form, the names it (re)introduces, the entities it declares, its other
effects, where it appears, and whether it defines what it declares. -/
structure Declaration where
  /-- Identity of the declaration within its translation unit. -/
  declId : Nat
  form : DeclarationForm
  /-- Names (re)introduced by the declaration ([basic.pre]/5). -/
  introduces : List Name
  /-- Entities declared by the declaration ([basic.def]/1). -/
  entities : List CppStd.EntityId
  /-- Whether the declaration binds its names in its target scope; friend
  declarations and declarations of template specializations do not
  ([basic.scope.scope]/2 note). -/
  bindsNames : Bool := true
  /-- Other effects ([basic.def]/1 note). -/
  effects : List DeclarationEffect := []
  /-- Scope inhabited at the declaration's locus ([basic.scope.pdecl]). -/
  locusScope : ScopeId
  /-- Target scope, when it differs from the inhabited scope ([basic.scope.scope]/2). -/
  targetScope : Option ScopeId := none
  /-- Position in the translation unit; used for precedence ([basic.scope.scope]/6). -/
  position : Nat
  /-- Why the declaration does not define what it declares ([basic.def]/2). -/
  nonDefinition : Option NonDefinitionReason := none

instance : Inhabited Declaration :=
  ⟨⟨0, .nameDeclaration, [], [], true, [], 0, none, 0, none⟩⟩

/-- [basic.pre]/5: a declaration introduces a name. -/
def Declaration.introducesName (d : Declaration) (n : Name) : Prop := n ∈ d.introduces

/-- [basic.pre]/8: a name denotes the underlying entity of the entity declared
by each declaration that introduces the name. -/
def Declaration.denotes (d : Declaration) (env : List Entity) (n : Name) (e : CppStd.EntityId) : Prop :=
  n ∈ d.introduces ∧ ∃ E ∈ env, E.id ∈ d.entities ∧ E.underlying = e

/-- [basic.pre]/5: every name is introduced by a declaration (one of the
`DeclarationForm`s). -/
structure NameEnvironment where
  declarations : List Declaration
  /-- Every name in the program is introduced by some declaration. -/
  all_names_introduced : ∀ n ∈ declarations.flatMap (·.introduces),
    ∃ d ∈ declarations, d.introducesName n

/-- The declarations that introduce a name. -/
def NameEnvironment.introducersOf (env : NameEnvironment) (n : Name) : List Declaration :=
  env.declarations.filter (fun d => d.introduces.any (fun m => m == n))

/-- [basic.pre]/5: every name has an introducer with a declaration form. -/
theorem introducesName_iff (d : Declaration) (n : Name) :
    d.introducesName n ↔ n ∈ d.introduces := Iff.rfl

/-! ## [basic.def]/1: Redeclaration and first declaration -/

/-- Reachability of declarations from declarations within a translation unit
([module.reach], owned by [module.reach]). -/
structure TranslationUnit where
  declarations : List Declaration
  /-- `reaches from to`: `to` is reachable from `from`. -/
  reaches : Declaration → Declaration → Prop
  /-- Decidability of reachability, so that the rules below can be evaluated
  on concrete translation units. -/
  decReaches : (a b : Declaration) → Decidable (reaches a b)

/-- [basic.def]/1: a declaration of `X` is a *redeclaration* of `X` if another
declaration of `X` is reachable from it. -/
def IsRedeclaration (tu : TranslationUnit) (d : Declaration) (X : CppStd.EntityId) : Prop :=
  tu.declarations.any
    (fun d' => !(d'.declId == d.declId) && d'.entities.contains X && @decide _ (tu.decReaches d d')) = true

/-- [basic.def]/1: a declaration of `X` that is not a redeclaration of `X` is a
*first declaration* of `X`. -/
def IsFirstDeclaration (tu : TranslationUnit) (d : Declaration) (X : CppStd.EntityId) : Prop :=
  d.entities.contains X = true ∧ ¬IsRedeclaration tu d X

instance (tu : TranslationUnit) (d : Declaration) (X : CppStd.EntityId) :
    Decidable (IsRedeclaration tu d X) := by
  unfold IsRedeclaration; infer_instance

instance (tu : TranslationUnit) (d : Declaration) (X : CppStd.EntityId) :
    Decidable (IsFirstDeclaration tu d X) := by
  unfold IsFirstDeclaration; infer_instance

theorem isRedeclaration_iff (tu : TranslationUnit) (d : Declaration) (X : CppStd.EntityId) :
    IsRedeclaration tu d X ↔
      ∃ d' ∈ tu.declarations, d'.declId ≠ d.declId ∧ d'.entities.contains X = true ∧
        tu.reaches d d' := by
  rw [IsRedeclaration, List.any_eq_true]
  constructor
  · rintro ⟨d', hd', hp⟩
    obtain ⟨h₁, hr⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h₁
    refine ⟨d', hd', ?_, h₃, ?_⟩
    · simpa using h₂
    · have := @decide_eq_true_iff (tu.reaches d d') (tu.decReaches d d'); simpa using this.mp hr
  · rintro ⟨d', hd', hne, hm, hr⟩
    refine ⟨d', hd', ?_⟩
    simp only [Bool.and_eq_true_iff, List.contains_iff_mem]
    exact ⟨⟨by simpa using hne, by simpa using hm⟩, by simpa using hr⟩

theorem first_or_redeclaration (tu : TranslationUnit) (d : Declaration) (X : CppStd.EntityId)
    (hA : d.entities.contains X = true) :
    IsFirstDeclaration tu d X ↔ IsRedeclaration tu d X → False := by
  simp only [IsFirstDeclaration, hA, true_and]

theorem not_first_iff (tu : TranslationUnit) (d : Declaration) (X : CppStd.EntityId)
    (hA : d.entities.contains X = true) :
    ¬IsFirstDeclaration tu d X ↔ IsRedeclaration tu d X := by
  simp only [IsFirstDeclaration, hA, true_and]
  exact ⟨fun hn => Classical.byContradiction hn, fun hr hn => hn hr⟩

/-- [basic.def]/1: a declaration may (re)introduce one or more names and/or
entities into a translation unit, and then specifies the interpretation and
semantic properties of these names. -/
def Declaration.reintroduces (d : Declaration) : Bool := d.introduces ≠ [] || d.entities ≠ []

/-- Example [basic.def]/1: `extern int a;` followed by `int a;`: the second
declaration is a redeclaration of `a`, the first is a first declaration. -/
def exampleTU : TranslationUnit :=
  { declarations :=
      [⟨0, .blockDeclaration, [.identifier "a"], [⟨7⟩], true, [], 0, none, 0,
         some .externOrLinkageSpecWithoutInitializerOrBody⟩,
       ⟨1, .initDeclarator, [.identifier "a"], [⟨7⟩], true, [], 0, none, 1, none⟩],
    reaches := fun a b => b.position < a.position,
    decReaches := fun a b => Nat.decLt b.position a.position }

example : IsRedeclaration exampleTU exampleTU.declarations[1] ⟨7⟩ := by decide
example : IsFirstDeclaration exampleTU exampleTU.declarations[0] ⟨7⟩ := by decide
#guard Declaration.reintroduces exampleTU.declarations[0]

/-! ## [basic.def]/2: Definitions -/

/-- [basic.def]/2: each entity declared by a declaration is *defined* by that
declaration unless the declaration is of one of the listed forms. -/
def IsDefinition (d : Declaration) (X : CppStd.EntityId) : Prop :=
  X ∈ d.entities ∧ d.nonDefinition = none

instance (d : Declaration) (X : CppStd.EntityId) : Decidable (IsDefinition d X) := by
  unfold IsDefinition; infer_instance

/-- [basic.def]/2: a declaration is a definition of each entity that it defines. -/
def Declaration.definedEntities (d : Declaration) : List CppStd.EntityId :=
  if d.nonDefinition.isNone then d.entities else []

theorem definedEntities_iff (d : Declaration) (X : CppStd.EntityId) :
    X ∈ d.definedEntities ↔ IsDefinition d X := by
  simp only [Declaration.definedEntities, IsDefinition]
  cases d.nonDefinition <;> simp

/-- A declaration that declares one entity and is not a definition for the
given reason. -/
def declWithReason (X : CppStd.EntityId) (r : NonDefinitionReason) : Declaration :=
  { declId := 0, form := .nameDeclaration, introduces := [], entities := [X],
    locusScope := 0, position := 0, nonDefinition := some r }

/-- [basic.def]/2 example: declarations that are definitions of their entities. -/
def exampleDefinitions : List (String × DeclarationForm) :=
  [("int a;", .initDeclarator),
   ("extern const int c = 1;", .initDeclarator),
   ("int f(int x) { return x+a; }", .initDeclarator),
   ("struct S { int a; int b; };", .classSpecifier),
   ("int X::y = 1;", .initDeclarator),
   ("enum { up, down };", .enumSpecifier),
   ("namespace N { int d; }", .nameDeclaration),
   ("X anX;", .initDeclarator)]

/-- [basic.def]/2 example: declarations that are just declarations, with the
reason each is not a definition. -/
def exampleNonDefinitions : List (String × NonDefinitionReason) :=
  [("extern int a;", .externOrLinkageSpecWithoutInitializerOrBody),
   ("extern const int c;", .externOrLinkageSpecWithoutInitializerOrBody),
   ("int f(int);", .functionWithoutBody),
   ("struct S;", .elaboratedTypeSpecifier),
   ("typedef int Int;", .typedefDeclaration),
   ("namespace N1 = N;", .namespaceAliasDefinition),
   ("extern X anotherX;", .externOrLinkageSpecWithoutInitializerOrBody),
   ("using N::d;", .usingDeclaration),
   ("static int y;", .staticDataMemberInClass)]

-- Every non-definition example declares nothing as a defined entity.
#guard (exampleNonDefinitions.map (fun e => (declWithReason ⟨0⟩ e.2).definedEntities == [])).all id
#guard exampleNonDefinitions.all (fun e => (declWithReason ⟨0⟩ e.2).nonDefinition.isSome)
#guard exampleDefinitions.length == 8

/-- Example [basic.def]/2: `int f(int x) { return x; }` defines both `f` and
the parameter `x` (a parameter-declaration in a function-definition's
declarator is defined). -/
def exampleFunctionDef : Declaration :=
  { declId := 0, form := .initDeclarator, introduces := [.identifier "f"],
    entities := [⟨1⟩, ⟨2⟩], locusScope := 0, position := 0 }

example : IsDefinition exampleFunctionDef ⟨1⟩ := by decide
example : IsDefinition exampleFunctionDef ⟨2⟩ := by decide
example : IsDefinition exampleTU.declarations[1] ⟨7⟩ := by decide
example : ¬IsDefinition exampleTU.declarations[0] ⟨7⟩ := by decide
example : (declWithReason ⟨5⟩ .functionWithoutBody).definedEntities = [] := by decide

/-! ## [basic.def]/5: Object definitions -/

/-- Type properties from other clauses ([term.incomplete.type], [class.abstract]). -/
structure TypeFacts where
  /-- Whether a type is complete [term.incomplete.type]. -/
  isComplete : CppType → Bool
  /-- Whether a class type is an abstract class [class.abstract]. -/
  isAbstractClass : EntityId → Bool

/-- [basic.def]/5: in the definition of an object, the type of that object
shall not be an incomplete type, an abstract class type, or a (possibly
multidimensional) array thereof. -/
def objectTypeWellFormed (F : TypeFacts) : QualType → Bool
  | .mk _ (.array elem _) => objectTypeWellFormed F elem
  | q => F.isComplete q.ty && !(match q.ty with | .class_ c => F.isAbstractClass c | _ => false)

/-- The rule of [basic.def]/5 as a requirement. -/
def objectDefinitionTypeRequirement (F : TypeFacts) (ty : QualType) :
    CppStd.Requirement :=
  { holds := objectTypeWellFormed F ty = true, onViolation := .illFormed }

/-- Example facts: `int` is complete; `struct S` (id 1) is only declared; the
class with id 2 is abstract. -/
def exampleFacts : TypeFacts :=
  { isComplete := fun t =>
      match t with
      | .class_ ⟨1⟩ => false
      | .fundamental .void => false
      | _ => true
    , isAbstractClass := fun c => c.id == 2 }

#guard objectTypeWellFormed exampleFacts (QualType.unqual (CppType.fundamental .int))
#guard objectTypeWellFormed exampleFacts (.mk CV.c (CppType.fundamental .int))
#guard objectTypeWellFormed exampleFacts (.mk {} (.array (CppType.fundamental .int) (some 3)))
#guard objectTypeWellFormed exampleFacts (CppType.pointer (.mk CV.none (CppType.class_ ⟨1⟩)))
#guard !objectTypeWellFormed exampleFacts (QualType.unqual (CppType.class_ ⟨1⟩))
#guard !objectTypeWellFormed exampleFacts (.mk {} (.array (CppType.class_ ⟨1⟩) (some 3)))
#guard !objectTypeWellFormed exampleFacts
    (.mk {} (.array (.mk {} (.array (CppType.class_ ⟨2⟩) (some 2))) (some 2)))
#guard (objectDefinitionTypeRequirement exampleFacts (QualType.unqual (CppType.class_ ⟨1⟩))).onViolation == CppStd.Conformance.illFormed
example : ¬(objectDefinitionTypeRequirement exampleFacts (QualType.unqual (CppType.class_ ⟨1⟩))).holds := by unfold objectDefinitionTypeRequirement; decide

end CppStd.Basic.Part01

import CppStd.Basic.Part02.Splice

/-!
# [basic.link]/8–19: the same entity, consistency, names, exposures and TU-local entities
-/

namespace CppStd.Basic.Part02

/-! ## [basic.link]/8: Declarations that declare the same entity -/

/-- Facts owned by other subclauses that the rules of [basic.link] need. -/
structure LinkRules where
  /-- [basic.scope.scope]: whether two declarations correspond. -/
  corresponds : Decl → Decl → Bool := fun a b => a.name == b.name
  /-- [basic.link]/11: equality of types after all adjustments, where array
  types may differ by the presence or absence of a major array bound. -/
  typeEquiv : CppType → CppType → Bool := fun _ _ => false
  /-- [temp.over.link]: equivalence of `template-head`s (given as classes). -/
  headEquiv : Nat → Nat → Bool := fun a b => a == b
  /-- [basic.def.odr], [basic.link]/13: whether an entity is a function or function template. -/
  isFunctionEntity : CppStd.EntityId → Bool := fun _ => false
  /-- [expr.const]: whether a value or object is usable in constant expressions. -/
  usableInConstantExpressions : CppStd.EntityId → Bool := fun _ => false
  deriving Inhabited

namespace Program

/-- Whether the declaration's target scope is a function, prototype or template parameter scope. -/
def targetScopeIsParameterScope (p : Program) (d : Decl) : Bool :=
  match (p.scope d.scope).kind with
  | .function | .prototype | .templateParam => true
  | _ => false

/-- [basic.link]/8: two declarations declare the same entity if, considering
declarations of unnamed types to introduce their names for linkage purposes,
they correspond, have the same target scope that is not a function or template
parameter scope, neither is a name-independent declaration, both or neither
declare a type alias, both or neither declare a namespace alias, and they
appear in the same translation unit, or declare aliases with the same underlying
entity, or declare names with module or external linkage attached to the same module. -/
def declareSameEntity (p : Program) (r : LinkRules) (d₁ d₂ : Decl) : Bool :=
  r.corresponds d₁ d₂ && d₁.scope == d₂.scope && !p.targetScopeIsParameterScope d₁ &&
    !p.targetScopeIsParameterScope d₂ && !d₁.attrs.isNameIndependent && !d₂.attrs.isNameIndependent &&
    (d₁.attrs.isAlias == d₂.attrs.isAlias) &&
    (d₁.tu == d₂.tu
      || (d₁.attrs.isAlias && d₁.aliasOf == d₂.aliasOf)
      || ((p.nameLinkage d₁ == .module || p.nameLinkage d₁ == .external) &&
          (p.nameLinkage d₂ == .module || p.nameLinkage d₂ == .external) && p.moduleOf d₁ == p.moduleOf d₂))

/-- [basic.link]/8: whether a declaration declares an entity (the same one) as another. -/
def declaresSameEntityAs (p : Program) (r : LinkRules) (d₁ d₂ : Decl) : Prop :=
  p.declareSameEntity r d₁ d₂ = true

end Program

/-! ## [basic.link]/9, /10: Conflicts across translation units -/

namespace Program

/-- [basic.link]/9: if a declaration `h` that declares a name with internal
linkage precedes a declaration `d` in another translation unit and would
declare the same entity as `d` if it appeared in that unit, the program is
ill-formed. As the example shows, the conflict also arises when `d` precedes
`h` (the declaration `d` is then reachable from `h`'s translation unit), so
either ordering is reported. -/
def internalLinkageConflict (p : Program) (r : LinkRules) (d h : Decl) : Bool :=
  p.nameLinkage h == .internal && h.tu != d.tu &&
    (p.precedes d.tu d.locus h || p.precedes h.tu h.locus d) &&
    p.declareSameEntity r d { h with tu := d.tu }

/-- [basic.link]/10: if two declarations correspond but are attached to
different modules, the program is ill-formed if one precedes the other. -/
def moduleAttachmentConflict (p : Program) (r : LinkRules) (d₁ d₂ : Decl) : Bool :=
  r.corresponds d₁ d₂ && p.moduleOf d₁ != p.moduleOf d₂ &&
    (p.precedes d₂.tu d₂.locus d₁ || p.precedes d₁.tu d₁.locus d₂)

/-- [basic.link]/10: as a consequence of these rules, all declarations of an
entity are attached to the same module; the entity is said to be *attached* to
that module. -/
def entityAttachedTo (p : Program) (r : LinkRules) (d : Decl) : Option Nat :=
  if p.decls.all fun k => ¬(r.corresponds d k) || p.moduleOf k == p.moduleOf d then
    some (p.moduleOf d)
  else none

end Program

/-! ## [basic.link]/11: Consistency of declarations -/

/-- What a declaration declares an entity to be, for the consistency rules. -/
inductive EntityDescription where
  /-- A variable or function of a type. -/
  | variableOrFunction (isVariable : Bool) (ty : CppType)
  /-- An enumerator. -/
  | enumerator
  /-- A namespace. -/
  | namespace_
  /-- A type of a kind ([dcl.type.elab]): class, union, enum, typedef. -/
  | type (kind : Nat)
  /-- A class template. -/
  | classTemplate (kind : Nat) (head : Nat)
  /-- A function template or (partial specialization of a) variable template. -/
  | functionOrVariableTemplate (isVariable : Bool) (head : Nat) (ty : CppType)
  /-- An alias template. -/
  | aliasTemplate (head : Nat) (definingType : CppType)
  /-- A concept. -/
  | concept
  /-- Anything else. -/
  | other
  deriving Inhabited

/-- [basic.link]/11: the consistency of two declarations of the same entity.
Types are compared after all adjustments; array types may differ by the
presence or absence of a major array bound; template heads must be equivalent. -/
def EntityDescription.consistent (r : LinkRules) (a b : EntityDescription) : Bool :=
  match a, b with
  | .variableOrFunction v t, .variableOrFunction v' t' => v == v' && (r.typeEquiv t t' || r.typeEquiv t' t)
  | .enumerator, .enumerator => true
  | .namespace_, .namespace_ => true
  | .type k, .type k' => k == k'
  | .classTemplate k h, .classTemplate k' h' => k == k' && r.headEquiv h h'
  | .functionOrVariableTemplate v h t, .functionOrVariableTemplate v' h' t' =>
    v == v' && r.headEquiv h h' && r.typeEquiv t t'
  | .aliasTemplate h t, .aliasTemplate h' t' => r.headEquiv h h' && r.typeEquiv t t'
  | .concept, .concept => true
  | .other, .other => true
  | _, _ => false

/-- The description of what a declaration declares, as far as it is recorded. -/
def Decl.description (d : Decl) : EntityDescription :=
  match d.kind with
  | .variable_ => .variableOrFunction true (d.ty.getD (.fundamental .void))
  | .function => .variableOrFunction false (d.ty.getD (.fundamental .void))
  | .enumerator => .enumerator
  | .namespace_ => .namespace_
  | .class_ => .type 0 | .enum => .type 1 | .typeAlias => .type 2
  | .classTemplate => .classTemplate 0 (d.templateHead.getD 0)
  | .functionTemplate => .functionOrVariableTemplate false (d.templateHead.getD 0) (d.ty.getD (.fundamental .void))
  | .variableTemplate => .functionOrVariableTemplate true (d.templateHead.getD 0) (d.ty.getD (.fundamental .void))
  | .aliasTemplate => .aliasTemplate (d.templateHead.getD 0) (d.ty.getD (.fundamental .void))
  | .concept => .concept
  | _ => .other

namespace Program

/-- [basic.link]/11: two declarations of the same entity shall describe it
consistently; no diagnostic is required if neither declaration is reachable
from the other. -/
def declarationsConsistent (p : Program) (r : LinkRules) (d₁ d₂ : Decl) : CppStd.Conformance :=
  if EntityDescription.consistent r (Decl.description d₁) (Decl.description d₂) then .wellFormed
  else if p.reachable d₂.locus d₁ || p.reachable d₁.locus d₂ then .illFormed else .illFormedNDR

/-- The conformance of a program with respect to [basic.link]/9, /10 and /11:
for every pair of declarations that declare the same entity, the declarations
are consistent, and no internal-linkage or module-attachment conflict occurs. -/
def linkConformance (p : Program) (r : LinkRules) : CppStd.Conformance :=
  let bad := p.decls.flatMap fun a => p.decls.filter fun b =>
    p.internalLinkageConflict r a b || p.moduleAttachmentConflict r a b ||
      (p.declareSameEntity r a b && (p.declarationsConsistent r a b == .illFormed))
  let ndr := p.decls.flatMap fun a => p.decls.filter fun b =>
    p.declareSameEntity r a b && p.declarationsConsistent r a b == .illFormedNDR
  if !bad.isEmpty then .illFormed else if !ndr.isEmpty then .illFormedNDR else .wellFormed

end Program

/-! ## [basic.link]/13: Naming an entity -/

/-- The entities a declaration names outside of its (ignorable) function body,
initializer, friend declarations and constant references. -/
def Decl.namesCore (r : LinkRules) (d : Decl) (e : CppStd.EntityId) : Bool :=
  d.naming.lambdas.contains e.id || d.naming.reflected.contains e.id ||
    (d.attrs.isInjected && d.naming.injectedMemberTypes.contains e.id) ||
    (if r.isFunctionEntity e then d.naming.namedFunctions.contains e.id || d.naming.overloadSets.any (·.contains e.id)
      else d.naming.denoted.contains e.id)

/-- [basic.link]/13: a declaration `d` names an entity `e` if it contains a
`lambda-expression` whose closure type is `e`, a `reflect-expression` or
`splice-specifier` that represents or designates `e`, is an injected
declaration whose characteristic sequence contains a data member description
with type `e`, contains an `id-expression`, `type-specifier`,
`nested-name-specifier`, `template-name` or `concept-name` denoting `e` (if
`e` is not a function or function template), or contains an expression naming
`e` or an `id-expression` referring to a set of overloads containing `e` (if
`e` is a function or function template). -/
def Decl.namesEntity (r : LinkRules) (d : Decl) (e : CppStd.EntityId) : Bool :=
  d.namesCore r e ||
    (d.naming.bodyNames ++ d.naming.initializerNames ++ d.naming.friendNames ++ d.naming.constRefNames).contains e.id

/-- What a program knows about an entity for the TU-local rules. -/
structure EntityFacts where
  /-- The kind of the entity. -/
  kind : DeclKind := .other
  /-- Linkage of its name, if it has one. -/
  nameLinkage : Linkage := .none
  /-- Whether it has a name with linkage. -/
  hasLinkageName : Bool := false
  /-- The entity within whose definition it is declared or introduced by a
  `lambda-expression`, if any. -/
  declaredWithin : Option CppStd.EntityId := none
  /-- Whether it is introduced by a `lambda-expression`. -/
  isClosure : Bool := false
  /-- A type with no name that is defined outside a `class-specifier`,
  function body or `initializer`, or is introduced by a
  `defining-type-specifier` used to declare only TU-local entities. -/
  isUnnamedTypeDefinedOutside : Bool := false
  /-- Whether it is introduced by a `defining-type-specifier`. -/
  introducedByDefiningTypeSpecifier : Bool := false
  /-- Whether it is a reflection value representing an annotation. -/
  isAnnotationReflection : Bool := false
  /-- The template of which it is a specialization. -/
  template : Option CppStd.EntityId := none
  /-- The template arguments of its specialization. -/
  templateArgs : List CppStd.EntityId := []
  /-- Whether it is of class or array type with subobjects or references to members. -/
  subobjects : List CppStd.EntityId := []
  /-- Whether it is, or is a pointer to, a function, or is the object of a variable. -/
  functionOrVariable : Option CppStd.EntityId := none
  deriving Repr, Inhabited

/-- The environment of entity facts. -/
abbrev EntityEnv := CppStd.EntityId → EntityFacts

/-- The declarations that declare or define an entity. -/
def Program.entityDeclarations (p : Program) (e : CppStd.EntityId) : List Decl :=
  p.decls.filter fun d => d.entity == e

/-- [basic.link]/14: the entities a declaration names, ignoring the
`function-body` of a non-inline function or function template (but not the
deduced return type), the `initializer` of a variable or variable template
(but not the variable's type; a `constexpr` variable definition is itself
covered by the second clause of the exposure rule), friend declarations in a
class definition, and references to non-volatile `const` objects or references
with internal or no linkage initialized with a constant expression that is not
an odr-use (which are never counted). -/
def Decl.namesIgnoring (r : LinkRules) (d : Decl) (e : CppStd.EntityId) : Bool :=
  let names := d.namesCore r e
  let body := d.naming.bodyNames.contains e.id && (!d.kind.isFunction || d.attrs.isInline)
  let init := d.naming.initializerNames.contains e.id && d.attrs.isConstexprVariableDef
  let friends := d.naming.friendNames.contains e.id && !d.attrs.friendOf.isSome
  names || body || init || friends

namespace Program

-- [basic.link]/15, /14, /16: mutually recursive notions of a TU-local
-- entity, an exposure and a TU-local value, computed with `fuel` steps.
mutual

  /-- An entity is *TU-local* if it is a type, type alias, namespace, namespace
  alias, function, variable or template whose name has internal linkage or
  which has no name with linkage and is declared, or introduced by a
  `lambda-expression`, within the definition of a TU-local entity; a type with
  no name defined outside a `class-specifier`, function body or `initializer`,
  or introduced by a `defining-type-specifier` used to declare only TU-local
  entities; a specialization of a TU-local template; a specialization of a
  template with any TU-local template argument; or a specialization of a
  template whose declaration is an exposure. -/
  def tuLocalAux (p : Program) (r : LinkRules) (env : EntityEnv) : Nat → CppStd.EntityId → Bool := fun
    | 0, _ => false
    | fuel + 1, e =>
      let f := env e
      f.nameLinkage == .internal
      || (!f.hasLinkageName &&
          (match f.declaredWithin with
           | some w => p.tuLocalAux r env fuel w || (f.isClosure && (env w).isClosure && p.tuLocalAux r env fuel w)
           | none => false))
      || (f.isUnnamedTypeDefinedOutside && (!f.introducedByDefiningTypeSpecifier ||
          (p.entityDeclarations e).all fun d => p.isExposureAux r env fuel d))
      || (match f.template with
          | some t => p.tuLocalAux r env fuel t || f.templateArgs.any (fun a => p.tuLocalAux r env fuel a)
            || (p.entityDeclarations t).any (p.isExposureAux r env fuel ·)
          | none => false)

  /-- [basic.link]/14: a declaration is an *exposure* if it names a TU-local
  entity (ignoring the parts listed in `Decl.namesIgnoring`), or defines a
  `constexpr` variable initialized to a TU-local value (its initializer names
  a TU-local entity). -/
  def isExposureAux (p : Program) (r : LinkRules) (env : EntityEnv) : Nat → Decl → Bool
    | 0, _ => false
    | fuel + 1, d =>
      p.decls.any fun k => p.tuLocalAux r env fuel k.entity && d.namesIgnoring r k.entity
      || (d.attrs.isConstexprVariableDef &&
          (d.naming.denoted ++ d.naming.initializerNames ++ d.naming.bodyNames).any (fun v => p.tuLocalValueAux r env fuel ⟨v⟩))

  /-- [basic.link]/16: a value or object is TU-local if it is of TU-local type;
  is, or is a pointer to, a TU-local function or the object associated with a
  TU-local variable; is an object of class or array type any of whose
  subobjects, or objects referenced by non-static data members of reference
  type, is TU-local and usable in constant expressions; or is a reflection
  value that represents a TU-local entity, value or object, an annotation, a
  base class relationship with a TU-local side, or a data member description
  with a TU-local type. -/
  def tuLocalValueAux (p : Program) (r : LinkRules) (env : EntityEnv) : Nat → CppStd.EntityId → Bool := fun
    | 0, _ => false
    | fuel + 1, v =>
      let f := env v
      p.tuLocalAux r env fuel v
      || (match f.functionOrVariable with | some e => p.tuLocalAux r env fuel e | none => false)
      || (f.subobjects.any fun s => p.tuLocalAux r env fuel s && r.usableInConstantExpressions s)
      || (match f.template with
          | some t =>
            (p.tuLocalAux r env fuel t) || f.isAnnotationReflection ||
              (match f.declaredWithin with
               | some d => p.tuLocalAux r env fuel d || f.templateArgs.any (fun a => p.tuLocalAux r env fuel a)
               | none => false)
          | none => false)
end

/-- The TU-local entities, exposures and values of a program (the fixed points). -/
def isTULocal (p : Program) (r : LinkRules) (env : EntityEnv) (e : CppStd.EntityId) : Bool :=
  p.tuLocalAux r env (p.decls.length + 1) e

/-- Whether a declaration is an exposure. -/
def isExposure (p : Program) (r : LinkRules) (env : EntityEnv) (d : Decl) : Bool :=
  p.isExposureAux r env (p.decls.length + 1) d

/-- Whether a value or object is TU-local. -/
def isTULocalValue (p : Program) (r : LinkRules) (env : EntityEnv) (v : CppStd.EntityId) : Bool :=
  p.tuLocalValueAux r env (p.decls.length + 1) v

/-- [basic.link]/17: if a (possibly instantiated) declaration of, or a
deduction guide for, a non-TU-local entity in a module interface unit (outside
the `private-module-fragment`) or module partition is an exposure, the program
is ill-formed; such a declaration in any other context is deprecated. -/
def exposureConformance (p : Program) (r : LinkRules) (env : EntityEnv) (d : Decl) : Option CppStd.Conformance :=
  if p.isExposure r env d && !p.isTULocal r env d.entity then
    some (if p.inModuleInterfacePortion d then .illFormed else .illFormedNDR)
  else none

/-- [basic.link]/18: if a declaration that appears in one translation unit
names a TU-local entity declared in another translation unit that is not a
header unit, the program is ill-formed. A declaration instantiated for a
template specialization appears at the point of instantiation of the
specialization: `d` is taken to appear in translation unit `tu`. -/
def crossTranslationUnitNaming (p : Program) (r : LinkRules) (env : EntityEnv) (tu : Nat) (d : Decl) : Bool :=
  p.decls.any fun k =>
    p.isTULocal r env k.entity && d.namesEntity r k.entity && k.tu != tu && !(p.unit k.tu).isHeaderUnit

end Program

/-! ### Checks -/

namespace LinkChecks

def rules : LinkRules :=
  { corresponds := fun a b => a.name == b.name, typeEquiv := fun a b => match a, b with
    | .fundamental x, .fundamental y => x == y
    | _, _ => false }

def scopes : List Scope :=
  [{ id := 0, kind := .namespace }, { id := 1, kind := .function, parent := some 0 }]
-- All declarations of `prog` are in the same translation unit and reachable from one another.
def prog : Program := { scopes := scopes, units := [{ id := 0 }], decls := [], reachable := fun _ _ => true }

def var (id : Nat) (ty : Fundamental) : Decl :=
  { Decl.mkSimple id 0 (.ordinary "g") .variable_ id with ty := some (.fundamental ty) }
def fn (id : Nat) (ty : Fundamental) : Decl :=
  { Decl.mkSimple id 0 (.ordinary "g") .function id with ty := some (.fundamental ty) }

-- `void g(); void g(int); int g();`: `g()` and `g(int)` are different entities; `g()` and `int g()` the same one.
def g0 : Decl := fn 1 .void
def gInt : Decl := { fn 2 .void with ty := some (.function (.mk {} (.fundamental .void)) [.mk {} (.fundamental .int)] false {} none false) }
def gRet : Decl := { fn 3 .int with entity := ⟨1⟩ }
#guard prog.declareSameEntity rules g0 gRet
#guard prog.declareSameEntity rules gInt gRet
#guard (prog.declarationsConsistent rules gInt gRet) == .illFormed
#guard prog.declareSameEntity rules g0 { gRet with scope := 1 } == false
-- In different translation units, external linkage attaches both to the global module: same entity.
#guard prog.declareSameEntity rules g0 { gRet with tu := 1 }
#guard (prog.declarationsConsistent rules g0 gRet) == .illFormed
#guard (prog.declarationsConsistent rules g0 { gRet with ty := some (.fundamental .void) }) == .wellFormed
-- `void h(); namespace h {}`: same entity, inconsistent kinds.
def hFn : Decl := { Decl.mkSimple 4 0 (.ordinary "h") .function 4 with ty := some (.fundamental .void) }
def hNs : Decl := { Decl.mkSimple 5 0 (.ordinary "h") .namespace_ 5 with entity := ⟨4⟩ }
#guard prog.declareSameEntity rules hFn hNs
#guard (prog.declarationsConsistent rules hFn hNs) == .illFormed
-- Class templates: same kind and equivalent template-head; default template arguments may differ.
def ct (id head : Nat) : Decl :=
  { Decl.mkSimple id 0 (.ordinary "TC") .classTemplate id with templateHead := some head, entity := ⟨9⟩ }
#guard (prog.declarationsConsistent rules (ct 1 1) (ct 2 1)) == .wellFormed
#guard (prog.declarationsConsistent rules (ct 1 1) (ct 2 2)) == .illFormed
-- No diagnostic is required if neither declaration is reachable from the other.
-- Neither declaration is reachable from the other.
def prog2 : Program := { prog with reachable := fun _ _ => false }
#guard (prog2.declarationsConsistent rules g0 { gRet with id := 7 }) == .illFormedNDR
-- Types alias are never the same entity as non-aliases.
#guard prog.declareSameEntity rules { g0 with attrs := { isAlias := true } } gRet == false
-- Declarations in different translation units attached to the same named module.
def progM : Program := { prog with units := [{ id := 0, module := 1 }, { id := 1, module := 1 }] }
#guard progM.declareSameEntity rules g0 { gRet with tu := 1 }
#guard !progM.declareSameEntity rules g0 { gRet with tu := 1, attrs := { isStatic := true } }

/-- [basic.link]/9, /10: the example. -/
def declsH1 : Decl := { Decl.mkSimple 1 0 (.ordinary "f") .function 1 with attrs := { isExported := true } }
def declsH2 : Decl := { Decl.mkSimple 2 0 (.ordinary "g") .function 2 with attrs := { isExported := true } }
def mG : Decl := { Decl.mkSimple 3 0 (.ordinary "g") .function 3 with tu := 1 }
def h3 : Decl := { Decl.mkSimple 4 0 (.ordinary "h") .function 4 with tu := 1, attrs := { isExported := true } }
def k4 : Decl := { Decl.mkSimple 5 0 (.ordinary "k") .function 5 with tu := 1, attrs := { isExported := true } }
def otherH : Decl := { Decl.mkSimple 6 0 (.ordinary "h") .function 6 with tu := 2, attrs := { isStatic := true } }
def otherK : Decl := { Decl.mkSimple 7 0 (.ordinary "k") .function 7 with tu := 2 }
def progEx : Program :=
  { scopes := scopes, units := [{ id := 0 }, { id := 1, module := 1, isInterface := true, imports := [0] },
      { id := 2, imports := [1] }],
    decls := [declsH1, declsH2, mG, h3, k4, otherH, otherK] }
-- `int g();` in `M` corresponds to #2 but is attached to `M`.
#guard progEx.moduleAttachmentConflict rules mG declsH2
-- `static int h();` in the other unit conflicts with #3 (internal linkage).
#guard progEx.internalLinkageConflict rules h3 otherH
-- `int k();` there corresponds to #4, attached to a different module, and #4 precedes it.
#guard progEx.moduleAttachmentConflict rules otherK k4
#guard (progEx.linkConformance rules) == .illFormed
-- All declarations of `f` are attached to the global module.
#guard progEx.entityAttachedTo rules declsH1 == some 0
#guard progEx.entityAttachedTo rules k4 == none

/-- [basic.link]/13: a declaration names an entity. -/
def lam : Decl := { Decl.mkSimple 8 0 (.ordinary "x") .variable_ 8 with naming := { lambdas := [42] } }
#guard lam.namesEntity rules ⟨42⟩
#guard !lam.namesEntity rules ⟨43⟩
def injected : Decl := { Decl.mkSimple 9 0 (.ordinary "y") .variable_ 9 with
  attrs := { isInjected := true }, naming := { injectedMemberTypes := [7] } }
#guard injected.namesEntity rules ⟨7⟩
-- A function is named only by expressions naming it or overload sets containing it.
def fnRules : LinkRules := { rules with isFunctionEntity := fun e => e.id == 5 }
def caller : Decl := { Decl.mkSimple 10 0 (.ordinary "z") .variable_ 10 with naming := { namedFunctions := [5], denoted := [5] } }
#guard caller.namesEntity fnRules ⟨5⟩
#guard !caller.namesEntity fnRules ⟨5⟩ == false
def denoter : Decl := { Decl.mkSimple 11 0 (.ordinary "w") .variable_ 11 with naming := { denoted := [5] } }
#guard !denoter.namesEntity fnRules ⟨5⟩
#guard denoter.namesEntity rules ⟨5⟩
def set : Decl := { Decl.mkSimple 12 0 (.ordinary "v") .variable_ 12 with naming := { overloadSets := [[4, 5]] } }
#guard set.namesEntity fnRules ⟨5⟩
#guard !set.namesEntity fnRules ⟨6⟩

/-- [basic.link]/14: exposures ignore the body of a non-inline function, the
initializer of a variable, friend declarations in a class definition, and
non-odr-used constant references. -/
def tuLocalFacts : EntityEnv := fun e =>
  if e.id == 1 then { nameLinkage := .internal, kind := .function } else default
def names (n : List Nat) : NamingInfo := { bodyNames := n }
def nonInline : Decl := { Decl.mkSimple 20 0 (.ordinary "a") .function 20 with naming := names [1] }
def inlineF : Decl := { nonInline with id := 21, attrs := { isInline := true } }
def inlineT : Decl := { nonInline with id := 22, kind := .functionTemplate, attrs := { isInline := true } }
def prog3 : Program := { prog with decls := [Decl.mkSimple 1 0 (.ordinary "f") .function 1, nonInline, inlineF, inlineT] }
#guard prog3.isTULocal rules tuLocalFacts ⟨1⟩
#guard !prog3.isExposure rules tuLocalFacts nonInline
#guard prog3.isExposure rules tuLocalFacts inlineF
#guard prog3.isExposure rules tuLocalFacts inlineT
def inits : Decl := { Decl.mkSimple 23 0 (.ordinary "b") .variable_ 23 with
  attrs := { isDefinition := true }, naming := { initializerNames := [1] } }
#guard !prog3.isExposure rules tuLocalFacts inits
-- A constexpr variable initialized to a TU-local value is an exposure.
def constexprInit : Decl := { inits with id := 24, attrs := { isDefinition := true, isConstexprVariableDef := true } }
#guard prog3.isExposure rules tuLocalFacts constexprInit
#guard !prog3.isExposure rules tuLocalFacts { constexprInit with naming := { initializerNames := [99] } }
def friends : Decl := { Decl.mkSimple 25 0 (.ordinary "c") .function 25 with
  attrs := { friendOf := some 9 }, naming := { friendNames := [1] } }
#guard !prog3.isExposure rules tuLocalFacts friends
def constRefs : Decl := { Decl.mkSimple 26 0 (.ordinary "d") .variable_ 26 with
  attrs := { isDefinition := true }, naming := { constRefNames := [1] } }
#guard !prog3.isExposure rules tuLocalFacts constRefs
#guard !prog3.isExposure rules tuLocalFacts { constRefs with attrs := { isDefinition := true, isConstexprVariableDef := true } }
-- A declaration that names nothing is not an exposure.
#guard !prog3.isExposure rules tuLocalFacts { Decl.mkSimple 27 0 (.ordinary "f") .function 27 with entity := ⟨1⟩ }
-- An exposure that is itself a declaration of a TU-local entity: /17 does not apply.
#guard prog3.isExposure rules tuLocalFacts { nonInline with entity := ⟨1⟩, attrs := { isInline := true } }
#guard prog3.exposureConformance rules tuLocalFacts { nonInline with entity := ⟨1⟩, attrs := { isInline := true } } == none
#guard prog3.exposureConformance rules tuLocalFacts { nonInline with attrs := { isInline := true } } == some .illFormedNDR

/-- [basic.link]/17: exposures in a module interface unit. -/
def progI : Program := { prog3 with units := [{ id := 0, module := 1, isInterface := true }] }
#guard progI.exposureConformance rules tuLocalFacts inlineF == some .illFormed
#guard progI.exposureConformance rules tuLocalFacts { inlineF with attrs := { isInline := true, inPrivateModuleFragment := true } } ==
  some .illFormedNDR
-- Outside a module interface unit the declaration is deprecated (ill-formed, no diagnostic required).
#guard prog3.exposureConformance rules tuLocalFacts inlineF == some .illFormedNDR

/-- [basic.link]/15: the other ways of being TU-local. -/
def chainFacts : EntityEnv := fun e =>
  match e.id with
  | 1 => { nameLinkage := .internal }
  | 2 => { declaredWithin := some ⟨1⟩, isClosure := true }
  | 3 => { isUnnamedTypeDefinedOutside := true }
  | 4 => { isUnnamedTypeDefinedOutside := true, introducedByDefiningTypeSpecifier := true }
  | 5 => { template := some ⟨1⟩ }
  | 6 => { template := some ⟨9⟩, templateArgs := [⟨1⟩] }
  | 7 => { template := some ⟨9⟩ }
  | _ => default
def decl4 : Decl := { Decl.mkSimple 4 0 (.ordinary "u") .variable_ 4 with entity := ⟨4⟩, naming := { denoted := [1] } }
-- The body of a (non-inline) function template is ignored, so `T` is not an exposure.
def declT : Decl := { Decl.mkSimple 9 0 (.ordinary "T") .functionTemplate 9 with
  entity := ⟨9⟩, templateHead := some 1, naming := { bodyNames := [1] } }
def declNonT : Decl := { Decl.mkSimple 10 0 (.ordinary "t") .variable_ 10 with entity := ⟨10⟩ }
def progChain : Program :=
  { prog with
    decls := [Decl.mkSimple 1 0 (.ordinary "f") .function 1, decl4, declT, declNonT, { declNonT with id := 7, entity := ⟨7⟩ }] }
#guard progChain.isTULocal rules chainFacts ⟨1⟩
#guard progChain.isTULocal rules chainFacts ⟨2⟩
#guard progChain.isTULocal rules chainFacts ⟨3⟩
-- A defining-type-specifier-declared unnamed type is TU-local only if all the entities it declares are exposures.
-- A defining-type-specifier-declared unnamed type all of whose declarations are exposures is TU-local.
#guard progChain.isTULocal rules chainFacts ⟨4⟩
-- ... but not if one of them is not an exposure.
def decl4b : Decl := { decl4 with id := 14, entity := ⟨14⟩, naming := {} }
#guard !({ progChain with decls := progChain.decls ++ [decl4b] }).isTULocal rules
    (fun e => if e.id == 14 then { isUnnamedTypeDefinedOutside := true, introducedByDefiningTypeSpecifier := true } else chainFacts e) ⟨14⟩
#guard progChain.isTULocal rules chainFacts ⟨5⟩
#guard progChain.isTULocal rules chainFacts ⟨6⟩
#guard !progChain.isTULocal rules chainFacts ⟨7⟩
#guard !progChain.isExposure rules chainFacts declT
#guard !progChain.isTULocal rules chainFacts ⟨10⟩

/-- [basic.link]/16: TU-local values. -/
def valueFacts : EntityEnv := fun e =>
  match e.id with
  | 1 => { nameLinkage := .internal }
  | 2 => { functionOrVariable := some ⟨1⟩ }
  | 3 => { subobjects := [⟨1⟩] }
  | 4 => { template := some ⟨1⟩ }
  | _ => default
def valRules : LinkRules := { rules with usableInConstantExpressions := fun e => e.id == 1 }
def valProg : Program := { prog with decls := [Decl.mkSimple 1 0 (.ordinary "f") .function 1] }

#guard valProg.isTULocalValue valRules valueFacts ⟨1⟩
#guard valProg.isTULocalValue valRules valueFacts ⟨2⟩
#guard valProg.isTULocalValue valRules valueFacts ⟨3⟩
#guard valProg.isTULocalValue valRules valueFacts ⟨4⟩
#guard !valProg.isTULocalValue valRules valueFacts ⟨5⟩
#guard !valProg.isTULocalValue valRules (fun _ => { subobjects := [⟨1⟩] }) ⟨3⟩
-- A reflection of an annotation is TU-local.
#guard valProg.isTULocalValue valRules (fun _ => { template := some ⟨9⟩, isAnnotationReflection := true }) ⟨8⟩

/-- [basic.link]/18: a declaration in one translation unit naming a TU-local entity declared in another. -/
def progCross : Program :=
  { prog3 with
    units := [{ id := 0 }, { id := 1 }, { id := 2, isHeaderUnit := true }],
    decls := prog3.decls.map (fun d => { d with tu := 1 }) ++ [nonInline, { nonInline with id := 30, tu := 0 },
      { nonInline with id := 31, tu := 2 }] }
#guard progCross.crossTranslationUnitNaming rules tuLocalFacts 0 (progCross.decl 30)
#guard !progCross.crossTranslationUnitNaming rules tuLocalFacts 1 (progCross.decl 30)
-- The entity is declared in a non-header translation unit: a declaration in the header unit naming it is ill-formed too.
#guard progCross.crossTranslationUnitNaming rules tuLocalFacts 2 (progCross.decl 31)
-- If the TU-local entity is declared in a header unit, declarations in importing units are fine.
def progCrossH : Program :=
  { progCross with decls := progCross.decls.map fun d => if d.entity == ⟨1⟩ then { d with tu := 2 } else d }
#guard !progCrossH.crossTranslationUnitNaming rules tuLocalFacts 0 (progCrossH.decl 20)
#guard !progCrossH.crossTranslationUnitNaming rules tuLocalFacts 2 (progCrossH.decl 30)

/-- [basic.link]/19: `static void f() {}` is TU-local; `inline void it() { f(); }` is an exposure
of `f` (ill-formed in the interface unit); `static inline void its() { f(); }` is itself TU-local;
`template<int> void g() { its(); }` is not an exposure (non-inline template) but its instantiation
in another translation unit names the TU-local `its`. -/
def exFacts : EntityEnv := fun e => if e.id == 1 || e.id == 2 then { nameLinkage := .internal } else default
def f0 : Decl := { Decl.mkSimple 1 0 (.ordinary "f") .function 1 with attrs := { isStatic := true, isDefinition := true } }
def its : Decl := { Decl.mkSimple 2 0 (.ordinary "its") .function 2 with
  attrs := { isStatic := true, isInline := true, isDefinition := true }, naming := { bodyNames := [1] } }
def it : Decl := { Decl.mkSimple 3 0 (.ordinary "it") .function 3 with
  attrs := { isInline := true, isDefinition := true }, naming := { bodyNames := [1] } }
def gT : Decl := { Decl.mkSimple 4 0 (.ordinary "g") .functionTemplate 4 with
  attrs := { isDefinition := true }, naming := { bodyNames := [2] } }
def gInst : Decl := { gT with id := 5, kind := .function, entity := ⟨10⟩, tu := 1 }
def prog19 : Program :=
  { prog with
    units := [{ id := 0, module := 1, isInterface := true }, { id := 1, module := 1 }],
    decls := [f0, its, it, gT, gInst] }
#guard prog19.isTULocal rules exFacts ⟨1⟩
#guard prog19.isTULocal rules exFacts ⟨2⟩
#guard prog19.isExposure rules exFacts it
#guard prog19.exposureConformance rules exFacts it == some .illFormed
#guard prog19.isExposure rules exFacts its
#guard prog19.exposureConformance rules exFacts its == none
#guard !prog19.isExposure rules exFacts gT
#guard prog19.exposureConformance rules exFacts gT == none
-- The instantiation `g<1>` in translation unit #2 uses the TU-local `its`: the program is ill-formed.
#guard prog19.crossTranslationUnitNaming rules exFacts 1 gInst
#guard !prog19.crossTranslationUnitNaming rules exFacts 0 ({ gInst with tu := 0 })

end LinkChecks

end CppStd.Basic.Part02

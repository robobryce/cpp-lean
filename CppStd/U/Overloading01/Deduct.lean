import CppStd.U.Overloading01.Init

/-!
# Class template argument deduction: [over.match.class.deduct]
-/

namespace CppStd.Overloading01

/-- A template parameter of a class template, constructor template or
deduction guide ([temp.param]). -/
structure TemplateParameter where
  name : String := "T"
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A template argument as used in the simple-template-id that a deduction
guide returns: a type, or (a use of) a template parameter. -/
inductive TemplateArgument where
  /-- A type argument. -/
  | type (q : QualType)
  /-- The template parameter of the enclosing guide with this name. -/
  | param (name : String)
  deriving Repr, Inhabited, BEq

/-- A simple-template-id ([temp.names]). -/
structure SimpleTemplateId where
  name : String := "C"
  args : List TemplateArgument := []
  deriving Repr, Inhabited, BEq

/-- A class-type name together with its template arguments, standing for the
type `C<A1, ..., An>` in a guide's parameter list. -/
def classTemplateType (id : SimpleTemplateId) : QualType :=
  -- The draft's `C<T...>` is a class type; the template arguments are
  -- carried by the `TemplateId` environment of the deduction.
  .mk {} (.class_ ⟨id.name.hash.toNat⟩)

/-- Where a deduction guide came from. -/
inductive GuideOrigin where
  /-- Formed from the constructor with this index ([over.match.class.deduct]/2). -/
  | constructor (idx : Nat)
  /-- Formed from a hypothetical default constructor ([over.match.class.deduct]/3). -/
  | defaultConstructor
  /-- The copy deduction candidate ([over.match.class.deduct]/3). -/
  | copyDeduction
  /-- A deduction guide declared for the class template ([over.match.class.deduct]/4). -/
  | deductionGuide (idx : Nat)
  /-- The aggregate deduction candidate ([over.match.class.deduct]/5). -/
  | aggregate
  /-- Formed from an alias template ([over.match.class.deduct]/6.3). -/
  | aliasTemplate
  deriving Repr, DecidableEq

/-- A deduction guide: `template<T...> C<params of C>(guide-params) -> C<T...>`. -/
structure Guide where
  /-- The template parameter list. -/
  templateParams : List TemplateParameter := []
  /-- The associated constraints: a conjunction of constraint ids owned by
  the [temp.constr] environment. -/
  constraints : List Nat := []
  /-- The guide's parameter-declaration-list. -/
  params : List QualType := []
  /-- Whether the guide is variadic. -/
  variadic : Bool := false
  /-- Whether the guide is `explicit`. -/
  explicit : Bool := false
  /-- The simple-template-id naming the class template with the guide's
  template parameters as arguments. -/
  result : SimpleTemplateId := {}
  /-- Provenance of the guide. -/
  origin : GuideOrigin := .deductionGuide 0
  deriving Repr, Inhabited

/-- A constructor of a class template, as used for guide formation. -/
structure ConstructorTemplate where
  /-- The constructor's own template parameter list. -/
  templateParams : List TemplateParameter := []
  /-- The constructor's associated constraints. -/
  constraints : List Nat := []
  /-- The constructor's parameter list. -/
  params : List QualType := []
  /-- Whether the constructor is variadic. -/
  variadic : Bool := false
  /-- Whether the constructor is `explicit`. -/
  explicit : Bool := false
  /-- Whether this constructor was inherited from a base class
  ([over.match.class.deduct]/2: inherited constructors do not take part in
  guide formation). -/
  inherited : Bool := false
  /-- Whether this constructor is a template with a trailing parameter pack
  that is not followed by other parameters (ignored for copy deduction). -/
  endsWithTrailingPack : Bool := false
  deriving Repr, Inhabited

/-- A class template, with the information needed to form its guides. -/
structure ClassTemplate where
  /-- The template-name. -/
  name : String := "C"
  /-- The template parameter list. -/
  templateParams : List TemplateParameter := []
  /-- The associated constraints of the class template. -/
  constraints : List Nat := []
  /-- Whether the class template is defined (needed for aggregate
  deduction). -/
  defined : Bool := true
  /-- Whether the class template specializations are aggregates
  ([dcl.aggr]). -/
  isAggregate : Bool := false
  /-- Whether the class has no base classes or virtual functions (needed for
  aggregate deduction). -/
  isSimpleAggregate : Bool := isAggregate
  /-- The constructors (including inherited ones). -/
  constructors : List ConstructorTemplate := []
  /-- Whether the class has a default constructor. -/
  hasDefaultConstructor : Bool := true
  /-- The declared deduction guides. -/
  deductionGuides : List Guide := []
  /-- Whether deduction guides are visible ([over.match.class.deduct]/5.5). -/
  hasDeductionGuides : Bool := false
  /-- The initializer list of the deduction (for aggregate deduction). -/
  initElements : List Argument := []
  deriving Repr, Inhabited

/-- The simple-template-id `C<template params of C>`. -/
def ClassTemplate.selfId (C : ClassTemplate) : SimpleTemplateId :=
  ⟨C.name, C.templateParams.map fun p => .param p.name⟩

/-- [over.match.class.deduct]/2: for each constructor of `C` (including
inherited constructors) a guide is formed with the class's template parameter
list followed by the constructor's, the associated constraints of both, the
constructor's parameters, and `C<...>` as the result. -/
def ClassTemplate.constructorGuides (C : ClassTemplate) : List Guide :=
  C.constructors.zipIdx.filterMap fun (ctor, i) =>
    if ctor.inherited then none
    else
      some { templateParams := C.templateParams ++ ctor.templateParams,
             constraints := C.constraints ++ ctor.constraints,
             params := ctor.params, variadic := ctor.variadic, explicit := ctor.explicit,
             result := C.selfId, origin := .constructor i }

/-- [over.match.class.deduct]/3: if `C` is not defined or has no constructors
(including inherited), or all of its constructors are inherited, an additional
guide is formed from a hypothetical constructor `C()`. -/
def ClassTemplate.defaultGuide? (C : ClassTemplate) : Option Guide :=
  if !C.defined || C.constructors.isEmpty || C.constructors.all (·.inherited) then
    some { templateParams := C.templateParams, constraints := C.constraints, params := [],
           variadic := false, explicit := false, result := C.selfId, origin := .defaultConstructor }
  else none

/-- [over.match.class.deduct]/3: in addition, if `C` is defined and its
constructors do not end with a trailing parameter pack, or if `C` has no
constructors (including inherited), an additional guide is formed from a
hypothetical constructor `C(C)` (the copy deduction candidate). -/
def ClassTemplate.copyGuide? (C : ClassTemplate) : Option Guide :=
  if !C.defined then none
  else if C.constructors.all (fun c => !c.endsWithTrailingPack) then
    some { templateParams := C.templateParams, constraints := C.constraints,
           params := [classTemplateType C.selfId], variadic := false,
           explicit := false, result := C.selfId, origin := .copyDeduction }
  else none

/-- [over.match.class.deduct]/4: the declared deduction guides of `C`. -/
def ClassTemplate.declaredGuides (C : ClassTemplate) : List Guide :=
  C.deductionGuides.filter fun g => g.result.name == C.name

/-- [over.match.class.deduct]/5: if `C` is defined, is an aggregate, has no
deduction guides, and the initializer is a non-empty braced list, an
additional guide is formed from the aggregate's element types, with the class's
template parameters. The simple-template-id and parameter types are formed
from the aggregate's elements by [dcl.aggr]. -/
def ClassTemplate.aggregateGuide? (C : ClassTemplate) (elementTypes : List QualType) :
    Option Guide :=
  if C.defined && C.isAggregate && !C.hasDeductionGuides && !C.initElements.isEmpty then
    some { templateParams := C.templateParams, constraints := C.constraints,
           params := elementTypes, variadic := false,
           explicit := false, result := C.selfId, origin := .aggregate }
  else none

/-- The complete overload set of guides for a placeholder naming a class
template ([over.match.class.deduct]/2–5). -/
def ClassTemplate.guides (C : ClassTemplate) (elementTypes : List QualType) : List Guide :=
  C.constructorGuides ++ (C.defaultGuide?.toList) ++ (C.copyGuide?.toList) ++
    C.declaredGuides ++ (C.aggregateGuide? elementTypes).toList

/-! ### Alias templates and template template parameters -/

/-- An alias template `A` whose defining-type-id is of the form
`[typename] [nested-name-specifier] [template] simple-template-id`
([over.match.class.deduct]/6.2). -/
structure AliasTemplate where
  /-- The alias-template-name. -/
  name : String := "A"
  /-- The alias's template parameter list. -/
  templateParams : List TemplateParameter := []
  /-- The defining-type-id. -/
  target : SimpleTemplateId := {}
  deriving Repr, Inhabited

/-- [over.match.class.deduct]/6.3: if the defining-type-id of `A` has the form
`B<...>` where `B` names an alias template, `A` is treated as an alias
template whose defining-type-id is the defining-type-id of `B` with the
template parameters of `B` replaced by the corresponding template arguments of
`A`'s defining-type-id; `none` if `A`'s target does not name `B`, or does not
supply one argument per template parameter of `B`. -/
def AliasTemplate.expand (B A : AliasTemplate) : Option AliasTemplate :=
  if A.target.name != B.name then none
  else if A.target.args.length != B.templateParams.length then none
  else
    some { templateParams := A.templateParams,
           target := { B.target with args := B.target.args.map fun arg =>
             match arg with
             | .param n =>
                 match B.templateParams.findIdx? (fun p => p.name == n) with
                 | some i => A.target.args[i]?.getD arg
                 | none => arg
             | _ => arg } }

/-- Expanding `A` through `B` keeps `A`'s template parameter list and yields
`B`'s template-name. -/
theorem AliasTemplate.expand_some (B A : AliasTemplate) (h : (B.expand A).isSome) :
    ∃ t : AliasTemplate, B.expand A = some t ∧ t.templateParams = A.templateParams := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  refine ⟨t, ht, ?_⟩
  simp only [AliasTemplate.expand] at ht
  split at ht
  · exact absurd ht (by simp)
  · split at ht
    · exact absurd ht (by simp)
    · injection ht with ht; subst ht; rfl

/-- If `A`'s target names another template, no expansion through `B` occurs. -/
theorem AliasTemplate_expand_none (B A : AliasTemplate) (h : A.target.name != B.name) :
    B.expand A = none := by simp only [AliasTemplate.expand, h, ite_true]

/-- [over.match.class.deduct]/6.3: if the defining-type-id of `A` is of the
form `B<...>` where `B` names an alias template, `A` is treated as if it were
an alias template whose defining-type-id is the defining-type-id of `B`
substituting the template arguments; otherwise (the defining-type-id is a
simple-template-id naming a class template) the guides formed from `A` are
those of the class template, with the template parameter list of `A` and the
result `A<...>`. -/
def AliasTemplate.guides (A : AliasTemplate) (classGuides : List Guide) : List Guide :=
  classGuides.map fun g =>
    { g with templateParams := A.templateParams ++ g.templateParams,
             constraints := g.constraints,
             result := ⟨A.target.name, A.templateParams.map fun p => .param p.name⟩,
             origin := .aliasTemplate }

/-! ### Deducible templates -/

/-- Whether the template arguments of `A` are deducible from a type `T`
([over.match.class.deduct]/7): given a class template `AA` with a single
partial specialization whose template parameter list is that of `A` and whose
template argument list is a specialization of `A` with the template argument
list of `A`, `AA<T>` matches the partial specialization ([temp.arg.type]). -/
def ArgumentsDeducible (matchesPartialSpecialization : SimpleTemplateId → SimpleTemplateId → Bool)
    (A : SimpleTemplateId) (T : QualType) : Bool :=
  let AA_T : SimpleTemplateId := ⟨"AA", [.type T]⟩
  matchesPartialSpecialization AA_T ⟨"AA", A.args⟩

/-! ### Resolution of the placeholder -/

/-- A guide acts as the constructor of the hypothetical class type, with its
parameters and explicitness. -/
def Guide.toFunction (g : Guide) : Function :=
  { name := "guide", params := g.params, variadic := g.variadic, explicit := g.explicit,
    kind := .constructor ⟨0⟩, isTemplate := true }

/-- The overload context formed from the guides of the template named by the
placeholder: the guides are the constructors of a hypothetical class type
([over.match.class.deduct]/8). -/
def ClassTemplate.context (C : ClassTemplate) (elementTypes : List QualType)
    (kind : InitializationKind) (arguments : List Argument) : OverloadContext :=
  let args := if kind == .default then [] else arguments
  ⟨.constructorInitialization,
    (C.guides elementTypes).map (fun g => toCandidate {} false g.toFunction), args⟩

/-- The guide selected by overload resolution, together with the template
arguments deduced ([over.match.class.deduct]/1). -/
structure DeductionResult where
  /-- The selected guide. -/
  guide : Guide := {}
  /-- The deduced template arguments, one per template parameter of the
  class template. -/
  templateArguments : List TemplateArgument := []
  deriving Repr, Inhabited

/-- [over.match.class.deduct]/1, /8: overload resolution selects the guide
whose parameters deduce the template arguments of the class template; the
placeholder is replaced by the class type named by the guide's result with the
deduced arguments. If no viable guide exists or resolution is ambiguous, or
the arguments cannot be deduced, deduction fails. -/
def ClassTemplate.deduce (o : Oracles ICS) (C : ClassTemplate) (elementTypes : List QualType)
    (kind : InitializationKind) (arguments : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument)) :
    Option DeductionResult :=
  (resolve o (C.context elementTypes kind arguments)).bind fun c =>
    (C.guides elementTypes).find? (fun g => g.params == c.fn.params && g.variadic == c.fn.variadic) |>.bind fun g =>
      (infer g arguments).map fun args => ⟨g, args⟩

/-- [over.match.class.deduct]/8: in copy-list-initialization, if an explicit
guide is selected, the initialization is ill-formed. -/
def ClassTemplate.conformance (o : Oracles ICS) (C : ClassTemplate) (elementTypes : List QualType)
    (kind : InitializationKind) (arguments : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument)) : Conformance :=
  match C.deduce o elementTypes kind arguments infer with
  | some ⟨g, _⟩ =>
      if kind.isCopyInitialization && g.explicit then .illFormed else .wellFormed
  | none => .illFormed

theorem ClassTemplate_conformance_explicit (o : Oracles ICS) (C : ClassTemplate)
    (elementTypes : List QualType) (kind : InitializationKind) (arguments : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (h : C.deduce o elementTypes kind arguments infer = some ⟨g, args⟩)
    (hk : kind.isCopyInitialization) (he : g.explicit) :
    C.conformance o elementTypes kind arguments infer = .illFormed := by
  simp only [ClassTemplate.conformance, h, hk, he]
  rfl

/-- The candidate functions of the hypothetical class are exactly the guides
of the template. -/
theorem ClassTemplate_context_candidates (C : ClassTemplate) (elementTypes : List QualType)
    (kind : InitializationKind) (arguments : List Argument) :
    (C.context elementTypes kind arguments).candidates =
      (C.guides elementTypes).map (fun g => toCandidate {} false g.toFunction) := by
  simp only [ClassTemplate.context]

end CppStd.Overloading01

import CppStd.Overloading.Part01.DeductType

/-!
# Class template argument deduction: [over.match.class.deduct]
-/

namespace CppStd.Overloading.Part01

/-- Where a deduction guide came from. -/
inductive GuideOrigin where
  /-- Formed from the constructor with this index ([over.match.class.deduct]/1, first bullet). -/
  | constructor (idx : Nat)
  /-- Formed from a hypothetical default constructor `C()`
  ([over.match.class.deduct]/1, second bullet). -/
  | defaultConstructor
  /-- The copy deduction candidate, formed from a hypothetical constructor
  `C(C)` ([over.match.class.deduct]/1, third bullet). -/
  | copyDeduction
  /-- A deduction guide declared for the class template
  ([over.match.class.deduct]/1, fourth bullet). -/
  | deductionGuide (idx : Nat)
  /-- The aggregate deduction candidate ([over.match.class.deduct]/1). -/
  | aggregate
  /-- A guide introduced for inherited constructors, formed from a guide of
  the alias template for the base class ([over.match.class.deduct]/1). -/
  | inheritedConstructor
  deriving Repr, DecidableEq

/-- An associated constraint of a guide ([temp.constr.decl]). -/
inductive Constraint where
  /-- A constraint of the surrounding environment, identified by number
  (e.g. a concept constraining a template parameter of the guide); its
  satisfaction is determined by an oracle given the deduced arguments. -/
  | external (id : Nat)
  /-- [over.match.class.deduct]/4: the constraint that is satisfied iff the
  arguments `params` of the alias template `alias`, whose defining-type-id is
  `target`, are all deducible ([over.match.class.deduct]/5, /6) from the
  return type `result` of the guide formed for `A`, i.e. iff `AA<result>`
  matches the partial specialization `AA<A<params>>`; the return type is
  that of the guide formed for `A` before its return type is replaced when
  the guide is inherited. -/
  | deducible (alias : String) (target : SimpleTemplateId) (params : List TemplateParameter)
    (result : SimpleTemplateId)
  deriving Repr, Inhabited, BEq

/-- A deduction guide: `template<T...> C<params of C>(guide-params) -> C<T...>`
([over.match.class.deduct]/1). -/
structure Guide where
  /-- The template parameter list. -/
  templateParams : List TemplateParameter := []
  /-- The associated constraints: a conjunction of constraints of the
  environment and of deducibility constraints of alias templates. -/
  constraints : List Constraint := []
  /-- The guide's parameter-declaration-list; each parameter type may mention
  the guide's template parameters. -/
  params : List TemplateArgument := []
  /-- Whether the guide is variadic. -/
  variadic : Bool := false
  /-- Whether the guide is `explicit`. -/
  explicit : Bool := false
  /-- The return type of the guide: a simple-template-id whose arguments may
  mention the guide's template parameters. -/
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
  /-- The constructor's parameter list, whose types may mention the class's
  and the constructor's template parameters. -/
  params : List TemplateArgument := []
  /-- Whether the constructor is variadic. -/
  variadic : Bool := false
  /-- Whether the constructor is `explicit`. -/
  explicit : Bool := false
  /-- Whether this constructor was inherited from a base class
  ([over.match.class.deduct]/2: inherited constructors do not take part in
  guide formation; their effect is modelled by `inheritedBases`). -/
  inherited : Bool := false
  /-- Whether this constructor is a template with a trailing parameter pack
  that is not followed by other parameters (ignored for copy deduction). -/
  endsWithTrailingPack : Bool := false
  deriving Repr, Inhabited

/-- An alias template `A` whose defining-type-id is of the form
`[typename] [nested-name-specifier] [template] simple-template-id`
([over.match.class.deduct]/4). -/
structure AliasTemplate where
  /-- The alias-template-name. -/
  name : String := "A"
  /-- The alias's template parameter list. -/
  templateParams : List TemplateParameter := []
  /-- The constraints of the alias's template-head ([temp.constr.decl]),
  carried by the guides formed for the alias. -/
  constraints : List Constraint := []
  /-- The defining-type-id. -/
  target : SimpleTemplateId := {}
  deriving Repr, Inhabited

/-- A direct base class denoted in the base-specifier-list of a class
template by a class-or-decltype from which the class inherits constructors
([namespace.udecl]). `alias` is the alias template `A` whose template
parameter list is that of the class and whose defining-type-id is the base
class ([over.match.class.deduct]/1); `guides` are the guides of `A`. -/

structure InheritedBase where
  /-- The alias template standing for the base class. -/
  alias : AliasTemplate := {}
  /-- The guides of the alias template ([over.match.class.deduct]/4). -/
  guides : List Guide := []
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
  /-- Whether deduction guides are visible ([over.match.class.deduct]/1). -/
  hasDeductionGuides : Bool := false
  /-- The initializer list of the deduction (for aggregate deduction). -/
  initElements : List Argument := []
  /-- Base classes whose constructors are inherited by the class
  ([over.match.class.deduct]/1). -/
  inheritedBases : List InheritedBase := []
  deriving Inhabited

/-- The simple-template-id `C<template params of C>`. -/
def ClassTemplate.selfId (C : ClassTemplate) : SimpleTemplateId :=
  ⟨C.name, C.templateParams.map fun p => .param p.name⟩

/-- [over.match.class.deduct]/1, first bullet: for each constructor of `C` a
guide is formed with the class's template parameter list followed by the
constructor's, the associated constraints of both, the constructor's
parameters, and `C<...>` as the result. Inherited constructors are not
used ([over.match.class.deduct]/2). -/
def ClassTemplate.constructorGuides (C : ClassTemplate) : List Guide :=
  C.constructors.zipIdx.filterMap fun (ctor, i) =>
    if ctor.inherited then none
    else
      some { templateParams := C.templateParams ++ ctor.templateParams,
             constraints := (C.constraints ++ ctor.constraints).map Constraint.external,
             params := ctor.params, variadic := ctor.variadic, explicit := ctor.explicit,
             result := C.selfId, origin := .constructor i }

/-- [over.match.class.deduct]/1, second bullet: if `C` is not defined or does
not declare any constructors (constructors inherited from a base class are
declared in `C`, [class.inhctor.init]), an additional guide is formed from a
hypothetical constructor `C()`. -/
def ClassTemplate.defaultGuide? (C : ClassTemplate) : Option Guide :=
  if !C.defined || C.constructors.isEmpty then
    some { templateParams := C.templateParams,
           constraints := C.constraints.map Constraint.external, params := [],
           variadic := false, explicit := false, result := C.selfId, origin := .defaultConstructor }
  else none

/-- [over.match.class.deduct]/1, third bullet: an additional guide is formed
from a hypothetical constructor `C(C)` (the copy deduction candidate), whose
parameter has the class's own type `C<template params of C>`. -/
def ClassTemplate.copyGuide? (C : ClassTemplate) : Option Guide :=
  if !C.defined then none
  else if C.constructors.all (fun c => !c.endsWithTrailingPack) then
    some { templateParams := C.templateParams,
           constraints := C.constraints.map Constraint.external,
           params := [.templateId C.name C.selfId.args], variadic := false,
           explicit := false, result := C.selfId, origin := .copyDeduction }
  else none

/-- [over.match.class.deduct]/1, fourth bullet: the declared deduction guides
of `C`. -/
def ClassTemplate.declaredGuides (C : ClassTemplate) : List Guide :=
  C.deductionGuides.filter fun g => g.result.name == C.name

/-- The aggregate deduction candidate of `C` with the parameter types
`params` for the hypothetical constructor, if `C` is defined, is an aggregate
and has no deduction guides. -/
def ClassTemplate.aggregateGuideWith (C : ClassTemplate) (params : List TemplateArgument) : Option Guide :=
  if C.defined && C.isAggregate && !C.hasDeductionGuides then
    some { templateParams := C.templateParams,
           constraints := C.constraints.map Constraint.external,
           params, variadic := false,
           explicit := false, result := C.selfId, origin := .aggregate }
  else none

/-- [over.match.class.deduct]/1: if `C` is defined, is an aggregate, has no
deduction guides, and the initializer is a non-empty braced list, an
additional guide is formed from the aggregate's element types (as
`aggregateParam` computes them), with the class's template parameters. -/
def ClassTemplate.aggregateGuide? (C : ClassTemplate) (elementTypes : List TemplateArgument) :
    Option Guide :=
  if C.initElements.isEmpty then none else C.aggregateGuideWith elementTypes

/-! ### Guides of alias templates -/

/-- [over.match.class.deduct]/4: the arguments of `A` are deducible from a
simple-template-id `T` if deducing the defining-type-id of `A` (as a pattern
over the template parameters of `A`) from `T` succeeds
([over.match.class.deduct]/5). -/
def AliasTemplate.deducibleFrom (A : AliasTemplate) (T : SimpleTemplateId) : Bool :=
  (deduceId [] A.target T).isSome

/-- [over.match.class.deduct]/4: if the defining-type-id of `A` has the form
`B<...>` where `B` names an alias template, `A` is treated as an alias
template whose defining-type-id is the defining-type-id of `B` with the
template parameters of `B` replaced by the corresponding template arguments of
`A`'s defining-type-id; `none` if `A`'s target does not name `B`, or does not
supply one argument per template parameter of `B`. -/
def AliasTemplate.expand (B A : AliasTemplate) : Option AliasTemplate :=
  if A.target.name != B.name then none
  else if A.target.args.length != B.templateParams.length then none
  else
    let m : String → Option TemplateArgument := fun n =>
      match B.templateParams.findIdx? (fun p => p.name == n) with
      | some i => A.target.args[i]?
      | none => none
    some { name := A.name, templateParams := A.templateParams, constraints := A.constraints,
           target := { B.target with args := B.target.args.map (·.subst m) } }

/-- Expanding `A` through `B` keeps `A`'s template-name, template parameter list
and constraints. -/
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

/-- The map from template parameter names of a guide to the arguments
deduced for them. -/
def Guide.argMap (g : Guide) (targs : List TemplateArgument) : String → Option TemplateArgument :=
  fun n =>
    match g.templateParams.findIdx? (fun p => p.name == n) with
    | some i => targs[i]?
    | none => none

/-- The guide obtained by substituting the deduced template arguments
`targs` into the parameter types and the return type of `g`: the function
(or function template) that takes part in overload resolution
([over.match.class.deduct]/6). -/
def Guide.instantiate (g : Guide) (targs : List TemplateArgument) : Guide :=
  let m := g.argMap targs
  { g with params := g.params.map (·.subst m), result := g.result.subst m, templateParams := [] }

/-- The class type named by the placeholder once the guide `g` has been
selected with the deduced template arguments `targs`. -/
def Guide.resultWith (g : Guide) (targs : List TemplateArgument) : SimpleTemplateId :=
  g.result.subst (g.argMap targs)

/-- Whether a guide can take part in deduction: its template parameters have
distinct names and every template parameter mentioned in its parameter types
or its return type is one of them. -/
def Guide.wellFormed (g : Guide) : Bool :=
  (g.templateParams.map (·.name)).zipIdx.all (fun (n, i) =>
    !((g.templateParams.map (·.name)).take i).contains n) &&
  TemplateArgument.listParamsBound (fun n => (g.templateParams.map (·.name)).contains n)
    (g.params ++ g.result.args)

/-- Satisfaction of the associated constraints of a guide once its template
arguments have been deduced ([temp.constr.constr]): constraints of the
environment are decided by `external`; a deducibility constraint of an alias
is satisfied iff the arguments of the alias are deducible from the return
type ([over.match.class.deduct]/4, /5). -/
def Guide.satisfied (external : Nat → Guide → List TemplateArgument → Bool)
    (g : Guide) (targs : List TemplateArgument) : Bool :=
  g.constraints.all fun
  | .external n => external n g targs
  | .deducible _ target params result =>
      -- the return type of the guide with the deduced template arguments substituted
      match deduceId [] target (result.subst (g.argMap targs)) with
      | some d => params.all fun p => (Deduction.lookup? d p.name).isSome
      | none => false

mutual
  /-- Rename every template parameter `n` of a type expression to `f$n`. -/
  def TemplateArgument.renameParams : TemplateArgument → TemplateArgument
    | .param n => .param ("f$" ++ n)
    | .pack n => .pack ("f$" ++ n)
    | .pointer a => .pointer a.renameParams
    | .reference k a => .reference k a.renameParams
    | .array a n => .array a.renameParams n.renameParams
    | .qualified cv a => .qualified cv a.renameParams
    | .templateId n args => .templateId n (listRenameParams args)
    | .wrapped a => .wrapped a.renameParams
    | .packExpansion args => .packExpansion (listRenameParams args)
    | a => a

  /-- Rename every template parameter of a list of type expressions. -/
  def TemplateArgument.listRenameParams : List TemplateArgument → List TemplateArgument
    | [] => []
    | a :: as => a.renameParams :: listRenameParams as
end

/-- The return type of `f` as a pattern over its template parameters, which
are renamed (`f$`) so that they do not collide with the template parameters
of an alias. -/
def Guide.resultPattern (f : Guide) : SimpleTemplateId :=
  ⟨f.result.name, f.result.args.map TemplateArgument.renameParams⟩

/-- [over.match.class.deduct]/4: the template arguments of the return type of
`f` deduced from the defining-type-id of `A` ([temp.deduct.type], with the
exception that deduction does not fail if not all arguments are deduced;
if it fails for another reason the deductions are empty). -/
def AliasTemplate.formDeduction (A : AliasTemplate) (f : Guide) : Deduction :=
  (deduceId [] f.resultPattern A.target).getD []

/-- The deductions of `formDeduction` as a substitution on the renamed template
parameters of `f`. -/
def AliasTemplate.formMap (A : AliasTemplate) (f : Guide) : String → Option TemplateArgument :=
  fun n => Deduction.lookup? (A.formDeduction f) ("f$" ++ n)

/-- [over.match.class.deduct]/4: the guide `f'` formed for the alias `A`
from a function or function template `f` among the guides of the template
named by `A`'s defining-type-id. The template arguments of the return type of
`f` are deduced from the defining-type-id of `A` ([temp.deduct.type], with the
exception that deduction does not fail if not all arguments are deduced; if
deduction fails for another reason, no arguments are deduced); `g` is `f` with
these deductions substituted; `f'` has the function type of `g`, the template
parameters of `A` that appear in the deductions followed by those of `f` that
were not deduced, the constraints of `g` conjoined with the deducibility
constraint of `A`, and the explicit-specifier, copy-deduction and
deduction-guide status of `g` ([over.match.class.deduct]/4). -/
def AliasTemplate.formGuide (A : AliasTemplate) (f : Guide) : Guide :=
  let m := AliasTemplate.formMap A f
  let d := A.formDeduction f
  let g : Guide := { f with params := f.params.map (·.subst m), result := f.result.subst m }
  let used : List TemplateParameter :=
    A.templateParams.filter fun p => d.any fun (_, a) => a.mentions p.name
  let undeduced : List TemplateParameter :=
    f.templateParams.filter fun p => !(d.any fun (n, _) => n == "f$" ++ p.name)
  { g with
    templateParams := used ++ undeduced,
    -- the deducibility constraints inherited from f concern f's return type,
    -- which is substituted along with f
    constraints := g.constraints.map (fun
        | .deducible n t ps r => .deducible n t ps (r.subst m)
        | c => c) ++
      A.constraints ++ [.deducible A.name A.target A.templateParams g.result] }

/-- [over.match.class.deduct]/4: the guides of the alias template `A` are
formed from each function or function template among the guides of the
template named by `A`'s defining-type-id. -/
def AliasTemplate.guides (A : AliasTemplate) (targetGuides : List Guide) : List Guide :=
  targetGuides.map (AliasTemplate.formGuide A)

/-- Forming a guide for `A` from `f` keeps the constraints of `f`, conjoins
those of `A` and adds the deducibility constraint of `A`. -/
theorem AliasTemplate_formGuide_constraints (A : AliasTemplate) (f : Guide) :
    (A.formGuide f).constraints =
      f.constraints.map (fun
        | .deducible n t ps r => .deducible n t ps (r.subst (AliasTemplate.formMap A f))
        | c => c) ++
      A.constraints ++ [.deducible A.name A.target A.templateParams (f.result.subst (AliasTemplate.formMap A f))] := by
  simp only [AliasTemplate.formGuide]

/-! ### Inherited constructors -/

/-- [over.match.class.deduct]/1: a guide of the alias template `A` (whose
template parameters are those of `C`) is included among the guides of `C`
with its return type `R` replaced by `CC<R>::type`, the class type `C<...>`
whose template arguments are those deduced for the template parameters of
`A` from `R` ([temp.deduct.type]); a parameter of `A` that is not deduced
from `R` is left unbound, which makes the guide ill-formed
(`Guide.wellFormed`). -/
def ClassTemplate.inheritGuide (C : ClassTemplate) (A : AliasTemplate) (g : Guide) : Guide :=
  let d : Deduction := (deduceId [] A.target g.result).getD []
  { g with
    result := ⟨C.name, C.templateParams.map fun p => (d.lookup? p.name).getD (.param p.name)⟩,
    origin := .inheritedConstructor }

/-- [over.match.class.deduct]/1: the guides introduced for inherited
constructors: the guides of the alias template of each base class whose
constructors `C` inherits, with their return types replaced. -/
def ClassTemplate.inheritedGuides (C : ClassTemplate) : List Guide :=
  C.inheritedBases.flatMap (fun (b : InheritedBase) => b.guides.map (C.inheritGuide b.alias))

/-- The complete set of guides for a placeholder naming a class template
([over.match.class.deduct]/1). -/
def ClassTemplate.guides (C : ClassTemplate) (elementTypes : List TemplateArgument) : List Guide :=
  C.constructorGuides ++ C.defaultGuide?.toList ++ C.copyGuide?.toList ++
    C.declaredGuides ++ (C.aggregateGuide? elementTypes).toList ++ C.inheritedGuides

/-- The guides of the alias `A` standing for a base class template `B`, to be
inherited into a derived class template: the guides of `B` formed for `A`
([over.match.class.deduct]/1, /4). -/
def InheritedBase.ofBase (B : ClassTemplate) (A : AliasTemplate) : InheritedBase :=
  { alias := A, guides := A.guides (B.guides []) }

instance : BEq Argument := ⟨fun a b => a.type == b.type && a.category == b.category⟩

/-! ### The aggregate deduction candidate -/

/-- An aggregate element `e_i` of `C` ([dcl.init.aggr]) as the aggregate
deduction candidate sees it: a declared type, an array type with a possibly
dependent bound, a subaggregate with `arity` elements (a candidate for brace
elision), or a pack expansion `P_j ...`. -/
inductive AggregateElement where
  /-- An element of the declared type `t`. -/
  | elem (t : TemplateArgument)
  /-- An array element whose element type is `elem` and bound `bound` (either
  may mention template parameters). -/
  | array (elem : TemplateArgument) (bound : TemplateArgument)
  /-- An element that is itself an aggregate with `arity` elements, of the
  declared type `t`; it may be initialized by several initializer elements
  through brace elision. -/
  | subaggregate (t : TemplateArgument) (arity : Nat)
  /-- A pack expansion of the template parameter `p`. -/
  | pack (p : TemplateParameter)
  deriving Repr, Inhabited, BEq

/-- An element `x_i` of the initializer of a deduction ([dcl.init.list]). -/
inductive InitElement where
  /-- An expression, an lvalue or prvalue of the given type. -/
  | expr (a : Argument)
  /-- A `braced-init-list` (or a group of initializer elements taken by a
  subaggregate through brace elision); it has no type of its own. -/
  | bracedInitList
  /-- A string literal with `n` characters, of type `const char[n + 1]`. -/
  | stringLiteral (n : Nat)
  deriving Repr, Inhabited, BEq

/-- [over.match.class.deduct]/1: the parameter type `T_i` of the hypothetical
constructor `C(T_1, ..., T_n)` for the aggregate element `e_i` initialized by
`x_i`: if `e_i` is of array type and `x_i` is a braced-init-list, `T_i` is an
rvalue reference to the declared type of `e_i`; if `e_i` is of array type and
`x_i` is a string literal, `T_i` is an lvalue reference to the
const-qualified declared type of `e_i`; otherwise `T_i` is the declared type
of `e_i`. -/
def aggregateParam (e : AggregateElement) (x : InitElement) : TemplateArgument :=
  match e, x with
  | .array a n, .bracedInitList => .reference .rvalue (.array a n)
  | .array a n, .stringLiteral _ => .reference .lvalue (.qualified CV.c (.array a n))
  | .array a n, .expr _ => .array a n
  | .elem t, _ => t
  | .subaggregate t _, _ => t
  | .pack p, _ => .param p.name

/-- The argument corresponding to an initializer element. -/
def InitElement.argument : InitElement → Argument
  | .expr a => a
  | .bracedInitList => default  -- a braced-init-list has no type
  | .stringLiteral n => lval (.mk CV.c (.array (.unqual (.fundamental .char)) (some (n + 1))))

/-- Whether the declared type of an aggregate element mentions one of the
template parameters `names`. -/
def AggregateElement.isDependent (names : List String) : AggregateElement → Bool
  | .elem t => names.any (t.mentions ·)
  | .array a n => names.any (a.mentions ·) || names.any (n.mentions ·)
  | .subaggregate t _ => names.any (t.mentions ·)
  | .pack _ => true

/-- [over.match.class.deduct]/1: brace elision is not considered for an
aggregate element that has a dependent non-array type, an array type with a
value-dependent bound, or an array type with a dependent array element type
initialized by a string literal; so a non-array element whose type mentions
no template parameter of the class allows brace elision, and no other
element does. -/
def AggregateElement.allowsElision (names : List String) (e : AggregateElement) : Bool :=
  match e with
  | .elem t => !(names.any (t.mentions ·))
  | .subaggregate t _ => !(names.any (t.mentions ·))
  | _ => false

/-- [over.match.class.deduct]/1: the aggregate elements `e_i` corresponding to
the initializer elements `x_i`: a non-trailing aggregate element that is a
pack expansion is assumed to correspond to no elements of the initializer
list, a trailing aggregate element that is a pack expansion is assumed to
correspond to all remaining elements, a subaggregate for which brace elision
is considered takes as many initializer elements as it has elements (as one
braced group), and other elements correspond to the initializer elements in
order; trailing elements without an initializer element are dropped. `none`
if some `x_i` has no aggregate element. `names` are the template parameters
of the class, which decide whether brace elision is considered. -/
def aggregateCorrespondence (names : List String) (elements : List AggregateElement)
    (xs : List InitElement) : Option (List (AggregateElement × InitElement)) :=
  match elements, xs with
  | [], [] => some []
  | [], _ :: _ => none
  | [.pack p], xs => some (xs.map fun x => (.pack p, x))
  | .pack _ :: rest, xs => aggregateCorrespondence names rest xs
  | .subaggregate t k :: rest, x :: xs' =>
      if (AggregateElement.subaggregate t k).allowsElision names && xs'.length + 1 ≥ k then
        (aggregateCorrespondence names rest (xs'.drop (k - 1))).map fun l =>
          (.subaggregate t k, .bracedInitList) :: l
      else
        (aggregateCorrespondence names rest xs').map fun l => (.subaggregate t k, x) :: l
  | _e :: _rest, [] => some []
  | e :: rest, x :: xs' => (aggregateCorrespondence names rest xs').map fun l => (e, x) :: l
termination_by elements.length + xs.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_drop]
  all_goals omega

/-- [over.match.class.deduct]/1: the aggregate deduction candidate of `C` for
the aggregate `elements` and initializer `xs`: the guide formed from the
hypothetical constructor `C(T_1, ..., T_n)` whose parameters are the
`aggregateParam`s of the corresponding pairs, if `C` is defined, an aggregate,
has no deduction guides, the initializer is non-empty, and every `x_i` has an
aggregate element; otherwise the candidate is not added. -/
def ClassTemplate.aggregateGuideFor (C : ClassTemplate) (elements : List AggregateElement)
    (xs : List InitElement) : Option Guide :=
  if xs.isEmpty then none
  else
    (aggregateCorrespondence (C.templateParams.map (·.name)) elements xs).bind fun pairs =>
      C.aggregateGuideWith (pairs.map fun (e, x) => aggregateParam e x)

/-! ### Deducible templates -/

/-- Whether the template arguments of `A` are deducible from a type `T`
([over.match.class.deduct]/5): given a class template `AA` with a single
partial specialization whose template parameter list is that of `A` and whose
template argument list is a specialization of `A` with the template argument
list of `A`, `AA<T>` matches the partial specialization ([temp.arg.type]). -/
def ArgumentsDeducible (matchesPartialSpecialization : SimpleTemplateId → SimpleTemplateId → Bool)
    (A : SimpleTemplateId) (T : QualType) : Bool :=
  let AA_T : SimpleTemplateId := ⟨"AA", [.type T]⟩
  matchesPartialSpecialization AA_T ⟨"AA", A.args⟩

/-! ### Resolution of the placeholder -/

/-- A guide acts as the constructor of the hypothetical class type, with its
parameters (erased to plain types once template arguments are substituted)
and explicitness; it is a function template iff it has template parameters. -/
def Guide.toFunction (g : Guide) : Function :=
  { name := "guide", params := g.params.map TemplateArgument.toQualType, variadic := g.variadic,
    explicit := g.explicit, kind := .constructor ⟨0⟩, isTemplate := !g.templateParams.isEmpty }

/-- [over.match.class.deduct]/6, [over.match.best]/2: the function taking part
in overload resolution for the guide `g` with deduced template arguments
`targs`: a function template specialization if `g` is a function template,
which is preferred over a function formed from a guide that is not a
function template. -/
def Guide.instantiatedFunction (g : Guide) (targs : List TemplateArgument) : Function :=
  let f := (g.instantiate targs).toFunction
  { f with isTemplate := !g.templateParams.isEmpty }

/-- The overload context formed from the guides of the template named by the
placeholder: the guides are the constructors of a hypothetical class type
([over.match.class.deduct]/6). -/
def ClassTemplate.context (C : ClassTemplate) (elementTypes : List TemplateArgument)
    (kind : InitializationKind) (arguments : List Argument) : OverloadContext :=
  let args := if kind == .default then [] else arguments
  ⟨.constructorInitialization,
    (C.guides elementTypes).map (fun g => toCandidate {} false g.toFunction), args⟩

/-- The guide selected by overload resolution, together with the template
arguments deduced for its template parameters ([over.match.class.deduct]/1). -/
structure DeductionResult where
  /-- The selected guide. -/
  guide : Guide := {}
  /-- The deduced template arguments, one per template parameter of the
  selected guide. -/
  templateArguments : List TemplateArgument := []
  deriving Repr, Inhabited

/-- [over.match.class.deduct]/6: the class type the placeholder denotes once
a guide has been selected: the guide's return type with the deduced template
arguments substituted. -/
def DeductionResult.resultType (r : DeductionResult) : SimpleTemplateId :=
  r.guide.resultWith r.templateArguments

/-- The deduction step for each guide: the guides for which template argument
deduction (`infer`, [temp.deduct.call]) succeeds, that are well-formed and
whose constraints are satisfied, paired with the deduced arguments. -/
def deduceSteps : List Guide → List Argument →
    (Guide → List Argument → Option (List TemplateArgument)) →
    (Nat → Guide → List TemplateArgument → Bool) → List (Guide × List TemplateArgument)
  | [], _, _, _ => []
  | g :: gs, args, infer, external =>
      match (infer g args).bind fun targs =>
        if g.wellFormed && g.satisfied external targs then some (g, targs) else none with
      | none => deduceSteps gs args infer external
      | some p => p :: deduceSteps gs args infer external

/-- Every step pairs a guide of the set with arguments deduced for it that
satisfy its constraints. -/
theorem deduceSteps_mem {guides : List Guide} {args : List Argument}
    {infer : Guide → List Argument → Option (List TemplateArgument)}
    {external : Nat → Guide → List TemplateArgument → Bool} {p : Guide × List TemplateArgument}
    (hp : p ∈ deduceSteps guides args infer external) :
    p.1 ∈ guides ∧ infer p.1 args = some p.2 ∧ p.1.wellFormed = true ∧
      p.1.satisfied external p.2 = true := by
  induction guides with
  | nil => simp [deduceSteps] at hp
  | cons g gs ih =>
      rw [deduceSteps] at hp
      cases hstep : (infer g args).bind fun targs =>
        if g.wellFormed && g.satisfied external targs then some (g, targs) else none with
      | none =>
          rw [hstep] at hp
          obtain ⟨h1, h2, h3, h4⟩ := ih hp
          exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
      | some p' =>
          rw [hstep] at hp
          obtain ⟨targs, ht, hsat⟩ := Option.bind_eq_some_iff.mp hstep
          split at hsat
          · rw [Option.some.injEq] at hsat
            rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain hp | hp := List.mem_cons.mp hp
            · subst hp; subst hsat
              exact ⟨List.mem_cons_self .., ht, hcond.1, hcond.2⟩
            · obtain ⟨h1, h2, h3, h4⟩ := ih hp
              exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
          · exact absurd hsat (by simp)

/-- If template argument deduction fails for every guide, no step remains. -/
theorem deduceSteps_nil_of_infer_none {guides : List Guide} {args : List Argument}
    {infer : Guide → List Argument → Option (List TemplateArgument)}
    {external : Nat → Guide → List TemplateArgument → Bool}
    (h : ∀ g ∈ guides, infer g args = none) : deduceSteps guides args infer external = [] := by
  induction guides with
  | nil => rfl
  | cons g gs ih =>
      rw [deduceSteps, h g (List.mem_cons_self ..)]
      exact ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-- The candidate functions of the hypothetical class type: the guides for
which template argument deduction succeeded and whose constraints are
satisfied, instantiated with the deduced arguments; the candidate's `id` is
its index in the deduction steps plus one. -/
def deduceCandidates (guides : List Guide) (args : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) : List Candidate :=
  (deduceSteps guides args infer external).zipIdx.map fun ((g, targs), i) =>
    { toCandidate {} false (g.instantiatedFunction targs) with id := i + 1 }

/-- [over.match.class.deduct]/1, /6: template argument deduction and overload
resolution among guides for the argument list `args`. For each guide, template
arguments are deduced from the arguments (`infer`, [temp.deduct.call]);
guides that are not well-formed, whose deduction fails or whose constraints
are not satisfied are dropped; overload resolution ([over.match.ctor],
[over.match.copy], [over.match.list]) is then performed among the
instantiated guides, and the guide of the selected candidate is returned with
its deduced arguments. If no candidate is viable or resolution is ambiguous,
deduction fails. `external` decides the constraints of the environment given
the deduced arguments. -/
def deduceGuidesWith (o : Oracles ICS) (guides : List Guide) (args : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) : Option DeductionResult :=
  (resolve o ⟨.constructorInitialization, deduceCandidates guides args infer external, args⟩).bind fun c =>
    ((deduceSteps guides args infer external)[c.id - 1]?).bind fun (g, targs) => some ⟨g, targs⟩

/-- The argument list submitted to deduction: none for default-initialization
([over.match.class.deduct]/6). -/
def deductionArguments (kind : InitializationKind) (arguments : List Argument) : List Argument :=
  if kind == .default then [] else arguments

/-- [over.match.class.deduct]/1, /6: template argument deduction and overload
resolution among guides for an initialization of kind `kind`. -/
def deduceGuides (o : Oracles ICS) (guides : List Guide) (kind : InitializationKind)
    (arguments : List Argument) (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) : Option DeductionResult :=
  deduceGuidesWith o guides (deductionArguments kind arguments) infer external

/-- If template argument deduction fails for every guide, deduction fails. -/
theorem deduceGuidesWith_none_of_infer_none (o : Oracles ICS) (guides : List Guide) (args : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool)
    (h : ∀ g ∈ guides, infer g args = none) : deduceGuidesWith o guides args infer external = none := by
  show (resolve o ⟨.constructorInitialization, deduceCandidates guides args infer external, args⟩).bind _ = none
  rw [deduceCandidates, deduceSteps_nil_of_infer_none h, List.zipIdx_nil, List.map_nil,
    resolve_none_of_empty o rfl]
  rfl

/-- If template argument deduction fails for every guide, deduction fails. -/
theorem deduceGuides_none_of_infer_none (o : Oracles ICS) (guides : List Guide) (kind : InitializationKind)
    (arguments : List Argument) (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool)
    (h : ∀ g ∈ guides, infer g (deductionArguments kind arguments) = none) :
    deduceGuides o guides kind arguments infer external = none :=
  deduceGuidesWith_none_of_infer_none o guides _ infer external h

/-- A successful deduction selects a guide of the set whose deduced arguments
satisfy its constraints. -/
theorem deduceGuidesWith_mem (o : Oracles ICS) (guides : List Guide) (args : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) {r : DeductionResult}
    (h : deduceGuidesWith o guides args infer external = some r) :
    r.guide ∈ guides ∧ infer r.guide args = some r.templateArguments ∧
      r.guide.wellFormed = true ∧ r.guide.satisfied external r.templateArguments = true := by
  unfold deduceGuidesWith at h
  cases hr : resolve o ⟨.constructorInitialization, deduceCandidates guides args infer external, args⟩ with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some c =>
      rw [hr, Option.bind_some] at h
      cases hsel : (deduceSteps guides args infer external)[c.id - 1]? with
      | none => rw [hsel] at h; exact absurd h (by simp)
      | some q =>
          rw [hsel, Option.bind_some] at h
          simp only [Option.some.injEq] at h
          have hmem : q ∈ deduceSteps guides args infer external := by
            rw [← (List.getElem?_eq_some_iff.mp hsel).2]
            exact List.getElem_mem (List.getElem?_eq_some_iff.mp hsel).1
          obtain ⟨h1, h2, h3, h4⟩ := deduceSteps_mem hmem
          cases h
          exact ⟨h1, h2, h3, h4⟩

/-- A successful deduction selects a guide of the set whose deduced arguments
satisfy its constraints. -/
theorem deduceGuides_mem (o : Oracles ICS) (guides : List Guide) (kind : InitializationKind)
    (arguments : List Argument) (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) {r : DeductionResult}
    (h : deduceGuides o guides kind arguments infer external = some r) :
    r.guide ∈ guides ∧ infer r.guide (deductionArguments kind arguments) = some r.templateArguments ∧
      r.guide.wellFormed = true ∧ r.guide.satisfied external r.templateArguments = true :=
  deduceGuidesWith_mem o guides _ infer external h

/-- [over.match.class.deduct]/1, /6: deduction for a placeholder naming the
class template `C`, with every constraint of the environment satisfied. -/
def ClassTemplate.deduce (o : Oracles ICS) (C : ClassTemplate) (elementTypes : List TemplateArgument)
    (kind : InitializationKind) (arguments : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument)) :
    Option DeductionResult :=
  deduceGuides o (C.guides elementTypes) kind arguments infer (fun _ _ _ => true)

/-- [over.match.class.deduct]/4, /6: deduction for a placeholder naming the
alias template `A`, whose guides `guides` have been formed from the template
named by its defining-type-id; the constraints of the environment are decided
by `external`. -/
def AliasTemplate.deduce (o : Oracles ICS) (_A : AliasTemplate) (guides : List Guide)
    (kind : InitializationKind) (arguments : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) : Option DeductionResult :=
  deduceGuides o guides kind arguments infer external

/-- [over.match.class.deduct]/6: in copy-list-initialization, if an explicit
guide is selected, the initialization is ill-formed. -/
def ClassTemplate.conformance (o : Oracles ICS) (C : ClassTemplate) (elementTypes : List TemplateArgument)
    (kind : InitializationKind) (arguments : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument)) : Conformance :=
  match C.deduce o elementTypes kind arguments infer with
  | some ⟨g, _⟩ =>
      if kind.isCopyInitialization && g.explicit then .illFormed else .wellFormed
  | none => .illFormed

theorem ClassTemplate_conformance_explicit (o : Oracles ICS) (C : ClassTemplate)
    (elementTypes : List TemplateArgument) (kind : InitializationKind) (arguments : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (h : C.deduce o elementTypes kind arguments infer = some ⟨g, args⟩)
    (hk : kind.isCopyInitialization) (he : g.explicit) :
    C.conformance o elementTypes kind arguments infer = .illFormed := by
  simp only [ClassTemplate.conformance, h, hk, he]
  rfl

/-- The candidate functions of the hypothetical class are exactly the guides
of the template. -/
theorem ClassTemplate_context_candidates (C : ClassTemplate) (elementTypes : List TemplateArgument)
    (kind : InitializationKind) (arguments : List Argument) :
    (C.context elementTypes kind arguments).candidates =
      (C.guides elementTypes).map (fun g => toCandidate {} false g.toFunction) := by
  simp only [ClassTemplate.context]

end CppStd.Overloading.Part01

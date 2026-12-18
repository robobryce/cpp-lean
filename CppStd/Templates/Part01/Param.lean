import CppStd.Templates.Part01.Constr.Decl

/-!
# [temp.param] Template parameters
-/

namespace CppStd.Templates.Part01

/-! ## Grammar -/

open CppStd.Grammar

private def t (s : String) : Sym := .t s
private def nt (n : String) : Sym := .nt n
private def opt (s : Sym) : Sym := .opt s

/-- The productions of [temp.param]/1 as grammar data. -/
def tempParamGrammar : Grammar :=
  [⟨"template-parameter", "temp.param",
    [[nt "type-parameter"], [nt "parameter-declaration"], [nt "type-tt-parameter"],
      [nt "variable-tt-parameter"], [nt "concept-tt-parameter"]]⟩,
   ⟨"type-parameter", "temp.param",
    [[nt "type-parameter-key", opt (t "..."), opt (nt "identifier")],
      [nt "type-parameter-key", opt (nt "identifier"), t "=", nt "type-id"],
      [nt "type-constraint", opt (t "..."), opt (nt "identifier")],
      [nt "type-constraint", opt (nt "identifier"), t "=", nt "type-id"]]⟩,
   ⟨"type-parameter-key", "temp.param", [[t "class"], [t "typename"]]⟩,
   ⟨"type-constraint", "temp.param",
    [[opt (nt "nested-name-specifier"), nt "concept-name"],
      [opt (nt "nested-name-specifier"), nt "concept-name", t "<", opt (nt "template-argument-list"), t ">"]]⟩,
   ⟨"type-tt-parameter", "temp.param",
    [[nt "template-head", nt "type-parameter-key", opt (t "..."), opt (nt "identifier")],
      [nt "template-head", nt "type-parameter-key", opt (nt "identifier"), nt "type-tt-parameter-default"]]⟩,
   ⟨"type-tt-parameter-default", "temp.param",
    [[t "=", opt (nt "nested-name-specifier"), nt "template-name"],
      [t "=", nt "nested-name-specifier", t "template", nt "template-name"]]⟩,
   ⟨"variable-tt-parameter", "temp.param",
    [[nt "template-head", t "auto", opt (t "..."), opt (nt "identifier")],
      [nt "template-head", t "auto", opt (nt "identifier"), t "=", opt (nt "nested-name-specifier"),
        nt "template-name"]]⟩,
   ⟨"concept-tt-parameter", "temp.param",
    [[t "template", t "<", nt "template-parameter-list", t ">", t "concept", opt (t "..."), opt (nt "identifier")],
      [t "template", t "<", nt "template-parameter-list", t ">", t "concept", opt (nt "identifier"), t "=",
        opt (nt "nested-name-specifier"), nt "template-name"]]⟩]

#guard tempParamGrammar.duplicates = []
#guard (tempParamGrammar.find? "template-parameter").map (·.alts.length) = some 5

/-! ## Kinds of template parameters ([temp.param]/2–3) -/

/-- [temp.param]/2: the kinds of template parameters. -/
inductive TemplateParameterKind where
  /-- Introduced by a type-parameter. -/
  | type
  /-- Introduced by a parameter-declaration. -/
  | constant
  /-- Introduced by a type-tt-parameter. -/
  | typeTemplate
  /-- Introduced by a variable-tt-parameter. -/
  | variableTemplate
  /-- Introduced by a concept-tt-parameter. -/
  | conceptTemplate
  deriving Repr, DecidableEq, Inhabited

/-- [temp.param]/3: type template, variable template and concept template
parameters are collectively *template template parameters*. -/
def TemplateParameterKind.isTemplateTemplate : TemplateParameterKind → Bool
  | .typeTemplate | .variableTemplate | .conceptTemplate => true
  | _ => false

/-- The `type-parameter-key`: no semantic difference between `class` and
-- `typename` ([temp.param]/7). -/
inductive TypeParameterKey where
  | class_ | typename
  deriving Repr, DecidableEq, Inhabited

/--
A type-constraint `Q` ([temp.param]/1): an optional nested-name-specifier, a
concept-name, and optional concept arguments. `nestedNameSpecifierDependent`
records whether the nested-name-specifier (if any) is dependent.
-/
structure TypeConstraint where
  nestedNameSpecifierDependent : Bool := false
  concept : ConceptId
  args : List TArg := []
  deriving Repr, DecidableEq, Inhabited

/--
A template parameter: its kind, identifier, whether it is a pack, its default
template argument (if any), and for constant template parameters the declared
type (with top-level cv-qualifiers, which are ignored). For template template
parameters, `innerParams` is the template-parameter-list of their
template-head and `innerConstraints` their associated constraints.
-/
structure TemplateParameter where
  kind : TemplateParameterKind
  name : ParamId
  isPack : Bool := false
  /-- Whether the parameter is a pack expansion ([temp.param]/6). -/
  isPackExpansion : Bool := false
  default : Option Nat := none
  /-- Declared type of a constant template parameter, as an index into the
  implementation's type table (top-level cv-qualifiers included); ignored for
  other kinds. -/
  declType : Option Nat := none
  /-- Type-constraint of a type parameter, if any. -/
  typeConstraint : Option TypeConstraint := none
  /-- Placeholder (deduced) type of a constant template parameter. -/
  hasPlaceholder : Bool := false
  /-- Unexpanded parameter packs appearing in the declared type of a constant
  template parameter (not tracked through the type table). -/
  declTypePacks : List ParamId := []
  /-- Template-parameter-list of a template template parameter. -/
  innerParams : List TemplateParameter := []
  /-- Associated constraints of a template template parameter. -/
  innerConstraints : Option Constraint := none
  /-- Whether the parameter is deducible from the parameter-type-list,
  see paragraph 19 of this subclause. -/
  deducible : Bool := false
  deriving Repr, Inhabited

/-- [temp.param]/7: the type denoted by a `class`/`typename` type parameter does
not depend on the key. -/
def typeParameterDenotation (p : TemplateParameter) (k : TypeParameterKey) (arg : CppStd.QualType) :
    CppStd.QualType := arg

theorem typeParameterDenotation_key_irrelevant (p : TemplateParameter) (arg : CppStd.QualType) :
    typeParameterDenotation p .class_ arg = typeParameterDenotation p .typename arg := rfl

/-! ## Rules on individual parameters ([temp.param]/4–5, /7–8, /11, /14–16, /21) -/

/-- [temp.param]/4: the nested-name-specifier of a type-constraint shall not be
dependent. -/
def typeConstraintWellFormed (q : TypeConstraint) : CppStd.Requirement :=
  { holds := q.nestedNameSpecifierDependent = false, onViolation := .illFormed }

/-- [temp.param]/5: a concept template parameter shall not have associated constraints. -/
def conceptTemplateParameterOk (p : TemplateParameter) : Bool :=
  !(p.kind == .conceptTemplate && p.innerConstraints.isSome)

def conceptTemplateParameterWellFormed (p : TemplateParameter) : CppStd.Requirement :=
  { holds := conceptTemplateParameterOk p = true, onViolation := .illFormed }

#guard conceptTemplateParameterOk { kind := .conceptTemplate, name := "C" } = true
#guard conceptTemplateParameterOk
    { kind := .conceptTemplate, name := "C", innerConstraints := some (.atomic (.lit true) []) } = false

/-- [temp.param]/8: an identifier that does not follow an ellipsis is defined,
in the scope of the template declaration, as a typedef-name, template-name,
template-name or concept-name respectively; the identifier of a parameter
denoting a type or template is not looked up. -/
inductive BoundAs where
  | typedefName | templateName | conceptName
  deriving Repr, DecidableEq, Inhabited

def TemplateParameter.boundAs (p : TemplateParameter) : Option BoundAs :=
  if p.isPack then none
  else match p.kind with
    | .type => some .typedefName
    | .typeTemplate | .variableTemplate => some .templateName
    | .conceptTemplate => some .conceptName
    | .constant => none

/-- [temp.param]/7: the parameter-declaration of a template parameter shall not
have a storage-class-specifier, and types shall not be defined in it. -/
structure ConstantParameterDeclaration where
  hasStorageClassSpecifier : Bool
  definesType : Bool
  declType : CppStd.QualType
  deriving Inhabited

def constantParameterDeclarationWellFormed (d : ConstantParameterDeclaration) : CppStd.Requirement :=
  { holds := d.hasStorageClassSpecifier = false ∧ d.definesType = false, onViolation := .illFormed }

/-- [temp.param]/11: the top-level cv-qualifiers of a constant template
parameter are ignored when determining its type. -/
def constantParameterType (d : ConstantParameterDeclaration) : CppStd.QualType :=
  d.declType.removeCV

theorem constantParameterType_addCV (d : ConstantParameterDeclaration) (c : CppStd.CV) :
    constantParameterType { d with declType := d.declType.addCV c } = constantParameterType d := rfl

/-! ### Structural types ([temp.param]/12) -/

/-- What a formalization of [class] must tell about a class type for
structural-ness: its base classes and non-static data members. -/
structure ClassShape where
  /-- Whether the library clauses designate the class as structural. -/
  libraryStructural : Bool := false
  /-- Base classes: type, and whether public and non-mutable. -/
  bases : List (CppStd.QualType × Bool) := []
  /-- Non-static data members: type, and whether public and non-mutable. -/
  members : List (CppStd.QualType × Bool) := []
  /-- Whether the class is a literal class type. -/
  literal : Bool := false

/-- Class information of the implementation: the shape of each class type. -/
abbrev ClassEnv := CppStd.EntityId → ClassShape

/-- The element type of a (possibly multidimensional) array type, if any. -/
def arrayElement (q : CppStd.QualType) : Option CppStd.QualType :=
  match q.ty with
  | .array e _ => some e
  | _ => none

/--
[temp.param]/12: a *structural type* is a scalar type, an lvalue reference
type, a class type designated as structural in the library clauses, or a
literal class type all of whose base classes and non-static data members are
public, non-mutable, and of structural type or arrays thereof.
-/
inductive StructuralType (env : ClassEnv) : CppStd.QualType → Prop where
  | scalar (q : CppStd.QualType) (h : q.ty.isScalar = true) : StructuralType env q
  | lvalueRef (q : CppStd.QualType) (r : CppStd.QualType) (h : q.ty = .reference .lvalue r) :
      StructuralType env q
  | libraryStructural (q : CppStd.QualType) (id : CppStd.EntityId) (h : q.ty = .class_ id)
      (hs : (env id).libraryStructural = true) : StructuralType env q
  | literalClass (q : CppStd.QualType) (id : CppStd.EntityId) (h : q.ty = .class_ id)
      (hl : (env id).literal = true)
      (hp : ∀ b ∈ (env id).bases, b.2 = true → StructuralType env ((arrayElement b.1).getD b.1))
      (hm : ∀ m ∈ (env id).members, m.2 = true → StructuralType env ((arrayElement m.1).getD m.1)) :
      StructuralType env q

/-- A structural type or a (possibly multidimensional) array thereof. -/
inductive StructuralArrayType (env : ClassEnv) : CppStd.QualType → Prop where
  | direct (q : CppStd.QualType) (h : StructuralType env q) : StructuralArrayType env q
  | array (q : CppStd.QualType) (n : Option Nat) (h : StructuralArrayType env q) :
      StructuralArrayType env (.mk {} (.array q n))

/-- Scalar types are structural. -/
example (env : ClassEnv) : StructuralType env (.mk {} (.fundamental .int)) :=
  .scalar _ (by decide)

example (env : ClassEnv) : StructuralType env (.mk {} (.pointer (.mk {} (.fundamental .int)))) :=
  .scalar _ (by decide)

/-! ### Constant template parameters ([temp.param]/11, /14–15) -/

/-- The implementation's table of types, indexed by `TemplateParameter.declType`. -/
abbrev TypeTable := Nat → CppStd.QualType

/-- [temp.param]/11: permitted (possibly cv-qualified) types of a constant
template parameter: a structural type, a type containing a placeholder type,
or a placeholder for a deduced class type. -/
def constantParameterTypePermitted (env : ClassEnv) (types : TypeTable) (p : TemplateParameter) : Prop :=
  p.hasPlaceholder = true ∨ ∃ q, p.declType = some q ∧ StructuralType env (types q)

/-- [temp.param]/11 as a requirement. -/
def constantParameterTypeRequirement (env : ClassEnv) (types : TypeTable) (p : TemplateParameter) :
    CppStd.Requirement :=
  { holds := p.kind ≠ .constant ∨ constantParameterTypePermitted env types p, onViolation := .illFormed }

/-- [temp.param]/14 note: `cv void` is not a permitted type for a constant
template parameter (it is not structural and contains no placeholder). -/
example (env : ClassEnv) : StructuralType env (.mk {} (.fundamental .void)) → False := by
  intro h
  cases h with
  | scalar _ hq =>
      simp [CppStd.CppType.isScalar, CppStd.CppType.isArithmetic, CppStd.CppType.isEnum,
        CppStd.CppType.isPointer, CppStd.CppType.isMemberPointer, CppStd.CppType.isNullptrT,
        CppStd.Fundamental.isArithmetic, CppStd.Fundamental.isIntegral, CppStd.Fundamental.isFloatingPoint,
        CppStd.Fundamental.isCharacter, CppStd.Fundamental.isSignedInteger, CppStd.Fundamental.isUnsignedInteger,
        CppStd.Fundamental.isStandardSigned, CppStd.Fundamental.isStandardUnsigned,
        CppStd.QualType.ty] at hq
  | lvalueRef _ _ h => simp [CppStd.QualType.ty] at h
  | libraryStructural _ _ h _ => simp [CppStd.QualType.ty] at h
  | literalClass _ _ h _ _ _ => simp [CppStd.QualType.ty] at h

/-- [temp.param]/15: a constant template parameter of type "array of `T`" or of
function type `T` is adjusted to be of type "pointer to `T`". -/
def adjustParameterType : CppStd.QualType → CppStd.QualType
  | .mk cv (.array (element := e) (bound := n)) => .mk cv (.pointer e)
  | .mk cv (.function r ps v _ _ _) =>
      .mk cv (.pointer (.mk {} (.function r ps v (CppStd.CV.mk false false) none false)))
  | q => q

-- `T[5]` adjusts to `T*`; other types are unchanged.
example : adjustParameterType (.mk {} (.array (.mk {} (.fundamental .int)) (some 5))) =
    .mk {} (.pointer (.mk {} (.fundamental .int))) := rfl
example : adjustParameterType (.mk {} (.pointer (.mk {} (.fundamental .int)))) =
    .mk {} (.pointer (.mk {} (.fundamental .int))) := rfl

/-! ### Template parameter packs ([temp.param]/6) -/

/--
[temp.param]/6: a template parameter declares a pack if it is a
parameter-declaration that declares a pack or otherwise has an ellipsis before
its optional identifier. A pack parameter is a pack expansion if it is a
constant parameter whose type contains an unexpanded pack, a template template
parameter whose template-parameter-list contains an unexpanded pack, or a
type parameter pack with a type-constraint containing an unexpanded pack.
-/
def TemplateParameter.packExpansionParams (p : TemplateParameter) : List ParamId :=
  if p.isPack then
    match p.kind with
    | .constant => p.declTypePacks
    | .type => (p.typeConstraint.getD { concept := .named 0 }).args.flatMap TArg.params
      | .typeTemplate | .variableTemplate | .conceptTemplate => p.innerParams.filter (·.isPack) |>.map (·.name)
  else []

/-- [temp.param]/6: a template parameter pack that is a pack expansion shall
not expand a template parameter pack declared in the same
template-parameter-list. -/
def packExpansionsWellFormed (ps : List TemplateParameter) : Bool :=
  ps.all fun p => (p.packExpansionParams.all fun q => !(ps.filter (·.name == q) |>.any (·.isPack)))

/-- The example of [temp.param]/6: `template<class... T, T... Values> struct static_array;`
is ill-formed. -/
def tT : TemplateParameter where
  kind := .type
  name := "T"
  isPack := true

/-- `T... Values` whose type-constraint mentions the pack `T` declared in the
same list. -/
def tValues : TemplateParameter where
  kind := .constant
  name := "Values"
  isPack := true
  isPackExpansion := true
  declType := some 0
  declTypePacks := ["T"]


#guard packExpansionsWellFormed [tT, tValues] = false
#guard packExpansionsWellFormed [tT] = true

/-! ### Immediately-declared constraints ([temp.param]/9–10, /16) -/

/--
[temp.param]/9: the *immediately-declared constraint* of a type-constraint `Q`
designating concept `C` for a type or template type parameter pack `T`: if
`Q` is `C<A₁,…,Aₙ>` it is `C<T, A₁,…,Aₙ>`, otherwise `C<T>`; if `T` is a pack,
it is `(E' && ...)`.
-/
def immediatelyDeclaredConstraint (q : TypeConstraint) (T : ParamId) (isPack : Bool) : CExpr :=
  let e' : CExpr := .conceptId ⟨q.concept, .param T :: q.args⟩
  if isPack then .fold .and [(T, false)] e' else e'

#guard immediatelyDeclaredConstraint { concept := .named 1, args := [] } "T" false =
  .conceptId ⟨.named 1, [.param "T"]⟩
#guard immediatelyDeclaredConstraint { concept := .named 1, args := [] } "T" true =
  .fold .and [("T", false)] (.conceptId ⟨.named 1, [.param "T"]⟩)
#guard immediatelyDeclaredConstraint { concept := .named 3, args := [.base 1] } "T" false =
  .conceptId ⟨.named 3, [.param "T", .base 1]⟩
#guard immediatelyDeclaredConstraint { concept := .named 3, args := [.base 1] } "T" true =
  .fold .and [("T", false)] (.conceptId ⟨.named 3, [.param "T", .base 1]⟩)

/-- [temp.param]/9: the concept designated by a type-constraint shall be a type
concept ([temp.concept]). -/
structure TypeConceptEnv where
  isTypeConcept : ConceptId → Bool

def typeConstraintConceptIsTypeConcept (env : TypeConceptEnv) (q : TypeConstraint) : CppStd.Requirement :=
  { holds := env.isTypeConcept q.concept = true, onViolation := .illFormed }

/-- [temp.param]/10: a type-parameter starting with a type-constraint
introduces the immediately-declared constraint of the type-constraint. -/
def introducedByTypeParameter (p : TemplateParameter) : List CExpr :=
  match p.typeConstraint, p.kind with
  | some q, .type => [immediatelyDeclaredConstraint q p.name p.isPack]
  | _, _ => []

/-- [temp.param]/16: a constant template parameter whose type contains a
placeholder type with a type-constraint introduces the immediately-declared
constraint for the invented type. -/
def introducedByPlaceholder (p : TemplateParameter) : List CExpr :=
  match p.typeConstraint, p.kind, p.hasPlaceholder with
  | some q, .constant, true => [immediatelyDeclaredConstraint q p.name false]
  | _, _, _ => []

/-! ### Default template arguments ([temp.param]/17–21) -/

/-- [temp.param]/17: rules on a default template argument. -/
structure DefaultArgumentContext where
  /-- The declaration is a member of a class template defined outside the
  member's class. -/
  outOfClassMemberDefinition : Bool := false
  /-- The declaration is a friend class template declaration. -/
  friendClassTemplate : Bool := false
  /-- For a friend function template declaration: it is a definition. -/
  friendFunctionDefinition : Bool := false
  /-- Another declaration of the function template is reachable from this
  one, or this one is reachable from it. -/
  otherReachableDeclaration : Bool := false
  deriving Repr, DecidableEq, Inhabited

def defaultArgumentPermitted (p : TemplateParameter) (ctx : DefaultArgumentContext) : CppStd.Requirement :=
  { holds := (p.default.isNone ∨ (¬p.isPack ∧ ¬ctx.outOfClassMemberDefinition ∧
      ¬ctx.friendClassTemplate ∧ (¬(ctx.friendFunctionDefinition ∧ ctx.otherReachableDeclaration))))
    ∨ p.default.isNone, onViolation := .illFormed }

/-- [temp.param]/18: default template arguments of prior declarations are
merged the way default function arguments are; conflicting defaults for the
same parameter make merging fail. -/
def mergeDefaults : List (Option Nat) → List (Option Nat) → Option (List (Option Nat))
  | [], ds => some ds
  | ds, [] => some ds
  | none :: ts, d :: ds => (d :: ·) <$> mergeDefaults ts ds
  | d :: ts, none :: ds => (d :: ·) <$> mergeDefaults ts ds
  | some a :: ts, some b :: ds =>
      if a = b then (some a :: ·) <$> mergeDefaults ts ds else none

#guard mergeDefaults [none, some 2] [some 1, none] = some [some 1, some 2]
#guard mergeDefaults [some 1] [some 2] = none

/--
The kind of template a template-parameter-list belongs to, for the rules of
[temp.param]/19.
-/
inductive TemplateKind where
  | classTemplate | variableTemplate | concept | aliasTemplate | functionTemplate
  | deductionGuide
  deriving Repr, DecidableEq, Inhabited

/--
[temp.param]/19: for a class template, variable template, concept or alias
template, every parameter after one with a default has a default or is a
pack, and a pack is last. For a function template, a pack is not followed by
a parameter unless that parameter is deducible from the parameter-type-list
or has a default. Every parameter of a deduction guide without a default is
deducible.
-/
def parameterListWellFormed (k : TemplateKind) : List TemplateParameter → Bool
  | [] => true
  | p :: ps =>
      (if p.isPack then
        (match k with
          | .functionTemplate => ps.all (fun q => q.deducible || q.default.isSome)
          | _ => ps.isEmpty)
        && parameterListWellFormed k ps
      else parameterListWellFormed k ps) &&
      (match k with
        | .functionTemplate => true
        | .deductionGuide => p.default.isSome || p.deducible
        | _ => true) &&
      (if p.default.isSome then
        (match k with
          | .functionTemplate | .deductionGuide => true
          | _ => ps.all (fun q => q.default.isSome || q.isPack))
        else true)
  termination_by ps => ps.length
  decreasing_by all_goals simp_wf <;> omega

/-- [temp.param]/19 example: `template<class T1 = int, class T2> class B;` is
ill-formed. -/
def t1Default : TemplateParameter where
  kind := .type
  name := "T1"
  default := some 1

def t2 : TemplateParameter where
  kind := .type
  name := "T2"

#guard parameterListWellFormed .classTemplate [t1Default, t2] = false
#guard parameterListWellFormed .classTemplate [t1Default, { t2 with default := some 2 }] = true
-- `template<class... T, class... U> void f() {}`: the pack `T` is followed by `U`, which
-- is neither deducible nor defaulted.
#guard parameterListWellFormed .functionTemplate [{ tT with deducible := true }, { tT with name := "U" }] = false
#guard parameterListWellFormed .functionTemplate [tT, { tT with name := "U", default := some 1 }] = true

-- [temp.param]/20: when parsing a default template argument for a constant
-- template parameter, the first non-nested `>` ends the template-parameter-list;
-- so `template<int i = 3 > 4 >` is a syntax error while `template<int i = (3 > 4)>` is not.
#guard scanArgList [] 0 0 ["int", "i", "=", "3", ">", "4", ">", "class"] =
  some (["int", "i", "=", "3"], ["4", ">", "class"])
#guard scanArgList [] 0 0 ["int", "i", "=", "(", "3", ">", "4", ")", ">", "class"] =
  some (["int", "i", "=", "(", "3", ">", "4", ")"], ["class"])

/-- [temp.param]/21: the associated constraints of a template template parameter
shall not contain a concept-dependent constraint. -/
def templateTemplateParameterOk (p : TemplateParameter) : Bool :=
  !(p.kind == .typeTemplate && p.innerConstraints.any (fun c => c.containsConceptDependent))

def templateTemplateParameterWellFormed (p : TemplateParameter) : CppStd.Requirement :=
  { holds := templateTemplateParameterOk p = true, onViolation := .illFormed }

/-- The example of [temp.param]/21: `template<C> class TT` with `C` a concept
template parameter forms a concept-dependent constraint. -/
def conceptDependentConstraint : Constraint :=
  .conceptDep ⟨.param "C", [.param "T"]⟩ [("C", .param "C"), ("T", .param "T")]

#guard conceptDependentConstraint.containsConceptDependent = true
#guard templateTemplateParameterOk
    { kind := .typeTemplate, name := "TT", innerConstraints := some conceptDependentConstraint } = false
#guard templateTemplateParameterOk
    { kind := .typeTemplate, name := "TT", innerConstraints := some (.atomic (.lit true) []) } = true

/-- [temp.param]/13: template parameter objects are distinct objects with
static storage duration and non-volatile const type, no two of which have
template-argument-equivalent values. -/
structure TemplateParameterObject where
  storage : CppStd.StorageDuration := .static
  /-- The type is `const T` for non-volatile `T`. -/
  isConst : Bool := true
  isVolatile : Bool := false
  /-- Value, compared for template-argument-equivalence ([temp.type]). -/
  value : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Distinctness: no two template parameter objects have equivalent values. -/
def TemplateParameterObjectsDistinct (objs : List TemplateParameterObject) : Prop :=
  ∀ i j : Nat, i < j → objs[i]? ≠ objs[j]?

/-- An id-expression naming a non-reference constant template parameter is a
prvalue if it has non-class type, and an lvalue of type `const T` if it is of
class type `T` ([temp.param]/13 note): so `&i` is ill-formed while `&a` is
well-formed. -/
def addressableConstantParameter : CppStd.QualType → Bool
  | .mk _ (.reference _ _) => true
  | .mk _ (.class_ _) => true
  | _ => false

-- (with `declType` a type-table index, the checks are on the implementation's
-- table `typeOf`)
/-- Example declared types for the addressability check. -/
def typeOf : Nat → CppStd.QualType
  | 0 => .mk {} (.fundamental .int)
  | 1 => .mk {} (.class_ ⟨1⟩)
  | _ => .mk {} (.reference .lvalue (.mk {} (.fundamental .int)))

-- `&i` (int) is ill-formed; `&a` (class type) and `&x` (reference) are well-formed.
#guard addressableConstantParameter (typeOf 0) = false
#guard addressableConstantParameter (typeOf 1) = true
#guard addressableConstantParameter (typeOf 2) = true

end CppStd.Templates.Part01

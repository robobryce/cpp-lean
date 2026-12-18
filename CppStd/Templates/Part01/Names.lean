import CppStd.Templates.Part01.Param

/-!
# [temp.names] Template names
-/

namespace CppStd.Templates.Part01

/-! ## Lookup -/

/-- What a name denotes in the context of a template declaration. -/
inductive NameDenotation where
  /-- A class, function, variable, alias or concept template. -/
  | template (isTypeTemplate : Bool)
  /-- A non-template (variable, function, type or namespace). -/
  | nonTemplate
  /-- A set of overloaded functions and function templates. -/
  | overloadSet (hasTemplates : Bool)
  | notFound
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/3: a *template-name* is a name that refers to a template. A
template-parameter of kind template is also a template-name. -/
def isTemplateName : NameDenotation → Bool
  | .template _ => true
  | _ => false

/-- The lookup of identifiers in scope, given as a function. -/
abbrev NameEnv := String → NameDenotation

/-- [temp.names]/4, /5: a `<` following a template-name begins a
template-argument-list unless the name is dependent and preceded by `template`. -/
def lessBeginsTemplateArgumentList (env : NameEnv) (name : String) (templateKeyword : Bool) : Bool :=
  templateKeyword || (match env name with
    | .template _ | .overloadSet _ => true
    | _ => false)

-- [temp.names]/5 note: `f<T>` where `f` is a non-template variable is parsed as
-- `(f < T) > …`, a relational expression.
#guard lessBeginsTemplateArgumentList (fun _ => .nonTemplate) "f" false = false
#guard lessBeginsTemplateArgumentList (fun _ => .template false) "f" false = true
-- a `<` after a dependent name is a less-than operator unless the name is
-- prefixed with `template`.
#guard lessBeginsTemplateArgumentList (fun _ => .nonTemplate) "Dependent" true = true

/-- Whether a `>` closes a template-argument-list: `>>` is two tokens
([temp.names]/6), the first of which closes the list. -/
def tokenGreaterThan (angleDepth : Nat) (parenDepth : Nat) (tok : String) : Bool :=
  angleDepth = 0 && parenDepth = 0 && (tok == ">" || tok == ">>")

#guard tokenGreaterThan 0 0 ">" = true
#guard tokenGreaterThan 0 0 ">>" = true
#guard tokenGreaterThan 1 0 ">" = false
#guard tokenGreaterThan 0 1 ">" = false

-- [temp.names]/7 example: in `f(&A::B<int>)` and `f(&A::B<int, 5>)` the `>`
-- after `int` closes the list; the tokens given are those after the opening `<`.
#guard splitTemplateId ["int", ">", ")", ";"] = some (["int"], [")", ";"])
#guard splitTemplateId ["(", "3", ">", "4", ")", ">", ")"] = some (["(", "3", ">", "4", ")"], [")"])

/-! ## Template-ids and component names ([temp.names]/1–2, /8–10) -/

/-- A *template-id*: a template-name followed by a template-argument-list. -/
structure TemplateId where
  /-- The template-name. -/
  name : String
  /-- Optional `template` keyword before a dependent name. -/
  templateKeyword : Bool := false
  /-- The template arguments. -/
  args : List TArg := []
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/8: a *simple-template-id*: template-name `<`
template-argument-list-opt `>`. -/
abbrev SimpleTemplateId := TemplateId

/-- Whether an argument is dependent: it names a template parameter or has a
dependent member-type component. -/
def TArg.isDependent : TArg → Bool
  | param _ | concept _ => true
  | memberType a => TArg.isDependent a
  | ptr a | ref a => TArg.isDependent a
  | elem _ _ => false
  | base _ => false

/-- [temp.names]/8: a *component name*: a (possibly dependent) member of a
class template; written as a nested-name-specifier followed by a template-id
or a pack-index-template-name. -/
inductive ComponentName where
  /-- `N::template X<…>` or `N::X<…>`. -/
  | templateId (nestedNameSpecifier : List String) (id : TemplateId)
  /-- `N::P...[idx]`. -/
  | packIndex (nestedNameSpecifier : List String) (pack : String) (index : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/10: the member of a class template named by a component name
is a member of the specialization designated by the template-id; a member of
an unknown specialization is named by a pack-index... -/
def ComponentName.isDependent : ComponentName → Bool
  | .templateId nns id => nns.any (· == "?") || id.args.any TArg.isDependent
  | .packIndex _ _ _ => true

-- [temp.names]/10: `A::template B<T>` is a component name when `A::B` is
-- dependent.
#guard (ComponentName.templateId ["A"] { name := "B", templateKeyword := true }).isDependent = false
#guard (ComponentName.templateId ["?"] { name := "B", args := [.param "T"] }).isDependent = true

/-- The template-id designating the specialization of which a component name
names a member ([temp.names]/10). -/
def ComponentName.specializationOf : ComponentName → Option TemplateId
  | .templateId _ id => some id
  | .packIndex _ _ _ => none

/-! ## Validity of template-ids ([temp.names]/11) -/

/-- Whether the template-argument-list matches the template-parameter-list:
arguments pair up with parameters, a pack takes all remaining arguments, and
trailing parameters need defaults. -/
def argsMatchParams : List TemplateParameter → List TArg → Bool
  | [], [] => true
  | p :: ps, [] => (p.isPack || p.default.isSome) && argsMatchParams ps []
  | p :: ps, _ :: as => argsMatchParams ps (if p.isPack then [] else as)
  | _, _ => false
  termination_by ps _ => ps.length
  decreasing_by all_goals simp_wf <;> omega

/-- [temp.names]/11: a template-id is valid if its template-name denotes a
template and its template-argument-list matches the template's parameters,
otherwise the program is ill-formed, no diagnostic required. -/
def templateIdValid (env : NameEnv) (params : String → List TemplateParameter) (id : TemplateId) : Bool :=
  match env id.name with
  | .template _ => argsMatchParams (params id.name) id.args
  | .overloadSet true => true
  | _ => false

def templateIdRequirement (env : NameEnv) (params : String → List TemplateParameter) (id : TemplateId) :
    CppStd.Requirement :=
  { holds := templateIdValid env params id = true, onViolation := .illFormedNDR }

/-- A class template `X` with one constant template parameter. -/
def xParams : String → List TemplateParameter := fun _ =>
  [{ kind := .constant, name := "N", declType := some 0 }]

-- `X<0>` is valid; `X<>` is not; a pack takes any number of arguments (or none);
-- a parameter after a pack needs a default.
#guard argsMatchParams (xParams "X") [.base 1] = true
#guard argsMatchParams (xParams "X") [] = false
#guard argsMatchParams [tT] [.base 1] = true
#guard argsMatchParams [tT] [] = true
#guard argsMatchParams [tT, t2] [.base 1] = false
#guard argsMatchParams [tT, { t2 with default := some 2 }] [.base 1] = true
#guard argsMatchParams [tT, { t2 with default := some 2 }] [.base 1, .base 2, .base 3] = true

/-- A function template `template<class T, int N = 0> void f(T, int);`: `f<int>` is valid. -/
def fParams : List TemplateParameter :=
  [{ kind := .type, name := "T" }, { kind := .constant, name := "N", declType := some 0, default := some 0 }]

#guard argsMatchParams fParams [.base 1] = true
#guard argsMatchParams fParams [.base 1, .base 2] = true

/-! ## Pack index expressions ([temp.names]/12–13) -/

/-- [temp.names]/12: `P...[N]` — a pack-index-template-name. -/
structure PackIndexTemplateName where
  pack : String
  /-- The index, a constant expression of type `size_t` ([temp.names]/13). -/
  index : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/13: `P...[N]` is valid if `N < sizeof...(P)`, otherwise ill-formed. -/
def packIndexValid (packSize : Nat) (pi : PackIndexTemplateName) : Bool := pi.index < packSize

def packIndexRequirement (packSize : Nat) (pi : PackIndexTemplateName) : CppStd.Requirement :=
  { holds := packIndexValid packSize pi = true, onViolation := .illFormed }

-- [temp.names]/13 note: `P...[sizeof...(P)]` is ill-formed; a negative `N` is
-- not a converted constant expression of type `size_t` (only natural indices are represented).
#guard packIndexValid 3 ⟨"P", 2⟩ = true
#guard packIndexValid 3 ⟨"P", 3⟩ = false

/-- [temp.names]/13 example: `Tuple<float, int> t = ci...[0]` where `ci` is
the pack of `const auto& ...& ci = t;` (two elements). -/
def packIndexExample : PackIndexTemplateName := ⟨"ci", 0⟩

#guard packIndexValid 2 packIndexExample = true

/-! ## Template names and dependent names ([temp.names]/3–4) -/

/-- [temp.names]/3: a name prefixed by `template` shall name a template
([temp.names]/5 note); the program is ill-formed otherwise. -/
def templateKeywordRequirement (env : NameEnv) (name : String) : CppStd.Requirement :=
  { holds := lessBeginsTemplateArgumentList env name false = true, onViolation := .illFormed }

end CppStd.Templates.Part01

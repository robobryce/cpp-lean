import CppStd.Templates.Part01.Names

/-!
# [temp.arg] Template arguments
-/

namespace CppStd.Templates.Part01

/-! ## Grammar ([temp.arg.general]/1) -/

open CppStd.Grammar

private def t (s : String) : Sym := .t s
private def nt (n : String) : Sym := .nt n
private def opt (s : Sym) : Sym := .opt s

/-- The productions of [temp.arg]/1 as grammar data. -/
def tempArgGrammar : Grammar :=
  [ ⟨"template-argument", "temp.arg",
      [[nt "constant-expression"], [nt "type-id"], [nt "id-prefix"]]⟩,
    ⟨"constant-expression", "temp.arg", [[nt "conditional-expression"]]⟩,
    ⟨"type-id", "temp.arg",
      [[nt "type-specifier-seq"], [nt "type-specifier-seq", nt "abstract-declarator"]]⟩,
    ⟨"id-prefix", "temp.arg",
      [[nt "qualified-concept-name"], [nt "template-name"], [nt "template-name", nt "pack-index-specifier"]]⟩]

#guard (tempArgGrammar.find? "template-argument").map (·.alts.length) = some 3

/-! ## Matching of arguments to parameters ([temp.arg.general]/2–3) -/

/-- [temp.arg.general]/2: the kind of a template argument. -/
inductive TemplateArgumentKind where
  /-- A type argument ([temp.arg.type]). -/
  | type
  /-- A constant template argument ([temp.arg.nontype]). -/
  | constant
  /-- A template template argument ([temp.arg.template]). -/
  | template
  deriving Repr, DecidableEq, Inhabited

/-- The kind of an argument as written. -/
def TArg.kind : TArg → TemplateArgumentKind
  | base _ | ptr _ | ref _ | memberType _ | elem _ _ => .type
  | param _ => .type
  | concept _ => .template

/-- [temp.arg.general]/2: the kind of template argument shall match the kind of
template parameter: type → type, constant → constant, template → template.
(Constant arguments are not distinguished by `TArg.kind`, so a constant
parameter accepts any argument.) -/
def argMatchesParamKind (p : TemplateParameter) (a : TArg) : Bool :=
  match p.kind with
  | .type => a.kind == .type
  | .constant => true
  | .typeTemplate | .variableTemplate | .conceptTemplate => a.kind == .template

#guard argMatchesParamKind tT (.base 1) = true
#guard argMatchesParamKind tT (.concept (.named 1)) = false
#guard argMatchesParamKind { kind := .typeTemplate, name := "TT" } (.concept (.named 1)) = true
#guard argMatchesParamKind { kind := .constant, name := "N" } (.base 1) = true

/-- [temp.arg.general]/3: a template-argument whose kind does not match the
template-parameter is ill-formed. -/
def kindMismatchRequirement (p : TemplateParameter) (a : TArg) : CppStd.Requirement :=
  { holds := argMatchesParamKind p a = true, onViolation := .illFormed }

/-- [temp.arg.general]/3 (note): template-argument-equivalence of the arguments
is defined in [temp.type]; two arguments are the same argument when their
template-argument-equivalent... -/
def sameArgument (a b : TArg) : Bool := a == b

/-! ## Pack expansions in template-argument-lists ([temp.arg.general]/5, /7) -/

/-- [temp.arg.general]/5: a template-argument that is a pack expansion expands
to zero or more arguments; a pack expansion that is not the last argument of a
list is ill-formed. -/
def argListWellFormed (args : List (TArg × Bool)) : Bool :=
  (List.range args.length).all fun i => !(args[i]!).2 || i + 1 = args.length

#guard argListWellFormed [] = true
#guard argListWellFormed [(.base 1, false)] = true
#guard argListWellFormed [(.param "T", true), (.base 1, false)] = false
#guard argListWellFormed [(.base 1, false), (.param "T", true)] = true

/-! ## Type arguments ([temp.arg.type]) -/

/-- [temp.arg.type]/1: a template-argument for a type parameter shall be a
type; a typedef-name denotes the same type. -/
def typeArgumentWellFormed (p : TemplateParameter) (a : TArg) : Bool :=
  p.kind == .type && a.kind == .type

/-- [temp.arg.type]/2: a type argument for a parameter with a type-constraint
shall satisfy the immediately-declared constraint of the type-constraint. -/
def typeArgumentSatisfiesConstraint (env : SatEnv) (p : TemplateParameter) (a : TArg) : Bool :=
  match p.typeConstraint with
  | none => true
  | some q =>
      let c := immediatelyDeclaredConstraint q p.name false
      satisfied { env with args := fun x => if x == p.name then [a] else env.args x } (.atomic c [])

/-- [temp.arg.type]/3 note: a type argument may be an incomplete type. -/
def incompleteTypeArgument : TArg := .base 0

#guard typeArgumentWellFormed tT (.base 1) = true
#guard typeArgumentWellFormed { kind := .constant, name := "N" } (.base 1) = false

/-! ## Constant template arguments ([temp.arg.nontype]) -/

/-- [temp.arg.nontype]/1: the type of a constant template argument shall not
be ... "shall be a converted constant expression of the type of the
template-parameter"; the result is a value of that type. -/
structure ConstantArgCheck where
  /-- The expression is a converted constant expression of the parameter type. -/
  isConvertedConstantExpr : Bool
  /-- The expression designates a function or object with external linkage, or
  a constant expression ... (for pointers/references to objects). -/
  designatesEntity : Bool := false
  /-- The expression designates a complete object with static storage duration. -/
  designatesCompleteObject : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [temp.arg.nontype]/1: a constant template argument shall be a converted
constant expression of the type of the template-parameter. -/
def constantArgumentOk (c : ConstantArgCheck) : Bool := c.isConvertedConstantExpr

def constantArgumentRequirement (c : ConstantArgCheck) : CppStd.Requirement :=
  { holds := constantArgumentOk c = true, onViolation := .illFormed }

/-- [temp.arg.nontype]/2: if the type of a constant template argument is not a
converted constant expression ... ill-formed. -/
def constantArgumentConvertedRequirement (c : ConstantArgCheck) : CppStd.Requirement :=
  { holds := c.isConvertedConstantExpr = true, onViolation := .illFormed }

/-- [temp.arg.nontype]/3: a constant template argument of pointer or reference
type shall designate the address of a complete object with static storage
duration or a function with external linkage. -/
def addressConstantArgumentOk (c : ConstantArgCheck) : Bool :=
  c.isConvertedConstantExpr && c.designatesCompleteObject

#guard constantArgumentOk { isConvertedConstantExpr := true } = true
#guard constantArgumentOk { isConvertedConstantExpr := false } = false
#guard addressConstantArgumentOk { isConvertedConstantExpr := true, designatesCompleteObject := true } = true

/-- [temp.arg.nontype]/4 note: temporaries and ... are not valid constant
template arguments (they have no linkage/storage). -/
def temporaryIsConstantArgument : ConstantArgCheck := { isConvertedConstantExpr := false }

-- The example of [temp.arg.nontype]/1: `template<const int* P> struct X` with
-- `X<&i>` where `i` is a `const int` object with static storage duration.
def exampleConstantArg : ConstantArgCheck := { isConvertedConstantExpr := true, designatesCompleteObject := true }

#guard addressConstantArgumentOk exampleConstantArg = true

/-! ## Template template arguments ([temp.arg.template]) -/

/-- [temp.arg.template]/1: a template-argument for a template
template-parameter shall name a class template or an alias template (for a type
template parameter), or a variable template or a concept, respectively. -/
def ttArgumentNamesClassOrAlias (a : TArg) (k : TemplateParameterKind) : Bool :=
  match k, a with
  | .typeTemplate, .concept _ => true
  | .variableTemplate, .concept _ => true
  | .conceptTemplate, .concept _ => true
  | _, _ => false

#guard ttArgumentNamesClassOrAlias (.concept (.named 1)) .typeTemplate = true
#guard ttArgumentNamesClassOrAlias (.base 1) .typeTemplate = false

/-- [temp.arg.template]/3–4: a template-argument `A` is at least as specialized as
a template template-parameter `P` when each parameter of `P` matches the
corresponding parameter of `A`: a parameter pack of `P` matches zero or more
parameters of `A` (and consumes the rest), a pack parameter of `A` matches
only a pack parameter of `P`, and a non-pack parameter of `P` needs a
parameter with a default or exactly one parameter of `A`. -/
def atLeastAsSpecializedAs : List TemplateParameter → List TemplateParameter → Bool
  | [], [] => true
  | q :: ps, [] => q.isPack || q.default.isSome
  | [], _ => false
  | q :: ps, b :: bs =>
      if q.isPack then
        ((List.range ((b :: bs).length + 1)).any fun k => atLeastAsSpecializedAs ps ((b :: bs).drop k))
      else
        !(b.isPack && !q.isPack) && atLeastAsSpecializedAs ps bs
  termination_by p _ => p.length
  decreasing_by all_goals simp_wf <;> omega

/-- [temp.arg.template]/5: a template-argument matches a template
template-parameter `P` when `P` is a pack or the argument is at least as
specialized as `P`. -/
def ttMatches (p : TemplateParameter) (a : List TemplateParameter) : Bool :=
  p.isPack || atLeastAsSpecializedAs a p.innerParams

#guard atLeastAsSpecializedAs [tT] [tT] = true
#guard atLeastAsSpecializedAs [tT, tT] [tT] = true
#guard atLeastAsSpecializedAs [tT] [tT, tT] = true
-- a pack parameter of `P` matches zero or more (a prefix of the remaining)
-- parameters of `A`
#guard atLeastAsSpecializedAs [tT] [t2] = true
#guard atLeastAsSpecializedAs [tT, t2] [tT, t2, t2] = true
-- a non-pack parameter of `P` after the pack has nothing left to match
#guard atLeastAsSpecializedAs [tT, t2] [tT] = false
-- a pack parameter of `A` matches only a pack parameter of `P`
#guard atLeastAsSpecializedAs [t2] [tT] = false

/-- [temp.arg.template]/9: a partial specialization ... shall be visible ... -/
def partialSpecializationVisibility (visibleAtInstantiation : Bool) : CppStd.Requirement :=
  { holds := visibleAtInstantiation = true, onViolation := .illFormedNDR }

/-- [temp.arg.template]/10 example: `template<class T> concept C = ...;` a
variable template ... -/
def conceptTemplateArg : TArg := .concept (.named 3)

#guard ttArgumentNamesClassOrAlias conceptTemplateArg .conceptTemplate = true

end CppStd.Templates.Part01

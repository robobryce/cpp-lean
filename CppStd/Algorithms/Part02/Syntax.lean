import CppStd.Core

/-!
# [algorithm.syn] — vocabulary for the `<algorithm>` header synopsis

The unit `algorithms-02` is the header synopsis of `<algorithm>`
(draft `source/algorithms.tex`, lines 804–4199): one code block of 644
declarations and no numbered paragraph. This module defines the abstract
syntax in which those declarations are recorded: the type expressions,
constraint expressions, template heads and function signatures that the
synopsis is written in, together with the operations on them that the
synopsis-level rules need (substitution, name occurrence, structural
equality).
-/

namespace CppStd.Algorithms.Part02

/-! ## Expressions and types appearing in signatures -/

/-- [algorithm.syn]: the expressions that occur inside a signature of the
synopsis. Only the *trailing-return-type* `decltype(comp(*b1, *b2))` of
`lexicographical_compare_three_way` contains one; it needs a name, unary `*`
([expr.unary.op]) and a function call ([expr.call]). -/
inductive Expr where
  /-- An *id-expression* naming a function parameter. -/
  | var (name : String)
  /-- Indirection `*e`. -/
  | deref (e : Expr)
  /-- Function call `f(args...)`. -/
  | call (f : Expr) (args : List Expr)
  deriving Repr, Inhabited

/-- [algorithm.syn]: a type as written in a declaration of the synopsis (a
*type-id*, [dcl.name]). The shared `CppStd.CppType` describes complete,
non-dependent types; the synopsis consists of templates, so its types are
dependent names applied to template arguments. -/
inductive Ty where
  /-- A fundamental type (`bool`, `void`). -/
  | fundamental (f : Fundamental)
  /-- A possibly qualified name, possibly a *simple-template-id*
  ([temp.names]): `I`, `ranges::less`, `projected<I, Proj>`. `scope` is the
  *nested-name-specifier* written in the synopsis. -/
  | named (scope : List String) (id : String) (args : List Ty)
  /-- A member type of a dependent type, `typename T::id` ([temp.res]):
  `iterator_traits<InputIterator>::difference_type`. -/
  | member (t : Ty) (id : String)
  /-- `const T`. -/
  | const (t : Ty)
  /-- `T&` ([dcl.ref]). -/
  | lref (t : Ty)
  /-- `T&&` ([dcl.ref]); a forwarding reference when `T` is a template
  parameter of the function template ([temp.deduct.call]/3). -/
  | rref (t : Ty)
  /-- `T*` ([dcl.ptr]). -/
  | ptr (t : Ty)
  /-- The placeholder `auto` ([dcl.spec.auto]). -/
  | auto
  /-- `decltype(e)` ([dcl.type.decltype]). -/
  | decltype (e : Expr)
  /-- The draft's *see below* placeholder: the type is specified in the
  subclause that describes the entity. -/
  | seeBelow
  deriving Repr, Inhabited

mutual
/-- [algorithm.syn]: structural equality of signature expressions. -/
def Expr.beq : Expr → Expr → Bool
  | .var a, .var b => a == b
  | .deref a, .deref b => Expr.beq a b
  | .call f a, .call g b => Expr.beq f g && Expr.beqList a b
  | _, _ => false
/-- [algorithm.syn]: structural equality of lists of signature expressions. -/
def Expr.beqList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => Expr.beq a b && Expr.beqList as bs
  | _, _ => false
end

instance : BEq Expr := ⟨Expr.beq⟩

mutual
/-- [algorithm.syn]: structural equality of types as written (no alias is
expanded, so this is equality of spelling up to whitespace). -/
def Ty.beq : Ty → Ty → Bool
  | .fundamental a, .fundamental b => a == b
  | .named s i a, .named s' i' a' => s == s' && i == i' && Ty.beqList a a'
  | .member t i, .member t' i' => Ty.beq t t' && i == i'
  | .const t, .const t' => Ty.beq t t'
  | .lref t, .lref t' => Ty.beq t t'
  | .rref t, .rref t' => Ty.beq t t'
  | .ptr t, .ptr t' => Ty.beq t t'
  | .auto, .auto => true
  | .decltype e, .decltype e' => e == e'
  | .seeBelow, .seeBelow => true
  | _, _ => false
/-- [algorithm.syn]: structural equality of template argument lists. -/
def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false
end

instance : BEq Ty := ⟨Ty.beq⟩

mutual
/-- [algorithm.syn]: `Ty.beq` is reflexive. -/
theorem Ty.beq_refl : ∀ t : Ty, Ty.beq t t = true
  | .fundamental a => by simp [Ty.beq]
  | .named s i a => by simp [Ty.beq, Ty.beqList_refl a]
  | .member t i => by simp [Ty.beq, Ty.beq_refl t]
  | .const t => by simp [Ty.beq, Ty.beq_refl t]
  | .lref t => by simp [Ty.beq, Ty.beq_refl t]
  | .rref t => by simp [Ty.beq, Ty.beq_refl t]
  | .ptr t => by simp [Ty.beq, Ty.beq_refl t]
  | .auto => by simp [Ty.beq]
  | .decltype e => by
      simp only [Ty.beq]; exact Expr.beq_refl e
  | .seeBelow => by simp [Ty.beq]
/-- [algorithm.syn]: `Ty.beqList` is reflexive. -/
theorem Ty.beqList_refl : ∀ l : List Ty, Ty.beqList l l = true
  | [] => by simp [Ty.beqList]
  | a :: as => by simp [Ty.beqList, Ty.beq_refl a, Ty.beqList_refl as]
/-- [algorithm.syn]: `Expr.beq` is reflexive. -/
theorem Expr.beq_refl : ∀ e : Expr, Expr.beq e e = true
  | .var a => by simp [Expr.beq]
  | .deref a => by simp [Expr.beq, Expr.beq_refl a]
  | .call f a => by simp [Expr.beq, Expr.beq_refl f, Expr.beqList_refl a]
/-- [algorithm.syn]: `Expr.beqList` is reflexive. -/
theorem Expr.beqList_refl : ∀ l : List Expr, Expr.beqList l l = true
  | [] => by simp [Expr.beqList]
  | a :: as => by simp [Expr.beqList, Expr.beq_refl a, Expr.beqList_refl as]
end

namespace Ty

/-- [algorithm.syn]: an unqualified name without template arguments, e.g. a
template parameter `I`. -/
abbrev n (id : String) : Ty := .named [] id []

/-- [algorithm.syn]: an unqualified *simple-template-id* `id<args...>`. -/
abbrev a (id : String) (args : List Ty) : Ty := .named [] id args

/-- [algorithm.syn]: `bool`, the return type of the predicates of the
synopsis. -/
abbrev bool : Ty := .fundamental .bool

/-- [algorithm.syn]: `void`. -/
abbrev void : Ty := .fundamental .void

mutual
/-- [algorithm.syn]: the unqualified names a type mentions, with the number
of template arguments each is used with, in order of appearance. Names
behind a *nested-name-specifier* and member names are not reported: they are
looked up in the scope named, not in the synopsis ([basic.lookup.qual]). -/
def names : Ty → List (String × Nat)
  | .named [] id args => (id, args.length) :: namesList args
  | .named (_ :: _) _ args => namesList args
  | .member t _ => names t
  | .const t | .lref t | .rref t | .ptr t => names t
  | .fundamental _ | .auto | .decltype _ | .seeBelow => []
/-- [algorithm.syn]: `names` over a template argument list. -/
def namesList : List Ty → List (String × Nat)
  | [] => []
  | t :: ts => names t ++ namesList ts
end

mutual
/-- [algorithm.syn]: the qualified names a type mentions (scope, name), e.g.
`ranges::less`. -/
def qualifiedNames : Ty → List (List String × String)
  | .named [] _ args => qualifiedNamesList args
  | .named (s :: ss) id args => (s :: ss, id) :: qualifiedNamesList args
  | .member t _ => qualifiedNames t
  | .const t | .lref t | .rref t | .ptr t => qualifiedNames t
  | .fundamental _ | .auto | .decltype _ | .seeBelow => []
/-- [algorithm.syn]: `qualifiedNames` over a template argument list. -/
def qualifiedNamesList : List Ty → List (List String × String)
  | [] => []
  | t :: ts => qualifiedNames t ++ qualifiedNamesList ts
end

mutual
/-- [temp.subst] as used by [algorithm.syn]: replace template parameters by
template arguments. `σ` maps the name of a type template parameter to its
argument; a parameter is only ever written as an unqualified name without
template arguments. -/
def subst (σ : String → Option Ty) : Ty → Ty
  | .named [] id [] => (σ id).getD (.named [] id [])
  | .named s id args => .named s id (substList σ args)
  | .member t id => .member (subst σ t) id
  | .const t => .const (subst σ t)
  | .lref t => .lref (subst σ t)
  | .rref t => .rref (subst σ t)
  | .ptr t => .ptr (subst σ t)
  | t => t
/-- [temp.subst]: substitution in a template argument list. -/
def substList (σ : String → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => subst σ t :: substList σ ts
end

mutual
/-- [temp.subst]: substituting nothing changes nothing. -/
theorem subst_none : ∀ t : Ty, subst (fun _ => none) t = t
  | .named [] id [] => by simp [subst]
  | .named [] id (x :: xs) => by simp [subst, substList_none (x :: xs)]
  | .named (s :: ss) id args => by simp [subst, substList_none args]
  | .member t id => by simp [subst, subst_none t]
  | .const t => by simp [subst, subst_none t]
  | .lref t => by simp [subst, subst_none t]
  | .rref t => by simp [subst, subst_none t]
  | .ptr t => by simp [subst, subst_none t]
  | .fundamental _ => by simp [subst]
  | .auto => by simp [subst]
  | .decltype _ => by simp [subst]
  | .seeBelow => by simp [subst]
/-- [temp.subst]: substituting nothing changes no template argument. -/
theorem substList_none : ∀ l : List Ty, substList (fun _ => none) l = l
  | [] => by simp [substList]
  | t :: ts => by simp [substList, subst_none t, substList_none ts]
end

/-- [dcl.ref], [basic.type.qualifier]: the type with top-level references
and `const` removed (what `remove_cvref_t` yields for the forms that occur in
the synopsis). -/
def stripRefConst : Ty → Ty
  | .lref t | .rref t => stripRefConst t
  | .const t => stripRefConst t
  | t => t

/-- [algorithm.syn]: the substitution that maps the `i`-th name of `params`
to the `i`-th type of `args` ([temp.arg]). -/
def bind (params : List String) (args : List Ty) : String → Option Ty :=
  fun x => (params.zip args).lookup x

end Ty

/-! ## Constraints ([temp.constr]) -/

/-- [algorithm.syn]: a *constraint-expression* as written in the
*requires-clause*s and *concept-definition*s of the synopsis
([temp.constr.op]): concept-ids combined with `&&` and `||`. -/
inductive Constraint where
  /-- A *concept-id* `C<args...>` ([temp.names]/9). `expos` records that the
  concept is exposition-only (written in italics with hyphens,
  [expos.only.entity]). -/
  | atom (concept : String) (expos : Bool) (args : List Ty)
  /-- Conjunction ([temp.constr.op]/2). -/
  | and (a b : Constraint)
  /-- Disjunction ([temp.constr.op]/3). -/
  | or (a b : Constraint)
  deriving Repr, Inhabited

namespace Constraint

/-- [algorithm.syn]: structural equality of constraint expressions. -/
def beq : Constraint → Constraint → Bool
  | .atom c e a, .atom c' e' a' => c == c' && e == e' && Ty.beqList a a'
  | .and a b, .and a' b' => beq a a' && beq b b'
  | .or a b, .or a' b' => beq a a' && beq b b'
  | _, _ => false

instance : BEq Constraint := ⟨beq⟩

/-- [temp.constr.op]: the concept-ids of a constraint, left to right. -/
def atoms : Constraint → List (String × Bool × List Ty)
  | .atom c e a => [(c, e, a)]
  | .and a b | .or a b => atoms a ++ atoms b

/-- [temp.subst]: substitution of template arguments in a constraint. -/
def subst (σ : String → Option Ty) : Constraint → Constraint
  | .atom c e a => .atom c e (Ty.substList σ a)
  | .and a b => .and (subst σ a) (subst σ b)
  | .or a b => .or (subst σ a) (subst σ b)

/-- [temp.constr.op]/2: the conjunction of a list of constraints, `none` for
the empty list (an unconstrained declaration). -/
def conj : List Constraint → Option Constraint
  | [] => none
  | c :: cs => some (cs.foldl .and c)

end Constraint

/-! ## Template heads ([temp.param]) -/

/-- [temp.param]/4: a *type-constraint* `C<args...>` introducing a type
template parameter, as in `sentinel_for<I> S`. -/
structure TypeConstraint where
  /-- The concept named. -/
  concept : String
  /-- Whether the concept is exposition-only. -/
  expos : Bool := false
  /-- The template arguments written after the concept name. -/
  args : List Ty := []
  deriving Repr, Inhabited

/-- [temp.param]: a type template parameter of a declaration of the
synopsis: `class T`, `class T = D`, `C<args> T`, or `C<args> T = D`. The
synopsis has no constant or template template parameters and no packs. -/
structure TParam where
  /-- The parameter's name. -/
  name : String
  /-- `none` for `class T`; the *type-constraint* otherwise. -/
  constraint : Option TypeConstraint := none
  /-- The default template argument ([temp.param]/10), if any. -/
  default : Option Ty := none
  deriving Repr, Inhabited

namespace TParam

/-- [algorithm.syn]: `class name`. -/
abbrev cls (name : String) : TParam := { name }

/-- [algorithm.syn]: `class name = d`. -/
abbrev clsD (name : String) (d : Ty) : TParam := { name, default := some d }

/-- [algorithm.syn]: `C<args> name` for a library concept `C`. -/
abbrev con (c : String) (args : List Ty) (name : String) : TParam :=
  { name, constraint := some { concept := c, args } }

/-- [algorithm.syn]: `C<args> name = d` for a library concept `C`. -/
abbrev conD (c : String) (args : List Ty) (name : String) (d : Ty) : TParam :=
  { name, constraint := some { concept := c, args }, default := some d }

/-- [algorithm.syn]: `C<args> name` for an exposition-only concept `C`. -/
abbrev xcon (c : String) (args : List Ty) (name : String) : TParam :=
  { name, constraint := some { concept := c, expos := true, args } }

/-- [temp.param]/4: the constraint a constrained parameter introduces:
`C<args...> T` introduces the *immediately-declared constraint* `C<T,
args...>` ([temp.constr.decl]). -/
def introduced (p : TParam) : Option Constraint :=
  p.constraint.map fun tc => .atom tc.concept tc.expos (.n p.name :: tc.args)

/-- [algorithm.syn]: unqualified names used by a parameter's constraint and
default argument. -/
def names (p : TParam) : List (String × Nat) :=
  (match p.constraint with | some tc => Ty.namesList tc.args | none => []) ++
  (match p.default with | some d => d.names | none => [])

end TParam

/-! ## Function signatures -/

/-- [dcl.fct]: a function parameter of a declaration of the synopsis. -/
structure Param where
  /-- The parameter's type. -/
  ty : Ty
  /-- The parameter's name; `none` when the synopsis leaves it unnamed. -/
  name : Option String := none
  /-- Whether the parameter has the default argument `= {}`
  ([dcl.fct.default]); no other default argument occurs in the synopsis. -/
  defaulted : Bool := false
  deriving Repr, Inhabited

namespace Param
/-- [algorithm.syn]: `ty name`. -/
abbrev p (ty : Ty) (name : String) : Param := { ty, name := some name }
/-- [algorithm.syn]: `ty name = {}`. -/
abbrev d (ty : Ty) (name : String) : Param := { ty, name := some name, defaulted := true }
end Param

/-- [algorithm.syn]: a function template declaration of the synopsis:
*template-head* (parameters and optional *requires-clause*,
[temp.pre]), `constexpr` specifier ([dcl.constexpr]), declared return type,
name, *parameter-declaration-clause* and optional *trailing-return-type*
([dcl.fct]). -/
structure FunDecl where
  /-- Template parameters, in order. -/
  tparams : List TParam
  /-- The *requires-clause* following the template parameter list. -/
  requiresClause : Option Constraint := none
  /-- Whether the declaration has the `constexpr` specifier. -/
  constexpr : Bool := false
  /-- The return type as declared (`auto` when a trailing return type or
  return type deduction is used). -/
  ret : Ty
  /-- The *trailing-return-type*, if any. -/
  trailingReturn : Option Ty := none
  /-- The function's name. -/
  name : String
  /-- The function parameters, in order. -/
  params : List Param
  deriving Repr, Inhabited

namespace FunDecl

/-- [temp.constr.decl]/3: the associated constraints of the declaration, in
the order the standard forms their conjunction: the constraints introduced
by each constrained template parameter in order of appearance, then the
*requires-clause*. -/
def constraints (f : FunDecl) : List Constraint :=
  f.tparams.filterMap TParam.introduced ++ f.requiresClause.toList

/-- [temp.constr.decl]/3: the associated constraint as one conjunction;
`none` if the template is unconstrained. -/
def associatedConstraint (f : FunDecl) : Option Constraint :=
  Constraint.conj f.constraints

/-- [dcl.fct]/[dcl.spec.auto]: the return type the declaration states: the
trailing return type when present, the declared one otherwise. -/
def returnType (f : FunDecl) : Ty := f.trailingReturn.getD f.ret

/-- [algorithm.syn]: names of the template parameters. -/
def tparamNames (f : FunDecl) : List String := f.tparams.map (·.name)

/-- [algorithm.syn]: names of the function parameters (unnamed ones
omitted). -/
def paramNames (f : FunDecl) : List String := f.params.filterMap (·.name)

/-- [dcl.fct.default]/4 as it bears on the synopsis: once a parameter has a
default argument every later one has one too. -/
def defaultsTrail : List Param → Bool
  | [] => true
  | p :: ps => (if p.defaulted then ps.all (·.defaulted) else true) && defaultsTrail ps

end FunDecl

end CppStd.Algorithms.Part02

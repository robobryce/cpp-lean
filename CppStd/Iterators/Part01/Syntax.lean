import CppStd.Core

/-!
# [iterator.synopsis] — abstract syntax of the declarations of a header synopsis

The synopsis of `<iterator>` is a list of C++ declarations.  This module gives
the abstract syntax in which `CppStd.Iterators.Part01.synopsis` records them
(types, expressions, constraints, template parameters, declarations), together
with the pieces of language semantics that the synopsis relies on and that can
be stated on the syntax alone: substitution of template arguments, completion
of a template-argument list by default template arguments, and the associated
constraints of a declaration.
-/

namespace CppStd.Iterators.Part01

/-! ## Types and expressions as written in the synopsis -/

mutual
/-- [iterator.synopsis] A type as written in a declaration of the synopsis. -/
inductive Ty where
  /-- A name: a template parameter, a builtin type, a non-template class, or
  the placeholder `auto`. -/
  | name (n : String)
  /-- A *simple-template-id* `tmpl<args...>`. -/
  | app (tmpl : String) (args : List Ty)
  /-- `const t`. -/
  | const (t : Ty)
  /-- `t&`. -/
  | lref (t : Ty)
  /-- `t&&`. -/
  | rref (t : Ty)
  /-- `t*`. -/
  | ptr (t : Ty)
  /-- `elem (&)[bound]`: reference to array, as in `T (&array)[N]`. -/
  | arrayRef (elem : Ty) (bound : String)
  /-- `typename t::m`. -/
  | member (t : Ty) (m : String)
  /-- `decltype(e)`. -/
  | decltype (e : Expr)
  /-- A pack expansion `t...`. -/
  | pack (t : Ty)
  /-- The draft's *see below* placeholder: specified in the subclause the
  declaration refers to. -/
  | seeBelow
  /-- The draft's *unspecified* placeholder. -/
  | unspecified
  deriving Repr

/-- [iterator.synopsis] An expression as written in a declaration of the
synopsis (in `decltype`, `noexcept`, initializers, default arguments and
function bodies). -/
inductive Expr where
  /-- An *id-expression* naming a variable or parameter. -/
  | var (n : String)
  /-- An integer literal. -/
  | int (n : Int)
  /-- A boolean literal. -/
  | bool (b : Bool)
  /-- `*e`. -/
  | deref (e : Expr)
  /-- `f(args...)`, `f` a possibly qualified function name. -/
  | call (f : String) (args : List Expr)
  /-- `obj.m(args...)`. -/
  | memCall (obj : Expr) (m : String) (args : List Expr)
  /-- `declval<t>()`. -/
  | declval (t : Ty)
  /-- `a - b`. -/
  | sub (a b : Expr)
  /-- The empty *braced-init-list* `{}` used as an initializer. -/
  | emptyBraces
  /-- The draft's *unspecified* placeholder. -/
  | unspecified
  deriving Repr
end

mutual
/-- Structural equality of types as written (the synopsis data is compared
with it in the checks). -/
def Ty.beq : Ty → Ty → Bool
  | .name a, .name b => a == b
  | .app t as, .app u bs => t == u && Ty.beqList as bs
  | .const a, .const b | .lref a, .lref b | .rref a, .rref b | .ptr a, .ptr b
  | .pack a, .pack b => a.beq b
  | .arrayRef a n, .arrayRef b m => a.beq b && n == m
  | .member a n, .member b m => a.beq b && n == m
  | .decltype a, .decltype b => a.beq b
  | .seeBelow, .seeBelow => true
  | .unspecified, .unspecified => true
  | _, _ => false
/-- Structural equality of lists of types. -/
def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Ty.beqList as bs
  | _, _ => false
/-- Structural equality of expressions as written. -/
def Expr.beq : Expr → Expr → Bool
  | .var a, .var b => a == b
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .deref a, .deref b => a.beq b
  | .call f as, .call g bs => f == g && Expr.beqList as bs
  | .memCall o m as, .memCall p n bs => o.beq p && m == n && Expr.beqList as bs
  | .declval a, .declval b => a.beq b
  | .sub a b, .sub c d => a.beq c && b.beq d
  | .emptyBraces, .emptyBraces => true
  | .unspecified, .unspecified => true
  | _, _ => false
/-- Structural equality of lists of expressions. -/
def Expr.beqList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Expr.beqList as bs
  | _, _ => false
end

instance : BEq Ty := ⟨Ty.beq⟩
instance : BEq Expr := ⟨Expr.beq⟩

instance : Inhabited Ty := ⟨.seeBelow⟩
instance : Inhabited Expr := ⟨.unspecified⟩

mutual
/-- [temp.arg] / [temp.deduct.general]: substitute template arguments for
template-parameter names in a type as written in the synopsis. -/
def Ty.subst (σ : String → Option Ty) : Ty → Ty
  | .name n => (σ n).getD (.name n)
  | .app t as => .app t (Ty.substList σ as)
  | .const t => .const (t.subst σ)
  | .lref t => .lref (t.subst σ)
  | .rref t => .rref (t.subst σ)
  | .ptr t => .ptr (t.subst σ)
  | .arrayRef e b => .arrayRef (e.subst σ) b
  | .member t m => .member (t.subst σ) m
  | .decltype e => .decltype (e.subst σ)
  | .pack t => .pack (t.subst σ)
  | .seeBelow => .seeBelow
  | .unspecified => .unspecified
/-- Substitution in a list of types. -/
def Ty.substList (σ : String → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => t.subst σ :: Ty.substList σ ts
/-- [temp.arg] substitution of template arguments in an expression. -/
def Expr.subst (σ : String → Option Ty) : Expr → Expr
  | .var n => .var n
  | .int n => .int n
  | .bool b => .bool b
  | .deref e => .deref (e.subst σ)
  | .call f as => .call f (Expr.substList σ as)
  | .memCall o m as => .memCall (o.subst σ) m (Expr.substList σ as)
  | .declval t => .declval (t.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .emptyBraces => .emptyBraces
  | .unspecified => .unspecified
/-- Substitution in a list of expressions. -/
def Expr.substList (σ : String → Option Ty) : List Expr → List Expr
  | [] => []
  | e :: es => e.subst σ :: Expr.substList σ es
end

mutual
/-- [iterator.synopsis] Whether a type as written is fully given by the
synopsis, i.e. contains neither *see below* nor *unspecified*. -/
def Ty.isSpecified : Ty → Bool
  | .name _ => true
  | .app _ as => Ty.allSpecified as
  | .const t | .lref t | .rref t | .ptr t | .arrayRef t _ | .member t _ | .pack t => t.isSpecified
  | .decltype e => e.isSpecified
  | .seeBelow => false
  | .unspecified => false
/-- All types of a list are specified. -/
def Ty.allSpecified : List Ty → Bool
  | [] => true
  | t :: ts => t.isSpecified && Ty.allSpecified ts
/-- [iterator.synopsis] Whether an expression contains no *unspecified* /
*see below* placeholder. -/
def Expr.isSpecified : Expr → Bool
  | .var _ | .int _ | .bool _ | .emptyBraces => true
  | .deref e => e.isSpecified
  | .call _ as => Expr.allSpecified as
  | .memCall o _ as => o.isSpecified && Expr.allSpecified as
  | .declval t => t.isSpecified
  | .sub a b => a.isSpecified && b.isSpecified
  | .unspecified => false
/-- All expressions of a list are specified. -/
def Expr.allSpecified : List Expr → Bool
  | [] => true
  | e :: es => e.isSpecified && Expr.allSpecified es
end

/-! ## Constraints -/

/-- [iterator.synopsis] One *requirement* of a *requires-expression*
([expr.prim.req]) as used in the synopsis. -/
inductive Req where
  /-- A *type-requirement* `typename t;`. -/
  | typename (t : Ty)
  /-- A *compound-requirement* `{ e } -> C<args...>;` (or `{ e };` when no
  *return-type-requirement* is present).  `C<args...>` is the
  *type-constraint*: it is satisfied when `C<decltype((e)), args...>` is
  ([expr.prim.req.compound]/1.3). -/
  | compound (e : Expr) (returns : Option (String × List Ty))
  deriving Repr, BEq

/-- [iterator.synopsis] A *constraint-expression* as written in a
*requires-clause*, a concept definition, or arising from a *type-constraint*
([temp.constr]). -/
inductive Constraint where
  /-- A concept-id or boolean variable-template-id `name<args...>`. -/
  | atom (name : String) (args : List Ty)
  /-- `!c`. -/
  | not (c : Constraint)
  /-- `a && b`. -/
  | and (a b : Constraint)
  /-- The fold expression `(c && ...)`. -/
  | foldAnd (c : Constraint)
  /-- `requires (params) { reqs }`. -/
  | requiresExpr (params : List (Ty × String)) (reqs : List Req)
  /-- *see below*. -/
  | seeBelow
  deriving Repr, BEq

/-! ## Template parameters -/

/-- [temp.param] The kind of a template parameter of the synopsis. -/
inductive TParamKind where
  /-- `class T`, or a constrained `C<...> T`. -/
  | type
  /-- `class... Ts`. -/
  | typePack
  /-- A constant template parameter of the given type, e.g. `size_t N`. -/
  | constant (ty : Ty)
  deriving Repr, BEq

/-- [temp.param] A template parameter as declared in the synopsis. -/
structure TParam where
  /-- Its name; `""` for an unnamed parameter (`template<class>`). -/
  name : String
  kind : TParamKind := .type
  /-- A *type-constraint* `C<args...>` in place of `class`
  ([temp.param]/4): concept name and the explicitly written arguments. -/
  constraint : Option (String × List Ty) := none
  /-- The default template argument, if any. -/
  default : Option Ty := none
  deriving Repr, BEq

/-- [temp.param]/4, [temp.constr.decl]/3.1: the constraint introduced by a
constrained template parameter `C<args...> T` is `C<T, args...>`. -/
def TParam.introducedConstraint (p : TParam) : Option Constraint :=
  p.constraint.map fun (c, args) => .atom c (.name p.name :: args)

/-- [temp.param]/14: whether the parameter is a template parameter pack. -/
def TParam.isPack (p : TParam) : Bool := p.kind == .typePack

/-- Look a template parameter name up in a list of bindings. -/
def lookupArg (env : List (String × Ty)) (n : String) : Option Ty :=
  (env.find? (·.1 == n)).map (·.2)

/-- Worker of `applyDefaults`: `env` binds the parameters already processed. -/
def applyDefaultsAux : List TParam → List Ty → List (String × Ty) → Option (List Ty)
  | [], [], _ => some []
  | [], _ :: _, _ => none
  | p :: ps, a :: as, env =>
    if p.isPack then some (a :: as)
    else (applyDefaultsAux ps as ((p.name, a) :: env)).map (a :: ·)
  | p :: ps, [], env =>
    if p.isPack then some []
    else match p.default with
      | none => none
      | some d =>
        let a := d.subst (lookupArg env)
        (applyDefaultsAux ps [] ((p.name, a) :: env)).map (a :: ·)

/-- [temp.arg.general]/4 with [temp.param]/10–14: complete an explicitly
written template-argument list using the default template arguments of the
template's parameters.  A default argument may refer to earlier parameters
(`traits = char_traits<charT>`); these are replaced by the corresponding
arguments.  `none` if there are too many arguments or a parameter has neither
an argument nor a default. -/
def applyDefaults (ps : List TParam) (args : List Ty) : Option (List Ty) :=
  applyDefaultsAux ps args []

/-- [iterator.synopsis] ([temp.param]) Completing a template argument list with
default arguments keeps the explicitly given arguments as a prefix (auxiliary,
for an arbitrary accumulated substitution). -/
theorem applyDefaultsAux_prefix : ∀ (ps : List TParam) (args : List Ty) (env : List (String × Ty))
    (r : List Ty), applyDefaultsAux ps args env = some r → args <+: r
  | [], [], _, r, _ => List.nil_prefix
  | [], _ :: _, _, _, h => by simp [applyDefaultsAux] at h
  | p :: ps, a :: as, env, r, h => by
    simp only [applyDefaultsAux] at h
    split at h
    · cases h; exact List.prefix_refl _
    · cases h' : applyDefaultsAux ps as ((p.name, a) :: env) with
      | none => simp [h'] at h
      | some r' =>
        simp [h'] at h; subst h
        exact (List.cons_prefix_cons).2 ⟨rfl, applyDefaultsAux_prefix ps as _ r' h'⟩
  | _ :: _, [], _, _, _ => List.nil_prefix

/-- [temp.arg.general]/4: completing a template-argument list keeps the
explicitly written arguments and only appends defaults. -/
theorem applyDefaults_prefix {ps : List TParam} {args r : List Ty}
    (h : applyDefaults ps args = some r) : args <+: r :=
  applyDefaultsAux_prefix ps args [] r h

/-- [iterator.synopsis] ([temp.param]) A completed template argument list has
at least as many arguments as were given (auxiliary). -/
theorem applyDefaultsAux_length : ∀ (ps : List TParam) (args : List Ty) (env : List (String × Ty))
    (r : List Ty), (∀ p ∈ ps, p.isPack = false) →
    applyDefaultsAux ps args env = some r → r.length = ps.length
  | [], [], _, r, _, h => by simp [applyDefaultsAux] at h; simp [← h]
  | [], _ :: _, _, _, _, h => by simp [applyDefaultsAux] at h
  | p :: ps, a :: as, env, r, hp, h => by
    have hp0 : p.isPack = false := hp p (by simp)
    simp only [applyDefaultsAux, hp0] at h
    cases h' : applyDefaultsAux ps as ((p.name, a) :: env) with
    | none => simp [h'] at h
    | some r' =>
      simp [h'] at h; subst h
      simp [applyDefaultsAux_length ps as _ r' (fun q hq => hp q (by simp [hq])) h']
  | p :: ps, [], env, r, hp, h => by
    have hp0 : p.isPack = false := hp p (by simp)
    simp only [applyDefaultsAux, hp0] at h
    cases hd : p.default with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      cases h' : applyDefaultsAux ps [] ((p.name, d.subst (lookupArg env)) :: env) with
      | none => simp [h'] at h
      | some r' =>
        simp [h'] at h; subst h
        simp [applyDefaultsAux_length ps [] _ r' (fun q hq => hp q (by simp [hq])) h']

/-- [temp.arg.general]/4: for a template without parameter packs the completed
argument list has exactly one argument per template parameter. -/
theorem applyDefaults_length {ps : List TParam} {args r : List Ty}
    (hp : ∀ p ∈ ps, p.isPack = false) (h : applyDefaults ps args = some r) :
    r.length = ps.length :=
  applyDefaultsAux_length ps args [] r hp h

/-! ## Declarations -/

/-- [iterator.synopsis] The namespace a declaration of the synopsis is a
member of. -/
inductive Namespace where
  /-- `namespace std`. -/
  | std
  /-- `namespace std::ranges`. -/
  | ranges
  /-- The `inline namespace` with *unspecified* name inside `std::ranges`
  that holds the customization point objects. -/
  | rangesInlineUnspecified
  deriving Repr, BEq

/-- [namespace.def]/7: members of an inline namespace can be used as members
of the enclosing namespace; the namespace through which a declaration of the
synopsis is named. -/
def Namespace.visibleIn : Namespace → Namespace
  | .rangesInlineUnspecified => .ranges
  | n => n

/-- [dcl.fct] A function parameter as declared in the synopsis. -/
structure Param where
  ty : Ty
  name : String
  /-- Default argument ([dcl.fct.default]). -/
  default : Option Expr := none
  deriving Repr, BEq

/-- [except.spec] The *noexcept-specifier* of a function of the synopsis. -/
inductive Noexcept where
  /-- No *noexcept-specifier*: potentially throwing. -/
  | absent
  /-- `noexcept`. -/
  | always
  /-- `noexcept(noexcept(e))`: non-throwing exactly when `e` is. -/
  | ifNoexcept (e : Expr)
  deriving Repr, BEq

/-- [iterator.synopsis] What a declaration of the synopsis declares. -/
inductive DeclKind where
  /-- An alias template (`using name = target;`). -/
  | alias (target : Ty)
  /-- A concept definition. -/
  | concept (definition : Constraint)
  /-- A class template declared but not defined in the synopsis. -/
  | classTemplate
  /-- A partial specialization `name<args...>` of a class template; `members`
  are the member typedefs when the synopsis defines it, `none` when it is only
  declared. -/
  | classSpec (args : List Ty) (members : Option (List (String × Ty)))
  /-- A non-template class; `defined` when the synopsis gives `{ }` (an empty
  class), with its public base classes. -/
  | class_ (bases : List String) (defined : Bool)
  /-- A `constexpr` variable or variable template, possibly `inline`. -/
  | variable (inline_ : Bool) (ty : Ty) (init : Expr)
  /-- A partial specialization `name<args...>` of a variable template. -/
  | variableSpec (args : List Ty) (ty : Ty) (init : Expr)
  /-- A function or function template.  `ret` is the declared return type
  (`auto` when a *trailing-return-type* is used); `body` is the returned
  expression when the synopsis defines the function. -/
  | function (constexpr : Bool) (ret : Ty) (params : List Param) (noex : Noexcept)
      (trailing : Option Ty) (body : Option Expr)
  deriving Repr, BEq

/-- [iterator.synopsis] One declaration of the header synopsis. -/
structure Decl where
  ns : Namespace := .std
  name : String
  /-- The *template-head*'s parameters; `none` for a non-template. -/
  tparams : Option (List TParam) := none
  /-- The *requires-clause* following the *template-head*. -/
  requires_ : Option Constraint := none
  kind : DeclKind
  /-- Marked `// freestanding` ([freestanding.item]). -/
  freestanding : Bool := true
  /-- Marked `// exposition only` ([expos.only.entity]). -/
  expos : Bool := false
  /-- The subclause named by the `// [label], …` comment the declaration
  appears under; `iterator.synopsis` for the ones preceding any comment. -/
  ref : String
  deriving Repr, BEq

/-- [temp.constr.decl]/3: the associated constraints of a templated
declaration, in order: the constraints introduced by each constrained template
parameter, in order of appearance, then the *requires-clause*.  Their
conjunction is the declaration's associated constraint. -/
def Decl.associatedConstraints (d : Decl) : List Constraint :=
  (d.tparams.getD []).filterMap TParam.introducedConstraint ++ d.requires_.toList

/-- [temp.constr.decl]/2: a declaration with no associated constraints is
unconstrained. -/
def Decl.isUnconstrained (d : Decl) : Bool := d.associatedConstraints.isEmpty

/-- [iterator.synopsis] Whether the synopsis itself gives the complete
definition of the entity (as opposed to declaring it, or deferring to
*see below* / *unspecified*). -/
def Decl.definedHere (d : Decl) : Bool :=
  match d.kind with
  | .alias t => t.isSpecified
  | .concept c => c != .seeBelow
  | .classTemplate => false
  | .classSpec _ ms => ms.isSome
  | .class_ _ defined => defined
  | .variable _ ty init => ty.isSpecified && init.isSpecified
  | .variableSpec _ ty init => ty.isSpecified && init.isSpecified
  | .function _ _ _ _ _ body => body.isSome

/-- [dcl.fct]/2 with [dcl.spec.auto]: the return type of a function of the
synopsis is its *trailing-return-type* when present, else the declared one. -/
def DeclKind.returnType? : DeclKind → Option Ty
  | .function _ ret _ _ trailing _ => some (trailing.getD ret)
  | _ => none

/-! ## Expression-validity oracle and SFINAE-friendly signatures -/

/-- The facts about expressions that the signatures of the synopsis refer to
but that are owned by [expr] and [except.spec]: whether an expression is
well-formed (and of which type) when its operands are as declared, and whether
`noexcept(e)` is `true`. -/
structure ExprOracle where
  /-- `decltype(e)` if `e` is well-formed, `none` otherwise ([dcl.type.decltype]). -/
  typeOf : Expr → Option Ty
  /-- The value of `noexcept(e)` ([expr.unary.noexcept]). -/
  nothrow : Expr → Bool

/-- [except.spec]/1–5: whether a function with the given *noexcept-specifier*
has a non-throwing exception specification. -/
def Noexcept.isNonThrowing (O : ExprOracle) : Noexcept → Bool
  | .absent => false
  | .always => true
  | .ifNoexcept e => O.nothrow e

/-- [temp.deduct.general]/7–8: the return type of a function template
specialization whose return type is `decltype(e)`: substitution fails (the
specialization is not a candidate) when `e` is not well-formed.  Other return
types are returned as written. -/
def resolveReturn (O : ExprOracle) : Ty → Option Ty
  | .decltype e => O.typeOf e
  | t => some t

/-- [temp.deduct.general]/8: whether a declaration of the synopsis, after
substitution `σ` of its template arguments, remains a candidate: its return
type must not be a `decltype` of an ill-formed expression. -/
def Decl.participates (O : ExprOracle) (σ : String → Option Ty) (d : Decl) : Bool :=
  match d.kind.returnType? with
  | some t => (resolveReturn O (t.subst σ)).isSome
  | none => true

end CppStd.Iterators.Part01

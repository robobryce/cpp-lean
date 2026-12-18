import CppStd.Algorithms.Part02.Synopsis

/-!
# [algorithm.syn] — names the synopsis depends on, and well-scopedness

The synopsis uses concepts, class templates and alias templates declared in
other headers. They are listed here as explicit tables (name, admissible
number of template arguments, owning subclause); every use in the synopsis
is checked against these tables and against the synopsis' own earlier
declarations.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn]: a class or alias template declared outside the synopsis
that the synopsis names in a signature. -/
structure ExternalType where
  /-- The *nested-name-specifier* the synopsis writes before the name. -/
  scope : List String := []
  /-- The name. -/
  name : String
  /-- Fewest template arguments the template accepts. -/
  minArgs : Nat
  /-- Most template arguments it accepts; `none` when it ends in a pack. -/
  maxArgs : Option Nat
  /-- Label of the subclause that declares or defines it. -/
  owner : String
  deriving Repr, DecidableEq, Inhabited

/-- [algorithm.syn]: the type names the synopsis takes from other
subclauses. Arities are those of the owning declarations: e.g.
`subrange<I, S = I, K = see below>` ([range.subrange]),
`indirect_result_t<F, Is...>` ([iterator.synopsis]),
`invoke_result_t<Fn, ArgTypes...>` ([meta.type.synop]). -/
def externalTypes : List ExternalType := [
  { name := "iterator_traits", minArgs := 1, maxArgs := some 1, owner := "iterator.traits" },
  { name := "pair", minArgs := 2, maxArgs := some 2, owner := "pairs.pair" },
  { name := "initializer_list", minArgs := 1, maxArgs := some 1, owner := "support.initlist" },
  { name := "identity", minArgs := 0, maxArgs := some 0, owner := "func.identity" },
  { name := "projected", minArgs := 2, maxArgs := some 2, owner := "projected" },
  { name := "projected_value_t", minArgs := 2, maxArgs := some 2, owner := "iterator.synopsis" },
  { name := "iter_value_t", minArgs := 1, maxArgs := some 1, owner := "readable.traits" },
  { name := "iter_reference_t", minArgs := 1, maxArgs := some 1, owner := "iterator.synopsis" },
  { name := "iter_difference_t", minArgs := 1, maxArgs := some 1, owner := "incrementable.traits" },
  { name := "indirect_result_t", minArgs := 1, maxArgs := none, owner := "iterator.synopsis" },
  { name := "iterator_t", minArgs := 1, maxArgs := some 1, owner := "range.range" },
  { name := "range_value_t", minArgs := 1, maxArgs := some 1, owner := "ranges.syn" },
  { name := "range_reference_t", minArgs := 1, maxArgs := some 1, owner := "ranges.syn" },
  { name := "range_difference_t", minArgs := 1, maxArgs := some 1, owner := "ranges.syn" },
  { name := "borrowed_iterator_t", minArgs := 1, maxArgs := some 1, owner := "range.dangling" },
  { name := "borrowed_subrange_t", minArgs := 1, maxArgs := some 1, owner := "range.dangling" },
  { name := "subrange", minArgs := 1, maxArgs := some 3, owner := "range.subrange" },
  { name := "invoke_result_t", minArgs := 1, maxArgs := none, owner := "meta.type.synop" },
  { name := "decay_t", minArgs := 1, maxArgs := some 1, owner := "meta.type.synop" },
  { name := "remove_reference_t", minArgs := 1, maxArgs := some 1, owner := "meta.type.synop" },
  { scope := ["ranges"], name := "equal_to", minArgs := 0, maxArgs := some 0, owner := "range.cmp" },
  { scope := ["ranges"], name := "less", minArgs := 0, maxArgs := some 0, owner := "range.cmp" }]

/-- [algorithm.syn]: a concept declared outside the synopsis that the
synopsis uses in a *type-constraint* or *requires-clause*. -/
structure ExternalConcept where
  /-- The concept's name. -/
  name : String
  /-- Whether it is exposition-only. -/
  expos : Bool := false
  /-- Fewest template arguments a *concept-id* for it takes. -/
  minArity : Nat
  /-- Most template arguments; `none` when the concept ends in a pack. -/
  maxArity : Option Nat
  /-- Label of the subclause that defines it. -/
  owner : String
  deriving Repr, DecidableEq, Inhabited

/-- [algorithm.syn]: the concepts the synopsis takes from other subclauses,
with the arities of their definitions (default template arguments make the
minimum smaller than the maximum, e.g. `sortable<I, R = ranges::less, P =
identity>` in [alg.req.sortable]). -/
def externalConcepts : List ExternalConcept := [
  { name := "same_as", minArity := 2, maxArity := some 2, owner := "concept.same" },
  { name := "convertible_to", minArity := 2, maxArity := some 2, owner := "concept.convertible" },
  { name := "assignable_from", minArity := 2, maxArity := some 2, owner := "concept.assignable" },
  { name := "constructible_from", minArity := 1, maxArity := none, owner := "concept.constructible" },
  { name := "copy_constructible", minArity := 1, maxArity := some 1, owner := "concept.copyconstructible" },
  { name := "movable", minArity := 1, maxArity := some 1, owner := "concepts.object" },
  { name := "copyable", minArity := 1, maxArity := some 1, owner := "concepts.object" },
  { name := "invocable", minArity := 1, maxArity := none, owner := "concept.invocable" },
  { name := "indirectly_readable", minArity := 1, maxArity := some 1, owner := "iterator.concept.readable" },
  { name := "indirectly_writable", minArity := 2, maxArity := some 2, owner := "iterator.concept.writable" },
  { name := "weakly_incrementable", minArity := 1, maxArity := some 1, owner := "iterator.concept.winc" },
  { name := "input_or_output_iterator", minArity := 1, maxArity := some 1, owner := "iterator.concept.iterator" },
  { name := "sentinel_for", minArity := 2, maxArity := some 2, owner := "iterator.concept.sentinel" },
  { name := "sized_sentinel_for", minArity := 2, maxArity := some 2, owner := "iterator.concept.sizedsentinel" },
  { name := "input_iterator", minArity := 1, maxArity := some 1, owner := "iterator.concept.input" },
  { name := "output_iterator", minArity := 2, maxArity := some 2, owner := "iterator.concept.output" },
  { name := "forward_iterator", minArity := 1, maxArity := some 1, owner := "iterator.concept.forward" },
  { name := "bidirectional_iterator", minArity := 1, maxArity := some 1, owner := "iterator.concept.bidir" },
  { name := "random_access_iterator", minArity := 1, maxArity := some 1, owner := "iterator.concept.random.access" },
  { name := "indirectly_unary_invocable", minArity := 2, maxArity := some 2, owner := "indirectcallable.indirectinvocable" },
  { name := "indirect_unary_predicate", minArity := 2, maxArity := some 2, owner := "indirectcallable.indirectinvocable" },
  { name := "indirect_binary_predicate", minArity := 3, maxArity := some 3, owner := "indirectcallable.indirectinvocable" },
  { name := "indirect_equivalence_relation", minArity := 2, maxArity := some 3, owner := "indirectcallable.indirectinvocable" },
  { name := "indirect_strict_weak_order", minArity := 2, maxArity := some 3, owner := "indirectcallable.indirectinvocable" },
  { name := "indirectly_movable", minArity := 2, maxArity := some 2, owner := "alg.req.ind.move" },
  { name := "indirectly_copyable", minArity := 2, maxArity := some 2, owner := "alg.req.ind.copy" },
  { name := "indirectly_copyable_storable", minArity := 2, maxArity := some 2, owner := "alg.req.ind.copy" },
  { name := "indirectly_swappable", minArity := 1, maxArity := some 2, owner := "alg.req.ind.swap" },
  { name := "indirectly_comparable", minArity := 3, maxArity := some 5, owner := "alg.req.ind.cmp" },
  { name := "permutable", minArity := 1, maxArity := some 1, owner := "alg.req.permutable" },
  { name := "mergeable", minArity := 3, maxArity := some 6, owner := "alg.req.mergeable" },
  { name := "sortable", minArity := 1, maxArity := some 3, owner := "alg.req.sortable" },
  { name := "input_range", minArity := 1, maxArity := some 1, owner := "range.refinements" },
  { name := "output_range", minArity := 2, maxArity := some 2, owner := "range.refinements" },
  { name := "forward_range", minArity := 1, maxArity := some 1, owner := "range.refinements" },
  { name := "bidirectional_range", minArity := 1, maxArity := some 1, owner := "range.refinements" },
  { name := "random_access_range", minArity := 1, maxArity := some 1, owner := "range.refinements" },
  { name := "sized_range", minArity := 1, maxArity := some 1, owner := "range.sized" },
  { name := "uniform_random_bit_generator", minArity := 1, maxArity := some 1, owner := "rand.req.urng" },
  { name := "execution-policy", expos := true, minArity := 1, maxArity := some 1,
    owner := "algorithms.parallel.defns" },
  { name := "sized-random-access-range", expos := true, minArity := 1, maxArity := some 1,
    owner := "range.refinements" }]

/-- [algorithm.syn]: whether `k` template arguments are admissible for a
template accepting between `lo` and `hi` of them. -/
def arityOK (lo : Nat) (hi : Option Nat) (k : Nat) : Bool :=
  lo ≤ k && (match hi with | some h => k ≤ h | none => true)

/-- [temp.arg]/[temp.param]: the number of template arguments a template
head requires at least (its parameters without a default argument). -/
def minTemplateArgs (ps : List TParam) : Nat := (ps.filter (·.default.isNone)).length

/-- [namespace.udecl]/[basic.lookup.unqual]: a declaration in namespace
`std` is visible from both `std` and `std::ranges`; one in `std::ranges` is
visible to unqualified lookup only from `std::ranges`. -/
def Namespace.sees : Namespace → Namespace → Bool
  | _, .std => true
  | .ranges, .ranges => true
  | .std, .ranges => false

/-- [algorithm.syn]: the lookup context of a signature: the declarations
that precede it in the synopsis, the namespace it is in, and the template
parameters in scope ([basic.scope.temp]). -/
structure Scope where
  /-- Declarations of the synopsis that precede the point of use. -/
  earlier : List Decl
  /-- The namespace of the using declaration. -/
  ns : Namespace
  /-- Template parameters in scope. -/
  tparams : List String

namespace Scope

/-- [basic.lookup.unqual]: an unqualified name used with `k` template
arguments resolves to a template parameter in scope (only with `k = 0`), to
a class or alias template declared earlier in the synopsis and visible from
the namespace, or to a name of `externalTypes`. -/
def typeNameOK (s : Scope) (use : String × Nat) : Bool :=
  (use.2 == 0 && s.tparams.contains use.1) ||
  s.earlier.any (fun d => d.entity.isTypeName && d.name == use.1 && s.ns.sees d.ns &&
    arityOK (minTemplateArgs d.entity.tparams) (some d.entity.tparams.length) use.2) ||
  externalTypes.any (fun e => e.scope.isEmpty && e.name == use.1 && arityOK e.minArgs e.maxArgs use.2)

/-- [basic.lookup.qual]: a qualified name resolves to an entry of
`externalTypes` with that scope. -/
def qualifiedOK (use : List String × String) : Bool :=
  externalTypes.any (fun e => e.scope == use.1 && e.name == use.2)

/-- [algorithm.syn]: every name of a type resolves. -/
def tyOK (s : Scope) (t : Ty) : Bool :=
  t.names.all s.typeNameOK && t.qualifiedNames.all qualifiedOK

/-- [temp.names]/9: a *concept-id* names a concept of `externalConcepts` or
an exposition-only concept defined earlier in the synopsis, with an
admissible number of arguments, and all its arguments resolve. -/
def atomOK (s : Scope) (a : String × Bool × List Ty) : Bool :=
  (externalConcepts.any (fun c => c.name == a.1 && c.expos == a.2.1 &&
      arityOK c.minArity c.maxArity a.2.2.length) ||
    (a.2.1 && s.earlier.any (fun d => match d.entity with
      | .concept ps n _ => n == a.1 && s.ns.sees d.ns &&
          arityOK (minTemplateArgs ps) (some ps.length) a.2.2.length
      | _ => false))) &&
  a.2.2.all s.tyOK

/-- [algorithm.syn]: every concept-id of a constraint resolves. -/
def constraintOK (s : Scope) (c : Constraint) : Bool := c.atoms.all s.atomOK

/-- [basic.scope.temp]/[temp.param]: a template parameter list is well
scoped when the constraint and default argument of each parameter use only
parameters declared before it (a *type-constraint* may also mention the
parameter it introduces only implicitly, as first argument), and no name is
declared twice. Returns the scope extended by the parameters. -/
def tparamsOK (s : Scope) : List TParam → Bool × Scope
  | [] => (true, s)
  | p :: ps =>
      let here :=
        !s.tparams.contains p.name &&
        (match p.constraint with
          | some tc => s.atomOK (tc.concept, tc.expos, .n p.name :: tc.args) ||
              -- the introduced parameter is not yet in scope for its own arguments
              ({ s with tparams := p.name :: s.tparams }).atomOK
                (tc.concept, tc.expos, .n p.name :: tc.args) && !(Ty.namesList tc.args).any (·.1 == p.name)
          | none => true) &&
        (match p.default with | some d => s.tyOK d | none => true)
      let r := tparamsOK { s with tparams := p.name :: s.tparams } ps
      (here && r.1, r.2)

end Scope

/-- [expr.prim.id]: the variables of a signature expression. -/
def Expr.vars : Expr → List String
  | .var n => [n]
  | .deref e => vars e
  | .call f args => vars f ++ varsList args
where
  /-- [expr.prim.id]: the variables of an argument list. -/
  varsList : List Expr → List String
    | [] => []
    | e :: es => vars e ++ varsList es

/-- [basic.scope.param]: a trailing return type may name the function's
parameters; every variable of a `decltype` operand is one. -/
def FunDecl.trailingOK (f : FunDecl) : Bool :=
  match f.trailingReturn with
  | some (.decltype e) => e.vars.all f.paramNames.contains
  | _ => true

/-- [algorithm.syn]: a function template declaration is well scoped: its
template head is, its *requires-clause*, return type and parameter types
resolve with all template parameters in scope, its function parameter names
are distinct ([basic.scope.scope]), default arguments are trailing
([dcl.fct.default]/4), and its trailing return type only names its
parameters. -/
def FunDecl.wellScoped (s : Scope) (f : FunDecl) : Bool :=
  let r := s.tparamsOK f.tparams
  r.1 &&
  (match f.requiresClause with | some c => r.2.constraintOK c | none => true) &&
  r.2.tyOK f.ret &&
  (match f.trailingReturn with | some t => r.2.tyOK t | none => true) &&
  f.params.all (fun p => r.2.tyOK p.ty) &&
  f.paramNames.eraseDups.length == f.paramNames.length &&
  FunDecl.defaultsTrail f.params && f.trailingOK

/-- [temp.param]/14: in a class template or alias template, once a template
parameter has a default argument each subsequent one has one too. (The rule
does not apply to function templates, and the synopsis relies on that:
`class Proj = identity, indirect_unary_predicate<projected<I, Proj>>
Pred`.) -/
def tparamDefaultsTrail : List TParam → Bool
  | [] => true
  | p :: ps => (if p.default.isSome then ps.all (·.default.isSome) else true) && tparamDefaultsTrail ps

/-- [algorithm.syn]: a declaration is well scoped with respect to the
declarations that precede it. -/
def Decl.wellScoped (earlier : List Decl) (d : Decl) : Bool :=
  let s : Scope := { earlier, ns := d.ns, tparams := [] }
  match d.entity with
  | .include _ _ => true
  | .classTemplate ps _ => (s.tparamsOK ps).1 && tparamDefaultsTrail ps
  | .aliasTemplate ps _ t =>
      let r := s.tparamsOK ps
      r.1 && r.2.tyOK t && tparamDefaultsTrail ps
  | .concept ps _ body =>
      let r := s.tparamsOK ps
      r.1 && r.2.constraintOK body
  | .exposClass c =>
      let r := s.tparamsOK c.tparams
      -- the class's own name is in scope in its body (injected-class-name)
      r.1 && c.members.all (fun m => r.2.tyOK m.1) && c.functions.all (FunDecl.wellScoped r.2)
  | .function f => f.wellScoped s

/-- [algorithm.syn]: every declaration of a list is well scoped with respect
to the declarations before it (`seen` holds those already passed, most
recent first). -/
def allWellScoped (seen : List Decl) : List Decl → Bool
  | [] => true
  | d :: ds => d.wellScoped seen && allWellScoped (d :: seen) ds

/-- [algorithm.syn]: the declarations of a list that are not well scoped
(for diagnostics). -/
def illScoped (seen : List Decl) : List Decl → List Decl
  | [] => []
  | d :: ds => (if d.wellScoped seen then [] else [d]) ++ illScoped (d :: seen) ds

end CppStd.Algorithms.Part02

import CppStd.Algorithms.Part02.Rules

/-!
# [algorithm.syn] — Header `<algorithm>` synopsis

Draft `source/algorithms.tex`, lines 804–4199. The subclause consists of a
single code block and has no numbered paragraphs. The model is:

* `Syntax` — abstract syntax of the signatures (types, constraints,
  template heads, function declarations);
* `Decl` — declarations with namespace, owning subclause, freestanding
  annotation, and the meaning of those annotations; execution-policy
  overloads;
* `Syn.Part1 … Part14` — one `Decl` per declaration of the synopsis;
* `Synopsis` — the synopsis as an ordered list, and its section comments;
* `Rules` — names taken from other subclauses and the well-scopedness
  check;
* this file — properties of the synopsis as a whole, checked by evaluation.
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn]: the function template declarations of the synopsis,
each with the declaration carrying it. -/
def functions : List (Decl × FunDecl) :=
  synopsis.filterMap (fun d => d.function?.map (fun f => (d, f)))

/-- [algorithm.syn]: the number of declarations satisfying a predicate. -/
def count (p : Decl → Bool) : Nat := (synopsis.filter p).length

/-- [algorithm.syn]: the declarations occur in the model in source order. -/
def inSourceOrder : List Decl → Bool
  | a :: b :: rest => a.line < b.line && inSourceOrder (b :: rest)
  | _ => true

/-- [algorithm.syn]: the declaration at a given source line, if any. -/
def declAt (line : Nat) : Option Decl := synopsis.find? (·.line == line)

/-- [algorithm.syn]: whether an overload taking an execution policy is
preceded, in the same namespace, by an overload of the same name that takes
none ([algorithms.parallel.overloads]: parallel algorithms are overloads of
existing algorithms). -/
def hasSequentialCounterpart (d : Decl) : Bool :=
  synopsis.any (fun e => e.ns == d.ns && e.name == d.name && e.line < d.line &&
    (e.function?.map (fun g => !g.isParallel)).getD false)

/-- [algorithm.syn]: the concept-ids of a function template declaration:
those of its associated constraints and the *type-constraint*s of its
template head ([temp.constr.decl]). -/
def funAtoms (f : FunDecl) : List (String × Bool × List Ty) :=
  f.tparams.filterMap (fun p => p.constraint.map (fun tc => (tc.concept, tc.expos, .n p.name :: tc.args))) ++
  (f.requiresClause.map (·.atoms)).getD []

/-- [algorithm.syn]: the concept-ids a declaration uses. -/
def declAtoms (d : Decl) : List (String × Bool × List Ty) :=
  let head (ps : List TParam) :=
    ps.filterMap (fun p => p.constraint.map (fun tc => (tc.concept, tc.expos, Ty.n p.name :: tc.args)))
  match d.entity with
  | .function f => funAtoms f
  | .concept ps _ body => head ps ++ body.atoms
  | .exposClass c => head c.tparams ++ c.functions.flatMap funAtoms
  | .classTemplate ps _ => head ps
  | .aliasTemplate ps _ _ => head ps
  | .include _ _ => []

/-- [algorithm.syn]: the types written in a function template declaration,
other than as arguments of concept-ids. -/
def funTypes (f : FunDecl) : List Ty :=
  f.ret :: (f.trailingReturn.toList ++ f.params.map (·.ty) ++ f.tparams.filterMap (·.default))

/-- [algorithm.syn]: all types a declaration writes, including the
arguments of its concept-ids. -/
def declTypes (d : Decl) : List Ty :=
  (declAtoms d).flatMap (·.2.2) ++
  (match d.entity with
   | .function f => funTypes f
   | .aliasTemplate _ _ t => [t]
   | .exposClass c => c.members.map (·.1) ++ c.functions.flatMap funTypes
   | _ => [])

/-! ## Size and order -/

-- The synopsis has 644 declarations: 1 include, 9 class templates, 35 alias
-- templates, 3 exposition-only concepts, 1 exposition-only class, 595
-- function templates.
#guard synopsis.length = 644
#guard count (fun d => d.entity matches .include ..) = 1
#guard count (fun d => d.entity matches .classTemplate ..) = 9
#guard count (fun d => d.entity matches .aliasTemplate ..) = 35
#guard count (fun d => d.entity matches .concept ..) = 3
#guard count (fun d => d.entity matches .exposClass ..) = 1
#guard functions.length = 595
#guard count (·.ns == .std) = 250
#guard inSourceOrder synopsis
#guard synopsis.all (fun d => 804 ≤ d.line && d.line ≤ 4199)
#guard sectionComments.length = 48

-- First and last declarations of the range.
#guard (synopsis.head?.map (·.name)) = some "initializer_list"
#guard (synopsis.getLast?.map (fun d => (d.name, d.ns, d.sec))) =
  some ("prev_permutation", Namespace.ranges, "alg.permutation.generators")

/-! ## Execution-policy overloads ([algorithms.parallel.overloads]) -/

#guard (functions.filter (·.2.isParallel)).length = 247

-- In namespace `std`, the comment "see [algorithms.parallel.overloads]" is
-- attached to exactly the overloads whose first parameter is
-- `ExecutionPolicy&& exec`.
#guard functions.all (fun p => p.1.seeParallel == (p.2.isParallel && p.1.ns == .std))

-- No execution-policy overload is `constexpr`.
#guard functions.all (fun p => !(p.2.isParallel && p.2.constexpr))

-- Every other function template is `constexpr`, except `sample` and
-- `shuffle` ([alg.random.sample], [alg.random.shuffle]).
#guard (functions.filter (fun p => !p.2.isParallel && !p.2.constexpr)).map (fun p => (p.1.name, p.1.line)) =
  [("sample", 2693), ("sample", 2700), ("sample", 2706),
   ("shuffle", 2714), ("shuffle", 2720), ("shuffle", 2724)]

-- Every execution-policy overload overloads an earlier algorithm of the
-- same name in the same namespace that takes no policy.
#guard functions.all (fun p => !p.2.isParallel || hasSequentialCounterpart p.1)

-- Removing the policy from an execution-policy overload leaves a
-- declaration that is not one.
#guard functions.all (fun p => !p.2.isParallel || !p.2.dropPolicy.isParallel)

/-! ## Freestanding annotations ([freestanding.item]) -/

-- Every `// freestanding-deleted` declaration is an execution-policy
-- overload.
#guard functions.all (fun p => p.1.comment != .freestandingDeleted || p.2.isParallel)

-- Only function templates carry an annotation.
#guard synopsis.all (fun d => d.comment == .none || d.function?.isSome)

-- The `// hosted` declarations are exactly the overloads of `stable_sort`,
-- `stable_partition` and `inplace_merge` (22 declarations), the algorithms
-- that may allocate.
#guard count (·.comment == .hosted) = 22
#guard synopsis.all (fun d =>
  (d.comment == .hosted) == (["stable_sort", "stable_partition", "inplace_merge"].contains d.name))

-- An execution-policy overload is `// freestanding-deleted` unless it is
-- `// hosted`.
#guard functions.all (fun p =>
  !p.2.isParallel || p.1.comment == .freestandingDeleted || p.1.comment == .hosted)

-- What a freestanding implementation owes: 622 declarations are
-- freestanding items, of which 236 may be deleted; 22 need not be provided.
#guard count (·.isFreestandingItem) = 622
#guard count (·.isFreestandingDeleted) = 236
#guard count (fun d => d.obligation .freestanding == .notRequired) = 22
#guard synopsis.all (fun d => d.obligation .hosted == .provided)

/-! ## Well-formedness of the signatures -/

-- In every function template, parameters with default arguments are
-- trailing ([dcl.fct.default]/4) and parameter names are distinct.
#guard functions.all (fun p => FunDecl.defaultsTrail p.2.params)
#guard functions.all (fun p => p.2.paramNames.eraseDups.length == p.2.paramNames.length)

-- Every name used in the synopsis resolves to a template parameter in
-- scope, to an earlier declaration of the synopsis, or to an entry of
-- `externalTypes` / `externalConcepts` with an admissible number of
-- arguments — with exactly one exception: the range overload of
-- `ranges::search_n` at line 1610 writes
-- `class T = projected_value_t<I, Proj>` although no `I` is in scope (the
-- neighbouring overloads show `iterator_t<R>` is meant). The model records
-- the draft text as written.
#guard (illScoped [] synopsis).map (fun d => (d.name, d.ns, d.line)) =
  [("search_n", Namespace.ranges, 1610)]

-- Every entry of `externalTypes` is used by some declaration, so the table
-- holds nothing the synopsis does not need.
#guard externalTypes.all (fun e => synopsis.any (fun d => (declTypes d).any (fun t =>
  if e.scope.isEmpty then t.names.any (·.1 == e.name)
  else t.qualifiedNames.contains (e.scope, e.name))))

-- Likewise every entry of `externalConcepts`.
#guard externalConcepts.all (fun c => synopsis.any (fun d =>
  (declAtoms d).any (fun a => a.1 == c.name && a.2.1 == c.expos)))

/-! ## Spot checks against the draft text -/

-- Lines 814–815: `template<class I, class F> struct in_fun_result;` in
-- `std::ranges`, specified in [algorithms.results].
#guard (declAt 814).map (fun d => (d.name, d.ns, d.sec, d.entity.tparams.map (·.name))) =
  some ("in_fun_result", Namespace.ranges, "algorithms.results", ["I", "F"])

-- The first algorithm is `std::all_of`, specified in [alg.all.of].
#guard ((functions.head?).map (fun p => (p.1.name, p.1.ns, p.1.sec, p.2.paramNames))) =
  some ("all_of", Namespace.std, "alg.all.of", ["first", "last", "pred"])

end CppStd.Algorithms.Part02

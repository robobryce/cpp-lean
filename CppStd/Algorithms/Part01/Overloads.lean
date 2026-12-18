import CppStd.Algorithms.Part01.Parallel

/-!
# [algorithms.parallel.overloads]: parallel algorithm overloads

Draft source: `source/algorithms.tex`, lines 576–618.
-/

namespace CppStd.Algorithms.Part01

/-! ## /1: the shape of a parallel algorithm overload -/

/-- [algorithms.parallel.overloads]/1: `par` is a parallel algorithm overload
of the algorithm overload `base`: it has an additional function parameter *P*
of type `T&&` as the first function parameter, where `T` is the execution
policy template parameter. -/
def IsParallelOverloadOf (par base : AlgorithmDecl) : Prop :=
  par.name = base.name ∧
  ∃ T, par.policyParam = some T ∧ par.params = .forwardingRef T.name :: base.params

/-- [algorithms.parallel.overloads]/1: decidability of the overload
relation. -/
instance (par base : AlgorithmDecl) : Decidable (IsParallelOverloadOf par base) :=
  match h : par.policyParam with
  | none => isFalse (by
      intro ⟨_, T, hT, _⟩
      rw [h] at hT
      cases hT)
  | some T =>
    if h1 : par.name = base.name ∧ par.params = .forwardingRef T.name :: base.params then
      isTrue ⟨h1.1, T, h, h1.2⟩
    else isFalse (by
      intro ⟨hn, T', hT, hp⟩
      rw [h] at hT
      cases hT
      exact h1 ⟨hn, hp⟩)

/-- [algorithms.parallel.overloads]/1: the parallel algorithm overload
corresponding to an algorithm overload, as the synopses declare it: a new
first template parameter `ExecutionPolicy` and a new first function parameter
`ExecutionPolicy&&`. -/
def AlgorithmDecl.parallelOverload (base : AlgorithmDecl) : AlgorithmDecl where
  name := base.name
  tparams := ⟨"ExecutionPolicy", none⟩ :: base.tparams
  params := .forwardingRef "ExecutionPolicy" :: base.params

/-- [algorithms.parallel.overloads]/1, [algorithms.parallel.defns]/2: the
constructed overload is a parallel algorithm and a parallel overload of its
base. -/
theorem AlgorithmDecl.parallelOverload_spec (base : AlgorithmDecl) :
    base.parallelOverload.isParallelAlgorithm = true ∧
    IsParallelOverloadOf base.parallelOverload base := by
  refine ⟨by simp [parallelOverload, isParallelAlgorithm, policyParam,
    TemplateParam.isExecutionPolicyParam], rfl, ⟨"ExecutionPolicy", none⟩, ?_, rfl⟩
  simp [parallelOverload, policyParam, TemplateParam.isExecutionPolicyParam]

/-- [algorithms.parallel.overloads]/1: a parallel overload has exactly one
more function parameter than the corresponding overload. -/
theorem IsParallelOverloadOf.params_length {par base : AlgorithmDecl}
    (h : IsParallelOverloadOf par base) : par.params.length = base.params.length + 1 := by
  obtain ⟨_, T, _, hp⟩ := h
  simp [hp]

/-- [algorithms.parallel.overloads]/1: "all but the first argument": the
corresponding overload's parameters are recovered by dropping *P*. -/
theorem IsParallelOverloadOf.params_tail {par base : AlgorithmDecl}
    (h : IsParallelOverloadOf par base) : par.params.tail = base.params := by
  obtain ⟨_, T, _, hp⟩ := h
  simp [hp]

/-- [alg.sort] synopsis, used as the example of [execpol.general]/1:
`template<class RandomAccessIterator>
 void sort(RandomAccessIterator first, RandomAccessIterator last);` -/
def sortDecl : AlgorithmDecl where
  name := "sort"
  tparams := [⟨"RandomAccessIterator", none⟩]
  params := [.other "RandomAccessIterator", .other "RandomAccessIterator"]

/-- [alg.sort] synopsis:
`template<class ExecutionPolicy, class RandomAccessIterator>
 void sort(ExecutionPolicy&& exec, RandomAccessIterator first, RandomAccessIterator last);` -/
def sortParDecl : AlgorithmDecl where
  name := "sort"
  tparams := [⟨"ExecutionPolicy", none⟩, ⟨"RandomAccessIterator", none⟩]
  params := [.forwardingRef "ExecutionPolicy", .other "RandomAccessIterator",
    .other "RandomAccessIterator"]

/-- [alg.sort] synopsis: the `ranges` parallel overload, whose execution
policy template parameter is constrained rather than named:
`template<execution-policy Ep, random_access_iterator I, sized_sentinel_for<I> S, …>
 I ranges::sort(Ep&& exec, I first, S last, Comp comp = {}, Proj proj = {});` -/
def rangesSortParDecl : AlgorithmDecl where
  name := "sort"
  tparams := [⟨"Ep", some "execution-policy"⟩, ⟨"I", some "random_access_iterator"⟩,
    ⟨"S", some "sized_sentinel_for"⟩]
  params := [.forwardingRef "Ep", .other "I", .other "S", .other "Comp", .other "Proj"]

#guard !sortDecl.isParallelAlgorithm
#guard sortParDecl.isParallelAlgorithm
#guard rangesSortParDecl.isParallelAlgorithm
#guard sortDecl.parallelOverload == sortParDecl
#guard decide (IsParallelOverloadOf sortParDecl sortDecl)
-- /1 (note): not all algorithms have parallel overloads; an overload is not a
-- parallel overload of itself, nor of an algorithm with other parameters.
#guard !decide (IsParallelOverloadOf sortDecl sortDecl)
#guard !decide (IsParallelOverloadOf rangesSortParDecl sortDecl)

/-! ## /2: semantics -/

/-- [algorithms.parallel.overloads]/2: the specification of an algorithm
overload: which results are allowed for which arguments. -/
abbrev CallSemantics (Args Res : Type) := Args → Res → Prop

/-- [algorithms.parallel.overloads]/2: unless otherwise specified
(`override`), the semantics of calling a parallel algorithm overload are
identical to calling the corresponding algorithm overload without the
parameter *P*, using all but the first argument. -/
def parallelSemantics {P Args Res : Type} (base : CallSemantics Args Res)
    (override : Option (P → CallSemantics Args Res) := none) : P → CallSemantics Args Res :=
  match override with
  | none => fun _ => base
  | some s => s

/-- [algorithms.parallel.overloads]/2: the result relation of a parallel
overload does not depend on which execution policy object is passed. -/
theorem parallelSemantics_policy_irrelevant {P Args Res : Type} (base : CallSemantics Args Res)
    (p q : P) (a : Args) (r : Res) :
    parallelSemantics base none p a r ↔ parallelSemantics base none q a r := Iff.rfl

/-- [algorithms.parallel.overloads]/2: a result is allowed for the parallel
overload exactly when it is allowed for the corresponding overload called
with the remaining arguments. -/
theorem parallelSemantics_iff_base {P Args Res : Type} (base : CallSemantics Args Res)
    (p : P) (a : Args) (r : Res) : parallelSemantics base none p a r ↔ base a r := Iff.rfl

/-- [algorithms.parallel.overloads]/2: when the base specification determines
the result uniquely (a function), so does the parallel overload, whatever the
policy. -/
theorem parallelSemantics_functional {P Args Res : Type} (f : Args → Res) (p : P) (a : Args)
    (r : Res) : parallelSemantics (fun a r => r = f a) none p a r ↔ r = f a := Iff.rfl

/-! ## /3: complexity -/

/-- [algorithms.parallel.overloads]/3: the forms a complexity guarantee can
take. `expr` gives the bound as a function of the input size. -/
inductive ComplexityBound where
  /-- "At most *expr*". -/
  | atMost (expr : Nat → Nat)
  /-- "Exactly *expr*". -/
  | exactly (expr : Nat → Nat)
  /-- Already expressed with 𝒪 notation: 𝒪(*expr*). -/
  | bigO (expr : Nat → Nat)

/-- [algorithms.parallel.overloads]/3: a complexity requirement: its bound and
whether it specifies the number of assignments or swaps. -/
structure ComplexityRequirement where
  /-- The bound. -/
  bound : ComplexityBound
  /-- The guarantee specifies the number of assignments or swaps. -/
  countsAssignmentsOrSwaps : Bool

/-- [defns.order.of.complexity]-style meaning of 𝒪(*expr*): `cost` is bounded
by a constant multiple of `expr` for all sufficiently large inputs. -/
def IsBigO (cost expr : Nat → Nat) : Prop :=
  ∃ c n₀, ∀ n, n₀ ≤ n → cost n ≤ c * expr n

/-- [algorithms.parallel.overloads]/3: an operation count `cost` (as a
function of input size) meets a bound. -/
def ComplexityBound.MetBy : ComplexityBound → (Nat → Nat) → Prop
  | .atMost e, cost => ∀ n, cost n ≤ e n
  | .exactly e, cost => ∀ n, cost n = e n
  | .bigO e, cost => IsBigO cost e

/-- [algorithms.parallel.overloads]/3: unless otherwise specified, the
complexity requirements of a parallel algorithm overload are relaxed from
those of the corresponding overload without *P*: when the guarantee says "at
most *expr*" or "exactly *expr*" and does not specify the number of
assignments or swaps, and *expr* is not already expressed with 𝒪 notation, the
complexity of the algorithm shall be 𝒪(*expr*). Otherwise it is unchanged. -/
def ComplexityRequirement.relax (c : ComplexityRequirement) : ComplexityRequirement :=
  if c.countsAssignmentsOrSwaps then c
  else match c.bound with
    | .atMost e | .exactly e => { c with bound := .bigO e }
    | .bigO _ => c

/-- [algorithms.parallel.overloads]/3: "unless otherwise specified": the
requirement on the parallel overload. -/
def parallelComplexity (base : ComplexityRequirement)
    (otherwiseSpecified : Option ComplexityRequirement := none) : ComplexityRequirement :=
  otherwiseSpecified.getD base.relax

/-- [algorithms.parallel.overloads]/3: the relaxation really is one: an
implementation meeting the corresponding overload's requirement meets the
parallel overload's. -/
theorem ComplexityRequirement.relax_weaker (c : ComplexityRequirement) (cost : Nat → Nat)
    (h : c.bound.MetBy cost) : c.relax.bound.MetBy cost := by
  unfold relax
  cases hc : c.countsAssignmentsOrSwaps
  · cases hb : c.bound with
    | atMost e =>
      rw [hb] at h
      exact ⟨1, 0, fun n _ => by simpa using h n⟩
    | exactly e =>
      rw [hb] at h
      exact ⟨1, 0, fun n _ => by simp [h n]⟩
    | bigO e => simpa [hb] using h
  · simpa using h

/-- [algorithms.parallel.overloads]/3: guarantees that specify the number of
assignments or swaps are not relaxed. -/
theorem ComplexityRequirement.relax_counts (c : ComplexityRequirement)
    (h : c.countsAssignmentsOrSwaps = true) : c.relax = c := by
  simp [relax, h]

/-- [algorithms.parallel.overloads]/3: relaxing twice is relaxing once (a
relaxed guarantee is "already expressed with 𝒪 notation" or untouched). -/
theorem ComplexityRequirement.relax_idem (c : ComplexityRequirement) : c.relax.relax = c.relax := by
  rcases c with ⟨b, s⟩
  cases s <;> cases b <;> simp [relax]

/-- [algorithms.parallel.overloads]/3: an implementation of a parallel
overload of an "at most `n - 1` comparisons" algorithm (e.g. `min_element`)
that performs `2 * n` comparisons meets the relaxed requirement though not the
original one. -/
theorem relaxed_example :
    (ComplexityRequirement.relax ⟨.atMost (· - 1), false⟩).bound.MetBy (2 * ·) ∧
    ¬ (ComplexityBound.atMost (· - 1)).MetBy (2 * ·) := by
  constructor
  · refine ⟨4, 2, fun n hn => ?_⟩
    show 2 * n ≤ 4 * (n - 1)
    omega
  · intro h
    have := h 1
    simp at this

/-! ## /4: overload resolution -/

/-- [algorithms.parallel.overloads]/4: a parallel algorithm with a template
parameter named `ExecutionPolicy` shall not participate in overload resolution
unless that template parameter satisfies *execution-policy*. `deduced` gives
the template argument for each template parameter name. Declarations without
such a parameter are not affected by this paragraph (for a parameter
constrained by the concept the same effect follows from the constraint
itself). -/
def participatesInOverloadResolution (I : PolicyTypes) (d : AlgorithmDecl)
    (deduced : String → QualType) : Bool :=
  if d.tparams.any (·.name == "ExecutionPolicy") then I.executionPolicyConcept (deduced "ExecutionPolicy")
  else true

/-- [algorithms.parallel.overloads]/4: for a declaration with a template
parameter named `ExecutionPolicy`, participation is equivalent to the concept
being satisfied. -/
theorem participates_iff (I : PolicyTypes) (d : AlgorithmDecl) (deduced : String → QualType)
    (h : d.tparams.any (·.name == "ExecutionPolicy") = true) :
    participatesInOverloadResolution I d deduced = I.executionPolicyConcept (deduced "ExecutionPolicy") := by
  simp only [participatesInOverloadResolution, h, ↓reduceIte]

/-- [algorithms.parallel.overloads]/4: passing any of the global policy
objects ([execpol.objects]) as an lvalue (`ExecutionPolicy` deduced as
`const P&`) makes the parallel overload participate. -/
theorem participates_with_policy_object (I : PolicyTypes) (base : AlgorithmDecl) (o : PolicyObject)
    (deduced : String → QualType)
    (h : deduced "ExecutionPolicy" = .mk {} (.reference .lvalue (.mk CV.c (o.type I)))) :
    participatesInOverloadResolution I base.parallelOverload deduced = true := by
  simp [participatesInOverloadResolution, AlgorithmDecl.parallelOverload, h, PolicyObject.type,
    PolicyTypes.executionPolicyConcept_constRef]

-- `sort(execution::par, first, last)`: participates.
#guard participatesInOverloadResolution samplePolicyTypes sortParDecl
  (fun _ => .mk {} (.reference .lvalue (.mk CV.c (samplePolicyTypes.typeOf .par))))
-- `sort(first, last, comp)` with pointers: `ExecutionPolicy` would be deduced
-- as `int*&`, which is not an execution policy: does not participate.
#guard !participatesInOverloadResolution samplePolicyTypes sortParDecl
  (fun _ => .mk {} (.reference .lvalue (QualType.unqual (.pointer (QualType.unqual (.fundamental .int))))))
-- The non-parallel overload is unaffected.
#guard participatesInOverloadResolution samplePolicyTypes sortDecl
  (fun _ => QualType.unqual (.fundamental .int))

end CppStd.Algorithms.Part01

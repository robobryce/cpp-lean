import CppStd.Core

/-!
# [execpol]: execution policies

Draft source: `source/algorithms.tex`, lines 620–803.
-/

namespace CppStd.Algorithms.Part01

/-! ## [execpol.general], [execpol.seq], [execpol.par], [execpol.parunseq], [execpol.unseq] -/

/-- [execpol.general]/1, [execpol.seq]/1, [execpol.par]/1, [execpol.parunseq]/1,
[execpol.unseq]/1: the execution policy types this document describes:
`execution::sequenced_policy`, `execution::parallel_policy`,
`execution::parallel_unsequenced_policy`, `execution::unsequenced_policy`. -/
inductive StdPolicy where
  | seq | par | parUnseq | unseq
  deriving Repr, DecidableEq

/-- [execpol.general]/1: all standard execution policy types. -/
def StdPolicy.all : List StdPolicy := [.seq, .par, .parUnseq, .unseq]

/-- [execpol.general]/1: `StdPolicy.all` is complete. -/
theorem StdPolicy.mem_all (p : StdPolicy) : p ∈ StdPolicy.all := by
  cases p <;> simp [StdPolicy.all]

/-- [execpol.seq], [execpol.par], [execpol.parunseq], [execpol.unseq]
(itemdecls): the class name of each policy type in namespace
`std::execution`. -/
def StdPolicy.className : StdPolicy → String
  | .seq => "sequenced_policy"
  | .par => "parallel_policy"
  | .parUnseq => "parallel_unsequenced_policy"
  | .unseq => "unsequenced_policy"

/-- [execpol.seq]/1, [execpol.par]/1, [execpol.parunseq]/1, [execpol.unseq]/1:
whether the policy indicates that a parallel algorithm's execution may be
parallelized. `sequenced_policy` requires that it may not be;
`parallel_policy` and `parallel_unsequenced_policy` indicate that it may;
`unsequenced_policy` indicates vectorization only ("executed on a single
thread"). -/
def StdPolicy.mayParallelize : StdPolicy → Bool
  | .seq => false
  | .par => true
  | .parUnseq => true
  | .unseq => false

/-- [execpol.parunseq]/1, [execpol.unseq]/1: whether the policy indicates that
a parallel algorithm's execution may be vectorized (e.g. executed on a single
thread using instructions that operate on multiple data items). -/
def StdPolicy.mayVectorize : StdPolicy → Bool
  | .seq => false
  | .par => false
  | .parUnseq => true
  | .unseq => true

/-- [execpol.general]/1: "an object of an execution policy type indicates the
kinds of parallelism allowed": the four standard policies are exactly the four
combinations of the two kinds, so a policy is determined by what it allows. -/
theorem StdPolicy.ext_kinds (p q : StdPolicy)
    (h1 : p.mayParallelize = q.mayParallelize) (h2 : p.mayVectorize = q.mayVectorize) : p = q := by
  cases p <;> cases q <;> first | rfl | (exfalso; revert h1 h2; decide)

/-- [execpol.general]/1 (note), [execpol.type]/2, [algorithms.parallel.exec]/10:
an execution policy: one of the standard ones or an implementation-defined
additional one, identified by its class. -/
inductive ExecutionPolicy where
  | std (p : StdPolicy)
  | implDefined (cls : EntityId)
  deriving Repr, DecidableEq

/-- [execpol.seq]–[execpol.unseq] (`class … { unspecified };`), [execpol.type]/2:
the implementation's choices for the execution policy types. The class
definitions are unspecified; what the draft fixes is that each standard policy
is its own ("unique") class type, and that any further execution policy types
are implementation-defined. -/
structure PolicyTypes where
  /-- The class type of each standard policy. -/
  classOf : StdPolicy → EntityId
  /-- [execpol.seq]/1 etc.: each is "a unique type to disambiguate parallel
  algorithm overloading": distinct policies are distinct types. -/
  classOf_injective : ∀ p q, classOf p = classOf q → p = q
  /-- [execpol.type]/2, [algorithms.parallel.exec]/10: implementation-defined
  additional execution policy types. -/
  additional : List EntityId
  /-- The additional policy types are not the standard ones. -/
  additional_disjoint : ∀ p, classOf p ∉ additional

namespace PolicyTypes

/-- [execpol.seq]/1 etc.: distinct standard policies have distinct types. -/
theorem classOf_ne (I : PolicyTypes) {p q : StdPolicy} (h : p ≠ q) : I.classOf p ≠ I.classOf q :=
  fun e => h (I.classOf_injective p q e)

/-- [execpol.seq]–[execpol.unseq]: the type `execution::…_policy`. -/
def typeOf (I : PolicyTypes) (p : StdPolicy) : CppType := .class_ (I.classOf p)

/-- [execpol.type]/2: the standard policy, if any, whose type is the class
`id`. -/
def stdPolicyOfClass (I : PolicyTypes) (id : EntityId) : Option StdPolicy :=
  StdPolicy.all.find? fun p => I.classOf p == id

/-- [execpol.type]/2: the execution policy, standard or implementation-defined,
whose type is the class `id`. -/
def policyOfClass (I : PolicyTypes) (id : EntityId) : Option ExecutionPolicy :=
  match I.stdPolicyOfClass id with
  | some p => some (.std p)
  | none => if id ∈ I.additional then some (.implDefined id) else none

/-- [execpol.type]/2: the execution policy a (cv-unqualified) type is the type
of. Only class types can be execution policy types ([execpol.general]/1). -/
def policyOfType (I : PolicyTypes) : CppType → Option ExecutionPolicy
  | .class_ id => I.policyOfClass id
  | _ => none

/-- [execpol.seq]/1 etc.: the type of a standard policy identifies that
policy ("unique type"). -/
theorem stdPolicyOfClass_classOf (I : PolicyTypes) (p : StdPolicy) :
    I.stdPolicyOfClass (I.classOf p) = some p := by
  have h : ∀ a b : StdPolicy, a ≠ b → (I.classOf a == I.classOf b) = false :=
    fun a b hab => by simpa using I.classOf_ne hab
  cases p <;>
    simp [stdPolicyOfClass, StdPolicy.all, List.find?, h .seq .par, h .seq .parUnseq,
      h .seq .unseq, h .par .parUnseq, h .par .unseq, h .parUnseq .unseq]

/-- [execpol.type]/2: round trip: the policy of the type of a standard policy
is that policy. -/
theorem policyOfType_typeOf (I : PolicyTypes) (p : StdPolicy) :
    I.policyOfType (I.typeOf p) = some (.std p) := by
  simp [policyOfType, typeOf, policyOfClass, stdPolicyOfClass_classOf]

/-- [execpol.type]/2: an implementation-defined additional policy type is
recognized as such. -/
theorem policyOfClass_additional (I : PolicyTypes) (id : EntityId) (h : id ∈ I.additional) :
    I.policyOfClass id = some (.implDefined id) := by
  have hn : I.stdPolicyOfClass id = none := by
    cases hs : I.stdPolicyOfClass id with
    | none => rfl
    | some p =>
      have := List.find?_some hs
      have hp : I.classOf p = id := by simpa using this
      exact absurd (hp ▸ h) (I.additional_disjoint p)
  simp [policyOfClass, hn, h]

/-! ## [execpol.type] -/

/-- [meta.trans.other]: `remove_cvref_t<T>`: remove a reference, then
top-level cv-qualifiers. -/
def removeCvref : QualType → CppType
  | .mk _ (.reference _ r) => r.ty
  | .mk _ t => t

/-- [execpol.type]/2: the base characteristic of `is_execution_policy<T>`:
`true_type` if `T` is the type of a standard or implementation-defined
execution policy, otherwise `false_type`. A cv-qualified or reference type is
not the type of an execution policy. -/
def isExecutionPolicy (I : PolicyTypes) (T : QualType) : Bool :=
  T.cv == CV.none && (I.policyOfType T.ty).isSome

/-- [execpol.type] (itemdecl), [meta.rqmts]: `is_execution_policy<T>` as a
*Cpp17UnaryTypeTrait*: a class template with one type parameter whose base
characteristic is `true_type` or `false_type`; `value` is the member
`value`. -/
structure UnaryTypeTrait where
  /-- Name of the trait template. -/
  name : String
  /-- `true_type` (`true`) or `false_type` (`false`) for each type argument. -/
  value : QualType → Bool

/-- [execpol.type]/2: the trait `is_execution_policy`. -/
def isExecutionPolicyTrait (I : PolicyTypes) : UnaryTypeTrait :=
  ⟨"is_execution_policy", I.isExecutionPolicy⟩

/-- [algorithms.parallel.defns]/2: the exposition-only concept
```
template<class Ep>
  concept execution-policy = is_execution_policy_v<remove_cvref_t<Ep>>;
```
-/
def executionPolicyConcept (I : PolicyTypes) (Ep : QualType) : Bool :=
  I.isExecutionPolicy (QualType.unqual (removeCvref Ep))

/-- [execpol.type]/2: every standard policy type has base characteristic
`true_type`. -/
theorem isExecutionPolicy_typeOf (I : PolicyTypes) (p : StdPolicy) :
    I.isExecutionPolicy (QualType.unqual (I.typeOf p)) = true := by
  simp [isExecutionPolicy, QualType.unqual, QualType.cv, QualType.ty, policyOfType_typeOf, CV.none]

/-- [execpol.type]/2: types that are not class types (in particular all
fundamental types) have base characteristic `false_type`. -/
theorem isExecutionPolicy_fundamental (I : PolicyTypes) (cv : CV) (f : Fundamental) :
    I.isExecutionPolicy (.mk cv (.fundamental f)) = false := by
  simp [isExecutionPolicy, QualType.ty, policyOfType]

/-- [algorithms.parallel.defns]/2: the concept ignores cv-qualifiers and
references: `const sequenced_policy&` (what `ExecutionPolicy&&` deduces to for
`execution::seq`) satisfies it. -/
theorem executionPolicyConcept_constRef (I : PolicyTypes) (p : StdPolicy) (cv : CV) (k : RefKind) :
    I.executionPolicyConcept (.mk {} (.reference k (.mk cv (I.typeOf p)))) = true := by
  simp [executionPolicyConcept, removeCvref, QualType.ty, isExecutionPolicy_typeOf]

/-- [execpol.type]/1: `is_execution_policy` can be used to detect execution
policies for the purpose of excluding function signatures from otherwise
ambiguous overload resolution participation: among the candidate signatures
of an overload set, each marked with whether it is the one whose first
parameter is the execution policy, keep the policy-taking ones exactly when
the first argument's type is an execution policy. -/
def viableByPolicy {Sig : Type} (I : PolicyTypes) (firstArg : QualType)
    (candidates : List (Sig × Bool)) : List Sig :=
  (candidates.filter fun c => c.2 == I.executionPolicyConcept firstArg).map (·.1)

/-- [execpol.type]/3: the behavior of a program that adds specializations for
`is_execution_policy` is undefined. -/
def specializationBehavior (programSpecializesIsExecutionPolicy : Bool) : BehaviorClass :=
  if programSpecializesIsExecutionPolicy then .undefined else .defined

/-- [execpol.type]/2 (note), /3: because a program cannot add specializations
with defined behavior, in a program with defined behavior the set of execution
policy types is exactly the implementation's: the standard four and
`I.additional`. -/
theorem policyOfClass_isSome_iff (I : PolicyTypes) (id : EntityId) :
    (I.policyOfClass id).isSome = true ↔ (∃ p, I.classOf p = id) ∨ id ∈ I.additional := by
  constructor
  · intro h
    cases hs : I.stdPolicyOfClass id with
    | some p =>
      have := List.find?_some hs
      exact Or.inl ⟨p, by simpa using this⟩
    | none =>
      by_cases hm : id ∈ I.additional
      · exact Or.inr hm
      · simp [policyOfClass, hs, hm] at h
  · rintro (⟨p, rfl⟩ | h)
    · simp [policyOfClass, stdPolicyOfClass_classOf]
    · simp [I.policyOfClass_additional id h]

end PolicyTypes

/-! ## Exceptions: [execpol.seq]/2, [execpol.par]/2, [execpol.parunseq]/2, [execpol.unseq]/2 -/

/-- [algorithms.parallel.exceptions]/2: what happens when, during the
execution of a parallel algorithm, the invocation of an element access
function exits via an uncaught exception. -/
inductive ExceptionDisposition where
  /-- `std::terminate` is invoked ([except.terminate]). -/
  | terminate
  /-- Implementation-defined, for an implementation-defined policy `cls`. -/
  | implDefined (cls : EntityId)
  deriving Repr, DecidableEq

/-- [execpol.seq]/2, [execpol.par]/2, [execpol.parunseq]/2, [execpol.unseq]/2:
during the execution of a parallel algorithm with the given policy, if the
invocation of an element access function exits via an exception, `terminate`
is invoked. One row per subclause. -/
def StdPolicy.onElementAccessException : StdPolicy → ExceptionDisposition
  | .seq => .terminate
  | .par => .terminate
  | .parUnseq => .terminate
  | .unseq => .terminate

/-- [algorithms.parallel.exceptions]/2: the behavior is determined by the
execution policy. -/
def ExecutionPolicy.onElementAccessException : ExecutionPolicy → ExceptionDisposition
  | .std p => p.onElementAccessException
  | .implDefined cls => .implDefined cls

/-- [execpol.seq]/2–[execpol.unseq]/2: with every policy described in this
document, an escaping exception leads to `terminate`; in particular it is
never propagated to the caller. -/
theorem std_exception_terminates (p : StdPolicy) :
    (ExecutionPolicy.std p).onElementAccessException = .terminate := by
  cases p <;> rfl

/-! ## [execpol.objects] -/

/-- [execpol.objects]/1 (itemdecl): a global execution policy object declared
in `<execution>`:
`inline constexpr execution::T execution::name{ unspecified };`. -/
structure PolicyObject where
  /-- Name in namespace `std::execution`. -/
  name : String
  /-- The policy whose type is the object's type. -/
  policy : StdPolicy
  /-- Declared `inline`. -/
  isInline : Bool
  /-- Declared `constexpr`. -/
  isConstexpr : Bool
  deriving Repr, DecidableEq

/-- [execpol.objects]/1: the header `<execution>` declares global objects
associated with each type of execution policy: `seq`, `par`, `par_unseq`,
`unseq`. -/
def policyObjects : List PolicyObject := [
  ⟨"seq", .seq, true, true⟩,
  ⟨"par", .par, true, true⟩,
  ⟨"par_unseq", .parUnseq, true, true⟩,
  ⟨"unseq", .unseq, true, true⟩]

/-- [execpol.objects]/1: look up `execution::name`. -/
def policyObject? (name : String) : Option PolicyObject :=
  policyObjects.find? (·.name == name)

/-- [execpol.objects]/1: the type of the object `execution::name`. -/
def PolicyObject.type (I : PolicyTypes) (o : PolicyObject) : CppType := I.typeOf o.policy

/-- [execpol.objects]/1: there is exactly one global object for each type of
execution policy. -/
theorem policyObjects_one_per_policy (p : StdPolicy) :
    (policyObjects.filter (·.policy == p)).length = 1 := by
  cases p <;> decide

/-- [execpol.objects]/1: every object is `inline constexpr`. -/
theorem policyObjects_inline_constexpr :
    ∀ o ∈ policyObjects, o.isInline = true ∧ o.isConstexpr = true := by decide

/-- [execpol.objects]/1: the type of every global policy object satisfies
*execution-policy*, so each can be passed as the first argument of a parallel
algorithm overload. -/
theorem policyObject_type_isPolicy (I : PolicyTypes) (o : PolicyObject) :
    I.isExecutionPolicy (QualType.unqual (o.type I)) = true :=
  I.isExecutionPolicy_typeOf o.policy

#guard (policyObject? "par_unseq").map (·.policy) == some .parUnseq
#guard (policyObject? "seq").map (·.policy.className) == some "sequenced_policy"
#guard (policyObject? "unseq").map (·.policy.className) == some "unsequenced_policy"
#guard policyObject? "parallel" == none

/-! ## [execpol.general]/1: the example -/

/-- [execpol.general]/1 (example): the kinds of parallelism permitted for a
call `sort(v.begin(), v.end())` (no policy argument: `none`) or
`sort(execution::name, v.begin(), v.end())`: (may be parallelized, may be
vectorized). `none` if the name is not a policy object. -/
def sortCallKinds (policyArg : Option String) : Option (Bool × Bool) :=
  match policyArg with
  | none => some (false, false)
  | some n => (policyObject? n).map fun o => (o.policy.mayParallelize, o.policy.mayVectorize)

-- standard sequential sort
#guard sortCallKinds none == some (false, false)
-- explicitly sequential sort
#guard sortCallKinds (some "seq") == some (false, false)
-- permitting parallel execution
#guard sortCallKinds (some "par") == some (true, false)
-- permitting vectorization as well
#guard sortCallKinds (some "par_unseq") == some (true, true)

/-- [execpol.seq]–[execpol.unseq]: a sample implementation's policy types (four
distinct classes, no additional policies), used in checks. -/
def samplePolicyTypes : PolicyTypes where
  classOf := fun
    | .seq => ⟨1⟩ | .par => ⟨2⟩ | .parUnseq => ⟨3⟩ | .unseq => ⟨4⟩
  classOf_injective := by intro p q; cases p <;> cases q <;> simp
  additional := []
  additional_disjoint := by simp

-- [execpol.type]/2 on the sample implementation.
#guard samplePolicyTypes.isExecutionPolicy (QualType.unqual (samplePolicyTypes.typeOf .par))
#guard !samplePolicyTypes.isExecutionPolicy (.mk CV.c (samplePolicyTypes.typeOf .par))
#guard !samplePolicyTypes.isExecutionPolicy (QualType.unqual (.fundamental .int))
#guard !samplePolicyTypes.isExecutionPolicy (QualType.unqual (.class_ ⟨7⟩))
#guard samplePolicyTypes.executionPolicyConcept
  (.mk {} (.reference .lvalue (.mk CV.c (samplePolicyTypes.typeOf .seq))))
#guard !samplePolicyTypes.executionPolicyConcept
  (.mk {} (.reference .lvalue (.mk CV.c (.pointer (QualType.unqual (.fundamental .int))))))
-- [execpol.type]/1: `sort(execution::par, first, last)` versus the three-argument
-- `sort(first, last, comp)`: the trait keeps only the right signature.
#guard samplePolicyTypes.viableByPolicy (QualType.unqual (samplePolicyTypes.typeOf .par))
  [("sort(ExecutionPolicy&&, RandomAccessIterator, RandomAccessIterator)", true),
   ("sort(RandomAccessIterator, RandomAccessIterator, Compare)", false)]
  == ["sort(ExecutionPolicy&&, RandomAccessIterator, RandomAccessIterator)"]
#guard samplePolicyTypes.viableByPolicy (QualType.unqual (.pointer (QualType.unqual (.fundamental .int))))
  [("sort(ExecutionPolicy&&, RandomAccessIterator, RandomAccessIterator)", true),
   ("sort(RandomAccessIterator, RandomAccessIterator, Compare)", false)]
  == ["sort(RandomAccessIterator, RandomAccessIterator, Compare)"]

end CppStd.Algorithms.Part01

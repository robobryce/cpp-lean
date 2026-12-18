import CppStd.Containers.Part07.Synopsis

/-!
# [container.adaptors.general] and [queue.syn]
-/

namespace CppStd.Containers.Part07

/-- [container.adaptors.general]/1: the container adaptors. -/
inductive Adaptor where
  | queue | priorityQueue | stack | flatMap | flatMultimap | flatSet | flatMultiset
  deriving Repr, DecidableEq

/-- All container adaptors. -/
def Adaptor.all : List Adaptor :=
  [.queue, .priorityQueue, .stack, .flatMap, .flatMultimap, .flatSet, .flatMultiset]

/-- [container.adaptors.general]/1: "The headers `<queue>`, `<stack>`, `<flat_map>`,
and `<flat_set>` define the container adaptors `queue` and `priority_queue`, `stack`,
`flat_map` and `flat_multimap`, and `flat_set` and `flat_multiset`, respectively." -/
def Header.adaptors : Header → List Adaptor
  | .queue => [.queue, .priorityQueue]
  | .stack => [.stack]
  | .flatMap => [.flatMap, .flatMultimap]
  | .flatSet => [.flatSet, .flatMultiset]
  | .unorderedMap | .unorderedSet => []

/-- [container.adaptors.general]/1: the header defining an adaptor. -/
def Adaptor.header : Adaptor → Header
  | .queue | .priorityQueue => .queue
  | .stack => .stack
  | .flatMap | .flatMultimap => .flatMap
  | .flatSet | .flatMultiset => .flatSet

/-- Each adaptor is defined by exactly its header. -/
theorem Adaptor.mem_header_adaptors (a : Adaptor) (h : Header) :
    a ∈ h.adaptors ↔ a.header = h := by
  cases a <;> cases h <;> simp [Header.adaptors, Adaptor.header]

/-- [container.adaptors.general]/2: the template parameters "named `Container`,
`KeyContainer`, or `MappedContainer` that denote the types of containers that the
container adaptor adapts". -/
inductive ContainerParam where
  | container | keyContainer | mappedContainer
  deriving Repr, DecidableEq

/-- [container.adaptors.general]/2: "Each container adaptor takes one or more template
parameters named `Container`, `KeyContainer`, or `MappedContainer`". (Which ones is
stated by the synopses: [queue.syn], [stack.syn], [flat.map.syn], [flat.set.syn].) -/
def Adaptor.containerParams : Adaptor → List ContainerParam
  | .queue | .priorityQueue | .stack => [.container]
  | .flatMap | .flatMultimap => [.keyContainer, .mappedContainer]
  | .flatSet | .flatMultiset => [.keyContainer]

/-- [container.adaptors.general]/2: one or more such parameters. -/
theorem Adaptor.containerParams_ne_nil (a : Adaptor) : a.containerParams ≠ [] := by
  cases a <;> simp [Adaptor.containerParams]

/-- How a constructor's container argument is transferred into the adaptor
([container.adaptors.general]/2). -/
inductive ContainerInit where
  /-- "If `C` takes an allocator, then a compatible allocator may be passed in to the
  adaptor's constructor." -/
  | withAllocator
  /-- "Otherwise, normal copy or move construction is used for the container argument." -/
  | copyOrMove
  deriving Repr, DecidableEq

/-- [container.adaptors.general]/2: the initialization used for a container argument,
given whether `C` takes an allocator and whether one was passed. -/
def containerInit (takesAllocator allocatorPassed : Bool) : ContainerInit :=
  if takesAllocator && allocatorPassed then .withAllocator else .copyOrMove

/-- A container-adaptor constructor: the adapted-container template parameters to which
it takes a reference argument. -/
structure AdaptorCtor where
  containerRefs : List ContainerParam
  /-- Whether it is a template with an `InputIterator` template parameter (/4). -/
  hasInputIterator : Bool := false
  deriving Repr, DecidableEq

/-- [container.adaptors.general]/2: "Each container adaptor has at least one constructor
that takes a reference argument to one or more such template parameters." -/
def AdaptorCtorsOk (a : Adaptor) (ctors : List AdaptorCtor) : Prop :=
  ∃ c ∈ ctors, c.containerRefs ≠ [] ∧ ∀ p ∈ c.containerRefs, p ∈ a.containerParams

/-- Abstract state of a container adaptor over containers of abstract value `C`: one
adapted container per container template parameter. -/
structure AdaptorState (C : Type) where
  containers : ContainerParam → Option C

/-- [container.adaptors.general]/2: "For each constructor reference argument to a
container `C`, the constructor copies the container into the container adaptor." The
postcondition of constructing from `args`: every adapted container given as an argument
holds a copy of (i.e. has the same abstract value as) the argument. -/
def AdaptorConstructsFrom {C : Type} (args : List (ContainerParam × C)) (s : AdaptorState C) : Prop :=
  ∀ p c, (p, c) ∈ args → s.containers p = some c

/-- An executable constructor satisfying [container.adaptors.general]/2. -/
def AdaptorState.ofArgs {C : Type} (args : List (ContainerParam × C)) : AdaptorState C :=
  ⟨fun p => (args.find? (fun x => x.1 == p)).map Prod.snd⟩

/-- `ofArgs` copies each argument into the adaptor, when each container parameter is
given at most once. -/
theorem AdaptorState.ofArgs_constructs {C : Type} (args : List (ContainerParam × C))
    (h : args.Pairwise (fun x y => x.1 ≠ y.1)) : AdaptorConstructsFrom args (ofArgs args) := by
  intro p c hm
  induction args with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    simp only [ofArgs, List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · have hne : x.1 ≠ p := h.1 _ hm'
      have : (x.1 == p) = false := by simpa using hne
      rw [this]
      exact ih h.2 hm'

/-- [container.adaptors.general]/2: "For the container adaptors that take a single
container template parameter `Container`, the first template parameter `T` of the
container adaptor shall denote the same type as `Container::value_type`." -/
def valueTypeRule {Ty : Type} [DecidableEq Ty] (a : Adaptor) (T containerValueType : Ty) :
    Conformance :=
  if a.containerParams = [.container] ∧ T ≠ containerValueType then .illFormed else .wellFormed

/-- The rule applies to `queue`, `priority_queue` and `stack` only. -/
theorem valueTypeRule_flat {Ty : Type} [DecidableEq Ty] (a : Adaptor) (T V : Ty)
    (h : a.containerParams ≠ [.container]) : valueTypeRule a T V = .wellFormed := by
  simp [valueTypeRule, h]

example : valueTypeRule .queue 0 1 = .illFormed := by decide
example : valueTypeRule .stack 1 1 = .wellFormed := by decide
example : valueTypeRule .flatSet 0 1 = .wellFormed := by decide

/-- [container.adaptors.general]/3: the sub-objects of an adaptor whose swap may throw:
its `Container`, `KeyContainer`, `MappedContainer`, or `Compare` object (if any). -/
inductive SwapPart where
  | adapted (p : ContainerParam)
  | compare
  deriving Repr, DecidableEq

/-- Which adaptors have a `Compare` object (per their synopses). -/
def Adaptor.hasCompare : Adaptor → Bool
  | .queue | .stack => false
  | _ => true

/-- [container.adaptors.general]/3: the parts of an adaptor that are swapped. -/
def Adaptor.swapParts (a : Adaptor) : List SwapPart :=
  a.containerParams.map .adapted ++ (if a.hasCompare then [.compare] else [])

/-- [container.adaptors.general]/3: "no `swap` function throws an exception unless that
exception is thrown by the swap of the adaptor's `Container`, `KeyContainer`,
`MappedContainer`, or `Compare` object (if any)." `partThrows p` is the exception (if
any) thrown by swapping part `p`; an outcome `thrown` of the adaptor's swap is permitted
iff it is absent or is the exception of one of the parts. -/
def SwapThrowsOk {Ex : Type} (a : Adaptor) (partThrows : SwapPart → Option Ex)
    (thrown : Option Ex) : Prop :=
  ∀ e, thrown = some e → ∃ p ∈ a.swapParts, partThrows p = some e

/-- [container.adaptors.general]/3: if no part's swap throws, the adaptor's swap does
not throw. -/
theorem swap_nothrow {Ex : Type} (a : Adaptor) (partThrows : SwapPart → Option Ex)
    (thrown : Option Ex) (ok : SwapThrowsOk a partThrows thrown)
    (h : ∀ p ∈ a.swapParts, partThrows p = none) : thrown = none := by
  cases ht : thrown with
  | none => rfl
  | some e =>
    obtain ⟨p, hp, he⟩ := ok e ht
    rw [h p hp] at he
    cases he

/-- A model swap: swaps the parts in order and propagates the first exception. -/
def swapThrown {Ex : Type} (a : Adaptor) (partThrows : SwapPart → Option Ex) : Option Ex :=
  a.swapParts.findSome? partThrows

/-- The model swap satisfies [container.adaptors.general]/3. -/
theorem swapThrown_ok {Ex : Type} (a : Adaptor) (partThrows : SwapPart → Option Ex) :
    SwapThrowsOk a partThrows (swapThrown a partThrows) := by
  intro e he
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some he
  exact ⟨p, hp, h⟩

/-- [container.adaptors.general]/4: "A constructor template of a container adaptor shall
not participate in overload resolution if it has an `InputIterator` template parameter
and a type that does not qualify as an input iterator is deduced for that parameter."
`deducedIsInputIterator` is the implementation's determination for the deduced type
([container.reqmts]: the extent is unspecified, subject to the constraints there). -/
def AdaptorCtor.participates (c : AdaptorCtor) (deducedIsInputIterator : Bool) : Bool :=
  !(c.hasInputIterator && !deducedIsInputIterator)

example : (AdaptorCtor.mk [] true).participates false = false := by decide
example : (AdaptorCtor.mk [] true).participates true = true := by decide
example : (AdaptorCtor.mk [.container] false).participates false = true := by decide

/-- [container.adaptors.general]/5: the members that affect validity. -/
inductive InvalidatingMember where
  | insert | emplace | erase
  deriving Repr, DecidableEq

/-- What an operation invalidates in a container: a predicate on positions for each of
iterators, references and pointers. -/
structure Invalidation (Pos : Type) where
  iterators : Pos → Bool
  references : Pos → Bool
  pointers : Pos → Bool

/-- [container.adaptors.general]/5: "For container adaptors that have them, the
`insert`, `emplace`, and `erase` members affect the validity of iterators, references,
and pointers to the adaptor's container(s) in the same way that the containers'
respective `insert`, `emplace`, and `erase` members do." Given the underlying
containers' invalidation behaviour, the adaptor's behaviour on each adapted container
is the same. -/
def adaptorInvalidation {Pos : Type} (a : Adaptor)
    (underlying : ContainerParam → InvalidatingMember → Invalidation Pos)
    (p : ContainerParam) (m : InvalidatingMember) : Option (Invalidation Pos) :=
  if p ∈ a.containerParams then some (underlying p m) else none

/-- [container.adaptors.general]/5, Example: "A call to `flat_map<Key, T>::insert` can
invalidate all iterators to the `flat_map`" — when the key container's `insert`
invalidates all iterators (as `vector`'s can), so does the adaptor's. -/
example : ((adaptorInvalidation (Pos := Nat) .flatMap
    (fun _ _ => ⟨fun _ => true, fun _ => true, fun _ => true⟩) .keyContainer .insert).map
      (fun i => (List.range 5).all i.iterators)) = some true := by decide

/-- [container.adaptors.general]/6: what is deduced for the template parameters of a
deduction guide for a container adaptor. `none` means the guide has no such template
parameter. -/
structure GuideDeduction where
  /-- `some b`: has `InputIterator`; `b` = the deduced type qualifies as an input iterator. -/
  inputIterator : Option Bool := none
  /-- `some b`: has `Compare`; `b` = the deduced type qualifies as an allocator. -/
  compareIsAllocator : Option Bool := none
  /-- `some b`: has `Container`; `b` = the deduced type qualifies as an allocator. -/
  containerIsAllocator : Option Bool := none
  /-- As `containerIsAllocator`, for `KeyContainer`. -/
  keyContainerIsAllocator : Option Bool := none
  /-- As `containerIsAllocator`, for `MappedContainer`. -/
  mappedContainerIsAllocator : Option Bool := none
  /-- `some b`: has `Allocator`; `b` = the deduced type qualifies as an allocator. -/
  allocatorIsAllocator : Option Bool := none
  /-- `uses_allocator_v<Container, Allocator>` (meaningful when both are present). -/
  usesAllocContainer : Bool := true
  /-- `uses_allocator_v<KeyContainer, Allocator>`. -/
  usesAllocKeyContainer : Bool := true
  /-- `uses_allocator_v<MappedContainer, Allocator>`. -/
  usesAllocMappedContainer : Bool := true
  /-- `is_invocable_v<const Compare&, const KeyContainer::value_type&,
  const KeyContainer::value_type&>`: `none` if not a valid expression. -/
  compareInvocable : Option Bool := some true
  deriving Repr, DecidableEq

/-- [container.adaptors.general]/6: the eight conditions, in the order of the bullets,
any of which removes the guide from overload resolution. -/
def GuideDeduction.excluded (d : GuideDeduction) : List Bool :=
  let hasAnyContainer := d.containerIsAllocator.isSome || d.keyContainerIsAllocator.isSome ||
    d.mappedContainerIsAllocator.isSome
  [ d.inputIterator == some false,
    d.compareIsAllocator == some true,
    d.containerIsAllocator == some true || d.keyContainerIsAllocator == some true ||
      d.mappedContainerIsAllocator == some true,
    !hasAnyContainer && d.allocatorIsAllocator == some false,
    d.containerIsAllocator.isSome && d.allocatorIsAllocator.isSome && !d.usesAllocContainer,
    d.keyContainerIsAllocator.isSome && d.allocatorIsAllocator.isSome &&
      !d.usesAllocKeyContainer,
    d.keyContainerIsAllocator.isSome && d.compareIsAllocator.isSome &&
      d.compareInvocable != some true,
    d.mappedContainerIsAllocator.isSome && d.allocatorIsAllocator.isSome &&
      !d.usesAllocMappedContainer ]

/-- [container.adaptors.general]/6: "A deduction guide for a container adaptor shall not
participate in overload resolution if any of the following are true". -/
def GuideDeduction.participates (d : GuideDeduction) : Bool := !d.excluded.any id

/-- `queue(Container)` with a container deduced. -/
example : GuideDeduction.participates { containerIsAllocator := some false } = true := by decide
/-- `queue(InputIterator, InputIterator)` with `int` deduced. -/
example : GuideDeduction.participates { inputIterator := some false } = false := by decide
/-- `priority_queue(Compare, Container)` with an allocator deduced for `Compare`. -/
example : GuideDeduction.participates
    { compareIsAllocator := some true, containerIsAllocator := some false } = false := by decide
/-- `queue(Container, Allocator)` where `uses_allocator_v<Container, Allocator>` is false. -/
example : GuideDeduction.participates
    { containerIsAllocator := some false, allocatorIsAllocator := some true,
      usesAllocContainer := false } = false := by decide
/-- `queue(InputIterator, InputIterator, Allocator)` with a non-allocator deduced. -/
example : GuideDeduction.participates
    { inputIterator := some true, allocatorIsAllocator := some false } = false := by decide
/-- `flat_set(KeyContainer, Compare)` where the comparison is not a valid expression. -/
example : GuideDeduction.participates
    { keyContainerIsAllocator := some false, compareIsAllocator := some false,
      compareInvocable := none } = false := by decide

/-- A guide with none of the named template parameters always participates. -/
example : GuideDeduction.participates {} = true := by decide

/-- [container.adaptors.general]/7: the exposition-only alias templates
*iter-value-type* ([sequences.general]) and *iter-key-type*, *iter-mapped-type*,
*range-key-type*, *range-mapped-type* ([associative.general]) "may appear in deduction
guides for container adaptors". -/
def adaptorGuideAliases : List ExpoAlias :=
  [.iterValueType, .iterKeyType, .iterMappedType, .rangeKeyType, .rangeMappedType]

/-- [container.adaptors.general]/7 vs [unord.general]/2: the adaptor list is a sublist
of the unordered-container list (it lacks the two *-to-alloc-type* aliases). -/
example : ∀ a ∈ adaptorGuideAliases, a ∈ unorderedGuideAliases := by decide

/-- [container.adaptors.general]/8: the exposition-only alias template
`alloc-rebind<Allocator, T> = allocator_traits<Allocator>::template rebind_alloc<T>`.
`rebindAlloc` is `allocator_traits<Allocator>::rebind_alloc` ([allocator.traits.types]). -/
def allocRebind {Ty : Type} (rebindAlloc : Ty → Ty → Ty) (allocator t : Ty) : Ty :=
  rebindAlloc allocator t

/-! ## [queue.syn] -/

/-- Type expressions of the `<queue>` synopsis. -/
inductive QTy where
  /-- A template parameter (`T`, `Container`, `Compare`, `Alloc`, `charT`). -/
  | param (n : String)
  | deque (t : QTy) | vector (t : QTy) | less (t : QTy)
  /-- `typename C::value_type` -/
  | valueTypeOf (c : QTy)
  | queue (t c : QTy)
  | priorityQueue (t c cmp : QTy)
  | bool | void
  /-- `compare_three_way_result_t<C>` -/
  | compareThreeWayResult (c : QTy)
  | constRef (t : QTy) | ref (t : QTy)
  deriving Repr, DecidableEq

/-- For allocators of the form `SomeAllocator<U>` (here the `deque` constructor stands in for the allocator template) whose `rebind_alloc<T>` is
`SomeAllocator<T>`, *alloc-rebind* replaces the value type. -/
example : allocRebind (fun (a t : QTy) => match a with | .deque _ => .deque t | x => x)
    (.deque (.param "int")) (.param "char") = .deque (.param "char") := by decide

/-- Concepts constraining template parameters in [queue.syn]. -/
inductive QConstraint where
  /-- `three_way_comparable` ([cmp.concept]) -/
  | threeWayComparable
  /-- `formattable<charT>` ([format.formattable]) -/
  | formattable (charT : String)
  deriving Repr, DecidableEq

/-- A template parameter: name, constraining concept, default argument. -/
structure QTParam where
  name : String
  constraint : Option QConstraint := none
  default : Option QTy := none
  deriving Repr, DecidableEq

/-- `queue<T, Container>` -/
def qQueue : QTy := .queue (.param "T") (.param "Container")
/-- `priority_queue<T, Container, Compare>` -/
def qPQ : QTy := .priorityQueue (.param "T") (.param "Container") (.param "Compare")

/-- The declarations of the `<queue>` synopsis. -/
inductive QDecl where
  /-- A class template declaration. -/
  | classTemplate (name : String) (tparams : List QTParam)
  /-- A `constexpr` function template; `noexceptAsMemberSwap` is
  `noexcept(noexcept(x.swap(y)))`. -/
  | function (name : String) (tparams : List QTParam) (params : List QTy) (ret : QTy)
      (noexceptAsMemberSwap : Bool)
  /-- A partial specialization `struct name<args...>`. -/
  | partialSpec (name : String) (tparams : List QTParam) (args : List QTy)
  /-- A `constexpr bool` variable template partial specialization with its value. -/
  | boolVarSpec (name : String) (tparams : List QTParam) (arg : QTy) (value : Bool)
  deriving Repr, DecidableEq

private def tpTC : List QTParam := [{ name := "T" }, { name := "Container" }]
private def tpTCC : List QTParam := tpTC ++ [{ name := "Compare" }]

/-- The six two-way comparison operators declared for `queue`. -/
def queueRelOps : List String := ["==", "!=", "<", ">", "<=", ">="]

/-- [queue.syn]: header `<queue>` synopsis, declarations in order. -/
def queueSynopsisDecls : List QDecl :=
  [ .classTemplate "queue"
      [{ name := "T" }, { name := "Container", default := some (.deque (.param "T")) }] ] ++
  queueRelOps.map (fun op =>
    .function ("operator" ++ op) tpTC [.constRef qQueue, .constRef qQueue] .bool false) ++
  [ .function "operator<=>"
      [{ name := "T" }, { name := "Container", constraint := some .threeWayComparable }]
      [.constRef qQueue, .constRef qQueue] (.compareThreeWayResult (.param "Container")) false,
    .function "swap" tpTC [.ref qQueue, .ref qQueue] .void true,
    .partialSpec "uses_allocator" (tpTC ++ [{ name := "Alloc" }]) [qQueue, .param "Alloc"],
    .partialSpec "formatter"
      [{ name := "charT" }, { name := "T" },
       { name := "Container", constraint := some (.formattable "charT") }]
      [qQueue, .param "charT"],
    .boolVarSpec "enable_nonlocking_formatter_optimization" tpTC qQueue false,
    .classTemplate "priority_queue"
      [{ name := "T" }, { name := "Container", default := some (.vector (.param "T")) },
       { name := "Compare", default := some (.less (.valueTypeOf (.param "Container"))) }],
    .function "swap" tpTCC [.ref qPQ, .ref qPQ] .void true,
    .partialSpec "uses_allocator" (tpTCC ++ [{ name := "Alloc" }]) [qPQ, .param "Alloc"],
    .partialSpec "formatter"
      [{ name := "charT" }, { name := "T" },
       { name := "Container", constraint := some (.formattable "charT") }, { name := "Compare" }]
      [qPQ, .param "charT"],
    .boolVarSpec "enable_nonlocking_formatter_optimization" tpTCC qPQ false ]

/-- [queue.syn]: the headers `<queue>` includes: `<compare>`, `<initializer_list>`. -/
def queueSynopsisIncludes : List String := ["compare", "initializer_list"]

example : queueSynopsisDecls.length = 17 := by decide

/-- The adaptor a class template declaration of the synopsis declares. -/
def QDecl.adaptor? : QDecl → Option Adaptor
  | .classTemplate "queue" _ => some .queue
  | .classTemplate "priority_queue" _ => some .priorityQueue
  | _ => none

/-- [queue.syn] declares exactly the adaptors [container.adaptors.general]/1 assigns to
`<queue>`. -/
example : queueSynopsisDecls.filterMap QDecl.adaptor? = Header.queue.adaptors := by decide

/-- [queue.syn]: `enable_nonlocking_formatter_optimization` is `false` for both
adaptors. -/
example : (queueSynopsisDecls.filterMap fun d =>
    match d with | .boolVarSpec _ _ a v => some (a, v) | _ => none)
    = [(qQueue, false), (qPQ, false)] := by decide

/-- [queue.syn]: the non-member `swap`s are `noexcept(noexcept(x.swap(y)))`: given
whether the member `swap` is non-throwing, whether the non-member one is. -/
def QDecl.noexceptHolds (memberSwapNoexcept : Bool) : QDecl → Bool
  | .function _ _ _ _ true => memberSwapNoexcept
  | _ => false

example (b : Bool) : (queueSynopsisDecls.filter (fun d =>
    match d with | .function "swap" .. => true | _ => false)).map (QDecl.noexceptHolds b)
    = [b, b] := by
  cases b <;> decide

/-- Default template arguments of [queue.syn], instantiated: `queue<T>` is
`queue<T, deque<T>>`; `priority_queue<T>` is
`priority_queue<T, vector<T>, less<vector<T>::value_type>>`. -/
def defaultedAdaptor (a : Adaptor) (t : QTy) : Option QTy :=
  match a with
  | .queue => some (.queue t (.deque t))
  | .priorityQueue => some (.priorityQueue t (.vector t) (.less (.valueTypeOf (.vector t))))
  | _ => none

example : defaultedAdaptor .queue (.param "int")
    = some (.queue (.param "int") (.deque (.param "int"))) := by decide

end CppStd.Containers.Part07

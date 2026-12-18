import CppStd.Diagnostics.Part01.Stacktrace

/-!
# [stacktrace.basic] Class template `basic_stacktrace`, formatting, hash
-/

namespace CppStd.Diagnostics.Part01

/-! ## [stacktrace.basic.overview] -/

/-- [stacktrace.basic.overview]: the abstract state of a
`basic_stacktrace<Allocator>`: the exposition-only member
`vector<value_type, allocator_type> frames_`, i.e. its elements and its
allocator (`A` is the type of allocator values). -/
structure BasicStacktrace (A : Type) where
  /-- the elements of `frames_` -/
  frames : List StacktraceEntry
  /-- `frames_.get_allocator()` -/
  alloc : A

/-- [stacktrace.basic.overview]: `allocator_traits<Allocator>` constants
and type properties used in the exception specifications of the
synopsis. -/
structure AllocTraits where
  /-- `is_nothrow_default_constructible_v<allocator_type>` -/
  nothrowDefaultConstructible : Bool
  /-- `propagate_on_container_move_assignment::value` -/
  pocma : Bool
  /-- `propagate_on_container_swap::value` -/
  pocs : Bool
  /-- `is_always_equal::value` -/
  isAlwaysEqual : Bool

/-- [stacktrace.basic.overview]: `basic_stacktrace()
noexcept(is_nothrow_default_constructible_v<allocator_type>)`. -/
def AllocTraits.defaultCtorNoexcept (T : AllocTraits) : Bool := T.nothrowDefaultConstructible

/-- [stacktrace.basic.overview]: move assignment is
`noexcept(propagate_on_container_move_assignment::value ||
is_always_equal::value)`. -/
def AllocTraits.moveAssignNoexcept (T : AllocTraits) : Bool := T.pocma || T.isAlwaysEqual

/-- [stacktrace.basic.overview], [stacktrace.basic.mod]: `swap` is
`noexcept(propagate_on_container_swap::value || is_always_equal::value)`;
by [stacktrace.syn] the non-member `swap` is `noexcept(noexcept(a.swap(b)))`,
the same value. -/
def AllocTraits.swapNoexcept (T : AllocTraits) : Bool := T.pocs || T.isAlwaysEqual

/-! ## [stacktrace.basic.cons] Creation and assignment -/

/-- [stacktrace.basic.cons]: the circumstances of a call to `current`. -/
structure CaptureContext where
  /-- The stacktrace of the current evaluation in the current thread of
  execution ([stacktrace.general]/3), as the implementation obtains it. By
  the note in [stacktrace.basic.cons]/1 its first entry represents
  approximately the current evaluation and its last approximately the
  initial function of the current thread. -/
  stack : Stacktrace
  /-- Whether the initialization of `frames_` with the given contents
  fails (e.g. the allocator cannot provide the storage). -/
  initFails : Stacktrace → Bool
  /-- Width of `size_type` (implementation-defined type). -/
  sizeWidth : Nat
  /-- Whether the implementation is hardened ([intro.compliance]). -/
  hardened : Bool

/-- [stacktrace.basic.cons]/1: `current(alloc)`: a `basic_stacktrace` with
`frames_` storing the stacktrace of the current evaluation in the current
thread of execution, or an empty object if the initialization of `frames_`
failed; `alloc` is passed to the constructor of `frames_`. -/
def BasicStacktrace.current {A : Type} (C : CaptureContext) (alloc : A) : BasicStacktrace A :=
  ⟨if C.initFails C.stack then [] else C.stack, alloc⟩

/-- [stacktrace.basic.cons]/2-3: `current(skip, alloc)`: with `t` as if
obtained via `current(alloc)` and `n = t.size()`, `frames_` is
direct-non-list-initialized from `t.begin() + min(n, skip)`, `t.end()` and
`alloc`; or an empty object if that initialization failed. -/
def BasicStacktrace.currentSkip {A : Type} (C : CaptureContext) (skip : Nat) (alloc : A) :
    BasicStacktrace A :=
  let t := (BasicStacktrace.current C alloc).frames
  let n := t.length
  let r := t.drop (min n skip)
  ⟨if C.initFails r then [] else r, alloc⟩

/-- [stacktrace.basic.cons]/5: the hardened precondition of
`current(skip, max_depth, alloc)`: `skip <= skip + max_depth` is `true`,
the sum being computed in the unsigned type `size_type`. -/
def currentDepthPre (C : CaptureContext) (skip maxDepth : Nat) : Prop :=
  skip ≤ (skip + maxDepth) % 2 ^ C.sizeWidth

instance (C : CaptureContext) (skip maxDepth : Nat) : Decidable (currentDepthPre C skip maxDepth) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- [stacktrace.basic.cons]/5: for `size_type` values, the precondition
says that `skip + max_depth` does not wrap around. -/
theorem currentDepthPre_iff (C : CaptureContext) {skip maxDepth : Nat}
    (hs : skip < 2 ^ C.sizeWidth) (hm : maxDepth < 2 ^ C.sizeWidth) :
    currentDepthPre C skip maxDepth ↔ skip + maxDepth < 2 ^ C.sizeWidth ∨ maxDepth = 0 := by
  unfold currentDepthPre
  by_cases h : skip + maxDepth < 2 ^ C.sizeWidth
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h1 : (skip + maxDepth) % 2 ^ C.sizeWidth = skip + maxDepth - 2 ^ C.sizeWidth := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]; omega

/-- [stacktrace.basic.cons]/4-6: `current(skip, max_depth, alloc)`.
*Hardened preconditions*: `skip <= skip + max_depth`; on violation the
result is the classification of the violation. Otherwise `frames_` is
direct-non-list-initialized from `t.begin() + min(n, skip)`,
`t.begin() + min(n, skip + max_depth)` and `alloc`; or the object is empty
if that initialization failed. -/
def BasicStacktrace.currentDepth {A : Type} (C : CaptureContext) (skip maxDepth : Nat)
    (alloc : A) : Except BehaviorClass (BasicStacktrace A) :=
  match checkHardened C.hardened (currentDepthPre C skip maxDepth) with
  | some violation => .error violation
  | none =>
    let t := (BasicStacktrace.current C alloc).frames
    let n := t.length
    let r := (t.take (min n (skip + maxDepth))).drop (min n skip)
    .ok ⟨if C.initFails r then [] else r, alloc⟩

/-- [stacktrace.basic.cons]/3: `current(0, alloc)` stores the same
entries as `current(alloc)` (when the second initialization succeeds). -/
theorem BasicStacktrace.currentSkip_zero {A : Type} (C : CaptureContext) (alloc : A)
    (h : C.initFails (BasicStacktrace.current C alloc).frames = false) :
    BasicStacktrace.currentSkip C 0 alloc = BasicStacktrace.current C alloc := by
  simp only [currentSkip, Nat.min_zero, List.drop_zero, h]
  rfl

/-- [stacktrace.basic.cons]/3: `current(skip, alloc)` has
`n - min(n, skip)` entries or is empty. -/
theorem BasicStacktrace.currentSkip_length {A : Type} (C : CaptureContext) (skip : Nat)
    (alloc : A) :
    (BasicStacktrace.currentSkip C skip alloc).frames.length ≤
      (BasicStacktrace.current C alloc).frames.length - skip := by
  simp only [currentSkip]
  split <;> simp <;> omega

/-- [stacktrace.basic.cons]/6: when the precondition holds, the result
has at most `max_depth` entries. -/
theorem BasicStacktrace.currentDepth_length {A : Type} (C : CaptureContext)
    (skip maxDepth : Nat) (alloc : A) (st : BasicStacktrace A)
    (h : BasicStacktrace.currentDepth C skip maxDepth alloc = .ok st) :
    st.frames.length ≤ maxDepth := by
  simp only [currentDepth] at h
  split at h
  · cases h
  · injection h with h
    subst h
    dsimp only
    split <;> simp <;> omega

/-- [stacktrace.basic.cons]/5: a violated hardened precondition is
undefined behavior in a non-hardened implementation and a contract
violation (defined) in a hardened one. -/
theorem BasicStacktrace.currentDepth_violation {A : Type} (C : CaptureContext)
    (skip maxDepth : Nat) (alloc : A) (h : ¬ currentDepthPre C skip maxDepth) :
    (BasicStacktrace.currentDepth C skip maxDepth alloc : Except BehaviorClass (BasicStacktrace A))
      = .error (if C.hardened then .defined else .undefined) := by
  simp [currentDepth, checkHardened, h, hardenedPreconditionFailure]

/-- [stacktrace.basic.cons]/6: the entries are those of
`current(skip, alloc)` truncated to `max_depth`, when no initialization
fails and the sum does not wrap. -/
theorem BasicStacktrace.currentDepth_eq_take {A : Type} (C : CaptureContext)
    (skip maxDepth : Nat) (alloc : A) (hf : ∀ s, C.initFails s = false)
    (hp : currentDepthPre C skip maxDepth) :
    BasicStacktrace.currentDepth C skip maxDepth alloc =
      .ok ⟨(BasicStacktrace.currentSkip C skip alloc).frames.take maxDepth, alloc⟩ := by
  simp only [currentDepth, checkHardened, hp, ite_true, currentSkip, current, hf,
    Bool.false_eq_true, ite_false]
  congr 2
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_drop, List.getElem_take]

/-- [stacktrace.basic.cons]/7: `basic_stacktrace()`: *Postconditions*:
`empty()` is `true`. The allocator is value-initialized (`dflt`). -/
def BasicStacktrace.default {A : Type} (dflt : A) : BasicStacktrace A := ⟨[], dflt⟩

/-- [stacktrace.basic.cons]/8-9: `explicit basic_stacktrace(const
allocator_type& alloc)`: `alloc` is passed to the `frames_` constructor;
*Postconditions*: `empty()` is `true`. -/
def BasicStacktrace.ofAlloc {A : Type} (alloc : A) : BasicStacktrace A := ⟨[], alloc⟩

/-- [stacktrace.basic.cons]/10: outcome of the copy constructor, the
allocator-extended copy and move constructors, and copy and move
assignment, which obtain storage through an allocator. -/
inductive CopyOutcome (A : Type) where
  /-- The operation completed with this value. -/
  | done (st : BasicStacktrace A)
  /-- The allocation failed and the exception propagated. -/
  | threw
  
/-- [stacktrace.basic.cons]/10: the copying/allocator-extended operations
(resulting allocator `alloc`, chosen per [container.alloc.reqmts]).
Implementations may strengthen the exception specification of these
functions ([res.on.exception.handling]) by ensuring that `empty()` is
`true` on failed allocation: with `strengthened`, a failed allocation
yields an empty stacktrace instead of an exception. -/
def BasicStacktrace.copyWith {A : Type} (strengthened allocFails : Bool)
    (other : BasicStacktrace A) (alloc : A) : CopyOutcome A :=
  if !allocFails then .done ⟨other.frames, alloc⟩
  else if strengthened then .done ⟨[], alloc⟩
  else .threw

/-- [stacktrace.basic.cons]/10: a strengthened implementation never
throws from these functions. -/
theorem BasicStacktrace.copyWith_strengthened {A : Type} (allocFails : Bool)
    (other : BasicStacktrace A) (alloc : A) :
    BasicStacktrace.copyWith true allocFails other alloc ≠ .threw := by
  cases allocFails <;> simp [copyWith]

/-- [stacktrace.basic.overview]: `basic_stacktrace(basic_stacktrace&&
other) noexcept`: the move constructor transfers the elements and the
allocator. -/
def BasicStacktrace.move {A : Type} (other : BasicStacktrace A) : BasicStacktrace A := other

/-! ## [stacktrace.basic.obs] Observers -/

/-- [stacktrace.basic.obs]/1: `const_iterator`: an implementation-defined
type modeling `random_access_iterator`; abstractly, a position in
`frames_` (0 ≤ position ≤ size). -/
abbrev StIter := Nat

/-- [stacktrace.basic.obs]/2: `get_allocator()` returns
`frames_.get_allocator()`. -/
def BasicStacktrace.getAllocator {A : Type} (st : BasicStacktrace A) : A := st.alloc

/-- [stacktrace.basic.obs]/3: `begin()`, `cbegin()`: an iterator referring
to the first element in `frames_`. -/
def BasicStacktrace.begin {A : Type} (_st : BasicStacktrace A) : StIter := 0

/-- [stacktrace.basic.obs]/4: `end()`, `cend()`: the end iterator. -/
def BasicStacktrace.end {A : Type} (st : BasicStacktrace A) : StIter := st.frames.length

/-- [stacktrace.basic.obs]/7: `empty()` returns `frames_.empty()`. -/
def BasicStacktrace.empty {A : Type} (st : BasicStacktrace A) : Bool := st.frames.isEmpty

/-- [stacktrace.basic.obs]/8: `size()` returns `frames_.size()`. -/
def BasicStacktrace.size {A : Type} (st : BasicStacktrace A) : Nat := st.frames.length

/-- [stacktrace.basic.obs]/9: `max_size()` returns `frames_.max_size()`
(`vectorMaxSize` gives [vector.capacity] `max_size` for the allocator). -/
def BasicStacktrace.maxSize {A : Type} (vectorMaxSize : A → Nat) (st : BasicStacktrace A) : Nat :=
  vectorMaxSize st.alloc

/-- [stacktrace.basic.obs]/3: if `empty()` is `true`, `begin()` returns
the same value as `end()`. -/
theorem BasicStacktrace.begin_eq_end_of_empty {A : Type} (st : BasicStacktrace A)
    (h : st.empty = true) : st.begin = st.end := by
  cases st with | mk f a => cases f <;> simp_all [empty, BasicStacktrace.begin, BasicStacktrace.end]

/-- [stacktrace.basic.cons]/7,9: the postcondition `empty()` of the
default and allocator constructors. -/
theorem BasicStacktrace.ofAlloc_empty {A : Type} (alloc : A) :
    (BasicStacktrace.ofAlloc alloc).empty = true ∧ (BasicStacktrace.default alloc).empty = true :=
  ⟨rfl, rfl⟩

/-- [random.access.iterators]: dereferencing the iterator at position `i`
(valid for `begin() ≤ i < end()`). -/
def BasicStacktrace.deref {A : Type} (st : BasicStacktrace A) (i : StIter) :
    Option StacktraceEntry := st.frames[i]?

/-- [stacktrace.basic.obs]/3: `*begin()` is the first element of
`frames_`. -/
theorem BasicStacktrace.deref_begin {A : Type} (st : BasicStacktrace A) :
    st.deref st.begin = st.frames.head? := by
  cases st with | mk f a => cases f <;> rfl

/-- [reverse.iterators]: a `reverse_iterator` is given by its `base()`
iterator. -/
structure StRevIter where
  /-- `base()` -/
  base : StIter
  deriving DecidableEq, Repr

/-- [stacktrace.basic.obs]/5: `rbegin()`, `crbegin()`: returns
`reverse_iterator(cend())`. -/
def BasicStacktrace.rbegin {A : Type} (st : BasicStacktrace A) : StRevIter := ⟨st.end⟩

/-- [stacktrace.basic.obs]/6: `rend()`, `crend()`: returns
`reverse_iterator(cbegin())`. -/
def BasicStacktrace.rend {A : Type} (st : BasicStacktrace A) : StRevIter := ⟨st.begin⟩

/-- [reverse.iter.elem]: `*r` is `*prev(r.base())`. -/
def BasicStacktrace.rderef {A : Type} (st : BasicStacktrace A) (r : StRevIter) :
    Option StacktraceEntry :=
  if r.base = 0 then none else st.frames[r.base - 1]?

/-- [stacktrace.basic.obs]/5-6: the `k`-th element of the reverse range
`[rbegin(), rend())` is the `k`-th element of `frames_` reversed. -/
theorem BasicStacktrace.rderef_rbegin_add {A : Type} (st : BasicStacktrace A) (k : Nat)
    (h : k < st.size) : st.rderef ⟨st.rbegin.base - k⟩ = st.frames.reverse[k]? := by
  simp only [size] at h
  have h0 : ¬ (st.frames.length - k = 0) := by omega
  simp only [rderef, rbegin, BasicStacktrace.end, h0, ite_false, List.getElem?_reverse h,
    Nat.sub_right_comm]

/-- [stacktrace.basic.obs]/10-12: `operator[](frame_no)`. *Hardened
preconditions*: `frame_no < size()`. *Returns*: `frames_[frame_no]`.
*Throws*: nothing. -/
def BasicStacktrace.index {A : Type} (hardened : Bool) (st : BasicStacktrace A) (frameNo : Nat) :
    Except BehaviorClass StacktraceEntry :=
  match st.frames[frameNo]? with
  | some e => .ok e
  | none => .error (hardenedPreconditionFailure hardened)

/-- [stacktrace.basic.obs]/10: `operator[]` fails exactly when the
hardened precondition `frame_no < size()` is violated, with the
classification `checkHardened` gives. -/
theorem BasicStacktrace.index_error_iff {A : Type} (hardened : Bool) (st : BasicStacktrace A)
    (frameNo : Nat) :
    (∃ b, st.index hardened frameNo = .error b) ↔
      checkHardened hardened (frameNo < st.size) = some (hardenedPreconditionFailure hardened)
      := by
  simp only [index, checkHardened, size]
  by_cases h : frameNo < st.frames.length
  · simp [h]
  · simp [h]

/-- [stacktrace.basic.obs]/13-14: outcome of `at`. -/
inductive AtResult where
  /-- returns `frames_[frame_no]` -/
  | value (e : StacktraceEntry)
  /-- throws `out_of_range` ([out.of.range]) -/
  | throwsOutOfRange
  deriving DecidableEq, Repr

/-- [stacktrace.basic.obs]/13-14: `at(frame_no)`: returns
`frames_[frame_no]`; throws `out_of_range` if `frame_no >= size()`. -/
def BasicStacktrace.at {A : Type} (st : BasicStacktrace A) (frameNo : Nat) : AtResult :=
  match st.frames[frameNo]? with
  | some e => .value e
  | none => .throwsOutOfRange

/-- [stacktrace.basic.obs]/14: the exception class thrown by `at`. -/
def AtResult.exceptionClass : StdExcept := .outOfRange

/-- [stacktrace.basic.obs]/14: `at` throws iff `frame_no >= size()`, which
is the [out.of.range] condition for the range `[0, size())`. -/
theorem BasicStacktrace.at_throws_iff {A : Type} (st : BasicStacktrace A) (frameNo : Nat) :
    st.at frameNo = .throwsOutOfRange ↔ OutOfRangeCondition 0 st.size frameNo := by
  simp only [BasicStacktrace.at, OutOfRangeCondition, size]
  by_cases h : frameNo < st.frames.length
  · simp [h]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]; omega

/-- [stacktrace.basic.obs]/11,13: within range, `operator[]` and `at`
return the same element. -/
theorem BasicStacktrace.index_eq_at {A : Type} (hardened : Bool) (st : BasicStacktrace A)
    (frameNo : Nat) (e : StacktraceEntry) :
    st.index hardened frameNo = .ok e ↔ st.at frameNo = .value e := by
  simp only [index, BasicStacktrace.at]
  cases st.frames[frameNo]? <;> simp

/-! ## [stacktrace.basic.cmp] Comparisons -/

/-- [stacktrace.basic.cmp]/1: `operator==(x, y)` (the allocator types may
differ): returns `equal(x.begin(), x.end(), y.begin(), y.end())`. -/
def BasicStacktrace.eq {A B : Type} (x : BasicStacktrace A) (y : BasicStacktrace B) : Bool :=
  x.frames == y.frames

/-- [alg.three.way]: `lexicographical_compare_three_way` with the
element comparison `cmp`. -/
def lexCompareThreeWay {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (cmp a b).then (lexCompareThreeWay cmp as bs)

/-- [stacktrace.basic.cmp]/2: `operator<=>(x, y)` on the element
sequences: `x.size() <=> y.size()` if `x.size() != y.size()`;
`lexicographical_compare_three_way(x.begin(), x.end(), y.begin(),
y.end())` otherwise. -/
def stacktraceCmp (cmp : StacktraceEntry → StacktraceEntry → Ordering) (x y : Stacktrace) :
    Ordering :=
  if x.length ≠ y.length then compare x.length y.length else lexCompareThreeWay cmp x y

/-- [stacktrace.basic.cmp]/2: `operator<=>(x, y)`. -/
def BasicStacktrace.cmp {A B : Type} (I : StacktraceEntryImpl) (x : BasicStacktrace A)
    (y : BasicStacktrace B) : Ordering :=
  stacktraceCmp I.cmp x.frames y.frames

/-- [alg.three.way]: the lexicographic comparison is `equal` iff the
sequences are equal. -/
theorem lexCompareThreeWay_eq_iff {α : Type} {cmp : α → α → Ordering} (h : StrongOrder cmp)
    (x y : List α) : lexCompareThreeWay cmp x y = .eq ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [lexCompareThreeWay]
  | cons a as ih =>
    cases y with
    | nil => simp [lexCompareThreeWay]
    | cons b bs => simp [lexCompareThreeWay, Ordering.then_eq_eq, h.eq_iff, ih]

/-- [alg.three.way]: swapping the operands reverses the result. -/
theorem lexCompareThreeWay_swap {α : Type} {cmp : α → α → Ordering} (h : StrongOrder cmp)
    (x y : List α) : (lexCompareThreeWay cmp x y).swap = lexCompareThreeWay cmp y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [lexCompareThreeWay]
  | cons a as ih =>
    cases y with
    | nil => simp [lexCompareThreeWay]
    | cons b bs => simp [lexCompareThreeWay, Ordering.swap_then, h.swap, ih]

/-- [alg.three.way]: `less` is transitive. -/
theorem lexCompareThreeWay_lt_trans {α : Type} {cmp : α → α → Ordering} (h : StrongOrder cmp)
    (x y z : List α) (h₁ : lexCompareThreeWay cmp x y = .lt)
    (h₂ : lexCompareThreeWay cmp y z = .lt) : lexCompareThreeWay cmp x z = .lt := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [lexCompareThreeWay] at h₁
    | cons b bs => cases z <;> simp [lexCompareThreeWay] at h₂ ⊢
  | cons a as ih =>
    cases y with
    | nil => simp [lexCompareThreeWay] at h₁
    | cons b bs =>
      cases z with
      | nil => simp [lexCompareThreeWay] at h₂
      | cons c cs =>
        simp only [lexCompareThreeWay, Ordering.then_eq_lt, h.eq_iff] at h₁ h₂ ⊢
        rcases h₁ with h₁ | ⟨rfl, h₁⟩
        · rcases h₂ with h₂ | ⟨rfl, _⟩
          · exact .inl (h.lt_trans _ _ _ h₁ h₂)
          · exact .inl h₁
        · rcases h₂ with h₂ | ⟨rfl, h₂⟩
          · exact .inl h₂
          · exact .inr ⟨rfl, ih _ _ h₁ h₂⟩

/-- [stacktrace.basic.cmp]/2: `<=>` yields `less` iff `x` is shorter, or
the sizes are equal and `x` is lexicographically less. -/
theorem stacktraceCmp_lt_iff (cmp : StacktraceEntry → StacktraceEntry → Ordering)
    (x y : Stacktrace) :
    stacktraceCmp cmp x y = .lt ↔
      x.length < y.length ∨ (x.length = y.length ∧ lexCompareThreeWay cmp x y = .lt) := by
  unfold stacktraceCmp
  by_cases h : x.length = y.length
  · simp [h]
  · simp [h, Nat.compare_eq_lt]

/-- [stacktrace.basic.cmp]/1-2: `<=>` is consistent with `==`: it yields
`equal` exactly when `operator==` returns `true`. -/
theorem BasicStacktrace.cmp_eq_iff {A B : Type} (I : StacktraceEntryImpl)
    (x : BasicStacktrace A) (y : BasicStacktrace B) : x.cmp I y = .eq ↔ x.eq y = true := by
  simp only [cmp, stacktraceCmp, eq, beq_iff_eq]
  by_cases h : x.frames.length = y.frames.length
  · simp [h, lexCompareThreeWay_eq_iff I.cmp_strong]
  · simp only [ne_eq, h, not_false_eq_true, ite_true, Nat.compare_eq_eq, false_iff]
    exact fun h' => h (congrArg List.length h')

/-- [stacktrace.basic.cmp]/2: swapping the operands of `<=>` reverses the
result. -/
theorem BasicStacktrace.cmp_swap {A B : Type} (I : StacktraceEntryImpl)
    (x : BasicStacktrace A) (y : BasicStacktrace B) : (x.cmp I y).swap = y.cmp I x := by
  simp only [cmp, stacktraceCmp]
  by_cases h : x.frames.length = y.frames.length
  · simp [h, lexCompareThreeWay_swap I.cmp_strong]
  · have h' : ¬ y.frames.length = x.frames.length := fun e => h e.symm
    simp [h, h', Nat.compare_swap]

/-- [stacktrace.basic.cmp]/2: `<` derived from `<=>` is transitive; with
`cmp_eq_iff` and `cmp_swap`, `<=>` is a strict total order on the element
sequences (shorter stacktraces first). -/
theorem BasicStacktrace.cmp_lt_trans {A B C : Type} (I : StacktraceEntryImpl)
    (x : BasicStacktrace A) (y : BasicStacktrace B) (z : BasicStacktrace C)
    (h₁ : x.cmp I y = .lt) (h₂ : y.cmp I z = .lt) : x.cmp I z = .lt := by
  simp only [cmp, stacktraceCmp_lt_iff] at *
  rcases h₁ with h₁ | ⟨e₁, h₁⟩
  · rcases h₂ with h₂ | ⟨e₂, _⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
  · rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, lexCompareThreeWay_lt_trans I.cmp_strong _ _ _ h₁ h₂⟩

/-- [stacktrace.basic.overview]/1: the semantics of the comparison
functions differ from those required for a container
([container.reqmts] uses plain lexicographic order): a shorter stacktrace
is less than a longer one whatever the entries. -/
theorem stacktraceCmp_shorter (cmp : StacktraceEntry → StacktraceEntry → Ordering)
    (x y : Stacktrace) (h : x.length < y.length) : stacktraceCmp cmp x y = .lt :=
  (stacktraceCmp_lt_iff cmp x y).mpr (.inl h)

/-! ## [stacktrace.basic.mod], [stacktrace.basic.nonmem] -/

/-- [stacktrace.basic.mod]/1: `a.swap(other)`: exchanges the contents of
`*this` and `other`; the result is the new pair of values. -/
def BasicStacktrace.swap {A : Type} (self other : BasicStacktrace A) :
    BasicStacktrace A × BasicStacktrace A := (other, self)

/-- [stacktrace.basic.nonmem]/1: `swap(a, b)`: equivalent to
`a.swap(b)`. -/
def swapStacktraces {A : Type} (a b : BasicStacktrace A) :
    BasicStacktrace A × BasicStacktrace A := a.swap b

/-- [stacktrace.basic.mod]/1: swapping twice restores both objects. -/
theorem BasicStacktrace.swap_swap {A : Type} (a b : BasicStacktrace A) :
    (a.swap b).1.swap (a.swap b).2 = (a, b) := rfl

/-- [stacktrace.basic.nonmem]/2-4: the unspecified textual descriptions. -/
structure StacktraceText where
  /-- [stacktrace.basic.nonmem]/2: `to_string(const stacktrace_entry& f)`:
  a string with a description of `f`. (Recommended practice, /3: it should
  include information from `f.source_file()` and `f.source_line()`.) -/
  entryToString : StacktraceEntry → CppString
  /-- [stacktrace.basic.nonmem]/4: `to_string(const basic_stacktrace&
  st)`: a string with a description of `st`; it is a function of the
  entries (the number of lines need not equal `st.size()`). -/
  stacktraceToString : Stacktrace → CppString

/-- [stacktrace.basic.nonmem]/4: `to_string(st)`. -/
def BasicStacktrace.toString {A : Type} (T : StacktraceText) (st : BasicStacktrace A) :
    CppString := T.stacktraceToString st.frames

/-- [stacktrace.basic.nonmem]/5: `os << f`: equivalent to
`return os << to_string(f);` — the characters inserted (default stream
state). -/
def StacktraceEntry.streamInsert (T : StacktraceText) (f : StacktraceEntry) : CppString :=
  T.entryToString f

/-- [stacktrace.basic.nonmem]/6: `os << st`: equivalent to
`return os << to_string(st);`. -/
def BasicStacktrace.streamInsert {A : Type} (T : StacktraceText) (st : BasicStacktrace A) :
    CppString := st.toString T

/-- [stacktrace.basic.nonmem]/4,6, [stacktrace.basic.cmp]/1: stacktraces
that compare equal have the same description and print identically, even
with different allocators. -/
theorem BasicStacktrace.toString_congr {A B : Type} (T : StacktraceText)
    (x : BasicStacktrace A) (y : BasicStacktrace B) (h : x.eq y = true) :
    x.streamInsert T = y.streamInsert T := by
  simp only [eq, beq_iff_eq] at h
  simp [streamInsert, toString, h]

/-! ## [stacktrace.format] Formatting support -/

/-- [stacktrace.format]/1: *stacktrace-entry-format-spec*:
*fill-and-align*ₒₚₜ *width*ₒₚₜ. -/
structure StacktraceEntryFormatSpec where
  /-- *fill* -/
  fill : Option Char := none
  /-- *align* -/
  align : Option FmtAlign := none
  /-- *width* -/
  width : Option FmtWidth := none
  deriving Repr, DecidableEq, Inhabited

/-- [stacktrace.format]/1: `formatter<stacktrace_entry>` interprets
*format-spec* as a *stacktrace-entry-format-spec*; returns the parsed
specifiers and the rest of the range, or `none` (`format_error`) if the
characters up to `}` do not match the grammar. -/
def StacktraceEntryFormatSpec.parse (s : List Char) :
    Option (StacktraceEntryFormatSpec × List Char) :=
  let (fill, align, s₁) := parseFillAndAlign s
  match parseWidth s₁ with
  | none => none
  | some (width, s₂) =>
    match s₂ with
    | [] | '}' :: _ => some ({ fill, align, width }, s₂)
    | _ => none

#guard StacktraceEntryFormatSpec.parse [] = some ({}, [])
#guard StacktraceEntryFormatSpec.parse "-<30}".toList =
  some ({ fill := some '-', align := some .left, width := some (.literal 30) }, "}".toList)
#guard StacktraceEntryFormatSpec.parse "?".toList = none
#guard StacktraceEntryFormatSpec.parse "10s".toList = none

/-- [stacktrace.format]/2: a `stacktrace_entry` object `se` is formatted
as if by copying `to_string(se)` through the output iterator of the
context with additional padding and adjustments as specified by the format
specifiers. -/
def StacktraceEntryFormatSpec.format (F : ErrorCodeFormatEnv) (T : StacktraceText)
    (spec : StacktraceEntryFormatSpec) (se : StacktraceEntry) : CppString :=
  fmtAdjust F spec.fill spec.align spec.width (T.entryToString se)

/-- [stacktrace.format]/2: with an empty specification the output is
`to_string(se)`. -/
theorem StacktraceEntryFormatSpec.format_default (F : ErrorCodeFormatEnv) (T : StacktraceText)
    (se : StacktraceEntry) :
    StacktraceEntryFormatSpec.format F T {} se = T.entryToString se := by
  simp [format, fmtAdjust]

/-- [stacktrace.format]/3: for `formatter<basic_stacktrace<Allocator>>`,
*format-spec* is empty: parsing succeeds (consuming nothing) only at the
end of the range or at `}`. -/
def stacktraceFormatParse : List Char → Option (List Char)
  | [] => some []
  | '}' :: rest => some ('}' :: rest)
  | _ => none

#guard stacktraceFormatParse "}".toList = some "}".toList
#guard stacktraceFormatParse "<5}".toList = none

/-- [stacktrace.format]/4: a `basic_stacktrace<Allocator>` object `s` is
formatted as if by copying `to_string(s)` through the output iterator of
the context. -/
def BasicStacktrace.format {A : Type} (T : StacktraceText) (s : BasicStacktrace A) : CppString :=
  s.toString T

/-- [stacktrace.format]/4, [stacktrace.basic.nonmem]/6: formatting and
stream insertion of a stacktrace produce the same characters. -/
theorem BasicStacktrace.format_eq_streamInsert {A : Type} (T : StacktraceText)
    (s : BasicStacktrace A) : s.format T = s.streamInsert T := rfl

/-! ## [stacktrace.basic.hash] Hash support -/

/-- [stacktrace.basic.hash]/1: the specializations `hash<stacktrace_entry>`
and `hash<basic_stacktrace<Allocator>>` are enabled ([unord.hash]). -/
structure StacktraceHash (A : Type) (sizeWidth : Nat) where
  /-- `hash<stacktrace_entry>` -/
  entry : EnabledHash StacktraceEntry StacktraceEntry.eq sizeWidth
  /-- `hash<basic_stacktrace<Allocator>>` -/
  stacktrace : EnabledHash (BasicStacktrace A) BasicStacktrace.eq sizeWidth

/-- [stacktrace.basic.hash]/1: the requirement is satisfiable: hash an
entry by its key and a stacktrace by combining the hashes of its entries
(the allocator does not take part, as it does not in `==`). -/
def StacktraceHash.reference (A : Type) (sizeWidth : Nat) : StacktraceHash A sizeWidth where
  entry :=
    { hash := fun e => e.key % 2 ^ sizeWidth
      hash_lt := fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
      hash_eq := fun a b h => by
        have : a = b := by simpa [StacktraceEntry.eq] using h
        rw [this] }
  stacktrace :=
    { hash := fun st => (st.frames.foldl (fun acc e => 31 * acc + e.key) 7) % 2 ^ sizeWidth
      hash_lt := fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
      hash_eq := fun a b h => by
        have : a.frames = b.frames := by simpa [BasicStacktrace.eq] using h
        rw [this] }

end CppStd.Diagnostics.Part01

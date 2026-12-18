import CppStd.Containers.Part01.Seq

/-!
# [sequence.reqmts]/4, /70–128: optional sequence container operations and the
# sequence container requirements
-/

namespace CppStd.Containers.Part01

variable {T A : Type}

/-! ## [sequence.reqmts]/70 -/

/-- [sequence.reqmts]/70: the operations provided for some types of sequence
containers but not others. -/
inductive SeqOptionalOp where
  | front | back | emplaceFront | emplaceBack | pushFront | prependRange
  | pushBack | appendRange | popFront | popBack | subscript | «at»
  deriving Repr, DecidableEq

/-- All optional operations, in the order of the draft. -/
def SeqOptionalOp.all : List SeqOptionalOp :=
  [.front, .back, .emplaceFront, .emplaceBack, .pushFront, .prependRange,
   .pushBack, .appendRange, .popFront, .popBack, .subscript, .at]

/-- [sequence.reqmts]/70: operations other than `prepend_range` and
`append_range` are implemented so as to take amortized constant time. -/
def SeqOptionalOp.amortizedConstant : SeqOptionalOp → Bool
  | .prependRange | .appendRange => false
  | _ => true

/-- The cost sequences of consecutive evaluations of an operation whose
evaluations transform the container state: `step s s' n` says one evaluation
can take `s` to `s'` at cost `n`. -/
inductive Run {S : Type} (step : S → S → Nat → Prop) : S → List Nat → Prop where
  | nil (s : S) : Run step s []
  | cons {s s' : S} {n : Nat} {l : List Nat} : step s s' n → Run step s' l → Run step s (n :: l)

/-- [sequence.reqmts]/70: amortized constant time for an operation, over
runs of evaluations starting from an empty container. -/
def TakesAmortizedConstantTime (step : CState T A → CState T A → Nat → Prop) : Prop :=
  ∀ s₀ : CState T A, s₀.elems = [] → AmortizedConstant (Run step s₀)

/-- [sequence.reqmts]/70: an operation each of whose evaluations costs at
most `c` takes amortized constant time. -/
theorem amortized_of_bounded (step : CState T A → CState T A → Nat → Prop) (c : Nat)
    (h : ∀ s s' n, step s s' n → n ≤ c) : TakesAmortizedConstantTime step := by
  intro s₀ h0
  clear h0
  refine ⟨c, fun l hl => ?_⟩
  induction hl with
  | nil => simp
  | cons hs _ ih =>
    have := h _ _ _ hs
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- A vector-like `push_back` cost model: appending to a container of size
`n` costs `n + 1` element operations when `n` is a power of two (a
reallocation) and `1` otherwise. -/
def doublingPushCost (n : Nat) : Nat := if n = 2 ^ n.log2 then n + 1 else 1

-- [sequence.reqmts]/70: 16 consecutive `push_back`s with capacity doubling: single
-- evaluations are not constant time (cost 9 at size 8), but the total is at most
-- `3 * 16`.
#guard doublingPushCost 8 = 9
#guard ((List.range 16).map (fun n => doublingPushCost (n + 1))).sum ≤ 3 * 16

/-! ## [sequence.reqmts]/71–128: the operations -/

/-- *Result*: `const_reference` if `a` is of type `const X`; `reference`
otherwise ([sequence.reqmts]/71, /75, /121, /125). -/
def refResult (isConst : Bool) : Option ResultType :=
  some (if isConst then .constReference else .reference)

/-- [sequence.reqmts]/71–74: `a.front()`. *Hardened preconditions*:
`a.empty()` is `false`. *Returns*: `*a.begin()`.
*Remarks*: required for `basic_string`, `array`, `deque`, `forward_list`,
`inplace_vector`, `list`, and `vector`. -/
def frontSpec : Spec (CState T A) T where
  result := refResult
  hardExpects := fun a => some (a.elems ≠ [])
  ensures := fun a r => a.deref a.begin = some r
  requiredFor := some [.basicString, .array, .deque, .forwardList, .inplaceVector, .list, .vector]

/-- [sequence.reqmts]/75–78: `a.back()`. *Hardened preconditions*:
`a.empty()` is `false`. *Effects*: equivalent to
`auto tmp = a.end(); --tmp; return *tmp;`.
*Remarks*: required for `basic_string`, `array`, `deque`, `inplace_vector`,
`list`, and `vector`. -/
def backSpec : Spec (CState T A) T where
  result := refResult
  hardExpects := fun a => some (a.elems ≠ [])
  ensures := fun a r => a.revDeref ⟨⟨a.end, false⟩⟩ = some r
  requiredFor := some [.basicString, .array, .deque, .inplaceVector, .list, .vector]

/-- [sequence.reqmts]/77: `a.back()` is the last element. -/
theorem backSpec_last (a : CState T A) (r : T) :
    (backSpec (T := T) (A := A)).ensures a r ↔ a.vals.getLast? = some r := by
  have := revDeref_rbegin a false ⟨⟨a.end, false⟩⟩ rfl
  simp only [backSpec, this]

/-- Outcome of an operation that changes `a` and returns a reference. -/
structure RefOut (T A : Type) where
  c : CState T A
  ret : T

/-- "Prepends": the new elements precede the old ones. -/
def Prepends (a : CState T A) (new : List T) (a' : CState T A) : Prop :=
  a'.vals = new ++ a.vals ∧ a'.alloc = a.alloc

/-- "Appends": the new elements follow the old ones. -/
def Appends (a : CState T A) (new : List T) (a' : CState T A) : Prop :=
  a'.vals = a.vals ++ new ∧ a'.alloc = a.alloc

/-- "Inserts ... before `begin()`" is prepending. -/
theorem prepends_of_insertsBefore {a a' : CState T A} {new : List T} {r : Iter}
    (h : InsertsBefore a a.begin new a' r) : Prepends a new a' := by
  obtain ⟨k, hk, hv, _, _, ha⟩ := h
  rw [CState.index_begin] at hk
  cases hk
  exact ⟨by simpa using hv, ha⟩

/-- "Inserts ... before `end()`" is appending. -/
theorem appends_of_insertsBefore {a a' : CState T A} {new : List T} {r : Iter}
    (h : InsertsBefore a a.end new a' r) : Appends a new a' := by
  obtain ⟨k, hk, hv, _, _, ha⟩ := h
  rw [CState.index_end] at hk
  cases hk
  refine ⟨?_, ha⟩
  have h1 : a.vals.take a.size = a.vals := List.take_of_length_le (by simp)
  have h2 : a.vals.drop a.size = [] := List.drop_of_length_le (by simp)
  simpa [h1, h2] using hv

/-- [sequence.reqmts]/79–83: `a.emplace_front(args)`. *Result*: `reference`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from `args`.
*Effects*: prepends an object of type `T` constructed with
`std::forward<Args>(args)...`. *Returns*: `a.front()`.
*Remarks*: required for `deque`, `forward_list`, and `list`. -/
def emplaceFrontSpec (E : Env T A) : Spec (CState T A × E.Args) (RefOut T A) where
  result := fun _ => some .reference
  expects := fun (_, args) => some (E.cm.EmplaceConstructible args)
  ensures := fun (a, args) o =>
    Prepends a [E.cm.constructArgs (E.insAlloc a.alloc) args] o.c ∧
    (frontSpec (T := T) (A := A)).ensures o.c o.ret
  requiredFor := some [.deque, .forwardList, .list]

/-- [sequence.reqmts]/84–88: `a.emplace_back(args)`. *Result*: `reference`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from `args`.
For `vector`, `T` is also *Cpp17MoveInsertable* into `X`.
*Effects*: appends an object of type `T` constructed with
`std::forward<Args>(args)...`. *Returns*: `a.back()`.
*Remarks*: required for `deque`, `inplace_vector`, `list`, and `vector`. -/
def emplaceBackSpec (E : Env T A) : Spec (CState T A × E.Args) (RefOut T A) where
  result := fun _ => some .reference
  expects := fun (_, args) => some (E.cm.EmplaceConstructible args ∧
    (E.kind = some .vector → E.cm.MoveInsertable))
  ensures := fun (a, args) o =>
    Appends a [E.cm.constructArgs (E.insAlloc a.alloc) args] o.c ∧
    (backSpec (T := T) (A := A)).ensures o.c o.ret
  requiredFor := some [.deque, .inplaceVector, .list, .vector]

/-- [sequence.reqmts]/87: the reference returned by `emplace_back` refers to
the newly constructed value. -/
theorem emplaceBack_returns (E : Env T A) (a : CState T A) (args : E.Args) (o : RefOut T A)
    (h : (emplaceBackSpec E).ensures (a, args) o) :
    o.ret = E.cm.constructArgs (E.insAlloc a.alloc) args := by
  obtain ⟨⟨hv, _⟩, hb⟩ := h
  rw [backSpec_last, hv] at hb
  simpa using hb.symm

/-- *Preconditions* of `push_front`/`push_back`: `T` is *Cpp17CopyInsertable*
(for `t`) or *Cpp17MoveInsertable* (for `rv`) into `X`
([sequence.reqmts]/90, /94, /102, /106). -/
def pushExpects (E : Env T A) : ValueOperand T → Prop
  | .t _ => E.cm.CopyInsertable
  | .rv _ => E.cm.MoveInsertable

/-- [sequence.reqmts]/89–96: `a.push_front(t)` and `a.push_front(rv)`.
*Result*: `void`. *Preconditions*: `T` is *Cpp17CopyInsertable* (resp.
*Cpp17MoveInsertable*) into `X`. *Effects*: prepends a copy of `t` (resp.
`rv`). *Remarks*: required for `deque`, `forward_list`, and `list`. -/
def pushFrontSpec (E : Env T A) : Spec (CState T A × ValueOperand T) (CState T A) where
  result := fun _ => some .void
  expects := fun (_, v) => some (pushExpects E v)
  ensures := fun (a, v) a' => Prepends a [v.construct E a.alloc] a'
  requiredFor := some [.deque, .forwardList, .list]

/-- [sequence.reqmts]/97–100: `a.prepend_range(rg)`. *Result*: `void`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from
`*ranges::begin(rg)`. For `deque`, `T` is also *Cpp17MoveInsertable* into
`X`, and `T` meets the *Cpp17MoveConstructible*, *Cpp17MoveAssignable*, and
*Cpp17Swappable* requirements.
*Effects*: inserts copies of elements in `rg` before `begin()`. Each
iterator in the range `rg` is dereferenced exactly once. (Note: the order
of elements in `rg` is not reversed.)
*Remarks*: required for `deque`, `forward_list`, and `list`. -/
def prependRangeSpec (E : Env T A) (R : RangeType) :
    Spec (CState T A × SrcRange E.Args) (RangeOut T A) where
  result := fun _ => some .void
  expects := fun (_, src) => some (R.inputRange = true ∧ src.convertible = true ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧
    (E.kind = some .deque → E.cm.MoveInsertable ∧ E.req.moveConstructible ∧
      E.req.moveAssignable ∧ E.req.swappable))
  ensures := fun (a, src) o =>
    Prepends a (built E a.alloc src.items) o.c ∧ DerefOnce src o.derefs
  requiredFor := some [.deque, .forwardList, .list]

/-- [sequence.reqmts]/101–108: `a.push_back(t)` and `a.push_back(rv)`.
*Result*: `void`. *Preconditions*: `T` is *Cpp17CopyInsertable* (resp.
*Cpp17MoveInsertable*) into `X`. *Effects*: appends a copy of `t` (resp.
`rv`). *Remarks*: required for `basic_string`, `deque`, `inplace_vector`,
`list`, and `vector`. -/
def pushBackSpec (E : Env T A) : Spec (CState T A × ValueOperand T) (CState T A) where
  result := fun _ => some .void
  expects := fun (_, v) => some (pushExpects E v)
  ensures := fun (a, v) a' => Appends a [v.construct E a.alloc] a'
  requiredFor := some [.basicString, .deque, .inplaceVector, .list, .vector]

/-- [sequence.reqmts]/109–112: `a.append_range(rg)`. *Result*: `void`.
*Preconditions*: `T` is *Cpp17EmplaceConstructible* into `X` from
`*ranges::begin(rg)`. For `vector`, `T` is also *Cpp17MoveInsertable* into
`X`.
*Effects*: inserts copies of elements in `rg` before `end()`. Each iterator
in the range `rg` is dereferenced exactly once.
*Remarks*: required for `deque`, `inplace_vector`, `list`, and `vector`. -/
def appendRangeSpec (E : Env T A) (R : RangeType) :
    Spec (CState T A × SrcRange E.Args) (RangeOut T A) where
  result := fun _ => some .void
  expects := fun (_, src) => some (R.inputRange = true ∧ src.convertible = true ∧
    (∀ x ∈ src.items, E.cm.EmplaceConstructible x) ∧
    (E.kind = some .vector → E.cm.MoveInsertable))
  ensures := fun (a, src) o =>
    Appends a (built E a.alloc src.items) o.c ∧ DerefOnce src o.derefs
  requiredFor := some [.deque, .inplaceVector, .list, .vector]

/-- [sequence.reqmts]/113–116: `a.pop_front()`. *Result*: `void`.
*Hardened preconditions*: `a.empty()` is `false`.
*Effects*: destroys the first element.
*Remarks*: required for `deque`, `forward_list`, and `list`. -/
def popFrontSpec : Spec (CState T A) (CState T A) where
  result := fun _ => some .void
  hardExpects := fun a => some (a.elems ≠ [])
  ensures := fun a a' => a'.vals = a.vals.tail ∧ a'.alloc = a.alloc ∧
    ∀ id, a.ids.head? = some id → id ∉ a'.ids
  requiredFor := some [.deque, .forwardList, .list]

/-- [sequence.reqmts]/117–120: `a.pop_back()`. *Result*: `void`.
*Hardened preconditions*: `a.empty()` is `false`.
*Effects*: destroys the last element.
*Remarks*: required for `basic_string`, `deque`, `inplace_vector`, `list`,
and `vector`. -/
def popBackSpec : Spec (CState T A) (CState T A) where
  result := fun _ => some .void
  hardExpects := fun a => some (a.elems ≠ [])
  ensures := fun a a' => a'.vals = a.vals.dropLast ∧ a'.alloc = a.alloc ∧
    ∀ id, a.ids.getLast? = some id → id ∉ a'.ids
  requiredFor := some [.basicString, .deque, .inplaceVector, .list, .vector]

/-- [sequence.reqmts]/114–115, /118–119: the hardened precondition makes the pops
remove exactly one element. -/
theorem pop_size (a a' : CState T A) (hne : a.elems ≠ [])
    (h : a'.vals = a.vals.tail ∨ a'.vals = a.vals.dropLast) : a'.size + 1 = a.size := by
  have hpos : 0 < a.size := List.length_pos_iff.mpr hne
  rcases h with h | h <;>
  · have := congrArg List.length h
    simp only [CState.vals_length, List.length_tail, List.length_dropLast] at this
    omega

/-- [sequence.reqmts]/72, /76, /114, /118 with [structure.specifications]: a violated hardened
precondition is a contract violation in a hardened implementation and
undefined behavior otherwise; here, the classification of a call on an
empty container in a non-hardened implementation. -/
def nonEmptyBehavior (a : CState T A) : BehaviorClass :=
  if a.elems.isEmpty then .undefined else .defined

/-- [sequence.reqmts]/121–124: `a[n]`. *Hardened preconditions*:
`n < a.size()` is `true`. *Effects*: equivalent to: `return *(a.begin() +
n);`. *Remarks*: required for `basic_string`, `array`, `deque`,
`inplace_vector`, and `vector`. -/
def subscriptSpec : Spec (CState T A × Nat) T where
  result := refResult
  hardExpects := fun (a, n) => some (n < a.size)
  ensures := fun (a, n) r => a.vals[n]? = some r
  requiredFor := some [.basicString, .array, .deque, .inplaceVector, .vector]

/-- [sequence.reqmts]/125–128: the outcome of `a.at(n)`. -/
inductive AtOutcome (T : Type) where
  | returns (v : T)
  /-- An exception of type `out_of_range` ([out.of.range]) is thrown. -/
  | throwsOutOfRange
  deriving Repr, DecidableEq

/-- [sequence.reqmts]/126–127: `a.at(n)` as a function: *Returns*
`*(a.begin() + n)`; *Throws* `out_of_range` if `n >= a.size()`. -/
def atFn (a : CState T A) (n : Nat) : AtOutcome T :=
  match a.vals[n]? with
  | some v => .returns v
  | none => .throwsOutOfRange

/-- [sequence.reqmts]/125–128: `a.at(n)`.
*Remarks*: required for `basic_string`, `array`, `deque`, `inplace_vector`,
and `vector`. -/
def atSpec : Spec (CState T A × Nat) (AtOutcome T) where
  result := refResult
  ensures := fun (a, n) r => r = atFn a n
  requiredFor := some [.basicString, .array, .deque, .inplaceVector, .vector]

/-- [sequence.reqmts]/127: `at` throws exactly when `n >= a.size()`. -/
theorem atFn_throws_iff (a : CState T A) (n : Nat) :
    atFn a n = .throwsOutOfRange ↔ a.size ≤ n := by
  unfold atFn
  cases h : a.vals[n]? with
  | none => simpa using (List.getElem?_eq_none_iff.mp h)
  | some v =>
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [CState.vals_length] at this
    simp; omega

/-- [sequence.reqmts]/123, /126: within bounds, `a.at(n)` returns what `a[n]`
returns. -/
theorem at_eq_subscript (a : CState T A) (n : Nat) (r : T)
    (h : (subscriptSpec (T := T) (A := A)).ensures (a, n) r) : atFn a n = .returns r := by
  simp only [subscriptSpec] at h
  simp [atFn, h]

#guard atFn (⟨[⟨0, 10⟩, ⟨1, 20⟩], (), 0⟩ : CState Nat Unit) 1 = .returns 20
#guard atFn (⟨[⟨0, 10⟩, ⟨1, 20⟩], (), 0⟩ : CState Nat Unit) 2 = .throwsOutOfRange

/-- [sequence.reqmts]/74, /78, ..., /128 (*Remarks*): the containers each
optional operation is required for. -/
def SeqOptionalOp.requiredFor : SeqOptionalOp → List StdContainer
  | .front => [.basicString, .array, .deque, .forwardList, .inplaceVector, .list, .vector]
  | .back => [.basicString, .array, .deque, .inplaceVector, .list, .vector]
  | .emplaceFront | .pushFront | .prependRange | .popFront => [.deque, .forwardList, .list]
  | .emplaceBack | .appendRange => [.deque, .inplaceVector, .list, .vector]
  | .pushBack | .popBack => [.basicString, .deque, .inplaceVector, .list, .vector]
  | .subscript | .at => [.basicString, .array, .deque, .inplaceVector, .vector]

-- The table agrees with the "Required for" remarks of the specifications.
example : (frontSpec (T := Nat) (A := Unit)).requiredFor = some (SeqOptionalOp.requiredFor .front) :=
  rfl
example : (backSpec (T := Nat) (A := Unit)).requiredFor = some (SeqOptionalOp.requiredFor .back) :=
  rfl
example : (popBackSpec (T := Nat) (A := Unit)).requiredFor =
    some (SeqOptionalOp.requiredFor .popBack) := rfl
example : (atSpec (T := Nat) (A := Unit)).requiredFor = some (SeqOptionalOp.requiredFor .at) := rfl

-- `forward_list` has `front` but no `back`; `vector` has no `push_front`.
#guard (SeqOptionalOp.requiredFor .front).contains .forwardList
#guard !(SeqOptionalOp.requiredFor .back).contains .forwardList
#guard !(SeqOptionalOp.requiredFor .pushFront).contains .vector
#guard SeqOptionalOp.all.all fun op => (op.requiredFor.all fun k => k != .hive)

/-! ## [sequence.reqmts]/4: the sequence container requirements -/

/-- The observable behavior of the statements and expressions of
[sequence.reqmts]/5–68. -/
structure SequenceBehavior (T A : Type) (Args : Type) where
  fillCtor : Behavior (Nat × T × A) (CState T A)
  rangeCtor : Behavior (SrcRange Args × A) (RangeOut T A)
  fromRangeCtor : Behavior (SrcRange Args × A) (RangeOut T A)
  ilCtor : Behavior (List T × A) (RangeOut T A)
  ilAssign : Behavior (CState T A × List T) (MoveAssignOut T A)
  emplace : Behavior (CState T A × Pos × Args) (CState T A × Iter)
  insert : Behavior (CState T A × Pos × ValueOperand T) (CState T A × Iter)
  insertFill : Behavior (CState T A × Pos × Nat × T) (CState T A × Iter)
  insertIter : Behavior (CState T A × Pos × SrcRange Args) (InsertRangeOut T A)
  insertRange : Behavior (CState T A × Pos × SrcRange Args) (InsertRangeOut T A)
  insertIl : Behavior (CState T A × Pos × List T) (InsertRangeOut T A)
  erase : Behavior (CState T A × Pos) (CState T A × Iter)
  eraseRange : Behavior (CState T A × Pos × Pos) (CState T A × Iter)
  clear : Behavior (CState T A) (CState T A)
  assignIter : Behavior (CState T A × SrcRange Args) (RangeOut T A)
  assignRange : Behavior (CState T A × SrcRange Args) (RangeOut T A)
  assignIl : Behavior (CState T A × List T) (RangeOut T A)
  assignFill : Behavior (CState T A × Nat × T × Bool) (CState T A)

/-- What the statements of [sequence.reqmts] depend on beyond `Env`: the
type `R` of `rg`, the argument pack made of a `const T` lvalue, and the
assignability facts. -/
structure SeqParams (E : Env T A) where
  R : RangeType
  copyArg : T → E.Args
  /-- `T` is assignable from `*i`. -/
  assignableFromDeref : Prop
  /-- `assignable_from<T&, ranges::range_reference_t<R>>` is modeled. -/
  assignableFromModeled : Prop
  /-- `ranges::size(rg)`, if it is a constant expression. -/
  constantSize : Option Nat
  /-- `a.max_size()`. -/
  maxSize : Nat

/-- [sequence.reqmts]/4: a type `X` meets the *sequence container*
requirements if `X` meets the container requirements and the statements and
expressions of the subclause are well-formed and have the specified
semantics. -/
structure MeetsSequenceContainerRequirements (I : Implementation) (E : Env T A) (Tty : CppType)
    (possible : CState T A → Prop) (P : SeqParams E) (B : ContainerBehavior T A)
    (S : SequenceBehavior T A E.Args) : Prop where
  container : MeetsContainerRequirements I E Tty possible B
  fillCtor : (fillCtorSpec E).Meets S.fillCtor
  rangeCtor : (rangeCtorSpec E).Meets S.rangeCtor
  fromRangeCtor : (fromRangeCtorSpec E P.R).Meets S.fromRangeCtor
  ilCtor : (ilCtorSpec E P.copyArg).Meets S.ilCtor
  ilAssign : (ilAssignSpec E).Meets S.ilAssign
  emplace : (emplaceSpec E).Meets S.emplace
  insert : (insertSpec E).Meets S.insert
  insertFill : (insertFillSpec E).Meets S.insertFill
  insertIter : (insertIterSpec E).Meets S.insertIter
  insertRange : (insertRangeSpec E P.R).Meets S.insertRange
  insertIl : (insertIlSpec E P.copyArg).Meets S.insertIl
  erase : (eraseSpec E).Meets S.erase
  eraseRange : (eraseRangeSpec E).Meets S.eraseRange
  clear : clearSpec.Meets S.clear
  assignIter : (assignIterSpec E P.assignableFromDeref).Meets S.assignIter
  /-- The *Mandates* of `assign_range` must hold for the call to be
  well-formed. -/
  assignRange : (assignRangeSpec E P.R P.assignableFromModeled P.constantSize P.maxSize).MandatesHold →
    (assignRangeSpec E P.R P.assignableFromModeled P.constantSize P.maxSize).Meets S.assignRange
  assignIl : (assignIlSpec E P.copyArg P.assignableFromDeref).Meets S.assignIl
  assignFill : (assignFillSpec E).Meets S.assignFill

/-- The optional operations of [sequence.reqmts]/70–128, as provided (or
not) by a container type. -/
structure SeqOptionalBehavior (T A : Type) (Args : Type) where
  front : Option (Behavior (CState T A) T)
  back : Option (Behavior (CState T A) T)
  emplaceFront : Option (Behavior (CState T A × Args) (RefOut T A))
  emplaceBack : Option (Behavior (CState T A × Args) (RefOut T A))
  pushFront : Option (Behavior (CState T A × ValueOperand T) (CState T A))
  prependRange : Option (Behavior (CState T A × SrcRange Args) (RangeOut T A))
  pushBack : Option (Behavior (CState T A × ValueOperand T) (CState T A))
  appendRange : Option (Behavior (CState T A × SrcRange Args) (RangeOut T A))
  popFront : Option (Behavior (CState T A) (CState T A))
  popBack : Option (Behavior (CState T A) (CState T A))
  subscript : Option (Behavior (CState T A × Nat) T)
  «at» : Option (Behavior (CState T A × Nat) (AtOutcome T))
  /-- The state transitions and costs of the evaluations of each operation. -/
  step : SeqOptionalOp → CState T A → CState T A → Nat → Prop

/-- Whether an optional operation is provided. -/
def SeqOptionalBehavior.provides {Args : Type} (O : SeqOptionalBehavior T A Args) :
    SeqOptionalOp → Bool
  | .front => O.front.isSome | .back => O.back.isSome
  | .emplaceFront => O.emplaceFront.isSome | .emplaceBack => O.emplaceBack.isSome
  | .pushFront => O.pushFront.isSome | .prependRange => O.prependRange.isSome
  | .pushBack => O.pushBack.isSome | .appendRange => O.appendRange.isSome
  | .popFront => O.popFront.isSome | .popBack => O.popBack.isSome
  | .subscript => O.subscript.isSome | .at => O.at.isSome

/-- [sequence.reqmts]/70–128: the operations are provided for some types of
sequence containers but not others; each is required for the containers its
*Remarks* list, each provided operation has the specified semantics, and
operations other than `prepend_range` and `append_range` are implemented so
as to take amortized constant time. -/
structure MeetsOptionalSequenceRequirements (E : Env T A) (R : RangeType)
    (O : SeqOptionalBehavior T A E.Args) : Prop where
  required : ∀ op k, E.kind = some k → k ∈ op.requiredFor → O.provides op = true
  amortized : ∀ op, O.provides op = true → op.amortizedConstant = true →
    TakesAmortizedConstantTime (O.step op)
  front : ∀ b, O.front = some b → frontSpec.Meets b
  back : ∀ b, O.back = some b → backSpec.Meets b
  emplaceFront : ∀ b, O.emplaceFront = some b → (emplaceFrontSpec E).Meets b
  emplaceBack : ∀ b, O.emplaceBack = some b → (emplaceBackSpec E).Meets b
  pushFront : ∀ b, O.pushFront = some b → (pushFrontSpec E).Meets b
  prependRange : ∀ b, O.prependRange = some b → (prependRangeSpec E R).Meets b
  pushBack : ∀ b, O.pushBack = some b → (pushBackSpec E).Meets b
  appendRange : ∀ b, O.appendRange = some b → (appendRangeSpec E R).Meets b
  popFront : ∀ b, O.popFront = some b → popFrontSpec.Meets b
  popBack : ∀ b, O.popBack = some b → popBackSpec.Meets b
  subscript : ∀ b, O.subscript = some b → subscriptSpec.Meets b
  «at» : ∀ b, O.at = some b → atSpec.Meets b

end CppStd.Containers.Part01

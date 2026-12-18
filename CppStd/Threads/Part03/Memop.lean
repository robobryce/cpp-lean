import CppStd.Threads.Part03.Pointer

/-!
# [atomics.types.memop] Member operators common to integers and pointers, and
# [atomics.nonmembers] non-member functions
-/

namespace CppStd.Threads.Part03

/-! ## Member operators common to integers and pointers -/

/-- The synopsis of `operator++` and `operator--` of [atomics.types.memop]:
each is declared with a `volatile` and a `constexpr` non-`volatile` overload,
both `noexcept`, and returns `value_type`. -/
def memopSynopsis : List (Member × List Overload) :=
  [(Member.postInc, Overload.pair false), (.postDec, Overload.pair false),
   (.preInc, Overload.pair false), (.preDec, Overload.pair false)]

/-- Every overload of the common member operators is `noexcept`. -/
theorem memopSynopsis_noexcept :
    ∀ m ∈ memopSynopsis, ∀ o ∈ m.2, o.noexcept = true := by
  intro m hm o ho
  simp only [memopSynopsis, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> exact Overload.mem_pair_noexcept ho

/-- In [atomics.types.memop], an overload is `constexpr` if and only if it is
not the `volatile` overload. -/
theorem memopSynopsis_lookup (m : Member) (hm : m ∈ [Member.postInc, .postDec, .preInc, .preDec]) :
    memopSynopsis.lookup m = some (Overload.pair false) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

/-- In [atomics.types.memop], an overload is `constexpr` if and only if it is
not the `volatile` overload. -/
theorem memopSynopsis_constexpr_iff_not_volatile (m : Member) (o : Overload)
    (hm : m ∈ [Member.postInc, .postDec, .preInc, .preDec])
    (ho : o ∈ ((memopSynopsis.lookup m).getD [])) : o.constexpr = !o.volatile := by
  rw [memopSynopsis_lookup m hm] at ho
  exact Overload.mem_pair ho

/-- An atomic specialization with the member operators common to integers and
pointers ([atomics.types.memop]): `fetch_add(1)` and `fetch_sub(1)` are
available and `succ`/`pred` are `+ 1` / `- 1` on the value type. -/
structure IncDecOps (V : Type) (R : ValueReprEq V) extends AtomicOps V R where
  /-- `+ 1` on values of the type (integer increment, or pointer arithmetic). -/
  succ : V → V
  /-- `- 1` on values of the type. -/
  pred : V → V
  /-- `fetch_add(1, order)` on the value `v`: `(returned, post-state)`. -/
  fetchAdd1 : MemoryOrder → V → V × V
  /-- `fetch_sub(1, order)` on the value `v`. -/
  fetchSub1 : MemoryOrder → V → V × V
  /-- `operator++(int)`: `(returned, post-state)`. -/
  postInc : MemoryOrder → V → V × V
  /-- Effects: "Equivalent to `return fetch_add(1);`" -/
  postInc_spec : ∀ o v, postInc o v = fetchAdd1 o v
  /-- `operator--(int)`. -/
  postDec : MemoryOrder → V → V × V
  /-- Effects: "Equivalent to `return fetch_sub(1);`" -/
  postDec_spec : ∀ o v, postDec o v = fetchSub1 o v
  /-- `operator++()`. -/
  preInc : MemoryOrder → V → V × V
  /-- Effects: "Equivalent to `return fetch_add(1) + 1;`": the post-state is
  that of `fetch_add(1)` and the returned value is one more. -/
  preInc_spec : ∀ o v, (preInc o v).2 = (fetchAdd1 o v).2 ∧ (preInc o v).1 = succ (fetchAdd1 o v).1
  /-- `operator--()`. -/
  preDec : MemoryOrder → V → V × V
  /-- Effects: "Equivalent to `return fetch_sub(1) - 1;`". -/
  preDec_spec : ∀ o v, (preDec o v).2 = (fetchSub1 o v).2 ∧ (preDec o v).1 = pred (fetchSub1 o v).1

/-- [atomics.types.memop], Constraints: "For the `volatile` overload of this
function, `is_always_lock_free` is `true`." A program using a `volatile`
overload of these operators conforms if and only if the type is always
lock-free. -/
theorem IncDecOps.volatileConstraint (a : IncDecOps V R) {m : Member}
    (_hm : m ∈ [Member.postInc, .postDec, .preInc, .preDec]) {o : Overload}
    (_ho : o ∈ ((memopSynopsis.lookup m).getD [])) (_hv : o.volatile = true) :
    (a.volatileAllowed).holds ↔ a.isAlwaysLockFree = true := Iff.rfl

/-- Every member listed in [atomics.types.memop] has a `volatile` overload, so
the constraint applies to each of them. -/
theorem IncDecOps.volatileConstraint_applies (_a : IncDecOps V R) (m : Member)
    (hm : m ∈ [Member.postInc, .postDec, .preInc, .preDec]) :
    ∃ o ∈ ((memopSynopsis.lookup m).getD []), o.volatile = true ∧ o.constexpr = false := by
  rw [memopSynopsis_lookup m hm]
  exact ⟨⟨true, false, true, false⟩, by decide, rfl, rfl⟩

/-- The post-increment returns the old value: `fetch_add(1)` returns "the value
pointed to by `this` immediately before the effects", so the prefix form returns
that value plus one. -/
theorem IncDecOps.preInc_returns_succ (a : IncDecOps V R) (o : MemoryOrder) (v : V)
    (h : (a.fetchAdd1 o v).1 = v) : (a.preInc o v).1 = a.succ v := by
  rw [(a.preInc_spec o v).2, h]

/-! ## Non-member functions ([atomics.nonmembers]) -/

/-- The member function names matched by the patterns `atomic_{f}` and
`atomic_{f}_explicit` ([atomics.flag], [atomics.types.operations],
[atomics.types.int], [atomics.types.pointer]). -/
inductive AtomicF where
  | isLockFree
  | load
  | store
  | exchange
  | compareExchangeWeak
  | compareExchangeStrong
  | wait
  | notifyOne
  | notifyAll
  | fetchAdd
  | fetchSub
  | fetchMax
  | fetchMin
  | storeAdd
  | storeSub
  | storeMax
  | storeMin
  deriving Repr, DecidableEq, Inhabited

/-- The member name `f`. -/
def AtomicF.name : AtomicF → String
  | .isLockFree => "is_lock_free"
  | .load => "load"
  | .store => "store"
  | .exchange => "exchange"
  | .compareExchangeWeak => "compare_exchange_weak"
  | .compareExchangeStrong => "compare_exchange_strong"
  | .wait => "wait"
  | .notifyOne => "notify_one"
  | .notifyAll => "notify_all"
  | .fetchAdd => "fetch_add" | .fetchSub => "fetch_sub"
  | .fetchMax => "fetch_max" | .fetchMin => "fetch_min"
  | .storeAdd => "store_add" | .storeSub => "store_sub"
  | .storeMax => "store_max" | .storeMin => "store_min"

/-- The non-member function template name. -/
def atomicName (f : AtomicF) (explicit : Bool) : String :=
  "atomic_" ++ f.name ++ (if explicit then "_explicit" else "")

/-- The parameters of a non-member function: the first parameter is the object
expression (dereferenced when it is a `value_type*`), the remaining ones are
the arguments of the member call, in order; the `_explicit` forms take the
`memory_order` arguments. -/
inductive NonMemberParam where
  /-- The object expression. -/
  | object
  /-- A forwarded argument, by position. -/
  | arg (i : Nat)
  /-- A `memory_order` argument (only for `_explicit` forms). -/
  | order (i : Nat)
  deriving Repr, DecidableEq

/-- Number of parameters of the non-member function. -/
def AtomicF.arity (f : AtomicF) (explicit : Bool) : Nat :=
  let n := match f with
    | .isLockFree | .notifyOne | .notifyAll => 1
    | .load | .wait => 2
    | .store | .exchange | .fetchAdd | .fetchSub | .fetchMax | .fetchMin
    | .storeAdd | .storeSub | .storeMax | .storeMin => 3
    | .compareExchangeWeak | .compareExchangeStrong => 4
  n + (if explicit then (match f with | .compareExchangeWeak | .compareExchangeStrong => 2 | _ => 1) else 0)

/-- The parameters of the non-member function. -/
def AtomicF.params (f : AtomicF) (explicit : Bool) : List NonMemberParam :=
  let n := (match f with
    | .isLockFree | .notifyOne | .notifyAll => 0
    | .load | .wait => 1
    | .store | .exchange | .fetchAdd | .fetchSub | .fetchMax | .fetchMin
    | .storeAdd | .storeSub | .storeMax | .storeMin => 2
    | .compareExchangeWeak | .compareExchangeStrong => 3)
  [NonMemberParam.object] ++ (List.range n).map NonMemberParam.arg ++
    (if explicit then (List.range ((match f with | .compareExchangeWeak | .compareExchangeStrong => 2 | _ => 1))).map NonMemberParam.order else [])

theorem AtomicF.params_length (f : AtomicF) (explicit : Bool) :
    (f.params explicit).length = f.arity explicit := by
  cases f <;> cases explicit <;> simp [AtomicF.params, AtomicF.arity, List.length_range, List.length_append]

/-- The first parameter is the object expression. -/
theorem AtomicF.params_object (f : AtomicF) (explicit : Bool) :
    (f.params explicit).head? = some NonMemberParam.object := by
  cases f <;> cases explicit <;> simp [AtomicF.params]

/-- "An argument for a parameter of type `atomic<T>::value_type*` is
dereferenced when passed to the member function call." -/
def NonMemberParam.deref : NonMemberParam → Bool
  | .object => true
  | _ => false

/-- [atomics.nonmembers]/1: "A non-member function template whose name matches
the pattern `atomic_{f}` or the pattern `atomic_{f}_explicit` invokes the member
function `f`, with the value of the first parameter as the object expression
and the values of the remaining parameters (if any) as the arguments of the
member function call, in order." The call `atomic_f(obj, a₁, …)` is well-formed
and means `obj.f(a₁, …)` when that member exists; otherwise the program is
ill-formed. -/
structure NonMemberCall (f : AtomicF) (explicit : Bool) where
  /-- Whether the specialization has the member `f` (with the matching
  arguments). -/
  hasMember : Bool
  /-- The object expression (the value of the first parameter, dereferenced
  when it is a `value_type*`). -/
  objectDeref : Bool
  /-- The arguments of the member call, in order. -/
  args : List NonMemberParam

/-- Conformance of the non-member call: well-formed when the member function
exists, ill-formed otherwise ("If no such member function exists, the program is
ill-formed"). -/
def NonMemberCall.conformance (c : NonMemberCall f explicit) : CppStd.Conformance :=
  if c.hasMember then .wellFormed else .illFormed

theorem NonMemberCall.conformance_illFormed_iff {c : NonMemberCall f explicit} :
    c.conformance = .illFormed ↔ c.hasMember = false := by
  simp [NonMemberCall.conformance]

/-- All member names matched by the patterns. -/
def AtomicF.all : List AtomicF :=
  [.isLockFree, .load, .store, .exchange, .compareExchangeWeak, .compareExchangeStrong, .wait,
   .notifyOne, .notifyAll, .fetchAdd, .fetchSub, .fetchMax, .fetchMin,
   .storeAdd, .storeSub, .storeMax, .storeMin]

/-- [atomics.nonmembers]/2 (Note): "The non-member functions enable programmers
to write code that can be compiled as either C or C++, for example in a shared
header file." -/
def nonMemberNames : List String :=
  (AtomicF.all).flatMap (fun f => [atomicName f false, atomicName f true])

theorem AtomicF.mem_all (f : AtomicF) : f ∈ AtomicF.all := by cases f <;> decide

/-- Every non-member name matches the pattern `atomic_{f}` or
`atomic_{f}_explicit` for exactly one member name. -/
theorem atomicName_injective (f g : AtomicF) (e1 e2 : Bool) (h : atomicName f e1 = atomicName g e2) :
    f = g ∧ e1 = e2 := by
  cases f <;> cases g <;> cases e1 <;> cases e2 <;> simp_all [atomicName, AtomicF.name]

/-! ## Checks -/

example : atomicName .load false = "atomic_load" := by decide
example : atomicName .load true = "atomic_load_explicit" := by decide
example : atomicName .compareExchangeWeak true = "atomic_compare_exchange_weak_explicit" := by decide
example : (AtomicF.compareExchangeWeak.params true) = [.object, .arg 0, .arg 1, .arg 2, .order 0, .order 1] := by decide
example : (AtomicF.load.params false) = [.object, .arg 0] := by decide
example : (AtomicF.isLockFree.params false) = [.object] := by decide
example : NonMemberParam.deref .object = true := by decide
example : atomicName .fetchAdd false = "atomic_fetch_add" := by decide

end CppStd.Threads.Part03

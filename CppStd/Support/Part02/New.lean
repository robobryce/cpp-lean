import CppStd.Core

/-!
# [support.dynamic] Dynamic memory management

The library allocation and deallocation functions ([new.delete]) are modelled
over an abstract store `σ`: an *attempt* either succeeds with an address or
fails, a *handler* ([new.handler]) either returns, throws or never returns, and
the default behaviour is the loop of [new.delete.single]/3, given both as an
inductive relation and as a fuel-bounded executable function.
-/

namespace CppStd.Support.Part02

/-! ## [support.dynamic.general] General -/

/-- The value of a `void*` argument or result ([basic.compound]): `none` is a
null pointer value and `some a` represents the address `a` of a byte in
memory. -/
abbrev PtrValue := Option Nat

/-- `std::align_val_t`, an enumeration type with underlying type `size_t`
([new.syn]). Only its value matters here. -/
structure AlignVal where
  /-- The integer value of the enumerator. -/
  val : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The arguments of an allocation function ([new.delete.single]/1): the
`size` argument and, for the forms that take one, the `alignment` argument. -/
structure AllocRequest where
  /-- `size`. -/
  size : Nat
  /-- `alignment`, absent for the non-aligned forms. -/
  alignment : Option AlignVal
  deriving Repr, DecidableEq, Inhabited

/-- A block of storage allocated by a call to an allocation function. -/
structure Block where
  /-- Address of the first byte of the block; never a null pointer. -/
  addr : Nat
  /-- The request the block was allocated for. -/
  req : AllocRequest
  /-- Allocated by an array form (`operator new[]`). -/
  array : Bool
  deriving Repr, DecidableEq

/-- The implementation-defined and [basic.stc.dynamic]-owned facts that
[support.dynamic] relies on. -/
structure AllocImpl where
  /-- Whether an integer is a *valid alignment value* ([basic.stc.dynamic]/2,
  [basic.align]). -/
  validAlignment : Nat → Bool
  /-- Storage at address `p` is suitably aligned for a request
  ([basic.stc.dynamic]/2). -/
  suitablyAligned : AllocRequest → Nat → Prop
  /-- [new.delete.general]/2: whether, on a freestanding implementation, the
  default versions of the replaceable global allocation functions satisfy the
  required behaviors of [new.delete.single] and [new.delete.array]
  (implementation-defined). -/
  freestandingDefaultsSatisfy : Bool
  /-- Whether the implementation is hosted ([intro.compliance]). -/
  hosted : Bool

/-- [new.delete.general]/1: if the `alignment` argument passed to any of these
functions is not a valid alignment value, the behavior is undefined; otherwise
it is defined (as specified by [basic.stc.dynamic]). -/
def alignmentArgumentBehavior (I : AllocImpl) (a : AlignVal) : CppStd.BehaviorClass :=
  if I.validAlignment a.val then .defined else .undefined

/-- [new.delete.general]/2: the defaults satisfy the required behaviors unless
the implementation is freestanding, where it is implementation-defined. -/
def defaultsSatisfyRequiredBehavior (I : AllocImpl) : CppStd.BehaviorClass :=
  if I.hosted then .defined else .implementationDefined

/-- [support.dynamic.general]/1: the header `<new>` defines functions that
manage the allocation of dynamic storage, and components for reporting storage
management errors ([alloc.errors]). -/
inductive NewHeaderComponent where
  /-- A storage allocation or deallocation function ([new.delete]). -/
  | allocationFunction
  /-- A storage management error type (`bad_alloc`, `bad_array_new_length`). -/
  | errorComponent
  /-- Global `operator new` control (`align_val_t`, `nothrow_t`, `new_handler`,
  `set_new_handler`, `get_new_handler`, `destroying_delete_t`). -/
  | allocationControl
  /-- The pointer optimization barrier (`std::launder`, [ptr.launder]). -/
  | pointerBarrier
  /-- The hardware interference sizes ([hardware.interference]). -/
  | interferenceSize
  deriving Repr, DecidableEq, Inhabited

/-! ## [new.syn] Header `<new>` synopsis -/

/-- Which of the four allocation/deallocation operators a synopsis entry
declares. -/
inductive OpKind where
  /-- `operator new`. -/
  | newOp
  /-- `operator new[]`. -/
  | newArray
  /-- `operator delete`. -/
  | deleteOp
  /-- `operator delete[]`. -/
  | deleteArray
  deriving Repr, DecidableEq, Inhabited

/-- The parameter list of an allocation/deallocation function, up to the
operator kind. -/
inductive OpForm where
  /-- `(size)` / `(ptr)`. -/
  | plain
  /-- `(size, alignment)`. -/
  | aligned
  /-- `(size, nothrow)`. -/
  | nothrow
  /-- `(size, alignment, nothrow)`. -/
  | alignedNothrow
  /-- `(ptr, size)`. -/
  | sized
  /-- `(ptr, size, alignment)`. -/
  | sizedAligned
  /-- `(size, ptr)` / `(ptr, ptr)`; the non-allocating forms. -/
  | placement
  /-- `(ptr, nothrow)`. -/
  | nothrowDelete
  /-- `(ptr, alignment, nothrow)`. -/
  | alignedNothrowDelete
  deriving Repr, DecidableEq, Inhabited

/-- One `operator new`/`operator delete` declaration of the synopsis. -/
structure OpSignature where
  kind : OpKind
  form : OpForm
  /-- Whether the declaration is `noexcept`. -/
  noexcept : Bool
  /-- Whether the declaration is `constexpr`. -/
  constexpr : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The 24 allocation and deallocation declarations of [new.syn], in order. -/
def newSynopsis : List OpSignature :=
  [.mk .newOp .plain false false, .mk .newOp .aligned false false,
    .mk .newOp .nothrow true false, .mk .newOp .alignedNothrow true false,
    .mk .deleteOp .plain true false, .mk .deleteOp .sized true false,
    .mk .deleteOp .aligned true false, .mk .deleteOp .sizedAligned true false,
    .mk .deleteOp .nothrowDelete true false, .mk .deleteOp .alignedNothrowDelete true false,
    .mk .newArray .plain false false, .mk .newArray .aligned false false,
    .mk .newArray .nothrow true false, .mk .newArray .alignedNothrow true false,
    .mk .deleteArray .plain true false, .mk .deleteArray .sized true false,
    .mk .deleteArray .aligned true false, .mk .deleteArray .sizedAligned true false,
    .mk .deleteArray .nothrowDelete true false, .mk .deleteArray .alignedNothrowDelete true false,
    .mk .newOp .placement true true, .mk .newArray .placement true true,
    .mk .deleteOp .placement true true, .mk .deleteArray .placement true true]

#guard newSynopsis.length == 24

/-- [new.syn]: a non-allocating (placement) form. -/
def OpSignature.isPlacement (s : OpSignature) : Bool := s.form == .placement

/-- [new.syn]: an allocation function (`operator new` / `operator new[]`). -/
def OpSignature.isAllocation (s : OpSignature) : Bool := s.kind == .newOp || s.kind == .newArray

/-- [new.syn]: a deallocation function (`operator delete` / `operator delete[]`). -/
def OpSignature.isDeallocation (s : OpSignature) : Bool := s.kind == .deleteOp || s.kind == .deleteArray

/-- [new.syn]: an array form. -/
def OpSignature.isArray (s : OpSignature) : Bool := s.kind == .newArray || s.kind == .deleteArray

/-- [new.syn]: a form with an `alignment` parameter. -/
def OpSignature.isAligned (s : OpSignature) : Bool :=
  s.form == .aligned || s.form == .alignedNothrow || s.form == .sizedAligned ||
    s.form == .alignedNothrowDelete

/-- [new.delete.single]/4, /9, /16, /21, [new.delete.array]/4, /8, /13, /18
(Remarks): "This function is replaceable ([term.replaceable.function])". The
placement forms are reserved instead ([new.delete.placement]/1). -/
def OpSignature.isReplaceable (s : OpSignature) : Bool := !s.isPlacement

/-- [new.syn]: a form that reports failure by returning a null pointer
rather than throwing (`nothrow` forms). -/
def OpSignature.isNothrow (s : OpSignature) : Bool :=
  s.form == .nothrow || s.form == .alignedNothrow || s.form == .nothrowDelete ||
    s.form == .alignedNothrowDelete

/- [new.syn]: exactly the allocation and deallocation functions are declared
`noexcept`; the throwing allocation functions are not. -/
#guard (newSynopsis.filter fun s => s.isAllocation && s.isNothrow).all fun s => s.noexcept
#guard (newSynopsis.filter fun s => s.isAllocation && !s.isNothrow && !s.isPlacement).all fun s => !s.noexcept
#guard (newSynopsis.filter OpSignature.isDeallocation).all fun s => s.noexcept
#guard (newSynopsis.filter OpSignature.isPlacement).all fun s => s.constexpr && s.noexcept
#guard (newSynopsis.filter fun s => !s.isPlacement).all fun s => !s.constexpr

/- Exactly the 20 non-placement functions are replaceable. -/
#guard (newSynopsis.filter OpSignature.isReplaceable).length == 20
#guard (newSynopsis.filter (fun s => !s.isReplaceable)) == newSynopsis.filter OpSignature.isPlacement

/-- [support.dynamic.general]/1: each allocation/deallocation declaration of
the synopsis is a storage management function. -/
def NewHeaderComponent.ofSignature : OpSignature → NewHeaderComponent := fun _ => .allocationFunction

/-- [support.dynamic.general]/1: the kinds of component the header `<new>`
defines: storage management functions and components for reporting storage
management errors, plus the global `operator new` control, the pointer
optimization barrier and the hardware interference sizes. -/
def newHeaderComponents : List NewHeaderComponent :=
  [.allocationFunction, .errorComponent, .allocationControl, .pointerBarrier, .interferenceSize]

#guard newHeaderComponents.length == 5
#guard (newSynopsis.map NewHeaderComponent.ofSignature).all (· == .allocationFunction)

/-! ## [new.delete.general] General -/

/-- [new.delete.general]/1: the provisions of [basic.stc.dynamic] apply to the
library versions of `operator new` and `operator delete` except where
otherwise specified; the placement forms are the exception
([new.delete.placement]/1). -/
def basicStcDynamicApplies (s : OpSignature) : Prop := s.isPlacement = false

/-! ## [new.delete.single], [new.delete.array]: allocation -/

/-- The result of calling an allocation or deallocation function. -/
inductive CallResult (σ : Type) where
  /-- Returns a non-null pointer to a block of storage. -/
  | block (b : Block) (σ' : σ)
  /-- Returns a null pointer (nothrow forms). -/
  | null (σ' : σ)
  /-- Throws `bad_alloc`. -/
  | throwsBadAlloc (σ' : σ)
  /-- A called handler function does not return. -/
  | doesNotReturn
  deriving Repr

/-- Whether a call returned a null pointer ([new.delete.single]/6). -/
def CallResult.isNull : CallResult σ → Bool
  | .null _ => true
  | _ => false

/-- The result of one attempt to allocate: success with an address and updated
store, or failure. -/
abbrev Attempt (σ : Type) := σ → AllocRequest → Option (Nat × σ)

/-- The outcome of calling a `new_handler` function ([new.handler]/2): it
makes more storage available and returns, throws `bad_alloc` (or a class
derived from it), or terminates execution without returning. -/
inductive HandlerStep (σ : Type) where
  /-- Made more storage available, then returned. -/
  | returned (σ' : σ)
  /-- Throws an exception of type `bad_alloc` or a class derived from it. -/
  | throwsBadAlloc
  /-- Terminates execution without returning to the caller. -/
  | doesNotReturn
  deriving Repr

/-- A handler function: `std::new_handler`. -/
abbrev Handler (σ : Type) := σ → HandlerStep σ

/-- [new.delete.single]/3, second bullet: a null `new_handler` makes the
allocation function throw `bad_alloc` when an attempt fails. -/
def nullHandler (σ : Type) : Handler σ := fun _ => .throwsBadAlloc

/-- The handler used by the default allocation loop: the current
`new_handler`, a null pointer meaning `nullHandler`. -/
def currentHandler (σ : Type) (h : Option (Handler σ)) : Handler σ :=
  h.getD (nullHandler σ)

/-- [new.delete.single]/3: the default allocation function, as a relation
between the store before and after the call and the result. -/
inductive DefaultAlloc {σ : Type} (attempt : Attempt σ) (handler : Handler σ)
    (req : AllocRequest) (array : Bool) : σ → CallResult σ → Prop where
  /-- The attempt succeeds: returns a pointer to the allocated storage. -/
  | success {s s' : σ} (a : attempt s req = some (p, s')) :
      DefaultAlloc attempt handler req array s (.block ⟨p, req, array⟩ s')
  /-- The attempt fails and the current `new_handler` is a null pointer
  value: throws `bad_alloc`. -/
  | noHandler {s : σ} (a : attempt s req = none) (h : handler s = .throwsBadAlloc) :
      DefaultAlloc attempt handler req array s (.throwsBadAlloc s)
  /-- The attempt fails and the handler returns: the loop repeats. -/
  | handlerReturns {s s' : σ} {r} (a : attempt s req = none) (h : handler s = .returned s')
      (rest : DefaultAlloc attempt handler req array s' r) :
      DefaultAlloc attempt handler req array s r
  /-- The attempt fails and the handler does not return: the loop
  terminates without a result. -/
  | handlerStops {s : σ} (a : attempt s req = none) (h : handler s = .doesNotReturn) :
      DefaultAlloc attempt handler req array s .doesNotReturn

/-- [new.delete.single]/3: the same loop as a fuel-bounded executable function;
`.unterminated` means the loop was still repeating (handler returning, every
attempt failing) after `fuel` iterations. -/
def defaultAllocLoop (attempt : Attempt σ) (handler : Handler σ)
    (req : AllocRequest) (array : Bool) : Nat → σ → CallResult σ ⊕ σ
  | 0, σ => .inr σ
  | fuel + 1, σ =>
    match attempt σ req with
    | some (p, σ') => .inl (.block ⟨p, req, array⟩ σ')
    | none =>
      match handler σ with
      | .returned σ' => defaultAllocLoop attempt handler req array fuel σ'
      | .throwsBadAlloc => .inl (.throwsBadAlloc σ)
      | .doesNotReturn => .inl .doesNotReturn

variable {σ : Type} (attempt : Attempt σ) (handler : Handler σ) (req : AllocRequest) (array : Bool)

/-- The fuel-bounded loop of [new.delete.single]/3 has at most one result:
whenever it has terminated after `fuel₁` and after `fuel₂` iterations, the
results agree. -/
theorem defaultAllocLoop_unique (fuel₁ : Nat) : ∀ fuel₂ (s : σ) (r₁ r₂ : CallResult σ),
    defaultAllocLoop attempt handler req array fuel₁ s = .inl r₁ →
    defaultAllocLoop attempt handler req array fuel₂ s = .inl r₂ → r₁ = r₂ := by
  induction fuel₁ with
  | zero => intro _ _ _ _ h₁ _; simp [defaultAllocLoop] at h₁
  | succ fuel₁ ih =>
    intro fuel₂ s r₁ r₂ h₁ h₂
    cases fuel₂ with
    | zero => simp [defaultAllocLoop] at h₂
    | succ fuel₂ =>
      simp only [defaultAllocLoop] at h₁ h₂
      generalize ha : attempt s req = o at h₁ h₂
      cases o with
      | some v =>
        obtain ⟨p, s'⟩ := v
        dsimp only at h₁ h₂
        injection h₁ with e₁; injection h₂ with e₂; rw [← e₁, ← e₂]
      | none =>
        dsimp only at h₁ h₂
        generalize hh : handler s = v at h₁ h₂
        cases v with
        | returned s' => exact ih fuel₂ s' r₁ r₂ h₁ h₂
        | throwsBadAlloc => injection h₁ with e₁; injection h₂ with e₂; rw [← e₁, ← e₂]
        | doesNotReturn => injection h₁ with e₁; injection h₂ with e₂; rw [← e₁, ← e₂]

/-- [new.delete.single]/3, last bullet: the loop terminates when an attempt
succeeds or the handler does not return; the executable function agrees with
the relation whenever the loop has terminated. -/
theorem defaultAllocLoop_spec (fuel : Nat) (s : σ) (r : CallResult σ)
    (h : defaultAllocLoop attempt handler req array fuel s = .inl r) :
    DefaultAlloc attempt handler req array s r := by
  induction fuel generalizing s with
  | zero => simp [defaultAllocLoop] at h
  | succ fuel ih =>
    simp only [defaultAllocLoop] at h
    generalize ha : attempt s req = o at h
    cases o with
    | some v =>
      obtain ⟨p, s'⟩ := v
      dsimp only at h
      injection h with e
      subst e
      exact .success ha
    | none =>
      dsimp only at h
      generalize hh : handler s = v at h
      cases v with
      | returned s' => exact .handlerReturns ha hh (ih s' h)
      | throwsBadAlloc => injection h with e; subst e; exact .noHandler ha hh
      | doesNotReturn => injection h with e; subst e; exact .handlerStops ha hh

/-- The relation never produces a result the executable loop cannot produce:
every terminated call is found within some number of iterations. -/
theorem DefaultAlloc.loops (h : DefaultAlloc attempt handler req array s r) :
    ∃ fuel, defaultAllocLoop attempt handler req array fuel s = .inl r := by
  induction h with
  | success a => exact ⟨1, by simp [defaultAllocLoop, a]⟩
  | noHandler a h => exact ⟨1, by simp [defaultAllocLoop, a, h]⟩
  | handlerReturns a h _ ih => obtain ⟨fuel, hf⟩ := ih; exact ⟨fuel + 1, by simp [defaultAllocLoop, a, h, hf]⟩
  | handlerStops a h => exact ⟨1, by simp [defaultAllocLoop, a, h]⟩

/-- The loop of [new.delete.single]/3 is deterministic: the store and the
request determine the result. -/
theorem DefaultAlloc.deterministic {s : σ} {r₁ r₂ : CallResult σ}
    (h₁ : DefaultAlloc attempt handler req array s r₁)
    (h₂ : DefaultAlloc attempt handler req array s r₂) : r₁ = r₂ := by
  obtain ⟨f₁, hf₁⟩ := h₁.loops
  obtain ⟨f₂, hf₂⟩ := h₂.loops
  exact defaultAllocLoop_unique attempt handler req array f₁ f₂ s r₁ r₂ hf₁ hf₂

/-- [new.delete.single]/2 (Required): a throwing allocation function returns a
non-null pointer to suitably aligned storage for the request, or throws
`bad_alloc` — or, per /3, does not return because a handler terminated
execution. -/
def AllocationRequired (I : AllocImpl) (array : Bool) (f : σ → AllocRequest → CallResult σ) : Prop :=
  ∀ s req r, f s req = r → (∀ b s', r = .block b s' → b.addr ≠ 0 ∧ b.req = req ∧ b.array = array ∧
      I.suitablyAligned req b.addr) ∧
    ((∃ b s', r = .block b s') ∨ (∃ s', r = .throwsBadAlloc s') ∨ r = .doesNotReturn)

/-- [new.delete.single]/6 (Required, nothrow forms): return a non-null pointer
to suitably aligned storage or else a null pointer. -/
def NothrowAllocationRequired (I : AllocImpl) (array : Bool) (f : σ → AllocRequest → CallResult σ) : Prop :=
  ∀ s req r, f s req = r → (∀ b s', r = .block b s' → b.addr ≠ 0 ∧ b.req = req ∧ b.array = array ∧
      I.suitablyAligned req b.addr) ∧
    (∀ s', r ≠ .throwsBadAlloc s') ∧ r ≠ .doesNotReturn

/-- [new.delete.single]/1: the allocation functions called by a new-expression
for `size` bytes: the aligned form for a type with new-extended alignment,
the plain form otherwise. -/
def calledByNewExpression (newExtendedAlignment : Bool) (array : Bool) : List OpSignature :=
  let aligned := newExtendedAlignment
  newSynopsis.filter fun s =>
    s.isAllocation && !s.isNothrow && !s.isPlacement && s.isArray == array && s.isAligned == aligned

#guard calledByNewExpression false false == [.mk .newOp .plain false false]
#guard calledByNewExpression true false == [.mk .newOp .aligned false false]
#guard calledByNewExpression false true == [.mk .newArray .plain false false]
#guard calledByNewExpression true true == [.mk .newArray .aligned false false]

/-- [new.delete.single]/5: the nothrow forms are called by a placement version
of a new-expression that prefers a null pointer result over a `bad_alloc`
exception. -/
def calledByNothrowNewExpression (newExtendedAlignment : Bool) (array : Bool) : List OpSignature :=
  newSynopsis.filter fun s =>
    s.isAllocation && s.isNothrow && !s.isPlacement && s.isArray == array &&
      s.isAligned == newExtendedAlignment

#guard calledByNothrowNewExpression false false == [.mk .newOp .nothrow true false]
#guard calledByNothrowNewExpression true true == [.mk .newArray .alignedNothrow true false]

/-- [new.delete.single]/7 (Default, nothrow forms): call the corresponding
non-placement function and return its result if it returns normally,
otherwise a null pointer. -/
def nothrowDefault (f : σ → AllocRequest → CallResult σ) (_s : σ) (req : AllocRequest) :
    σ → CallResult σ :=
  fun s => match f s req with
    | .block b _ => .block b s
    | .null s' => .null s'
    | .throwsBadAlloc _ => .null s
    | .doesNotReturn => .doesNotReturn

/- [new.delete.single]/8 example: `new T` throws `bad_alloc` if it fails,
`new(nothrow) T` returns `nullptr`. -/
#guard (let f : Unit → AllocRequest → CallResult Unit := fun _ _ => .throwsBadAlloc ()
        (nothrowDefault f () { size := 1, alignment := none } ()).isNull = true)

/-- [new.delete.single]/3: the default loop satisfies the Required behavior
/2 whenever every successful attempt yields a non-null, suitably aligned
address (which is what [basic.stc.dynamic] demands of the attempt). -/
theorem DefaultAlloc.required (I : AllocImpl)
    (attempt_ok : ∀ s req p s', attempt s req = some (p, s') → p ≠ 0 ∧ I.suitablyAligned req p)
    {s : σ} {r : CallResult σ} (h : DefaultAlloc attempt handler req array s r) :
    ((∃ b s', r = .block b s') ∨ (∃ s', r = .throwsBadAlloc s') ∨ r = .doesNotReturn) ∧
    ∀ b s', r = .block b s' → b.addr ≠ 0 ∧ b.req = req ∧ b.array = array ∧ I.suitablyAligned req b.addr := by
  induction h with
  | success a =>
    obtain ⟨hp, hal⟩ := attempt_ok _ _ _ _ a
    refine ⟨Or.inl ⟨_, _, rfl⟩, ?_⟩
    intro b s'' hb; injection hb with e _; subst e; exact ⟨hp, rfl, rfl, hal⟩
  | noHandler _ _ => exact ⟨Or.inr (Or.inl ⟨_, rfl⟩), by intro b s'' hb; cases hb⟩
  | handlerReturns _ _ _ ih => exact ih
  | handlerStops _ _ => exact ⟨Or.inr (Or.inr rfl), by intro b s'' hb; cases hb⟩

/-! ## [new.delete.single], [new.delete.array]: deallocation -/

/-- The heap: the blocks allocated by earlier calls to allocation functions
that have not been invalidated by an intervening deallocation. -/
abbrev Heap := List Block

/-- A block is live if some live block has address `p`. -/
def Heap.live (h : Heap) (p : PtrValue) : Prop := ∃ b, b ∈ h ∧ some b.addr = p

/-- Invariant: live blocks have non-null addresses. -/
def Heap.ok (h : Heap) : Prop := ∀ b ∈ h, b.addr ≠ 0

/-- [new.delete.single]/10–11 (Preconditions on `ptr`): `ptr` is a null
pointer, or the address of a live block allocated by the single-object (or
array) form without an `alignment` argument if none is given, with the same
`alignment` argument if one is given, and with the same `size` argument if
one is given. -/
def DeletePrecondition (h : Heap) (array : Bool) (p : PtrValue)
    (alignment : Option AlignVal) (size : Option Nat) : Prop :=
  p = none ∨ ∃ b, b ∈ h ∧ b.array = array ∧ some b.addr = p ∧
    (alignment.isNone → b.req.alignment.isNone) ∧
    (∀ a, alignment = some a → b.req.alignment = some a) ∧
    (∀ n, size = some n → b.req.size = n)

/-- [new.delete.single]/12 (Effects): the deallocation functions render the
value of `ptr` invalid. -/
def renderInvalid (h : Heap) (p : PtrValue) : Heap := h.filter fun b => some b.addr ≠ p

/-- [new.delete.single]/15 (Default): if `ptr` is null, does nothing;
otherwise reclaims the storage allocated by the earlier call. -/
def defaultDelete (h : Heap) (p : PtrValue) : Heap :=
  if p = none then h else renderInvalid h p

/-- [new.delete.single]/14 (Default): the functions that have a `size`
parameter forward their other parameters to the corresponding function
without a `size` parameter. -/
def defaultSizedDelete (h : Heap) (p : PtrValue) (_size : Option Nat) (alignment : Option AlignVal) :
    Heap :=
  match alignment with
  | none => defaultDelete h p
  | some _ => defaultDelete h p

theorem renderInvalid_not_live (h : Heap) (p : PtrValue) : ¬ (renderInvalid h p).live p := by
  intro ⟨_, hb, ha⟩
  simp only [renderInvalid, List.mem_filter] at hb
  rw [ha] at hb
  exact absurd hb.2 (by simp)

theorem renderInvalid_subset (h : Heap) (p : PtrValue) : ∀ b ∈ renderInvalid h p, b ∈ h :=
  fun _ hb => (List.mem_filter.1 hb).1

/-- Deallocation never creates storage and leaves `ptr` invalid. -/
theorem defaultDelete_spec (h : Heap) (p : PtrValue) (hp : p ≠ none) :
    ∀ b', b' ∈ defaultDelete h p → b' ∈ h ∧ some b'.addr ≠ p := by
  intro b hb
  simp only [defaultDelete, hp, ite_false, renderInvalid, List.mem_filter] at hb
  rw [decide_eq_true_eq] at hb
  exact ⟨hb.1, fun hba => hb.2 hba⟩

/-- [new.delete.single]/13 (Required): a call to `operator delete` with a
`size` parameter may be changed to a call to the corresponding function
without a `size` parameter, without affecting memory allocation: the default
sized form is exactly the default unsized form. -/
theorem defaultSizedDelete_eq (h : Heap) (p : PtrValue) (size : Option Nat) (a : AlignVal) :
    defaultSizedDelete h p size (some a) = defaultDelete h p := rfl

/-- [new.delete.single]/13 (Required) for arbitrary implementations: the
sized form is a call to the unsized form. -/
def SizedMayBeChanged (unsized : Heap → PtrValue → Heap)
    (sized : Heap → PtrValue → Nat → Heap) : Prop := ∀ h p n, sized h p n = unsized h p

/-- [new.delete.single]/16 (Remarks): whether and when reclaimed storage is
allocated again by a subsequent allocation is unspecified. -/
def reclaimedStorageReuse : CppStd.BehaviorClass := .unspecified

/-- The replacement `operator delete` functions a program defines. -/
structure DeleteReplacements where
  /-- The program defines a replacement without a `size` parameter. -/
  unsized : Bool
  /-- The program defines a replacement with a `size` parameter. -/
  sized : Bool
  deriving Repr, DecidableEq

/-- [new.delete.single]/16 (Remarks): if a replacement with a `size` parameter
is defined, the program shall also define the version without it
(ill-formed otherwise); the converse is only recommended. -/
def DeleteReplacements.conformance (r : DeleteReplacements) : CppStd.Conformance :=
  if r.sized && !r.unsized then .illFormed else .wellFormed

/-- [new.delete.single]/16: the program should also define the sized version
when it defines the unsized one. -/
def DeleteReplacements.recommended (r : DeleteReplacements) : Prop := r.unsized = true → r.sized = true

#guard ({ unsized := false, sized := false } : DeleteReplacements).conformance = .wellFormed
#guard ({ unsized := true, sized := false } : DeleteReplacements).conformance = .wellFormed
#guard ({ unsized := false, sized := true } : DeleteReplacements).conformance = .illFormed
example : ¬ ({ unsized := true, sized := false } : DeleteReplacements).recommended := by
  intro h; exact absurd (h rfl) (by decide)

/-- [new.delete.single]/17–21: the nothrow `operator delete` functions are
called by the implementation when the constructor invoked from a nothrow
placement new-expression throws; their default behavior calls the
corresponding non-nothrow function. -/
def nothrowDeleteDefault (h : Heap) (p : PtrValue) (alignment : Option AlignVal) : Heap :=
  defaultSizedDelete h p none alignment

theorem nothrowDeleteDefault_eq (h : Heap) (p : PtrValue) (a : AlignVal) :
    nothrowDeleteDefault h p (some a) = defaultDelete h p := rfl

/-- [new.delete.array]/1 footnote: the array form of a new-expression may
increase the `size` argument to obtain space for supplemental information. -/
def arrayNewSize (elements : Nat) (elementSize : Nat) (supplemental : Nat) : Nat :=
  elements * elementSize + supplemental

theorem arrayNewSize_ge (elements elementSize supplemental : Nat) :
    elements * elementSize ≤ arrayNewSize elements elementSize supplemental :=
  Nat.le_add_right _ _

/-- [new.delete.array]/5 (Default): the array forms without a `size` parameter
forward their parameters to the corresponding single-object function. -/
def defaultArrayDelete (h : Heap) (p : PtrValue) : Heap := defaultDelete h p

/-! ## [new.delete.placement] Non-allocating forms -/

/-- [new.delete.placement]/2–3: `operator new(size, ptr)` returns `ptr` and
intentionally performs no other action. -/
def placementNew (_req : AllocRequest) (p : PtrValue) : PtrValue := p

/-- [new.delete.placement]/5–6: `operator new[](size, ptr)` returns `ptr`. -/
def placementNewArray (_req : AllocRequest) (p : PtrValue) : PtrValue := p

/-- [new.delete.placement]/7–8, /9–10: the placement `operator delete`
functions intentionally perform no action. -/
def placementDelete (_p : PtrValue) (_place : PtrValue) : Heap → Heap := id

/-- [new.delete.placement]/1: these functions are reserved; a program that
displaces them is ill-formed ([constraints]); [basic.stc.dynamic] does not
apply to them. -/
def displacesPlacementForms (programDefinesPlacement : Bool) : CppStd.Conformance :=
  if programDefinesPlacement then .illFormed else .wellFormed

/- [new.delete.placement]/4 example: constructing an object at a known
address with `new (place) Something()` uses `placementNew`, which returns
the given address. -/
#guard placementNew { size := 16, alignment := none } (some 4096) == some 4096
#guard placementNewArray { size := 16, alignment := none } (some 4096) == some 4096

/-! ## [new.delete.dataraces] Data races -/

/-- The functions of [new.delete.dataraces]/1 that shall not introduce a data
race. -/
inductive RacyFunction where
  /-- The library versions of `operator new`. -/
  | libraryNew
  /-- User replacement versions of global `operator new`. -/
  | userNew
  /-- `aligned_alloc`, `calloc`, `malloc`. -/
  | cAlloc
  /-- The library versions of `operator delete`. -/
  | libraryDelete
  /-- User replacement versions of `operator delete`. -/
  | userDelete
  /-- `free`. -/
  | free
  /-- `realloc`. -/
  | realloc
  deriving Repr, DecidableEq, Inhabited

/-- A call to one of these functions that allocates or deallocates a
particular unit of storage. -/
structure AllocCall where
  /-- Identity of the call. -/
  id : Nat
  /-- Whether the call allocates or deallocates. -/
  allocates : Bool
  /-- The unit of storage concerned. -/
  storage : Nat
  deriving Repr, DecidableEq

/-- The `happens before` relation of [intro.multithread] among calls. -/
abbrev HappensBefore := Nat → Nat → Prop

/-- A strict total order on calls. -/
structure StrictTotalOrder (r : Nat → Nat → Prop) : Prop where
  /-- Irreflexive. -/
  irrefl : ∀ a, ¬ r a a
  /-- Transitive. -/
  trans : ∀ {a b c}, r a b → r b c → r a c
  /-- Total. -/
  total : ∀ a b, a ≠ b → r a b ∨ r b a

/-- [new.delete.dataraces]/1: none of these functions introduces a data race
([res.on.data.races]); this is a requirement on the implementation, expressed
as a predicate on the implementation's `introducesDataRace`. -/
def NoDataRaces (introducesDataRace : RacyFunction → Prop) : Prop := ∀ f, ¬ introducesDataRace f

/-- [new.delete.dataraces]/1: calls that allocate or deallocate a particular
unit of storage occur in a single total order, and each deallocation call
happens before the next allocation (if any) of that unit in this order. -/
def SingleTotalOrder (hb : HappensBefore) (calls : List AllocCall) : Prop :=
  ∃ r, StrictTotalOrder r ∧
    ∀ d ∈ calls, d.allocates = false → ∀ a ∈ calls, a.allocates = true → a.storage = d.storage →
      r d.id a.id → (∀ c ∈ calls, c.storage = d.storage → c.id ≠ d.id → c.id ≠ a.id →
        r d.id c.id → r c.id a.id → False) →
      hb d.id a.id

/-- A two-call check: deallocation `0` of storage `7` precedes allocation `1`
of storage `7` in the usual order on indices, so it happens before it. -/
example : SingleTotalOrder (fun a b => a < b) [{ id := 0, allocates := false, storage := 7 },
    { id := 1, allocates := true, storage := 7 }] := by
  refine ⟨fun a b => a < b, ⟨fun a => Nat.lt_irrefl a, fun h₁ h₂ => Nat.lt_trans h₁ h₂,
    fun a b h => by
      rcases Nat.lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl h1
      · exact absurd h2 h
      · exact Or.inr h3⟩, ?_⟩
  intro d hd _ a ha _ hst hda _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ha
  rcases hd with rfl | rfl
  · rcases ha with rfl | rfl
    · exact absurd hda (by decide)
    · exact hda
  · rcases ha with rfl | rfl
    · exact absurd hda (by decide)
    · exact absurd hda (by decide)

end CppStd.Support.Part02

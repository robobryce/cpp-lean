import CppStd.Core

/-!
# Shared model for [exec]: expressions, types, completion signatures

The execution control library is specified almost entirely by expression-level
rules of the form "is expression-equivalent to X if X is well-formed, otherwise
Y" and by mandates on the types of results. This file fixes the vocabulary in
which those rules are restated:

* an *expression* computes a `Res α`: `none` when it is ill-formed,
  `some (.error e)` when it throws, `some (.ok a)` otherwise;
* *types* are terms of a small universe `Ty` rich enough for `decay_t`,
  `tuple`, `variant`, function types and the library types named in [exec];
* completion signatures and `MATCHING-SIG`.
-/

namespace CppStd.Exec.Part01

/-! ## Types -/

mutual
/-- A universe of C++ types sufficient for the type computations of [exec].
Packs of types are `TyList` (a mutual, non-nested list) so that type equality
is decidable by derivation. -/
inductive Ty where
  /-- `void` -/
  | void
  /-- `bool` -/
  | bool
  /-- `int`, standing for any scalar type not otherwise named. -/
  | int
  /-- `std::exception_ptr` ([propagate.exception]). -/
  | exceptionPtr
  /-- `std::error_code` ([syserr.errcode]). -/
  | errorCode
  /-- `std::stop_token` ([thread.stoptoken]). -/
  | stopToken
  /-- a type satisfying the `scheduler` concept ([exec.sched]). -/
  | scheduler
  /-- a type satisfying exposition-only concept `simple-allocator`. -/
  | allocator
  /-- a domain tag type ([exec.domain.general]). -/
  | domain
  /-- `forward_progress_guarantee` ([exec.get.fwd.progress]). -/
  | forwardProgressGuarantee
  /-- an awaitable completion adaptor type ([exec.get.await.adapt]). -/
  | awaitAdaptor
  /-- any other type, named by the number of its `CppStd.EntityId`. -/
  | entity (id : Nat)
  /-- pointer to `t` -/
  | pointer (t : Ty)
  /-- array of `t` with optional bound -/
  | array (t : Ty) (bound : Option Nat)
  /-- reference to `t` -/
  | ref (kind : RefKind) (t : Ty)
  /-- `const`-qualified `t` -/
  | const (t : Ty)
  /-- function type `ret(params...)` -/
  | fn (ret : Ty) (params : TyList)
  /-- `tuple<ts...>` ([tuple.tuple]) -/
  | tuple (ts : TyList)
  /-- `variant<ts...>` ([variant.variant]) -/
  | variant (ts : TyList)
  /-- `type_identity_t<t>` ([type.identity] / [meta.trans]) -/
  | typeIdentity (t : Ty)
  deriving Repr, DecidableEq, Inhabited

/-- A pack of types `Ts...`. -/
inductive TyList where
  /-- empty pack -/
  | nil
  /-- `T, Ts...` -/
  | cons (t : Ty) (rest : TyList)
  deriving Repr, DecidableEq, Inhabited
end


/-- A type comparison that is decidable equality. -/
theorem beq_eq_of_decide {α : Type} [DecidableEq α] (a b : α) : (a == b) = true ↔ a = b := by
  simp only [BEq.beq, decide_eq_true_eq]

instance : BEq Ty := ⟨fun a b => decide (a = b)⟩
instance : BEq TyList := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq Ty := ⟨fun h => (beq_eq_of_decide _ _).1 h⟩
instance : LawfulBEq TyList := ⟨fun h => (beq_eq_of_decide _ _).1 h⟩

/-- Conversion to a `List`. -/
def TyList.toList : TyList → List Ty
  | .nil => []
  | .cons t r => t :: r.toList

/-- Conversion from a `List`. -/
def TyList.ofList : List Ty → TyList
  | [] => .nil
  | t :: r => .cons t (ofList r)

@[simp] theorem TyList.toList_ofList : ∀ l : List Ty, (ofList l).toList = l
  | [] => rfl
  | t :: r => by simp only [ofList, toList, toList_ofList]

@[simp] theorem TyList.ofList_toList : ∀ l : TyList, ofList l.toList = l
  | .nil => rfl
  | .cons t r => by simp only [ofList, toList, ofList_toList]

/-- Number of types in a pack. -/
def TyList.length : TyList → Nat
  | .nil => 0
  | .cons _ r => r.length + 1

/-- `sizeof...(Ts) == 0`. -/
def TyList.isEmpty : TyList → Bool
  | .nil => true
  | .cons _ _ => false

/-- `remove_cvref_t` ([meta.trans.unary]) on `Ty`. -/
def Ty.removeCVRef : Ty → Ty
  | .const t => t.removeCVRef
  | .ref _ t => t.removeCVRef
  | t => t

/-- `remove_reference_t` ([meta.unary.prop]) on `Ty`. -/
def Ty.removeReference : Ty → Ty
  | .ref _ t => t
  | t => t

/-- `is_array_v` ([meta.unary.prop]) on `Ty`. -/
def Ty.isArray : Ty → Bool
  | .array .. => true | _ => false

/-- The array-to-pointer and function-to-pointer conversions. -/
@[simp] def Ty.strip (x : Ty) : Ty :=
  match x with
  | .array e _ => .pointer e
  | .fn r ps => .pointer (.fn r ps)
  | t => t

/-- `decay_t` ([meta.unary.prop]): `remove_cvref_t`, then array-to-pointer and
function-to-pointer conversion. -/
def Ty.decay (t : Ty) : Ty := strip t.removeCVRef

theorem Ty.removeCVRef_idem (t : Ty) : t.removeCVRef.removeCVRef = t.removeCVRef := by
  cases t <;> first
    | rfl
    | (simp only [Ty.removeCVRef]; exact removeCVRef_idem _)

/-- Whether `x` is a reference or cv-qualified. -/
def Ty.isRefOrCV : Ty → Bool
  | .ref .. | .const .. => true
  | _ => false

@[simp] theorem Ty.removeCVRef_not_refOrCV (t : Ty) : t.removeCVRef.isRefOrCV = false := by
  cases t <;> first
    | rfl
    | (simp only [Ty.removeCVRef]; exact removeCVRef_not_refOrCV _)

theorem Ty.removeCVRef_strip (x : Ty) (h : x.isRefOrCV = false) : (strip x).removeCVRef = strip x := by
  cases x <;> first
    | rfl
    | (simp [isRefOrCV] at h)

theorem Ty.strip_strip (x : Ty) : strip (strip x) = strip x := by
  cases x <;> first | rfl | rfl

@[simp] theorem Ty.decay_idem (t : Ty) : t.decay.decay = t.decay := by
  simp only [decay]
  rw [removeCVRef_strip _ (removeCVRef_not_refOrCV _), strip_strip]

@[simp] theorem Ty.decay_removeCVRef (t : Ty) : t.removeCVRef.decay = t.decay := by
  simp only [decay]; rw [removeCVRef_idem]

/-- `is_array_v<remove_reference_t<T>>` -/
def Ty.removeReferenceIsArray (t : Ty) : Bool := t.removeReference.isArray

/-- A type is a function type `ret(params...)`. -/
def Ty.isFn : Ty → Bool | .fn .. => true | _ => false

/-- The parameter-type-list of a function type, if any. -/
def Ty.paramsOf : Ty → Option TyList
  | .fn _ ps => some ps | _ => none

/-- The return type of a function type, if any. -/
def Ty.retOf : Ty → Option Ty
  | .fn r _ => some r | _ => none

/-! ## Completion signatures -/

/-- The three completion tags: the unqualified types of the completion
functions ([exec.async.ops]/8). -/
inductive CompletionTag where
  /-- `set_value_t` ([exec.set.value]) -/
  | setValue
  /-- `set_error_t` ([exec.set.error]) -/
  | setError
  /-- `set_stopped_t` ([exec.set.stopped]) -/
  | setStopped
  deriving Repr, DecidableEq, Inhabited

/-- A completion signature `Tag(Args...)` ([exec.async.ops]/12, [exec.cmplsig]). -/
structure CompletionSig where
  tag : CompletionTag
  /-- `Args...` -/
  args : List Ty
  deriving Repr, DecidableEq, Inhabited

/-- The type of a `completion_signatures<Sigs...>` specialization
([exec.cmplsig]); the exposition-only concept `valid-completion-signatures`
([execution.syn]/11) is satisfied exactly by these. -/
structure CompletionSignatures where
  /-- `Sigs...` -/
  sigs : List CompletionSig
  deriving Repr, DecidableEq, Inhabited

/-- `CS().count-of(Tag())`: the number of signatures in `CS` with tag `Tag`. -/
def CompletionSignatures.countOf (cs : CompletionSignatures) (t : CompletionTag) : Nat :=
  (cs.sigs.filter fun s => s.tag == t).length

/-- The signatures of `CS` with tag `t`. -/
def CompletionSignatures.sigsOf (cs : CompletionSignatures) (t : CompletionTag) : List CompletionSig :=
  cs.sigs.filter fun s => s.tag == t

theorem CompletionSignatures.countOf_sigsOf (cs : CompletionSignatures) (t : CompletionTag) :
    cs.countOf t = (cs.sigsOf t).length := rfl

theorem CompletionSignatures.countOf_zero_iff (cs : CompletionSignatures) (t : CompletionTag) :
    cs.countOf t = 0 ↔ cs.sigsOf t = [] := by
  simp [countOf, sigsOf]

/-- [exec.general]/8: `MATCHING-SIG(F1, F2)` is `true` iff
`same_as<R1(Args1&&...), R2(Args2&&...)>` is `true`. The function types carry no
cv-qualifier, ref-qualifier or exception specification, so type equality is
equality of return types and of parameter-type-lists. -/
def matchingSig (f1 f2 : Ty) : Bool :=
  match f1, f2 with
  | .fn r1 ps1, .fn r2 ps2 => (r1 == r2) && (ps1 == ps2)
  | _, _ => false

theorem matchingSig_refl (f : Ty) : f.isFn = true → matchingSig f f = true := by
  cases f with
  | fn r ps => simp [matchingSig, Ty.isFn]
  | _ => simp [Ty.isFn]

theorem matchingSig_symm (f1 f2 : Ty) : matchingSig f1 f2 = true → matchingSig f2 f1 = true := by
  cases f1 with
  | fn r1 ps1 =>
    cases f2 with
    | fn r2 ps2 =>
        intro h
        simp only [matchingSig, Bool.and_eq_true, beq_eq_of_decide] at h
        simp only [matchingSig, Bool.and_eq_true, beq_eq_of_decide]
        constructor <;> simp_all
    | _ => simp [matchingSig]
  | _ => simp [matchingSig]

theorem matchingSig_trans (f1 f2 f3 : Ty) :
    matchingSig f1 f2 = true → matchingSig f2 f3 = true → matchingSig f1 f3 = true := by
  cases f1 with
  | fn r1 ps1 =>
    cases f2 with
    | fn r2 ps2 =>
      cases f3 with
      | fn r3 ps3 =>
          intro h1 h2
          simp only [matchingSig, Bool.and_eq_true, beq_eq_of_decide] at h1 h2
          simp only [matchingSig, Bool.and_eq_true, beq_eq_of_decide]
          constructor <;> simp_all
      | _ => simp [matchingSig]
    | _ => simp [matchingSig]
  | _ => simp [matchingSig]

theorem matchingSig_iff (f1 f2 : Ty) :
    matchingSig f1 f2 = true ↔ ∃ r ps, f1 = .fn r ps ∧ f2 = .fn r ps := by
  cases f1 with
  | fn r1 ps1 =>
    cases f2 with
    | fn r2 ps2 =>
        constructor
        · intro h
          simp only [matchingSig, Bool.and_eq_true, beq_eq_of_decide] at h
          exact ⟨r1, ps1, rfl, by rw [h.1, h.2]⟩
        · intro ⟨r, ps, h1, h2⟩
          simp only [matchingSig, Bool.and_eq_true, beq_eq_of_decide]
          injection h1 with h1a h1b
          injection h2 with h2a h2b
          exact ⟨h1a.trans h2a.symm, h1b.trans h2b.symm⟩
    | _ => simp [matchingSig]
  | _ => simp [matchingSig]

/-- A signature with `t` as its tag and `args` as its arguments. -/
def CompletionSig.mk' (t : CompletionTag) (args : List Ty) : CompletionSig := ⟨t, args⟩

@[simp] theorem CompletionSig.mk'_tag (t : CompletionTag) (args : List Ty) :
    (CompletionSig.mk' t args).tag = t := rfl

@[simp] theorem CompletionSig.mk'_args (t : CompletionTag) (args : List Ty) :
    (CompletionSig.mk' t args).args = args := rfl

/-! ## Execution resources, schedulers, stop tokens, domains -/

/-- An execution resource ([exec.async.ops]/1): a program entity managing
execution agents; it is either valid or invalid. -/
structure Resource where
  /-- identity of the resource -/
  id : Nat
  /-- whether the resource is currently valid -/
  valid : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `forward_progress_guarantee` ([exec.get.fwd.progress]/1). -/
inductive ForwardProgressGuarantee where
  | concurrent
  | parallel
  | weaklyParallel
  deriving Repr, DecidableEq, Inhabited

/-- A stop token ([thread.stoptoken]): whether a stop is possible and whether
it has been requested. -/
structure StopToken where
  /-- `stop_possible()` -/
  stopPossible : Bool
  /-- `stop_requested()` -/
  stopRequested : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `never_stop_token{}` ([thread.stoptoken]/3). -/
def neverStopToken : StopToken := ⟨false, false⟩

/-- The `stoppable_token` concept ([thread.stoptoken]): a token for which a
stop can be requested. -/
def StopToken.stoppable (t : StopToken) : Bool := t.stopPossible

/-- The `unstoppable_token` concept. -/
def StopToken.unstoppable (t : StopToken) : Bool := !t.stopPossible

@[simp] theorem neverStopToken_unstoppable : neverStopToken.unstoppable = true := by
  simp [neverStopToken, StopToken.unstoppable]

/-- An execution domain tag ([exec.domain.general]). -/
inductive DomainTag where
  /-- `default_domain` ([exec.domain.default]) -/
  | defaultDomain
  /-- `indeterminate_domain<Ds...>` ([exec.domain.indeterminate]) with the
  pack `Ds` of domain tag types. -/
  | indeterminate (ds : List Ty)
  /-- a user-defined domain tag, named by the number of its `CppStd.EntityId` -/
  | other (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A scheduler value ([exec.async.ops]/10): an abstraction of an execution
resource. Multiple schedulers can refer to the same resource. A scheduler
answers `get_domain` with its associated domain tag ([exec.sched]) and
`get_forward_progress_guarantee` with the guarantee of its resource
([exec.get.fwd.progress]). -/
structure Scheduler where
  /-- the associated execution resource -/
  resource : Resource
  /-- distinguishes schedulers over the same resource -/
  index : Nat
  /-- the scheduler's answer to `sch.query(get_domain)` -/
  domain : DomainTag := .defaultDomain
  /-- the scheduler's answer to `get_forward_progress_guarantee(sch)` -/
  progress : ForwardProgressGuarantee := .concurrent
  deriving Repr, DecidableEq, Inhabited

/-! ## Query results -/

/-! ## Exceptions, values, and `exception_ptr`

Every exception object is represented by the value it carries:
`std::system_error(ec)` carries an `error_code` ([syserr.syserr]). -/
mutual
  /-- An exception object ([except.throw], [intro.exceptions]). -/
  structure Exception where
    /-- the value of the exception object -/
    payload : Value
    deriving Repr, DecidableEq

  /-- Values of query expressions and of result datums, tagged with their types. -/
  inductive Value where
    /-- a `bool` -/
    | bool (b : Bool)
    /-- a scheduler -/
    | scheduler (s : Scheduler)
    /-- a stop token -/
    | stopToken (t : StopToken)
    /-- an allocator (identified by its type) -/
    | allocator (a : Ty)
    /-- a domain tag value -/
    | domain (d : DomainTag)
    /-- a `forward_progress_guarantee` enumerator -/
    | progress (g : ForwardProgressGuarantee)
    /-- an awaitable completion adaptor (identified by its type) -/
    | awaitAdaptor (a : Ty)
    /-- an `exception_ptr` -/
    | exceptionPtr (ep : ExceptionPtr)
    /-- an `error_code` (identified by its value) -/
    | errorCode (code : Nat)
    /-- an object of any other type, identified by its type -/
    | other (t : Ty)
    deriving Repr, DecidableEq, Inhabited

  /-- `std::exception_ptr` ([propagate.exception]/2): null or a reference to an
  exception object. -/
  inductive ExceptionPtr where
    /-- a null `exception_ptr` -/
    | null
    /-- `make_exception_ptr(e)` -/
    | ptr (e : Exception)
    deriving Repr, DecidableEq, Inhabited
end

/-- Any exception object of a type not otherwise modelled. -/
instance : Inhabited Exception := ⟨⟨.other .void⟩⟩

/-- `std::system_error(ec)` ([syserr.syserr]). -/
def systemError (code : Nat) : Exception := ⟨.errorCode code⟩

/-- `make_exception_ptr(e)` ([propagate.exception]/10). -/
def makeExceptionPtr (e : Exception) : ExceptionPtr := .ptr e

/-- `!ep` is `false` ([propagate.exception]/2.2). -/
def ExceptionPtr.nonNull : ExceptionPtr → Bool
  | .null => false
  | .ptr _ => true

/-- The type of a query result. -/
def Value.typeOf : Value → Ty
  | .bool _ => .bool
  | .scheduler _ => .scheduler
  | .stopToken _ => .stopToken
  | .allocator a => a
  | .domain _ => .domain
  | .progress _ => .forwardProgressGuarantee
  | .awaitAdaptor a => a
  | .exceptionPtr _ => .exceptionPtr
  | .errorCode _ => .errorCode
  | .other t => t

/-- The exception object an `exception_ptr` refers to, if any. -/
def ExceptionPtr.exception? : ExceptionPtr → Option Exception
  | .null => none
  | .ptr e => some e

theorem makeExceptionPtr_exception (e : Exception) : (makeExceptionPtr e).exception? = some e := rfl

theorem ExceptionPtr.exception?_eq_null {ep : ExceptionPtr} : ep.exception? = none ↔ ep = .null := by
  cases ep <;> simp [exception?]

/-! ## Expressions -/

/-- Result of evaluating a subexpression: `none` if ill-formed,
`some (.error e)` if the evaluation exits via an exception, otherwise the
value. -/
abbrev Res (α : Type) := Option (Except Exception α)

/-- `Except` carries no decidable equality in Lean's core; results of
expressions are compared by comparing their outcomes. -/
def exceptDecEq {ε α : Type} [DecidableEq ε] [DecidableEq α] : (a b : Except ε α) → Decidable (a = b)
  | .ok a, .ok b =>
      if h : a = b then isTrue (congrArg Except.ok h)
      else isFalse (fun hcon => by injection hcon with heq; exact h heq)
  | .error e, .error f =>
      if h : e = f then isTrue (congrArg Except.error h)
      else isFalse (fun hcon => by injection hcon with heq; exact h heq)
  | .ok _, .error _ => isFalse (fun h => nomatch h)
  | .error _, .ok _ => isFalse (fun h => nomatch h)

instance DecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  exceptDecEq

namespace Res

/-- A value with no exception. -/
def pure (a : α) : Res α := some (.ok a)
/-- An ill-formed expression. -/
def illFormed : Res α := none
/-- An expression whose evaluation throws `e`. -/
def throws' (e : Exception) : Res α := some (.error e)
/-- Whether the expression is well-formed. -/
def wellFormed : Res α → Bool
  | none => false | _ => true
/-- Whether the evaluation exits via an exception. -/
def exitsWithException : Res α → Bool
  | some (.error _) => true | _ => false
/-- The value, if the expression is well-formed and does not throw. -/
def value? : Res α → Option α
  | some (.ok a) => some a | _ => none
/-- Sequencing: a thrown exception propagates, ill-formedness propagates. -/
def bind (r : Res α) (f : α → Res β) : Res β :=
  match r with
  | some (.ok a) => f a
  | some (.error e) => some (.error e)
  | none => none
/-- "X if X is well-formed, otherwise Y" ([exec.queryable.general]/5 etc.). -/
def orElse (r s : Res α) : Res α := r <|> s
/-- Map a function over the value of a well-formed, non-throwing expression. -/
def map (f : α → β) (r : Res α) : Res β := r.bind (fun a => .pure (f a))

/-- [exec.general]/5: `MANDATE-NOTHROW(expr)` is expression-equivalent to `expr`;
the mandate is `noexcept(expr)` is `true`. -/
def MandateNoThrow (r : Res α) : Prop := r.exitsWithException = false

theorem noThrow_of_pure (a : α) : MandateNoThrow (pure a) := rfl
theorem noThrow_of_illFormed : MandateNoThrow (illFormed : Res α) := rfl
theorem not_noThrow_of_throw (e : Exception) : ¬ MandateNoThrow (throws' e : Res α) := by
  simp [MandateNoThrow, exitsWithException, throws']

@[simp] theorem orElse_self (r : Res α) : r.orElse r = r := by
  cases r <;> rfl

/-- A well-formed expression is chosen over the alternative, whether it throws or not. -/
theorem orElse_wellFormed (r : Res α) (s : Res α) (h : r.wellFormed = true) : r.orElse s = r := by
  cases r with
  | none => simp [wellFormed] at h
  | some a => rfl

@[simp] theorem illFormed_orElse (s : Res α) : (illFormed : Res α).orElse s = s := rfl

end Res


end CppStd.Exec.Part01

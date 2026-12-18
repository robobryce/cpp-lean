import CppStd.Exec.Part01.Queryable

/-!
# [exec.general] General
-/

namespace CppStd.Exec.Part01

/-! ## Summary -/

/-- Table [exec.summary]: the execution control library summary; each entry is
the label of a subclause, its title, and the header(s) it belongs to. -/
def execSummary : List (String × String × String) :=
  [("exec.sched", "Schedulers", "<execution>"),
   ("exec.recv", "Receivers", "<execution>"),
   ("exec.opstate", "Operation states", "<execution>"),
   ("exec.snd", "Senders", "<execution>")]

/-- [exec.general]/1–2: the clause describes components supporting execution of
function objects ([function.objects]); the four subclauses of the summary are
distinct. -/
theorem execSummary_labels_nodup : (execSummary.map (·.1)).Nodup := by decide

/-- One row of Table [exec.pos]. -/
structure CpoKind where
  /-- the customization point object type -/
  kind : String
  /-- its purpose -/
  purpose : String
  /-- examples -/
  examples : List String
  deriving Repr, DecidableEq, Inhabited

/-- Table [exec.pos]: types of customization point objects in the execution
control library. -/
def customizationPointTypes : List CpoKind :=
  [ ⟨"core", "provide core execution functionality, and connection between core components", ["connect", "start"]⟩,
    ⟨"completion functions", "called by senders to announce the completion of the work (success, error, or cancellation)", ["set_value", "set_error", "set_stopped"]⟩,
    ⟨"senders", "allow the specialization of the provided sender algorithms", ["sender factories (e.g., schedule, just, read_env)", "sender adaptors (e.g., continues_on, then, let_value)", "sender consumers (e.g., sync_wait)"]⟩,
    ⟨"queries", "allow querying different properties of objects", ["general queries (e.g., get_allocator, get_stop_token)", "environment queries (e.g., get_scheduler, get_delegation_scheduler)", "scheduler queries (e.g., get_forward_progress_guarantee)", "sender attribute queries (e.g., get_completion_scheduler)"]⟩ ]

/-- Table [exec.pos] lists four kinds of customization point objects, with the
completion functions among them. -/
theorem customizationPointTypes_spec :
    customizationPointTypes.length == 4 ∧ customizationPointTypes[1]!.kind == "completion functions"
      ∧ customizationPointTypes[1]!.examples == ["set_value", "set_error", "set_stopped"] := by
  decide

/-! ## [exec.general]/4–5: exposition-only entities, `MANDATE-NOTHROW` -/

/-- [exec.general]/4 lists the exposition-only entities defined in /5–/9 and in
the subclauses that follow; they are `mandateNoThrow`, `movableValue`,
`matchingSig`, `asExceptPtr` and `Env.asConst`. -/
def expositionOnlyEntities : List String :=
  ["MANDATE-NOTHROW", "movable-value", "MATCHING-SIG", "AS-EXCEPT-PTR", "AS-CONST"]

/-- [exec.general]/5: for a subexpression `expr`, `MANDATE-NOTHROW(expr)` is
expression-equivalent to `expr`; the mandate is that `noexcept(expr)` is
`true`. -/
abbrev mandateNoThrow {α : Type} (expr : Res α) : Res α := expr

/-- The mandate attached to `MANDATE-NOTHROW(expr)`: the expression is
well-formed or throws nothing. -/
theorem mandateNoThrow_illFormed {α : Type} : Res.MandateNoThrow (mandateNoThrow (Res.illFormed : Res α)) := rfl

/-- An expression that throws violates the mandate. -/
theorem mandateNoThrow_throw {α : Type} (e : Exception) :
    ¬ Res.MandateNoThrow (mandateNoThrow (Res.throws' e : Res α)) :=
  Res.not_noThrow_of_throw e

/-! ## [exec.general]/6: `movable-value` -/

/-- Traits of types that the exposition-only concepts `movable-value` and
`class-type` depend on; `move_constructible`, `constructible_from` and
`is_class_v` are owned by [concept.moveconstructible], [concept.constructible]
and [meta.unary.prop]. -/
structure TypeTraits where
  /-- `move_constructible<T>` -/
  moveConstructible : Ty → Bool
  /-- `constructible_from<T, Args...>` (a single argument type) -/
  constructibleFrom : Ty → Ty → Bool
  /-- `is_class_v<T>` -/
  isClass : Ty → Bool
  deriving Inhabited

/-- [exec.general]/6: `movable-value<T>` is
`move_constructible<decay_t<T>> && constructible_from<decay_t<T>, T> &&
(!is_array_v<remove_reference_t<T>>)`. -/
def movableValue (traits : TypeTraits) (T : Ty) : Bool :=
  traits.moveConstructible T.decay && traits.constructibleFrom T.decay T && !T.removeReference.isArray

/-- An array type never satisfies `movable-value`, whatever the traits say. -/
theorem movableValue_array (traits : TypeTraits) (t : Ty) (n : Option Nat) :
    movableValue traits (.array t n) = false := by
  simp [movableValue, Ty.removeReference, Ty.isArray]

/-- A reference to an array never satisfies `movable-value`, whatever the traits say. -/
theorem movableValue_refToArray (traits : TypeTraits) (k : RefKind) (t : Ty) (n : Option Nat) :
    movableValue traits (.ref k (.array t n)) = false := by
  simp [movableValue, Ty.removeReference, Ty.isArray]

/-- A cv-qualified lvalue reference to a scalar type satisfies `movable-value` when the
decayed type is move-constructible and constructible from the reference type. -/
example (traits : TypeTraits) (h1 : traits.moveConstructible .int = true)
    (h2 : traits.constructibleFrom .int (.const (.ref .lvalue .int)) = true) :
    movableValue traits (.const (.ref .lvalue .int)) = true := by
  simp [movableValue, Ty.removeReference, Ty.isArray, Ty.decay, Ty.removeCVRef, Ty.strip, h1, h2]

/-- `movable-value` depends on `T` only through `decay_t<T>` and `remove_reference_t<T>`. -/
theorem movableValue_congr (traits : TypeTraits) {T₁ T₂ : Ty}
    (hd : T₁.decay = T₂.decay) (hr : T₁.removeReference = T₂.removeReference)
    (hc : traits.constructibleFrom T₂.decay T₁ = traits.constructibleFrom T₂.decay T₂) :
    movableValue traits T₁ = movableValue traits T₂ := by
  simp only [movableValue, hd, hr, hc]

/-! ## [exec.general]/7: `MATCHING-SIG` -/

/-- [exec.general]/7: `MATCHING-SIG(F1, F2)` is `true` if and only if
`same_as<R1(Args1&&...), R2(Args2&&...)>` is `true`; see `matchingSig` in
`CppStd.Exec.Part01.Model`. -/
def matchingSigRel : Ty → Ty → Prop := fun f g => matchingSig f g = true

/-- A relation that is symmetric and transitive (an equivalence on the part of
the domain where it holds). -/
structure PartialEquivalence (r : α → α → Prop) where
  symm : ∀ {a b}, r a b → r b a
  trans : ∀ {a b c}, r a b → r b c → r a c

/-- `MATCHING-SIG` is symmetric and transitive, and reflexive on function types. -/
theorem matchingSigRel_partialEquivalence : PartialEquivalence matchingSigRel where
  symm h := matchingSig_symm _ _ h
  trans h1 h2 := matchingSig_trans _ _ _ h1 h2

/-- `MATCHING-SIG(F, F)` holds exactly for function types. -/
theorem matchingSigRel_refl_iff (f : Ty) : matchingSigRel f f ↔ f.isFn = true := by
  cases f with
  | fn r ps => simp [matchingSigRel, matchingSig, Ty.isFn]
  | _ => simp [matchingSigRel, matchingSig, Ty.isFn]

/-- [exec.general]/7: two function types match exactly when they have the same
return type and parameter-type-list. -/
theorem matchingSigRel_iff (f1 f2 : Ty) :
    matchingSigRel f1 f2 ↔ ∃ r ps, f1 = .fn r ps ∧ f2 = .fn r ps := matchingSig_iff f1 f2

/-- A reference type is never equal to its referent. -/
theorem Ty.ref_ne : ∀ (k : RefKind) (t : Ty), Ty.ref k t ≠ t
  | _, .void => fun h => nomatch h
  | _, .bool => fun h => nomatch h
  | _, .int => fun h => nomatch h
  | _, .exceptionPtr => fun h => nomatch h
  | _, .errorCode => fun h => nomatch h
  | _, .stopToken => fun h => nomatch h
  | _, .scheduler => fun h => nomatch h
  | _, .allocator => fun h => nomatch h
  | _, .domain => fun h => nomatch h
  | _, .forwardProgressGuarantee => fun h => nomatch h
  | _, .awaitAdaptor => fun h => nomatch h
  | _, .entity _ => fun h => nomatch h
  | _, .pointer _ => fun h => nomatch h
  | _, .array _ _ => fun h => nomatch h
  | _, .ref k' t' => fun h => by injection h with _ h2; exact Ty.ref_ne k' t' h2
  | _, .const _ => fun h => nomatch h
  | _, .fn _ _ => fun h => nomatch h
  | _, .tuple _ => fun h => nomatch h
  | _, .variant _ => fun h => nomatch h
  | _, .typeIdentity _ => fun h => nomatch h

/-- The parameter-type-list `Args1&&...` of [exec.general]/7. -/
def Ty.withRvalueRefs : TyList → TyList
  | .nil => .nil
  | .cons t r => .cons (.ref .rvalue t) (withRvalueRefs r)

/-- `R()` matches itself. -/
theorem matchingSig_withRvalueRefs_nil (r : Ty) :
    matchingSig (.fn r .nil) (.fn r (Ty.withRvalueRefs .nil)) = true := by
  simp only [Ty.withRvalueRefs, matchingSig]
  simp

/-- `R(T, Rest...)` and `R(T&&, Rest&&...)` are different function types, so a
signature never matches the type of a completion function taking rvalue
references unless it has no parameters. -/
theorem matchingSig_withRvalueRefs_cons (r t : Ty) (ps : TyList) :
    matchingSig (.fn r (.cons t ps)) (.fn r (Ty.withRvalueRefs (.cons t ps))) = false := by
  simp only [Ty.withRvalueRefs, matchingSig]
  have h : (TyList.cons t ps : TyList) ≠ TyList.cons (.ref .rvalue t) (Ty.withRvalueRefs ps) := by
    intro h
    rw [TyList.cons.injEq] at h
    exact Ty.ref_ne _ _ h.1.symm
  have hb : ((TyList.cons t ps : TyList) == TyList.cons (.ref .rvalue t) (Ty.withRvalueRefs ps)) = false := by
    simp only [BEq.beq, decide_eq_false_iff_not]
    exact h
  rw [hb]
  simp

/-- `system_error(ec)` for an `error_code` value; any other value is the
exception object itself. -/
def Value.systemErrorOf : Value → Exception
  | .errorCode c => systemError c
  | v => ⟨v⟩

/-- The exception object that `make_exception_ptr` receives for `err`:
`system_error(err)` if `decay_t<Err>` is `error_code`, `err` otherwise. -/
def Exception.ofErr (v : Value) : Exception :=
  if v.typeOf.decay = Ty.errorCode then v.systemErrorOf else ⟨v⟩

/-- [exec.general]/8: for a subexpression `err` with `Err = decltype((err))`,
`AS-EXCEPT-PTR(err)` is `err` if `decay_t<Err>` is `exception_ptr`,
`make_exception_ptr(system_error(err))` if `decay_t<Err>` is `error_code`, and
`make_exception_ptr(err)` otherwise. Ill-formed if `err` is. -/
def asExceptPtr (err : Res Value) : Res ExceptionPtr :=
  err.bind fun v =>
    if v.typeOf.decay = Ty.exceptionPtr then
      match v with
      | .exceptionPtr ep => Res.pure ep
      | _ => Res.illFormed
    else Res.pure (makeExceptionPtr (Exception.ofErr v))

/-- The precondition of the first bullet: `!err` is `false`, i.e. the
`exception_ptr` is non-null. -/
def AsExceptPtrPrecondition (err : Res Value) : Prop :=
  ∀ v, err = Res.pure v → (match v with | .exceptionPtr ep => ep.nonNull | _ => true) = true

/-- [exec.general]/8: an `error_code` becomes a non-null `exception_ptr` referring to a
`system_error` object. -/
example (c : Nat) : asExceptPtr (Res.pure (.errorCode c)) = Res.pure (.ptr (systemError c)) := by
  have h : (Value.errorCode c).typeOf.decay = Ty.errorCode := rfl
  simp only [asExceptPtr, Res.bind, Res.pure, h, Exception.ofErr, Value.systemErrorOf, makeExceptionPtr]
  simp

/-- [exec.general]/8: an `exception_ptr` is passed through unchanged. -/
example (e : Exception) :
    asExceptPtr (Res.pure (.exceptionPtr (.ptr e))) = Res.pure (.ptr e) := by
  simp [asExceptPtr, Res.bind, Res.pure, Value.typeOf, Ty.decay, Ty.removeCVRef, Ty.strip]

/-- [exec.general]/8: any other value is wrapped by `make_exception_ptr`. -/
example : asExceptPtr (Res.pure (.other (.entity 3))) = Res.pure (.ptr ⟨.other (.entity 3)⟩) := by
  simp only [asExceptPtr, Res.bind, Res.pure]
  decide

/-- [exec.general]/8: an ill-formed or throwing `err` makes `AS-EXCEPT-PTR(err)` ill-formed or
throwing. -/
theorem asExceptPtr_illFormed : asExceptPtr (Res.illFormed : Res Value) = Res.illFormed := rfl

theorem asExceptPtr_throw (e : Exception) :
    asExceptPtr (Res.throws' e : Res Value) = Res.throws' e := rfl

/-- [exec.general]/8: the result of `AS-EXCEPT-PTR` is non-null. -/
theorem asExceptPtr_nonNull (v : Value)
    (h : (match v with | .exceptionPtr ep => ep.nonNull | _ => true) = true) :
    ∀ ep, asExceptPtr (Res.pure v) = Res.pure ep → ep.nonNull = true := by
  intro ep hres
  simp only [asExceptPtr, Res.bind, Res.pure] at hres
  split at hres
  · cases v with
    | exceptionPtr ep' =>
        simp only [Option.some.injEq, Except.ok.injEq] at hres
        subst hres; exact h
    | _ => simp [Res.illFormed] at hres
  · simp only [makeExceptionPtr, Option.some.injEq, Except.ok.injEq] at hres
    subst hres; rfl

end CppStd.Exec.Part01

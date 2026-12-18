import CppStd.Exec.Part04.TaskScheduler

/-!
# [exec.task] `execution::task`: [task.overview], [task.class], [task.members]
-/

namespace CppStd.Exec.Part04

/-! ## [task.overview] -/

/-- `task<T, E>` ([task.overview]/1, [task.class]/1): a sender usable as the
return type of coroutines. Its only data is the coroutine handle. -/
structure Task (P : Type) where
  /-- `handle`: `coroutine_handle<promise_type>`; the null handle (address
  `0`) when the task has been moved from or connected. -/
  handle : CoroutineHandle P
  deriving Repr

instance [Inhabited P] : Inhabited (Task P) := ⟨⟨default⟩⟩

/-- The null task: `exchange(other.handle, {})` leaves `other` with it. -/
def Task.null [Inhabited P] : Task P := ⟨default⟩

/-- [task.overview]/1: `T` defines the type of the value completion datum if
`T` is not `void`; otherwise there are no value completion datums. -/
def Task.valueDatum (isVoid : Bool) (operand : Option T) : Option T :=
  if isVoid then none else operand

theorem Task.valueDatum_void (operand : Option T) :
    Task.valueDatum true operand = none := by simp [Task.valueDatum]

theorem Task.valueDatum_not_void (operand : Option T) :
    Task.valueDatum false operand = operand := by simp [Task.valueDatum]

/-- [task.overview]/1: inside coroutines returning `task<T, E>` the operand of
`co_return` becomes the argument of `set_value`. -/
theorem Task.coReturn_sets_value (isVoid : Bool) (operand : Option T) :
    (Completion.value (Task.valueDatum isVoid operand) : Completion T ExceptionPtr).sig =
      CompSig.value (Task.valueDatum isVoid operand) := rfl

/-! ## [task.class] Well-formedness ([task.class]/1) -/

/-- [task.class]/1: `task<T, E>` models `sender` if `T` is `void`, a reference
type, or a cv-unqualified non-array object type, and `E` is a class type. -/
def Task.valueTypeOk (T : QualType) : Bool :=
  T.ty.isVoid || T.ty.isReference ||
    (T.cv = CV.none && !T.ty.isArray && T.ty.isObjectType)

/-- See `Task.valueTypeOk` for the conditions on `T`. -/
def Task.modelsSender (T E : QualType) : Bool := Task.valueTypeOk T && E.ty.isClass

/-- Otherwise a program that instantiates the definition of `task<T, E>` is
ill-formed. -/
def Task.instantiation (T E : QualType) : Conformance :=
  if Task.modelsSender T E then .wellFormed else .illFormed

theorem Task.instantiation_iff (T E : QualType) :
    Task.instantiation T E = .wellFormed ↔ Task.modelsSender T E = true := by
  simp [Task.instantiation]

/-- `task<void, C>` for a class type `C` models `sender`. -/
theorem Task.modelsSender_void (E : QualType) (h : E.ty.isClass = true) :
    Task.modelsSender (QualType.unqual (.fundamental .void)) E = true := by
  simp only [Task.modelsSender, h, Bool.true_and]
  decide

/-- `task<int, C>` models `sender`: `int` is a cv-unqualified non-array object type. -/
theorem Task.modelsSender_int (E : QualType) (h : E.ty.isClass = true) :
    Task.modelsSender (QualType.unqual (.fundamental .int)) E = true := by
  simp only [Task.modelsSender, h, Bool.true_and]
  decide

/-- `task<const int, C>` does not: `T` is cv-qualified. -/
theorem Task.not_modelsSender_const_int (E : QualType) :
    Task.modelsSender (QualType.addCV (QualType.unqual (.fundamental .int)) CV.c) E = false := by
  rw [Task.modelsSender, show Task.valueTypeOk (QualType.addCV (QualType.unqual (.fundamental .int)) CV.c) = false from by decide]
  simp

/-- `task<int[3], C>` does not: `T` is an array type. -/
theorem Task.not_modelsSender_array (E : QualType) :
    Task.modelsSender (QualType.unqual (.array (.unqual (.fundamental .int)) (some 3))) E = false := by
  rw [Task.modelsSender, show Task.valueTypeOk (QualType.unqual (.array (.unqual (.fundamental .int)) (some 3))) = false from by decide]
  simp

/-- `task<int, int>` does not: `E` is not a class type. -/
theorem Task.not_modelsSender_non_class_env (T : QualType) :
    Task.modelsSender T (QualType.unqual (.fundamental .int)) = false := by
  simp only [Task.modelsSender]
  cases Task.valueTypeOk T <;> rfl

/-! ## [task.class] Nested types ([task.class]/2-5) -/

/-- Identity of an allocator type (`allocator_type`). -/
inductive AllocatorTypeId where
  /-- `allocator<byte>`, the default. -/
  | allocatorByte
  /-- `Environment::allocator_type`, indexed. -/
  | fromEnv (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Identity of a scheduler type (`start_scheduler_type`). -/
inductive SchedulerTypeId where
  /-- `task_scheduler`, the default. -/
  | taskScheduler
  /-- `inline_scheduler`. -/
  | inlineScheduler
  /-- `Environment::start_scheduler_type`, indexed. -/
  | fromEnv (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Identity of a stop source type (`stop_source_type`). -/
inductive StopSourceTypeId where
  /-- `inplace_stop_source`, the default. -/
  | inplaceStopSource
  /-- `Environment::stop_source_type`, indexed. -/
  | fromEnv (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The parts of `Environment` that customize `task` ([task.class]/2): each
nested type is overridden if the corresponding qualified-id is valid and
denotes a type. -/
structure TaskEnvironment (E : Type) where
  /-- `Environment::allocator_type`, if valid. -/
  allocatorType : Option AllocatorTypeId
  /-- `Environment::start_scheduler_type`, if valid. -/
  startSchedulerType : Option SchedulerTypeId
  /-- `Environment::stop_source_type`, if valid. -/
  stopSourceType : Option StopSourceTypeId
  /-- `Environment::error_types`, if valid: the `E`s of its `set_error_t(E)`. -/
  errorTypes : Option (List E)
  deriving Repr

instance : Inhabited (TaskEnvironment E) := ⟨⟨none, none, none, none⟩⟩

/-- The default `env<>`: no overrides. -/
def TaskEnvironment.empty : TaskEnvironment E := default

/-- The nested types of `task<T, Environment>`: each is the environment's
if valid, else the default ([task.class]/2). -/
structure TaskNestedTypes (E : Type) where
  /-- `allocator_type`. -/
  allocatorType : AllocatorTypeId
  /-- `start_scheduler_type`. -/
  startSchedulerType : SchedulerTypeId
  /-- `stop_source_type`. -/
  stopSourceType : StopSourceTypeId
  /-- `error_types`: the template arguments of the `completion_signatures`
  specialization, each of the form `set_error_t(E)`. -/
  errorTypes : List E
  deriving Repr

/-- `stop_token_type` is `decltype(declval<stop_source_type>().get_token())`. -/
def TaskNestedTypes.stopTokenType (_ : TaskNestedTypes E) : Type := StopToken

/-- The nested types are taken from `Environment` when present, else the
defaults `allocator<byte>`, `task_scheduler`, `inplace_stop_source`,
`completion_signatures<set_error_t(exception_ptr)>`. -/
def TaskNestedTypes.ofEnvironment (env : TaskEnvironment E) (defaultError : E) :
    TaskNestedTypes E :=
  { allocatorType := env.allocatorType.getD .allocatorByte
    startSchedulerType := env.startSchedulerType.getD .taskScheduler
    stopSourceType := env.stopSourceType.getD .inplaceStopSource
    errorTypes := env.errorTypes.getD [defaultError] }

theorem TaskNestedTypes.allocator_ofEnvironment (env : TaskEnvironment E) (a : AllocatorTypeId)
    (h : env.allocatorType = some a) :
    (TaskNestedTypes.ofEnvironment env e).allocatorType = a := by simp [ofEnvironment, h]

theorem TaskNestedTypes.startScheduler_ofEnvironment (env : TaskEnvironment E)
    (s : SchedulerTypeId) (h : env.startSchedulerType = some s) :
    (TaskNestedTypes.ofEnvironment env e).startSchedulerType = s := by simp [ofEnvironment, h]

theorem TaskNestedTypes.stopSource_ofEnvironment (env : TaskEnvironment E)
    (s : StopSourceTypeId) (h : env.stopSourceType = some s) :
    (TaskNestedTypes.ofEnvironment env e).stopSourceType = s := by simp [ofEnvironment, h]

theorem TaskNestedTypes.errorTypes_ofEnvironment (env : TaskEnvironment E) (es : List E)
    (h : env.errorTypes = some es) :
    (TaskNestedTypes.ofEnvironment env e).errorTypes = es := by simp [ofEnvironment, h]

theorem TaskNestedTypes.allocator_default (env : TaskEnvironment E)
    (h : env.allocatorType = none) :
    (TaskNestedTypes.ofEnvironment env e).allocatorType = .allocatorByte := by
  simp [ofEnvironment, h]

/-- `error_types` as a `completion_signatures` specialization:
`completion_signatures<set_error_t(E)...>`. -/
def setErrorSignatures (es : List E) : CompletionSignatures V E := es.map CompSig.error

/-- [task.class]/3: `error_types` is a specialization of
`execution::completion_signatures` whose template arguments are all of the
form `set_error_t(E)`. -/
def isErrorSpecialization (cs : CompletionSignatures V E) : Bool :=
  cs.all fun s => match s with | .error _ => true | _ => false

theorem setErrorSignatures_isError (V E : Type) (es : List E) :
    isErrorSpecialization (V := V) (setErrorSignatures es) := by
  simp [setErrorSignatures, isErrorSpecialization]

/-- Every signature list satisfying the rule is `setErrorSignatures` of its
error arguments. -/
theorem isErrorSpecialization_eq (cs : CompletionSignatures V E)
    (h : isErrorSpecialization cs = true) :
    ∃ es, cs = setErrorSignatures es := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons s t ih =>
    cases s with
    | error e =>
      obtain ⟨es, hcs⟩ := ih (by simpa [isErrorSpecialization] using h)
      exact ⟨e :: es, by simp [setErrorSignatures, hcs]⟩
    | value v => simp [isErrorSpecialization] at h
    | stopped => simp [isErrorSpecialization] at h

/-- A program is ill-formed if `error_types` violates [task.class]/3. -/
def Task.errorTypesConformance (cs : CompletionSignatures V E) : Conformance :=
  if isErrorSpecialization cs then .wellFormed else .illFormed

theorem Task.errorTypesConformance_iff (cs : CompletionSignatures V E) :
    Task.errorTypesConformance cs = .wellFormed ↔ isErrorSpecialization cs = true := by
  simp [Task.errorTypesConformance]

/-- [task.class]/4: `start_scheduler_type` shall model `scheduler`,
`allocator_type` shall meet the `Allocator` requirements, and `stop_source_type`
shall model `stoppable-source`. -/
def TaskNestedTypes.requirements (E : Type) (_nt : TaskNestedTypes E)
    (schedulerOk allocatorOk stoppableSourceOk : Prop) : Prop :=
  schedulerOk ∧ allocatorOk ∧ stoppableSourceOk

/-! ## [task.members] -/

/-- `task(task&& other) noexcept` ([task.members]/1): initializes `handle`
with `exchange(other.handle, {})`. -/
def Task.move [Inhabited P] (other : Task P) : Task P × Task P :=
  (⟨other.handle⟩, Task.null)

theorem Task.move_self [Inhabited P] (other : Task P) : (Task.move other).1 = ⟨other.handle⟩ := rfl

theorem Task.move_other [Inhabited P] (other : Task P) :
    (Task.move other).2 = Task.null := rfl

/-- `~task()` ([task.members]/2): `if (handle) handle.destroy();`. -/
def Task.destroyEvents (t : Task P) : List (CoroutineHandle P) :=
  if t.handle.bool then [t.handle] else []

theorem Task.destroyEvents_bool (t : Task P) (h : t.handle.bool = true) :
    t.destroyEvents = [t.handle] := by simp [destroyEvents, h]

theorem Task.destroyEvents_null (t : Task P) (h : t.handle.bool = false) :
    t.destroyEvents = [] := by simp [destroyEvents, h]

/-- `get_completion_signatures<Self, Env...>()` ([task.members]/3-4): `C` is
`set_value_t()` if `T` is `void` and `set_value_t(T)` otherwise, plus the
arguments of `error_types`, plus `set_stopped_t()`. -/
def Task.completionSignatures [Inhabited T] (isVoid : Bool) (errorTypes : List E) :
    CompletionSignatures T E :=
  [.value (if isVoid then none else some (default : T))] ++ setErrorSignatures errorTypes ++ [.stopped]

theorem Task.completionSignatures_stopped_mem [Inhabited T] (isVoid : Bool) (errorTypes : List E) :
    CompSig.stopped ∈ Task.completionSignatures (T := T) isVoid errorTypes := by
  simp [Task.completionSignatures, setErrorSignatures]

theorem Task.completionSignatures_value_mem [Inhabited T] (isVoid : Bool)
    (errorTypes : List E) :
    CompSig.value (if isVoid then none else some default) ∈
      Task.completionSignatures (T := T) isVoid errorTypes := by
  simp [Task.completionSignatures]

/-- The error signatures are exactly those of `error_types`. -/
theorem Task.completionSignatures_errors [Inhabited T] (isVoid : Bool) (errorTypes : List E) (e : E) :
    CompSig.error e ∈ Task.completionSignatures (T := T) isVoid errorTypes ↔ e ∈ errorTypes := by
  simp [Task.completionSignatures, setErrorSignatures]

/-- `get_completion_signatures` returns `C()`. -/
def Task.getCompletionSignatures [Inhabited T] (isVoid : Bool) (errorTypes : List E) :
    CompletionSignatures T E :=
  Task.completionSignatures isVoid errorTypes

/-- [task.members]/5-7: `connect(Rcvr&& recv) &&`. Mandates: at least one of
`allocator_type(get_allocator(get_env(rcvr)))` and `allocator_type()` is
well-formed. Expects: `bool(handle)` is `true`. Effects: `state<Rcvr>(exchange(handle, {}), std::forward<Rcvr>(recv))`. -/
def Task.connect [Inhabited P] (allocatorOk : Bool) (t : Task P) (rcvr : Rcvr) :
    Option (CoroutineHandle P × Rcvr × Task P) :=
  if allocatorOk && t.handle.bool then
    some (t.handle, rcvr, Task.null)
  else none

/-- The handle passed to the state is the task's handle, and the task is left
with the null handle ([task.members]/7: `exchange(handle, {})`). -/
theorem Task.connect_handle [Inhabited P] (allocatorOk : Bool) (t : Task P) (rcvr : Rcvr)
    (ha : allocatorOk = true) (hb : t.handle.bool = true) :
    Task.connect allocatorOk t rcvr = some (t.handle, rcvr, Task.null) := by
  simp only [Task.connect, ha, hb, Bool.true_and]
  simp

/-- If the precondition `bool(handle)` fails, no operation state is produced. -/
theorem Task.connect_null_handle [Inhabited P] (allocatorOk : Bool) (t : Task P) (rcvr : Rcvr)
    (hb : t.handle.bool = false) : Task.connect allocatorOk t rcvr = none := by
  simp [Task.connect, hb]

/-- If neither allocator expression is well-formed the mandates fail and no
operation state is produced. -/
theorem Task.connect_no_allocator [Inhabited P] (t : Task P) (rcvr : Rcvr) :
    Task.connect false t rcvr = none := by
  simp [Task.connect]

end CppStd.Exec.Part04

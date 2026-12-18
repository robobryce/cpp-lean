import CppStd.Threads.Part07.State

/-!
# Object states of the classes of [futures]

The abstract state of `promise<R>`, `future<R>`, `shared_future<R>` and
`packaged_task<R(ArgTypes...)>` objects: the shared state each refers to
(and, for a task, its stored task). The shared states themselves live in the
`FutureSys`.
-/

namespace CppStd.Threads.Part07

/-- How a value is passed to `set_value` ([futures.promise]/11): by copy
(`const R&`), by move (`R&&`), by reference (`R&`, for `promise<R&>`), or
nothing (`promise<void>`). -/
inductive StoreKind where
  /-- `set_value(const R& r)`: the value is copied. -/
  | copied
  /-- `set_value(R&& r)`: the value is moved. -/
  | moved
  /-- `promise<R&>::set_value(R& r)`: a reference is stored. -/
  | referred
  /-- `promise<void>::set_value()`. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- The type of the value stored in the shared state of `X<R>`, `X<R&>` or
`X<void>`; a reference to an `R` object is modelled by the object itself. -/
def ValueType (spec : TemplateSpecialization) (R : Type) : Type :=
  match spec with
  | .primary => R
  | .reference => R
  | .void => Unit

/-- The argument of `set_value` / `set_value_at_thread_exit`: the value, how
it is passed, and the exception (if any) thrown by the constructor selected to
copy or move an object of `R` ([futures.promise]/12, /16). -/
structure SetValue (spec : TemplateSpecialization) (R : Type) where
  /-- The value `r`. -/
  value : ValueType spec R
  /-- How the value is passed. -/
  kind : StoreKind
  /-- The exception thrown by the copy or move constructor, if any. -/
  ctorException : Option Exception

/-- The state of a `promise<R>` object: the shared state it refers to, if
any ([futures.promise]/1). -/
structure Promise (R : Type) where
  /-- The shared state (if any). -/
  state : Option StateId
  deriving Repr, DecidableEq, Inhabited

/-- The state of a `future<R>` object ([futures.unique.future]/1). -/
structure Future (R : Type) where
  /-- The shared state (if any). -/
  state : Option StateId
  deriving Repr, DecidableEq, Inhabited

/-- The state of a `shared_future<R>` object ([futures.shared.future]/1). -/
structure SharedFuture (R : Type) where
  /-- The shared state (if any). -/
  state : Option StateId
  deriving Repr, DecidableEq, Inhabited

/-- The stored task of a `packaged_task<R(ArgTypes...)>`: a callable taking
the arguments ([futures.task.general]/1–2). -/
abbrev Task (R : Type) (Args : Type) := Args → Outcome R

/-- The state of a `packaged_task<R(ArgTypes...)>` object: its shared state
(if any) and its stored task (if any). -/
structure PackagedTask (R Args : Type) where
  /-- The shared state (if any). -/
  state : Option StateId
  /-- The stored task of type `decay_t<F>` (if any). -/
  task : Option (Task R Args)

/-! ## [futures.state]/3–4: asynchronous return objects and providers -/

instance {R : Type} : AsyncReturn (Future R) where
  state := Future.state

instance {R : Type} : AsyncReturn (SharedFuture R) where
  state := SharedFuture.state

instance {R : Type} : AsyncProvider (Promise R) where
  state := Promise.state
  valid p := p.state.isSome

instance {R Args : Type} : AsyncProvider (PackagedTask R Args) where
  state := PackagedTask.state
  valid t := t.state.isSome

/-- The object's shared state, as an option, for each class. -/
def Promise.valid {R : Type} (p : Promise R) : Bool := p.state.isSome
def Future.valid {R : Type} (f : Future R) : Bool := f.state.isSome
def SharedFuture.valid {R : Type} (f : SharedFuture R) : Bool := f.state.isSome
def PackagedTask.valid {R Args : Type} (t : PackagedTask R Args) : Bool := t.state.isSome

@[simp] theorem Future.valid_eq {R : Type} (f : Future R) : AsyncReturn.valid (Future R) f = f.state.isSome := rfl
@[simp] theorem SharedFuture.valid_eq {R : Type} (f : SharedFuture R) : AsyncReturn.valid (SharedFuture R) f = f.state.isSome := rfl
@[simp] theorem Promise.valid_eq {R : Type} (p : Promise R) : AsyncProvider.valid p = p.state.isSome := rfl
@[simp] theorem PackagedTask.valid_eq {R Args : Type} (t : PackagedTask R Args) : AsyncProvider.valid t = t.state.isSome := rfl

/-- The members of the classes of this clause, by name. -/
inductive FutureMember where
  /-- Default constructor. -/
  | defaultCtor
  /-- Move constructor. -/
  | moveCtor
  /-- Copy constructor (`shared_future`). -/
  | copyCtor
  /-- Destructor. -/
  | dtor
  /-- Move assignment. -/
  | moveAssign
  /-- Copy assignment (`shared_future`). -/
  | copyAssign
  /-- `swap`. -/
  | swap
  /-- `share`. -/
  | share
  /-- `get`. -/
  | get
  /-- `valid`. -/
  | valid
  /-- `wait`. -/
  | wait
  /-- `wait_for`. -/
  | waitFor
  /-- `wait_until`. -/
  | waitUntil
  /-- `get_future`. -/
  | getFuture
  /-- `set_value`. -/
  | setValue
  /-- `set_exception`. -/
  | setException
  /-- `set_value_at_thread_exit`. -/
  | setValueAtThreadExit
  /-- `set_exception_at_thread_exit`. -/
  | setExceptionAtThreadExit
  /-- `operator()`. -/
  | invoke
  /-- `make_ready_at_thread_exit`. -/
  | makeReadyAtThreadExit
  /-- `reset`. -/
  | reset
  deriving Repr, DecidableEq, Inhabited

end CppStd.Threads.Part07

import CppStd.Core

/-!
# [coro.generator] Range generators — abstract machine

An executable model of the run-time content of [coro.generator.members],
[coro.generator.promise] and [coro.generator.iterator].

Coroutine bodies are given as state machines (`Program`). The machine state
(`Machine`) holds the coroutine states ("frames", each with its promise
object) and the stacks `*active_`. Every member function of `generator`,
`generator::promise_type` and `generator::iterator` is a function on that
state; a violated precondition yields `undefined`.
-/

namespace CppStd.Ranges.Part09

/-- [coroutine.handle]: a non-null `coroutine_handle` value, identified with
the coroutine state it refers to. A null handle is `none : Option Handle`. -/
abbrev Handle := Nat

/-- Identity of a `stack<coroutine_handle<>>` object owned through a
`unique_ptr` ([coro.generator.class] synopsis, member `active_`). -/
abbrev StackId := Nat

/-- [coro.generator.class] synopsis: the abstract state of a `generator`
object: `coroutine_` (default `nullptr`) and `active_`. -/
structure Generator where
  /-- `coroutine_handle<promise_type> coroutine_ = nullptr` -/
  coroutine : Option Handle := none
  /-- `unique_ptr<stack<coroutine_handle<>>> active_` -/
  active : Option StackId := none
  deriving Repr, DecidableEq

/-- [coro.generator.iterator] synopsis: the abstract state of an *iterator*:
its member `coroutine_`. -/
structure Iterator where
  /-- `coroutine_handle<promise_type> coroutine_` -/
  coroutine : Option Handle
  deriving Repr, DecidableEq

/-- [iterator.synopsis], [default.sentinel]: `default_sentinel_t`, whose only
value is `default_sentinel`. -/
inductive DefaultSentinel where
  | defaultSentinel
  deriving Repr, DecidableEq

/-- What a coroutine body does when it is resumed, up to the next
*yield-expression*, return or escaping exception ([coroutine.generator.overview]/2,
[coro.generator.promise] synopsis). There is no `co_await` action:
`await_transform` is deleted, so an *await-expression* in the body is
ill-formed ([expr.await]). Falling off the end or `co_return;` calls
`return_void()`, which has no effects. -/
inductive Action (V E Fn σ ρ : Type) where
  /-- `co_yield v`, selecting `yield_value(yielded)`. -/
  | yield (v : V) (next : σ)
  /-- `co_yield lval`, selecting `yield_value(const remove_reference_t<yielded>&)`. -/
  | yieldLvalue (v : V) (next : σ)
  /-- `co_yield ranges::elements_of(f(...))` where `f` is a coroutine
  returning a `generator` with the same `yielded` type. -/
  | yieldGenerator (f : Fn) (next : σ)
  /-- `co_yield ranges::elements_of(r)` for another input range `r`. -/
  | yieldRange (r : ρ) (next : σ)
  /-- `co_return;` or flowing off the end of the body. -/
  | ret
  /-- An exception escapes the body ([dcl.fct.def.coroutine]). -/
  | throw (e : E)

/-- A set of generator coroutines with a common `yielded` type. -/
structure Program where
  /-- The objects denoted by values of type `yielded`. -/
  V : Type
  /-- Exception objects ([except.throw]). -/
  E : Type
  /-- Invocations of generator-returning coroutines (function and arguments). -/
  Fn : Type
  /-- Suspended-body states (resume points with local variables). -/
  State : Type
  /-- States of iteration over input ranges used with `elements_of`. -/
  Range : Type
  /-- The body state at the initial suspend point. -/
  start : Fn → State
  /-- Resume the body. The second argument is an exception thrown by the
  *yield-expression* at which the body was suspended, if any. -/
  step : State → Option E → Action V E Fn State Range
  /-- [range.range]: `i != s`, then `static_cast<yielded>(*i)` and `++i`. -/
  rangeNext : Range → Option (V × Range)
  /-- [coro.generator.promise]/7: direct-non-list-initialization of an object
  of type `remove_cvref_t<yielded>` from an lvalue; it may throw. -/
  copyInit : V → Except E V

/-- The body of a generator coroutine: a user coroutine, or the coroutine
lambda `nested` of [coro.generator.promise]/13. -/
inductive Cont (P : Program) where
  | user (s : P.State)
  /-- [coro.generator.promise]/13: `for (; i != s; ++i) co_yield static_cast<yielded>(*i);` -/
  | range (r : P.Range)

/-- Resume a body. For `Cont.range` this is the code of
[coro.generator.promise]/13: yield each element in turn, then return. -/
def Cont.step {P : Program} : Cont P → Option P.E → Action P.V P.E P.Fn (Cont P) P.Range
  | .user s, exc =>
    match P.step s exc with
    | .yield v n => .yield v (.user n)
    | .yieldLvalue v n => .yieldLvalue v (.user n)
    | .yieldGenerator f n => .yieldGenerator f (.user n)
    | .yieldRange r n => .yieldRange r (.user n)
    | .ret => .ret
    | .throw e => .throw e
  | .range _, some e => .throw e
  | .range r, none =>
    match P.rangeNext r with
    | some (v, r') => .yield v (.range r')
    | none => .ret

/-- Where a coroutine is ([dcl.fct.def.coroutine], [coroutine.handle]). -/
inductive Status where
  /-- Suspended at its initial suspend point. -/
  | initial
  /-- Suspended at a `co_yield` of a single element. -/
  | yield
  /-- Suspended at a `co_yield elements_of(g)`, waiting for `g`. -/
  | nested
  /-- Suspended at its final suspend point: `done()` is `true`. -/
  | final
  /-- Not suspended. -/
  | running
  deriving Repr, DecidableEq

/-- A coroutine state together with its promise object
([coro.generator.promise] synopsis). -/
structure Frame (P : Program) where
  /-- The rest of the body. -/
  cont : Cont P
  status : Status
  /-- `add_pointer_t<yielded> value_ = nullptr`: the object pointed to. -/
  value_ : Option P.V
  /-- `exception_ptr except_`. -/
  except_ : Option P.E
  /-- [coro.generator.promise]/11: the generator moved into the awaitable
  object of a pending `co_yield elements_of(g)`. -/
  awaited : Option Generator
  /-- An exception to be thrown from the current *yield-expression* when the
  body continues ([coro.generator.promise]/8). -/
  pending : Option P.E

/-- The abstract state: live coroutine states and `*active_` stacks. A stack
is a list with its top at the head. -/
structure Machine (P : Program) where
  frames : Handle → Option (Frame P)
  stacks : StackId → Option (List Handle)
  nextHandle : Handle
  nextStack : StackId

variable {P : Program}

namespace Machine

/-- No coroutines, no stacks. -/
def empty : Machine P := ⟨fun _ => none, fun _ => none, 0, 0⟩

/-- Replace (or with `none`, destroy) a coroutine state. -/
def setFrame (m : Machine P) (h : Handle) (f : Option (Frame P)) : Machine P :=
  { m with frames := fun k => if k = h then f else m.frames k }

/-- Update a coroutine state in place. -/
def modifyFrame (m : Machine P) (h : Handle) (g : Frame P → Frame P) : Machine P :=
  m.setFrame h ((m.frames h).map g)

/-- Replace (or with `none`, destroy) a stack. -/
def setStack (m : Machine P) (sid : StackId) (s : Option (List Handle)) : Machine P :=
  { m with stacks := fun k => if k = sid then s else m.stacks k }

end Machine

/-- The outcome of an operation of this subclause. -/
inductive Outcome (P : Program) (α : Type) where
  /-- Normal return with result `a`. -/
  | ok (m : Machine P) (a : α)
  /-- Exit via an exception. -/
  | threw (m : Machine P) (e : P.E)
  /-- A precondition was violated ([structure.specifications]). -/
  | undefined

/-- The behavior class of an outcome. -/
def Outcome.behavior {α : Type} : Outcome P α → BehaviorClass
  | .ok _ _ | .threw _ _ => .defined
  | .undefined => .undefined

/-- Replace the result of a normal return. -/
def Outcome.map {α β : Type} (f : α → β) : Outcome P α → Outcome P β
  | .ok m a => .ok m (f a)
  | .threw m e => .threw m e
  | .undefined => .undefined

/-- How control leaves a promise member function or awaitable. -/
inductive Ctl (E : Type) where
  /-- Execution continues in the coroutine at the top of `*active_`. -/
  | transfer
  /-- Control returns to the caller of `resume()`. -/
  | returned
  /-- An exception propagates to the caller of `resume()`. -/
  | threw (e : E)
  /-- Undefined behavior. -/
  | undefined

/-! ## [coro.generator.members]: constructor, destructor, assignment, `end` -/

namespace Generator

/-- [coro.generator.members]/1: `generator(generator&& other) noexcept`
initializes `coroutine_` with `exchange(other.coroutine_, {})` and `active_`
with `exchange(other.active_, nullptr)`. Returns the new object and the new
state of `other`. -/
def moveConstruct (other : Generator) : Generator × Generator :=
  ({ coroutine := other.coroutine, active := other.active }, { coroutine := none, active := none })

/-- Destruction of the member `active_` (a `unique_ptr`): the stack it owns,
if any, is released. -/
def freeStack (m : Machine P) : Option StackId → Machine P
  | some sid => m.setStack sid none
  | none => m

/-- Destruction of a generator: its coroutine state and what that owns.
`fuel` bounds the length of the chain of nested generators. -/
def destroyAux : Nat → Machine P → Generator → Machine P
  | 0, m, _ => m
  | n + 1, m, g =>
    match g.coroutine with
    | none => freeStack m g.active
    | some h =>
      match (freeStack m g.active).frames h with
      | none => freeStack m g.active
      | some f =>
        match f.awaited with
        | some g' => destroyAux n ((freeStack m g.active).setFrame h none) g'
        | none => (freeStack m g.active).setFrame h none

/-- [coro.generator.members]/3: `~generator()` is equivalent to
`if (coroutine_) coroutine_.destroy();`. Destroying a coroutine state
destroys the awaitable objects in it, and with them the generators they own
(paragraph 4), recursively; destruction of the member `active_` releases the
stack. -/
def destroy (m : Machine P) (g : Generator) : Machine P :=
  destroyAux (m.nextHandle + 1) m g

/-- [coro.generator.members]/5: the body of
`generator& operator=(generator other) noexcept`:
`swap(coroutine_, other.coroutine_); swap(active_, other.active_);`.
Returns the new `*this` (paragraph 6: the function returns `*this`) and the
new value of the parameter `other`. -/
def assignSwap (self other : Generator) : Generator × Generator :=
  ({ coroutine := other.coroutine, active := other.active },
   { coroutine := self.coroutine, active := self.active })

/-- [coro.generator.members]/5–6 followed by the destruction of the by-value
parameter `other` at the end of the call ([expr.call]), which now holds the
previous state of `*this`. -/
def assign (m : Machine P) (self other : Generator) : Machine P × Generator :=
  let r := assignSwap self other
  (r.2.destroy m, r.1)

/-- [coro.generator.members]/12: `end()` returns `default_sentinel`. -/
def end_ (_ : Generator) : DefaultSentinel := .defaultSentinel

end Generator

/-- [coro.generator.promise]/5, [coro.generator.iterator]/4, /6: "the handle
`h` is in `*x.active_`". -/
def InActive (m : Machine P) (x : Generator) (h : Handle) : Prop :=
  ∃ sid stk, x.active = some sid ∧ m.stacks sid = some stk ∧ h ∈ stk

/-- [coro.generator.members]/2, /7: `it` is an iterator into `x`: its
`coroutine_` is in `*x.active_`. -/
def Iterator.Into (m : Machine P) (it : Iterator) (x : Generator) : Prop :=
  ∃ h, it.coroutine = some h ∧ InActive m x h

/-! ## [coro.generator.promise] -/

namespace Promise

/-- [coro.generator.promise]/1: `get_return_object()` returns a `generator`
whose `coroutine_` is `coroutine_handle<promise_type>::from_promise(*this)`
and whose `active_` points to an empty stack. `h` is the handle of the
coroutine whose promise is `*this`. -/
def getReturnObject (m : Machine P) (h : Handle) : Machine P × Generator :=
  ({ m with
      stacks := fun k => if k = m.nextStack then some [] else m.stacks k
      nextStack := m.nextStack + 1 },
   { coroutine := some h, active := some m.nextStack })

/-- [coro.generator.promise]/2–3: `final_suspend()`. *Preconditions*: `h`,
the handle of the coroutine whose promise is `*this`, is at the top of the
stack `sid` (`*x.active_`). The returned awaitable suspends the coroutine (at
its final suspend point), pops the handle, and resumes the coroutine at the
new top if the stack is not empty; otherwise control returns to the current
coroutine caller or resumer. -/
def finalSuspend (m : Machine P) (sid : StackId) (h : Handle) : Machine P × Ctl P.E :=
  match m.stacks sid with
  | some (t :: rest) =>
    if t = h then
      ((m.modifyFrame h fun f => { f with status := .final }).setStack sid (some rest),
       if rest.isEmpty then .returned else .transfer)
    else (m, .undefined)
  | _ => (m, .undefined)

/-- [coro.generator.promise]/4–5: `suspend_always yield_value(yielded val)`:
equivalent to `value_ = addressof(val)`; returns `{}` (`suspend_always`), so
the coroutine suspends and control returns to its resumer
([coroutine.trivial.awaitables]). -/
def yieldValue (m : Machine P) (h : Handle) (val : P.V) : Machine P × Ctl P.E :=
  (m.modifyFrame h fun f => { f with value_ := some val, status := .yield }, .returned)

/-- [coro.generator.promise]/6–8: `yield_value(const remove_reference_t<yielded>& lval)`.
The awaitable stores an object direct-non-list-initialized with `lval`,
makes `value_` point to it and suspends the coroutine. *Throws*: any
exception thrown by the initialization of the stored object; it is then
thrown from the *yield-expression* in the body, which keeps running.
*Preconditions*: `h` is at the top of the stack `sid`. -/
def yieldValueLvalue (m : Machine P) (sid : StackId) (h : Handle) (lval : P.V) :
    Machine P × Ctl P.E :=
  match m.stacks sid with
  | some (t :: _) =>
    if t = h then
      match P.copyInit lval with
      | .ok stored => yieldValue m h stored
      | .error e => (m.modifyFrame h fun f => { f with pending := some e }, .transfer)
    else (m, .undefined)
  | _ => (m, .undefined)

/-- [coro.generator.promise]/10–11:
`yield_value(ranges::elements_of<generator<R2, V2, Alloc2>&&, Unused> g)` and
the lvalue overload. *Preconditions*: `h` is at the top of the stack `sid`
(`*x.active_`), and the coroutine referred to by `g.range.coroutine_` is
suspended at its initial suspend point. The awaitable takes ownership of
`g.range`; `await_ready` returns `false`; `await_suspend` pushes
`g.range.coroutine_` onto `*x.active_` and resumes that coroutine. -/
def yieldValueGenerator (m : Machine P) (sid : StackId) (h : Handle) (g : Generator) :
    Machine P × Ctl P.E :=
  match m.stacks sid, g.coroutine with
  | some (t :: rest), some hg =>
    match m.frames hg with
    | some fg =>
      if t = h ∧ fg.status = .initial then
        ((m.modifyFrame h fun f => { f with awaited := some g, status := .nested }).setStack sid
            (some (hg :: t :: rest)),
         .transfer)
      else (m, .undefined)
    | none => (m, .undefined)
  | _, _ => (m, .undefined)

/-- [coro.generator.promise]/11: `await_resume` of the awaitable returned by
the `elements_of` overloads evaluates `rethrow_exception(except_)` if
`bool(except_)` is `true` and otherwise has no effects. The `except_`
consulted is that of the promise of the nested generator `g.range`, the one
that `unhandled_exception` (paragraph 16) assigns to. Also delivers an
exception pending from paragraph 8. Returns the exception thrown, if any. -/
def awaitResume (m : Machine P) (f : Frame P) : Option P.E :=
  match f.pending with
  | some e => some e
  | none =>
    match f.awaited with
    | some g =>
      match g.coroutine with
      | some hg =>
        match m.frames hg with
        | some fg => fg.except_
        | none => none
      | none => none
    | none => none

/-- Result of `unhandled_exception()`. -/
inductive Unhandled (E : Type) where
  /-- The exception was rethrown (`throw;`). -/
  | rethrown (e : E)
  /-- The exception was stored in `except_`; the function returned. -/
  | stored
  /-- Precondition violated. -/
  | undefined

/-- [coro.generator.promise]/15–16: `unhandled_exception()` with current
exception `e`. *Preconditions*: `h` is at the top of the stack `sid`
(`*x.active_`). *Effects*: if `h` is the sole element of the stack,
equivalent to `throw;`, otherwise assigns `current_exception()` to
`except_`. -/
def unhandledException (m : Machine P) (sid : StackId) (h : Handle) (e : P.E) :
    Machine P × Unhandled P.E :=
  match m.stacks sid with
  | some (t :: rest) =>
    if t = h then
      if rest.isEmpty then (m, .rethrown e)
      else (m.modifyFrame h fun f => { f with except_ := some e }, .stored)
    else (m, .undefined)
  | _ => (m, .undefined)

end Promise

/-- A call of a generator coroutine with body `c` ([dcl.fct.def.coroutine]):
a coroutine state is allocated (`promise_type::operator new`), the promise is
constructed (`value_ = nullptr`, `except_` empty), `get_return_object()`
produces the returned generator, and since `initial_suspend()` returns
`suspend_always` the coroutine is suspended at its initial suspend point. -/
def callCoroutine (m : Machine P) (c : Cont P) : Machine P × Generator :=
  Promise.getReturnObject
    { m with
      frames := fun k =>
        if k = m.nextHandle then
          some { cont := c, status := .initial, value_ := none, except_ := none,
                 awaited := none, pending := none }
        else m.frames k
      nextHandle := m.nextHandle + 1 }
    m.nextHandle

/-- [coro.generator.promise]/13: `yield_value(ranges::elements_of<R, Alloc> r)`
is equivalent to calling the coroutine lambda `nested` on the range (here
`Cont.range r`) and returning
`yield_value(ranges::elements_of(nested(...)))`. -/
def Promise.yieldValueRange (m : Machine P) (sid : StackId) (h : Handle) (r : P.Range) :
    Machine P × Ctl P.E :=
  let c := callCoroutine m (.range r)
  Promise.yieldValueGenerator c.1 sid h c.2

/-! ## Resumption -/

/-- One step of `x.active_->top().resume()` ([coroutine.handle.resumption])
on the stack `sid`: the coroutine at the top continues from its suspend
point until its next promise interaction. Resuming a coroutine suspended at
its final suspend point, or with an empty stack, is undefined. -/
def stepTop (m : Machine P) (sid : StackId) : Machine P × Ctl P.E :=
  match m.stacks sid with
  | some (h :: _) =>
    match m.frames h with
    | some f =>
      if f.status = .final then (m, .undefined) else
      -- `await_resume` of the awaitable at which the coroutine is suspended
      let exc := Promise.awaitResume m f
      -- the awaitable (and a generator it owns) is destroyed
      let m1 := match f.awaited with
        | some g => g.destroy m
        | none => m
      let resumed (c : Cont P) : Machine P :=
        m1.setFrame h (some { f with cont := c, status := .running, awaited := none, pending := none })
      match f.cont.step exc with
      | .yield v next => Promise.yieldValue (resumed next) h v
      | .yieldLvalue v next => Promise.yieldValueLvalue (resumed next) sid h v
      | .yieldGenerator fn next =>
        let c := callCoroutine (resumed next) (.user (P.start fn))
        Promise.yieldValueGenerator c.1 sid h c.2
      | .yieldRange r next => Promise.yieldValueRange (resumed next) sid h r
      | .ret => Promise.finalSuspend (resumed f.cont) sid h
      | .throw e =>
        match Promise.unhandledException (resumed f.cont) sid h e with
        | (m2, .rethrown e') =>
          -- [dcl.fct.def.coroutine]: if `unhandled_exception` exits via an
          -- exception, the coroutine is considered suspended at its final
          -- suspend point
          (m2.modifyFrame h fun f => { f with status := .final }, .threw e')
        | (m2, .stored) => Promise.finalSuspend m2 sid h
        | (m2, .undefined) => (m2, .undefined)
    | none => (m, .undefined)
  | _ => (m, .undefined)

/-- `x.active_->top().resume()`: iterate `stepTop` while control transfers
between coroutines of the stack, for at most `fuel` transfers. `none` means
the fuel ran out. -/
def run : Nat → Machine P → StackId → Option (Outcome P Unit)
  | 0, _, _ => none
  | n + 1, m, sid =>
    match (stepTop m sid).2 with
    | .transfer => run n (stepTop m sid).1 sid
    | .returned => some (.ok (stepTop m sid).1 ())
    | .threw e => some (.threw (stepTop m sid).1 e)
    | .undefined => some .undefined

/-- The resumption relation: `resume()` on the top of stack `sid` in state `m`
terminates with outcome `o`. -/
def Resumes (m : Machine P) (sid : StackId) (o : Outcome P Unit) : Prop :=
  ∃ fuel, run fuel m sid = some o

/-! ## [coro.generator.members]: `begin` -/

/-- [coro.generator.members]/8–10: `begin()`. *Preconditions*: `coroutine_`
refers to a coroutine suspended at its initial suspend point. *Effects*:
pushes `coroutine_` into `*active_`, then evaluates `coroutine_.resume()`.
*Returns*: an iterator whose `coroutine_` refers to the same coroutine. -/
def Generator.begin_ (fuel : Nat) (m : Machine P) (g : Generator) : Option (Outcome P Iterator) :=
  match g.coroutine, g.active with
  | some h, some sid =>
    match m.frames h, m.stacks sid with
    | some f, some stk =>
      if f.status = .initial then
        (run fuel (m.setStack sid (some (h :: stk))) sid).map
          (Outcome.map fun _ => { coroutine := some h })
      else some .undefined
    | _, _ => some .undefined
  | _, _ => some .undefined

/-! ## [coro.generator.iterator] -/

namespace Iterator

/-- [coro.generator.iterator]/1: `iterator(iterator&& other) noexcept`
initializes `coroutine_` with `exchange(other.coroutine_, {})`. Returns the
new iterator and the new state of `other`. -/
def moveConstruct (other : Iterator) : Iterator × Iterator :=
  ({ coroutine := other.coroutine }, { coroutine := none })

/-- [coro.generator.iterator]/2–3: `operator=(iterator&& other) noexcept` is
equivalent to `coroutine_ = exchange(other.coroutine_, {})` and returns
`*this`. Returns the new `*this` and the new state of `other`. -/
def moveAssign (_self other : Iterator) : Iterator × Iterator :=
  ({ coroutine := other.coroutine }, { coroutine := none })

/-- [coro.generator.iterator]/4–5: `operator*()`. *Preconditions*: for some
generator object `x` (whose stack is `sid`), `coroutine_` is in `*x.active_`
and `x.active_->top()` refers to a suspended coroutine with promise object
`p`. *Effects*: `return static_cast<reference>(*p.value_);` — `cast` is that
conversion. `none` is undefined behavior (precondition violated, or `value_`
null). -/
def deref {R : Type} (cast : P.V → R) (m : Machine P) (sid : StackId) (it : Iterator) : Option R :=
  match it.coroutine, m.stacks sid with
  | some h, some (top :: rest) =>
    if (top :: rest).contains h then
      match m.frames top with
      | some p => if p.status = .running then none else p.value_.map cast
      | none => none
    else none
  | _, _ => none

/-- [coro.generator.iterator]/6–8: `operator++()`. *Preconditions*: for some
generator object `x` (whose stack is `sid`), `coroutine_` is in
`*x.active_`. *Effects*: equivalent to `x.active_->top().resume()`.
*Returns*: `*this`. -/
def incr (fuel : Nat) (m : Machine P) (sid : StackId) (it : Iterator) :
    Option (Outcome P Iterator) :=
  match it.coroutine, m.stacks sid with
  | some h, some stk =>
    if stk.contains h then (run fuel m sid).map (Outcome.map fun _ => it)
    else some .undefined
  | _, _ => some .undefined

/-- [coro.generator.iterator]/9: `void operator++(int)` is equivalent to
`++*this` (the result is discarded). -/
def postIncr (fuel : Nat) (m : Machine P) (sid : StackId) (it : Iterator) :
    Option (Outcome P Unit) :=
  (incr fuel m sid it).map (Outcome.map fun _ => ())

/-- [coro.generator.iterator]/10: `operator==(const iterator& i, default_sentinel_t)`
is equivalent to `return i.coroutine_.done();` ([coroutine.handle.observers]:
`done()` requires a handle to a suspended coroutine and is `true` iff it is
suspended at its final suspend point). `none` is undefined behavior. -/
def eqSentinel (m : Machine P) (i : Iterator) (_ : DefaultSentinel) : Option Bool :=
  match i.coroutine with
  | some h =>
    match m.frames h with
    | some f => if f.status = .running then none else some (decide (f.status = .final))
    | none => none
  | none => none

end Iterator

/-! ## [coroutine.generator.overview]: the sequence of elements -/

/-- The observable result of iterating a generator. -/
inductive Trace (V E : Type) where
  /-- Iteration ended after producing these elements. -/
  | done (elements : List V)
  /-- An exception left `begin()` or `operator++` after these elements. -/
  | threw (elements : List V) (e : E)
  /-- Undefined behavior was reached. -/
  | undefined (elements : List V)
  /-- A resumption did not finish within the fuel given. -/
  | outOfFuel (elements : List V)
  deriving Repr, DecidableEq

/-- The loop `for (; count != 0 && it != end(); ++it, --count) use(*it);`,
i.e. iteration through `views::take(count)` ([range.take]). -/
def drain (fuel : Nat) : Nat → Machine P → Generator → StackId → Iterator → List P.V →
    Trace P.V P.E
  | 0, _, _, _, _, acc => .done acc
  | k + 1, m, g, sid, it, acc =>
    match it.eqSentinel m g.end_ with
    | none => .undefined acc
    | some true => .done acc
    | some false =>
      match it.deref id m sid with
      | none => .undefined acc
      | some v =>
        match it.incr fuel m sid with
        | none => .outOfFuel (acc ++ [v])
        | some (.ok m' it') => drain fuel k m' g sid it' (acc ++ [v])
        | some (.threw _ e) => .threw (acc ++ [v]) e
        | some .undefined => .undefined (acc ++ [v])

/-- [coroutine.generator.overview]/1–2: the sequence of elements presented by
the generator returned from the coroutine call `f`, observed through
`views::take(count)`: the coroutine is repeatedly resumed and each
`co_yield` produces one element; `co_yield elements_of(r)` produces each
element of `r` in turn. -/
def elements (P : Program) (fuel count : Nat) (f : P.Fn) : Trace P.V P.E :=
  let c := callCoroutine (Machine.empty : Machine P) (.user (P.start f))
  match c.2.active with
  | none => .undefined []
  | some sid =>
    match c.2.begin_ fuel c.1 with
    | none => .outOfFuel []
    | some (.ok m it) => drain fuel count m c.2 sid it []
    | some (.threw _ e) => .threw [] e
    | some .undefined => .undefined []

end CppStd.Ranges.Part09

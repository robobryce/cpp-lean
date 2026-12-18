import CppStd.Ranges.Part09.Machine

/-!
# [coro.generator] Range generators — properties and examples

Facts that the draft states or implies about the members specified in
`Machine.lean`, and the draft's example as executable checks.
-/

namespace CppStd.Ranges.Part09

variable {P : Program}

/-! ## [coro.generator.members] -/

/-- [coro.generator.members]/1: after move construction `other` holds a null
handle and a null `active_`. -/
theorem Generator.moveConstruct_other (other : Generator) :
    (Generator.moveConstruct other).2 = { coroutine := none, active := none } := rfl

/-- [coro.generator.members]/2 (note): iterators previously obtained from
`other` are not invalidated by move construction; they become iterators into
`*this`. -/
theorem Generator.moveConstruct_into (m : Machine P) (it : Iterator) (other : Generator)
    (h : it.Into m other) : it.Into m (Generator.moveConstruct other).1 := h

/-- [coro.generator.members]/7 (note): iterators previously obtained from
`other` are not invalidated by assignment; they become iterators into
`*this`. -/
theorem Generator.assignSwap_into (m : Machine P) (it : Iterator) (self other : Generator)
    (h : it.Into m other) : it.Into m (Generator.assignSwap self other).1 := h

/-- [coro.generator.members]/5: the parameter `other` receives the previous
state of `*this` (and is then destroyed). -/
theorem Generator.assignSwap_other (self other : Generator) :
    (Generator.assignSwap self other).2 = self := rfl

/-- Releasing the stack does not touch coroutine states. -/
theorem Generator.freeStack_frames (m : Machine P) (o : Option StackId) :
    (Generator.freeStack m o).frames = m.frames := by
  cases o <;> rfl

/-- Destruction never brings a coroutine state back. -/
theorem Generator.destroyAux_frames_none (n : Nat) (m : Machine P) (g : Generator) (h : Handle)
    (hm : m.frames h = none) : (Generator.destroyAux n m g).frames h = none := by
  induction n generalizing m g with
  | zero => simpa [Generator.destroyAux] using hm
  | succ n ih =>
    unfold Generator.destroyAux
    have hm1 : (Generator.freeStack m g.active).frames h = none := by
      rw [Generator.freeStack_frames]; exact hm
    generalize Generator.freeStack m g.active = m1 at hm1 ⊢
    have hm2 : ∀ k, (m1.setFrame k none).frames h = none := by
      intro k; simp only [Machine.setFrame]; split <;> simp [hm1]
    split
    · exact hm1
    · split
      · exact hm1
      · split
        · exact ih _ _ (hm2 _)
        · exact hm2 _

/-- [coro.generator.members]/3: after `~generator()`, the coroutine referred
to by `coroutine_` has been destroyed. -/
theorem Generator.destroy_frame (m : Machine P) (g : Generator) (h : Handle)
    (hg : g.coroutine = some h) : (g.destroy m).frames h = none := by
  unfold Generator.destroy Generator.destroyAux
  generalize Generator.freeStack m g.active = m1
  have hm2 : (m1.setFrame h none).frames h = none := by simp [Machine.setFrame]
  split
  · simp [hg] at *
  · rename_i h' heq
    rw [hg] at heq
    cases heq
    split
    · assumption
    · split
      · exact Generator.destroyAux_frames_none _ _ _ _ hm2
      · exact hm2

/-- [coro.generator.members]/3: `~generator()` has no effect on coroutines
when `coroutine_` is null. -/
theorem Generator.destroy_null (m : Machine P) (g : Generator) (hg : g.coroutine = none) :
    (g.destroy m).frames = m.frames := by
  unfold Generator.destroy Generator.destroyAux
  simp only [hg]
  exact Generator.freeStack_frames _ _

/-- [coro.generator.members]/8: calling `begin()` when `coroutine_` does not
refer to a coroutine suspended at its initial suspend point is undefined
(in particular a second call, paragraph 11). -/
theorem Generator.begin_undefined (fuel : Nat) (m : Machine P) (g : Generator) (h : Handle)
    (f : Frame P) (hg : g.coroutine = some h) (hf : m.frames h = some f)
    (hs : f.status ≠ .initial) : g.begin_ fuel m = some .undefined := by
  unfold Generator.begin_
  simp only [hg]
  cases g.active with
  | none => rfl
  | some sid =>
    simp only [hf]
    cases m.stacks sid <;> simp [hs]

/-! ## [coro.generator.promise] -/

/-- [coro.generator.promise]/1: the generator returned by
`get_return_object()` refers to the coroutine of the promise and its
`active_` points to an empty stack. -/
theorem Promise.getReturnObject_spec (m : Machine P) (h : Handle) :
    (Promise.getReturnObject m h).2.coroutine = some h ∧
    ∃ sid, (Promise.getReturnObject m h).2.active = some sid ∧
      (Promise.getReturnObject m h).1.stacks sid = some [] :=
  ⟨rfl, m.nextStack, rfl, by simp [Promise.getReturnObject]⟩

/-- A freshly called coroutine is suspended at its initial suspend point with
`value_` null and no stored exception ([coro.generator.promise] synopsis:
`initial_suspend()` returns `suspend_always`). -/
theorem callCoroutine_spec (m : Machine P) (c : Cont P) :
    ∃ h f, (callCoroutine m c).2.coroutine = some h ∧ (callCoroutine m c).1.frames h = some f ∧
      f.status = .initial ∧ f.value_ = none ∧ f.except_ = none :=
  ⟨m.nextHandle,
    { cont := c, status := .initial, value_ := none, except_ := none, awaited := none,
      pending := none },
    rfl, by simp [callCoroutine, Promise.getReturnObject], rfl, rfl, rfl⟩

/-- [coro.generator.promise]/3: with the precondition satisfied,
`final_suspend` pops the handle; the coroutine is then at its final suspend
point; control returns to the resumer exactly when the stack became empty. -/
theorem Promise.finalSuspend_spec (m : Machine P) (sid : StackId) (h : Handle)
    (rest : List Handle) (f : Frame P) (hs : m.stacks sid = some (h :: rest))
    (hf : m.frames h = some f) :
    (Promise.finalSuspend m sid h).1.stacks sid = some rest ∧
    (Promise.finalSuspend m sid h).1.frames h = some { f with status := .final } ∧
    (Promise.finalSuspend m sid h).2 = (if rest.isEmpty then .returned else .transfer) := by
  simp [Promise.finalSuspend, hs, Machine.setStack, Machine.modifyFrame, Machine.setFrame, hf]

/-- [coro.generator.promise]/2: `final_suspend` called by a coroutine that is
not at the top of the stack is undefined. -/
theorem Promise.finalSuspend_undefined (m : Machine P) (sid : StackId) (h t : Handle)
    (rest : List Handle) (hs : m.stacks sid = some (t :: rest)) (hne : t ≠ h) :
    (Promise.finalSuspend m sid h).2 = .undefined := by
  simp [Promise.finalSuspend, hs, hne]

/-- [coro.generator.promise]/4–5: `yield_value(val)` makes `value_` point to
`val`, and the coroutine suspends, returning control to its resumer. -/
theorem Promise.yieldValue_spec (m : Machine P) (h : Handle) (v : P.V) (f : Frame P)
    (hf : m.frames h = some f) :
    (Promise.yieldValue m h v).1.frames h = some { f with value_ := some v, status := .yield } ∧
    (Promise.yieldValue m h v).2 = .returned := by
  simp [Promise.yieldValue, Machine.modifyFrame, Machine.setFrame, hf]

/-- [coro.generator.promise]/7: when the initialization of the stored object
succeeds, the copying overload behaves as `yield_value` on the stored
object. -/
theorem Promise.yieldValueLvalue_ok (m : Machine P) (sid : StackId) (h : Handle)
    (rest : List Handle) (v stored : P.V) (hs : m.stacks sid = some (h :: rest))
    (hc : P.copyInit v = .ok stored) :
    Promise.yieldValueLvalue m sid h v = Promise.yieldValue m h stored := by
  simp [Promise.yieldValueLvalue, hs, hc]

/-- [coro.generator.promise]/8: when the initialization of the stored object
throws, the coroutine is not suspended and `value_` is unchanged. -/
theorem Promise.yieldValueLvalue_throws (m : Machine P) (sid : StackId) (h : Handle)
    (rest : List Handle) (v : P.V) (e : P.E) (f : Frame P)
    (hs : m.stacks sid = some (h :: rest)) (hf : m.frames h = some f)
    (hc : P.copyInit v = .error e) :
    (Promise.yieldValueLvalue m sid h v).2 = .transfer ∧
    (Promise.yieldValueLvalue m sid h v).1.frames h = some { f with pending := some e } := by
  simp [Promise.yieldValueLvalue, hs, hc, Machine.modifyFrame, Machine.setFrame, hf]

/-- [coro.generator.promise]/11: with the preconditions satisfied, the nested
generator's coroutine is pushed onto `*x.active_` and control transfers to
it; the awaitable owns `g`. -/
theorem Promise.yieldValueGenerator_spec (m : Machine P) (sid : StackId) (h hg : Handle)
    (rest : List Handle) (g : Generator) (f fg : Frame P)
    (hs : m.stacks sid = some (h :: rest)) (hgc : g.coroutine = some hg)
    (hf : m.frames h = some f) (hfg : m.frames hg = some fg) (hi : fg.status = .initial) :
    (Promise.yieldValueGenerator m sid h g).1.stacks sid = some (hg :: h :: rest) ∧
    (Promise.yieldValueGenerator m sid h g).1.frames h =
      some { f with awaited := some g, status := .nested } ∧
    (Promise.yieldValueGenerator m sid h g).2 = .transfer := by
  simp [Promise.yieldValueGenerator, hs, hgc, hfg, hi, Machine.setStack, Machine.modifyFrame,
    Machine.setFrame, hf]

/-- [coro.generator.promise]/10: yielding a generator whose coroutine is not
suspended at its initial suspend point is undefined. -/
theorem Promise.yieldValueGenerator_undefined (m : Machine P) (sid : StackId) (h hg : Handle)
    (g : Generator) (fg : Frame P) (hgc : g.coroutine = some hg)
    (hfg : m.frames hg = some fg) (hi : fg.status ≠ .initial) :
    (Promise.yieldValueGenerator m sid h g).2 = .undefined := by
  unfold Promise.yieldValueGenerator
  simp only [hgc]
  cases m.stacks sid with
  | none => rfl
  | some stk => cases stk <;> simp [hfg, hi]

/-- [coro.generator.promise]/11: `await_resume` has no effects when no
exception is pending and the nested generator's `except_` is empty. -/
theorem Promise.awaitResume_none (m : Machine P) (f fg : Frame P) (g : Generator) (hg : Handle)
    (hp : f.pending = none) (ha : f.awaited = some g) (hgc : g.coroutine = some hg)
    (hfg : m.frames hg = some fg) (he : fg.except_ = none) :
    Promise.awaitResume m f = none := by
  simp [Promise.awaitResume, hp, ha, hgc, hfg, he]

/-- [coro.generator.promise]/11: `await_resume` rethrows the stored
exception when `bool(except_)` is `true`. -/
theorem Promise.awaitResume_some (m : Machine P) (f fg : Frame P) (g : Generator) (hg : Handle)
    (e : P.E) (hp : f.pending = none) (ha : f.awaited = some g) (hgc : g.coroutine = some hg)
    (hfg : m.frames hg = some fg) (he : fg.except_ = some e) :
    Promise.awaitResume m f = some e := by
  simp [Promise.awaitResume, hp, ha, hgc, hfg, he]

/-- [coro.generator.promise]/13: the range overload is, by definition, a call
of the `nested` coroutine followed by the generator overload. -/
theorem Promise.yieldValueRange_eq (m : Machine P) (sid : StackId) (h : Handle) (r : P.Range) :
    Promise.yieldValueRange m sid h r =
      Promise.yieldValueGenerator (callCoroutine m (.range r)).1 sid h
        (callCoroutine m (.range r)).2 := rfl

/-- [coro.generator.promise]/13: the `nested` coroutine yields the next
element of the range, if there is one. -/
theorem Cont.step_range_some (r r' : P.Range) (v : P.V) (h : P.rangeNext r = some (v, r')) :
    (Cont.range r : Cont P).step none = .yield v (.range r') := by
  simp [Cont.step, h]

/-- [coro.generator.promise]/13: the `nested` coroutine returns when `i == s`. -/
theorem Cont.step_range_none (r : P.Range) (h : P.rangeNext r = none) :
    (Cont.range r : Cont P).step none = .ret := by
  simp [Cont.step, h]

/-- [coro.generator.promise]/16: if the coroutine is the sole element of
`*x.active_`, `unhandled_exception()` rethrows and leaves `except_` alone. -/
theorem Promise.unhandledException_sole (m : Machine P) (sid : StackId) (h : Handle) (e : P.E)
    (hs : m.stacks sid = some [h]) :
    Promise.unhandledException m sid h e = (m, .rethrown e) := by
  simp [Promise.unhandledException, hs]

/-- [coro.generator.promise]/16: otherwise the exception is stored in
`except_` and the function returns. -/
theorem Promise.unhandledException_nested (m : Machine P) (sid : StackId) (h t : Handle)
    (rest : List Handle) (e : P.E) (f : Frame P) (hs : m.stacks sid = some (h :: t :: rest))
    (hf : m.frames h = some f) :
    (Promise.unhandledException m sid h e).1.frames h = some { f with except_ := some e } ∧
    (∃ m', Promise.unhandledException m sid h e = (m', .stored)) := by
  simp [Promise.unhandledException, hs, Machine.modifyFrame, Machine.setFrame, hf]

/-! ## Resumption is deterministic -/

/-- More fuel does not change the outcome of a resumption. -/
theorem run_succ (n : Nat) (m : Machine P) (sid : StackId) (o : Outcome P Unit)
    (h : run n m sid = some o) : run (n + 1) m sid = some o := by
  induction n generalizing m with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h ⊢
    cases hc : (stepTop m sid).2 with
    | transfer => rw [hc] at h; simp only at h ⊢; exact ih _ h
    | returned => rw [hc] at h; simpa using h
    | threw e => rw [hc] at h; simpa using h
    | undefined => rw [hc] at h; simpa using h

/-- More fuel does not change the outcome of a resumption. -/
theorem run_add (n k : Nat) (m : Machine P) (sid : StackId) (o : Outcome P Unit)
    (h : run n m sid = some o) : run (n + k) m sid = some o := by
  induction k with
  | zero => exact h
  | succ k ih => exact run_succ _ _ _ _ ih

/-- `resume()` has at most one outcome: the semantics of this subclause is
deterministic given the coroutine bodies. -/
theorem Resumes.unique (m : Machine P) (sid : StackId) (o₁ o₂ : Outcome P Unit)
    (h₁ : Resumes m sid o₁) (h₂ : Resumes m sid o₂) : o₁ = o₂ := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  have a := run_add n₁ n₂ m sid o₁ h₁
  have b := run_add n₂ n₁ m sid o₂ h₂
  rw [Nat.add_comm] at b
  rw [a] at b
  exact Option.some.inj b

/-! ## [coro.generator.iterator] -/

/-- [coro.generator.iterator]/1: the moved-from iterator holds a null handle,
and the new iterator refers to the same coroutine. -/
theorem Iterator.moveConstruct_spec (other : Iterator) :
    (Iterator.moveConstruct other).1 = other ∧
    (Iterator.moveConstruct other).2.coroutine = none := ⟨rfl, rfl⟩

/-- [coro.generator.iterator]/2: move assignment has the same effect on the
handles as move construction, whatever `*this` held. -/
theorem Iterator.moveAssign_eq (self other : Iterator) :
    Iterator.moveAssign self other = Iterator.moveConstruct other := rfl

/-- [coro.generator.iterator]/4: dereferencing an iterator whose
`coroutine_` is not in `*x.active_` is undefined. -/
theorem Iterator.deref_undefined {R : Type} (cast : P.V → R) (m : Machine P) (sid : StackId)
    (h : Handle) (stk : List Handle) (hs : m.stacks sid = some stk) (hn : h ∉ stk) :
    Iterator.deref cast m sid ⟨some h⟩ = none := by
  unfold Iterator.deref
  simp only [hs]
  cases stk with
  | nil => rfl
  | cons t r => simp at hn ⊢; intro hc; rcases hc with hc | hc <;> simp_all

/-- [coro.generator.iterator]/5: with the preconditions satisfied the result
is `static_cast<reference>(*p.value_)` for the promise `p` of the coroutine
at the top of the stack. -/
theorem Iterator.deref_spec {R : Type} (cast : P.V → R) (m : Machine P) (sid : StackId)
    (h top : Handle) (rest : List Handle) (p : Frame P) (v : P.V)
    (hs : m.stacks sid = some (top :: rest)) (hin : h ∈ top :: rest)
    (hp : m.frames top = some p) (hsusp : p.status ≠ .running) (hv : p.value_ = some v) :
    Iterator.deref cast m sid ⟨some h⟩ = some (cast v) := by
  rcases List.mem_cons.mp hin with h1 | h1 <;> simp [Iterator.deref, hs, hp, hsusp, hv, h1]

/-- [coro.generator.iterator]/6: incrementing an iterator whose `coroutine_`
is not in `*x.active_` is undefined. -/
theorem Iterator.incr_undefined (fuel : Nat) (m : Machine P) (sid : StackId) (h : Handle)
    (stk : List Handle) (hs : m.stacks sid = some stk) (hn : h ∉ stk) :
    Iterator.incr fuel m sid ⟨some h⟩ = some .undefined := by
  simp [Iterator.incr, hs, hn]

/-- [coro.generator.iterator]/7–8: with the precondition satisfied,
`operator++` is `x.active_->top().resume()` and returns `*this`. -/
theorem Iterator.incr_spec (fuel : Nat) (m : Machine P) (sid : StackId) (h : Handle)
    (stk : List Handle) (hs : m.stacks sid = some stk) (hin : h ∈ stk) :
    Iterator.incr fuel m sid ⟨some h⟩ =
      (run fuel m sid).map (Outcome.map fun _ => (⟨some h⟩ : Iterator)) := by
  simp [Iterator.incr, hs, hin]

/-- [coro.generator.iterator]/10: comparison with `default_sentinel` is
`coroutine_.done()`. -/
theorem Iterator.eqSentinel_spec (m : Machine P) (h : Handle) (f : Frame P) (s : DefaultSentinel)
    (hf : m.frames h = some f) (hsusp : f.status ≠ .running) :
    Iterator.eqSentinel m ⟨some h⟩ s = some (decide (f.status = .final)) := by
  simp [Iterator.eqSentinel, hf, hsusp]

/-! ## Examples -/

section Examples

/-- [coroutine.generator.overview]/2 example:
`generator<int> ints(int start = 0) { while (true) co_yield start++; }`.
The body state is the value of `start`. -/
abbrev intsProgram : Program where
  V := Nat
  E := Unit
  Fn := Nat
  State := Nat
  Range := List Nat
  start := id
  step := fun n _ => .yield n (n + 1)
  rangeNext := fun
    | [] => none
    | x :: xs => some (x, xs)
  copyInit := .ok

/-- [coroutine.generator.overview]/2 example:
`for (auto i : ints() | views::take(3)) cout << i << ' ';` prints `0 1 2`. -/
example : (elements intsProgram 10 3 0 : Trace Nat Unit) = .done [0, 1, 2] := by decide

#guard (elements intsProgram 10 3 0 : Trace Nat Unit) = .done [0, 1, 2]
#guard (elements intsProgram 10 5 7 : Trace Nat Unit) = .done [7, 8, 9, 10, 11]
#guard (elements intsProgram 10 0 0 : Trace Nat Unit) = .done []

/-- [coro.generator.members]/11 (note): calling `begin` more than once on the
same generator has undefined behavior. -/
example :
    (let c := callCoroutine (Machine.empty : Machine intsProgram) (.user 0)
     match c.2.begin_ 10 c.1 with
     | some (.ok m' _) =>
       (match c.2.begin_ 10 m' with
        | some .undefined => true
        | _ => false)
     | _ => false) = true := by decide

/-- Coroutines used by the examples below. -/
inductive DemoFn where
  | outer | inner | thrower | propagator | catcher | copier | recursive (depth : Nat)
  deriving Repr, DecidableEq

/-- A program exercising every `yield_value` overload:
```
generator<int> inner()  { co_yield 2; co_yield 3; }
generator<int> outer()  { co_yield 1; co_yield elements_of(inner()); co_yield 4;
                          co_yield elements_of(vector{5, 6}); const int x = 7; co_yield x; }
generator<int> thrower()    { co_yield 10; throw "boom"; }
generator<int> propagator() { co_yield elements_of(thrower()); co_yield 11; }
generator<int> catcher()    { try { co_yield elements_of(thrower()); } catch (...) { co_yield 99; } }
generator<int> copier()     { const int x = 13; try { co_yield x; } catch (...) { co_yield 0; } }
generator<int> recursive(int d) { co_yield d; if (d) co_yield elements_of(recursive(d - 1)); }
```
where copying the value 13 throws. -/
abbrev demoProgram : Program where
  V := Nat
  E := String
  Fn := DemoFn
  State := DemoFn × Nat
  Range := List Nat
  start := fun f => (f, 0)
  step := fun s exc =>
    match s, exc with
    | (.outer, 0), none => .yield 1 (.outer, 1)
    | (.outer, 1), none => .yieldGenerator .inner (.outer, 2)
    | (.outer, 2), none => .yield 4 (.outer, 3)
    | (.outer, 3), none => .yieldRange [5, 6] (.outer, 4)
    | (.outer, 4), none => .yieldLvalue 7 (.outer, 5)
    | (.inner, 0), none => .yield 2 (.inner, 1)
    | (.inner, 1), none => .yield 3 (.inner, 2)
    | (.thrower, 0), none => .yield 10 (.thrower, 1)
    | (.thrower, 1), none => .throw "boom"
    | (.propagator, 0), none => .yieldGenerator .thrower (.propagator, 1)
    | (.propagator, 1), none => .yield 11 (.propagator, 2)
    | (.catcher, 0), none => .yieldGenerator .thrower (.catcher, 1)
    | (.catcher, 1), some _ => .yield 99 (.catcher, 2)
    | (.copier, 0), none => .yieldLvalue 13 (.copier, 1)
    | (.copier, 1), some _ => .yield 0 (.copier, 2)
    | (.recursive d, 0), none => .yield d (.recursive d, 1)
    | (.recursive (d + 1), 1), none => .yieldGenerator (.recursive d) (.recursive (d + 1), 2)
    | _, some e => .throw e
    | _, none => .ret
  rangeNext := fun
    | [] => none
    | x :: xs => some (x, xs)
  copyInit := fun v => if v = 13 then .error "copy failed" else .ok v

/-- [coroutine.generator.overview]/2: `co_yield` produces one element;
`co_yield elements_of(r)` produces each element of `r` in turn, for nested
generators ([coro.generator.promise]/11) and other ranges (paragraph 13). -/
example : (elements demoProgram 10 100 .outer : Trace Nat String) =
    .done [1, 2, 3, 4, 5, 6, 7] := by decide

#guard (elements demoProgram 10 100 .inner : Trace Nat String) = .done [2, 3]
#guard (elements demoProgram 10 4 .outer : Trace Nat String) = .done [1, 2, 3, 4]

-- [coro.generator.promise]/16: an exception escaping the root coroutine is
-- rethrown to the caller of `operator++`.
#guard (elements demoProgram 10 100 .thrower : Trace Nat String) = .threw [10] "boom"

-- [coro.generator.promise]/11, /16: an exception escaping a nested generator
-- is stored, rethrown by `await_resume` in the yielding coroutine, and (not
-- being caught there) leaves `operator++`.
#guard (elements demoProgram 10 100 .propagator : Trace Nat String) = .threw [10] "boom"

-- [coro.generator.promise]/11: the yielding coroutine can catch it and go on.
#guard (elements demoProgram 10 100 .catcher : Trace Nat String) = .done [10, 99]

-- [coro.generator.promise]/8: an exception from initializing the stored
-- object is thrown from the yield-expression.
#guard (elements demoProgram 10 100 .copier : Trace Nat String) = .done [0]

-- [coro.generator.promise]/3, /11: recursion to arbitrary depth; one
-- `operator++` may unwind several finished generators.
#guard (elements demoProgram 10 100 (.recursive 4) : Trace Nat String) = .done [4, 3, 2, 1, 0]

-- A single resumption that needs more coroutine transfers than the fuel.
#guard (elements demoProgram 2 100 (.recursive 4) : Trace Nat String) = .outOfFuel [4, 3, 2, 1, 0]

/-- [coro.generator.members]/3–4: destroying the root generator while nested
generators are active destroys the entire stack of yielded generators: no
coroutine state remains. -/
example :
    (let c := callCoroutine (Machine.empty : Machine demoProgram) (.user (.recursive 3, 0))
     match c.2.begin_ 10 c.1 with
     | some (.ok m it) =>
       (match it.incr 10 m 0 with
        | some (.ok m' _) =>
          -- two coroutines are now live: `recursive(3)` and `recursive(2)`
          let live (m : Machine demoProgram) := (List.range 8).filter fun h => (m.frames h).isSome
          live m' == [0, 1] && live (c.2.destroy m') == []
        | _ => false)
     | _ => false) = true := by decide

/-- [coro.generator.iterator]/10, [coro.generator.members]/12: after the
coroutine has finished, the iterator compares equal to `end()`, and a
further `operator++` is undefined (the stack is empty). -/
example :
    (let c := callCoroutine (Machine.empty : Machine demoProgram) (.user (.recursive 0, 0))
     match c.2.begin_ 10 c.1 with
     | some (.ok m it) =>
       (match it.incr 10 m 0 with
        | some (.ok m' it') =>
          it'.eqSentinel m' c.2.end_ == some true &&
          (match it'.incr 10 m' 0 with
           | some .undefined => true
           | _ => false)
        | _ => false)
     | _ => false) = true := by decide

end Examples

end CppStd.Ranges.Part09

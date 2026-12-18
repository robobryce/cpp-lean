import CppStd.Core

/-!
# [futures]: shared vocabulary

Minimal local definitions of entities that are defined elsewhere in the draft
and are not in `CppStd.Core`: threads, exceptions and `exception_ptr`,
`error_code` / `error_condition` / `error_category`, allocators and the type
traits used by `async` and `packaged_task`. Each docstring names the owning
subclause label. The member-specification structure used for every library
function of the unit is defined here too.
-/

namespace CppStd.Threads.Part07

/-! ## Threads ([intro.multithread.general], [thread.thread]) -/

/-- Identity of an execution agent (thread) ([intro.multithread.general]/3). -/
abbrev ThreadId := Nat

/-- Identity of an object with thread storage duration
([basic.stc.thread]): the owning thread and an index among that thread's
objects. -/
structure ThreadObject where
  /-- The thread whose storage duration the object has. -/
  thread : ThreadId
  /-- Index of the object among that thread's objects. -/
  index : Nat
  deriving Repr, DecidableEq, Inhabited

/-! ## Exceptions ([except.throw], [except.exception.ptr], [except.exception]) -/

/-- An exception object as seen by this clause: its dynamic type name and
its `what()` string ([except.exception]/1, [except.exception]/6). -/
structure Exception where
  /-- Dynamic type, e.g. `"future_error"`. -/
  type : String
  /-- `what()`. -/
  what : String
  deriving Repr, DecidableEq, Inhabited

/-- `std::bad_alloc` ([new.bad.alloc]/1). -/
def badAllocException : Exception where
  type := "bad_alloc"
  what := "std::bad_alloc"

/-- A `std::system_error` with the given error code
([system.err.errno.general]/1). -/
def systemErrorException (code : ErrorCode) : Exception where
  type := "system_error"
  what := "system_error"

/-- `std::exception_ptr` ([except.exception.ptr]): a null pointer or a
reference to an exception object. Modelled as an optional exception object. -/
abbrev ExceptionPtr := Option Exception

/-! ## Error support ([system.error], [system.error.errcat], [system.error.errcode],
[system.error.errcondition]) -/

/-- Identity of an `error_category` object: comparisons of categories in
[system.error] compare the addresses of the category objects. -/
abbrev CategoryId := Nat

/-- `std::error_code` ([system.error.errcode]/1): a value and a reference to
a category (the category's identity). -/
structure ErrorCode where
  /-- `value()`. -/
  value : Int
  /-- `category()` ([system.error.errcode]/10): identifies the category
  object. -/
  category : CategoryId
  deriving Repr, DecidableEq, Inhabited

/-- `std::error_condition` ([system.error.errcondition]/1). -/
structure ErrorCondition where
  /-- `value()`. -/
  value : Int
  /-- `category()`. -/
  category : CategoryId
  deriving Repr, DecidableEq, Inhabited

/-- `std::error_category` ([system.error.errcat]/1): the virtual functions
`name()`, `message()`, `default_error_condition()` and the two `equivalent()`
overloads. -/
structure ErrorCategory where
  /-- Identity of the object (`addressof`). -/
  id : CategoryId
  /-- `name()`: a pointer to a ntbs naming the category. -/
  name : String
  /-- `message(ev)`: the message for error value `ev`. -/
  message : Int → String
  /-- `default_error_condition(ev)`. -/
  default_error_condition : Int → ErrorCondition
  /-- `equivalent(const error_code& code, int condition) const noexcept`. -/
  equivalent_code : ErrorCode → Int → Bool
  /-- `equivalent(int code, const error_condition& condition) const noexcept`. -/
  equivalent_cond : Int → ErrorCondition → Bool
  deriving Inhabited

namespace ErrorCategory

/-- `*this == cat` ([system.error.errcat]/13): the same category object. -/
def same (c : ErrorCategory) (cat : CategoryId) : Bool := cat == c.id

/-- The behaviour specified for `error_category::default_error_condition`
([system.error.errcat]/18): `error_condition(ev, *this)`. -/
def baseDefaultErrorCondition (c : ErrorCategory) (ev : Int) : ErrorCondition :=
  ⟨ev, c.id⟩

/-- The behaviour specified for `error_category::equivalent(const error_code&, int)`
([system.error.errcat]/16): `*this == code.category() && condition == code.value()`. -/
def baseEquivalentCode (c : ErrorCategory) (code : ErrorCode) (condition : Int) : Bool :=
  c.same code.category && code.value == condition

/-- The behaviour specified for `error_category::equivalent(int, const error_condition&)`
([system.error.errcat]/17): `*this == condition.category() && code == condition.value()`. -/
def baseEquivalentCond (c : ErrorCategory) (code : Int) (condition : ErrorCondition) : Bool :=
  c.same condition.category && code == condition.value

/-- The object "behaves as specified for the class `error_category`"
([system.error.errcat]): its `default_error_condition` and `equivalent`
virtual functions have the behaviour specified for the base class. -/
def BehavesAsBase (c : ErrorCategory) : Prop :=
  c.default_error_condition = c.baseDefaultErrorCondition ∧
    c.equivalent_code = c.baseEquivalentCode ∧ c.equivalent_cond = c.baseEquivalentCond

/-- A category object that is exactly the base-class behaviour, named `n`. -/
def ofName (id : CategoryId) (n : String) (msg : Int → String) : ErrorCategory where
  id := id
  name := n
  message := msg
  default_error_condition := fun ev => ⟨ev, id⟩
  equivalent_code := fun code cond => code.category == id && code.value == cond
  equivalent_cond := fun code cond => cond.category == id && code == cond.value

theorem ofName_behavesAsBase (id : CategoryId) (n : String) (msg : Int → String) :
    (ErrorCategory.ofName id n msg).BehavesAsBase := by
  refine ⟨rfl, ?_, ?_⟩
  · apply funext; intro code; apply funext; intro cond
    simp [ofName, ErrorCategory.baseEquivalentCode, ErrorCategory.same]
  · apply funext; intro code; apply funext; intro cond
    simp [ofName, ErrorCategory.baseEquivalentCond, ErrorCategory.same]

/-- `error_code(ev, cat)` and `error_condition(ev, cat)` constructors. -/
def toErrorCode (c : ErrorCategory) (ev : Int) : ErrorCode := ⟨ev, c.id⟩
def toErrorCondition (c : ErrorCategory) (ev : Int) : ErrorCondition := ⟨ev, c.id⟩

/-- `ec.message()` ([system.error.errcode]/14): `category().message(value())`,
computed by looking the category up among the known categories. -/
def errorCodeMessage (cats : List ErrorCategory) (ec : ErrorCode) : String :=
  ((cats.find? (·.id == ec.category)).map (·.message ec.value)).getD ""

end ErrorCategory

/-- `is_error_code_enum<E>` ([sys.err.err.code]/2): whether `E`'s values
convert to `error_code` through `make_error_code`. -/
class IsErrorCodeEnum (E : Type) where
  /-- `make_error_code(e)`, enabled by the trait specialization. -/
  makeErrorCode : E → ErrorCode

export IsErrorCodeEnum (makeErrorCode)

/-! ## Allocators and callables ([allocator.requirements.general], [func.invoke]) -/

/-- `std::allocator_arg_t` ([allocator.tag]/1). -/
inductive AllocatorArg where
  | allocator_arg
  deriving Repr, DecidableEq, Inhabited

/-- An allocator object ([allocator.requirements.general]) reduced to what
this clause observes: a label (the stored copy of an allocator, e.g. in
the shared state created by `packaged_task`) and whether a request for
storage succeeds. -/
structure Allocator where
  /-- `a2`: the type name of `allocator_traits<Allocator>::rebind_alloc<unspec>`. -/
  typeName : String
  /-- Whether `allocate` throws `bad_alloc` instead of returning storage. -/
  canAllocate : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `INVOKE<R>(f, t1, ..., tN)` ([func.require]/1): the outcome of invoking a
callable: a value convertible to `R`, or a propagated exception. -/
inductive Outcome (R : Type) where
  /-- The invocation returned `v`. -/
  | value (v : R)
  /-- The invocation exited via an exception, captured in `p`. -/
  | exception (p : ExceptionPtr)
  deriving Repr, DecidableEq

/-! ## Member specifications -/

/-- What a library function does with an argument: the abstract state of
the objects it touches (`S`), its arguments (`A`) and its return value (`R`). -/
structure MemberSpec (S A R : Type) where
  /-- `\expects`: preconditions on the state and arguments. -/
  expects : S → A → Prop
  /-- `\effects`: relation between the state before, the arguments, the state
  after and the return value. -/
  effects : S → A → S → R → Prop
  /-- `\throws` / `\errors` (`mayThrow`): the exceptions the function may throw, from the
  state before and the arguments, with no state change. -/
  mayThrow : S → A → Exception → Prop
  /-- The executable model of the function: a normal return with the new
  state and result, or an exception. -/
  run : S → A → Except Exception (S × R)
  /-- Proof that the model conforms: a normal return satisfies `\effects`. -/
  run_effects : ∀ s a s' r, run s a = Except.ok (s', r) → effects s a s' r
  /-- Proof that the model conforms: an exception satisfies `\throws`. -/
  run_throws : ∀ s a e, run s a = Except.error e → mayThrow s a e
  /-- The model only returns normally when `\expects` holds (a precondition
  violation is outside the domain of `run`). -/
  run_expects : ∀ s a s' r, run s a = Except.ok (s', r) → expects s a

/-- A call `s, a ↝ s', r` conforms to the specification: under the
precondition, the effects relation holds. -/
def MemberSpec.Conforms (sp : MemberSpec S A R) (s : S) (a : A) (s' : S) (r : R) : Prop :=
  sp.expects s a → sp.effects s a s' r

/-- Throws nothing (`noexcept` without a `\throws` clause). -/
def noThrows (S A : Type) : S → A → Exception → Prop := fun _ _ _ => False

/-! ### Combinators for member specifications -/

/-- A member that never throws and whose effect is the function `f`
(`noexcept` members, and members with a single normal behaviour). -/
def MemberSpec.total (expects : S → A → Prop) (f : S → A → S × R)
    (effects : S → A → S → R → Prop) (h : ∀ s a, effects s a (f s a).1 (f s a).2)
    (hexp : ∀ s a, expects s a) : MemberSpec S A R where
  expects := expects
  effects := effects
  mayThrow := fun _ _ _ => False
  run := fun s a => .ok (f s a)
  run_effects := by
    intro s a s' r hp
    have h1 : (Except.ok (f s a) : Except Exception (S × R)) = Except.ok (s', r) := hp
    injection h1 with h2
    have h4 : (f s a).1 = s' := congrArg Prod.fst h2
    have h5 : (f s a).2 = r := congrArg Prod.snd h2
    subst h4; subst h5; exact h s a
  run_throws := fun s a e h => absurd h (by simp)
  run_expects := by
    intro s a s' r hp
    have h1 : (Except.ok (f s a) : Except Exception (S × R)) = Except.ok (s', r) := hp
    injection h1 with h2
    have h4 : (f s a).1 = s' := congrArg Prod.fst h2
    have h5 : (f s a).2 = r := congrArg Prod.snd h2
    subst h4; subst h5; exact hexp s a

/-- A member whose behaviour is `f` when the precondition `pre` holds and
which throws the exception `e s a` otherwise. -/
def MemberSpec.guarded (pre : S → A → Bool) (e : S → A → Exception) (f : S → A → S × R)
    (effects : S → A → S → R → Prop) (mayThrow : S → A → Exception → Prop)
    (h : ∀ s a, pre s a = true → effects s a (f s a).1 (f s a).2)
    (hth : ∀ s a, pre s a = false → mayThrow s a (e s a)) : MemberSpec S A R where
  expects := fun s a => pre s a = true
  effects := effects
  mayThrow := mayThrow
  run := fun s a => if pre s a then .ok (f s a) else .error (e s a)
  run_effects := by
    intro s a s' r hp
    have h1 : (if pre s a = true then (Except.ok (f s a) : Except Exception (S × R))
        else Except.error (e s a)) = Except.ok (s', r) := hp
    by_cases hpre : pre s a = true
    · rw [hpre] at h1
      have h2 := Except.ok.inj h1
      have h4 : (f s a).1 = s' := congrArg Prod.fst h2
      have h5 : (f s a).2 = r := congrArg Prod.snd h2
      subst h4; subst h5; exact h s a hpre
    · rw [Bool.not_eq_true] at hpre; rw [hpre] at h1
      have h2 : (Except.error (e s a) : Except Exception (S × R)) = Except.ok (s', r) := h1
      simp at h2
  run_throws := by
    intro s a ex hp
    have h1 : (if pre s a = true then (Except.ok (f s a) : Except Exception (S × R))
        else Except.error (e s a)) = Except.error ex := hp
    by_cases hpre : pre s a = true
    · rw [hpre] at h1
      have h2 : (Except.ok (f s a) : Except Exception (S × R)) = Except.error ex := h1
      simp at h2
    · rw [Bool.not_eq_true] at hpre; rw [hpre] at h1
      have h2 : (Except.error (e s a) : Except Exception (S × R)) = Except.error ex := h1
      rw [← Except.error.inj h2]; exact hth s a hpre
  run_expects := by
    intro s a s' r hp
    have h1 : (if pre s a = true then (Except.ok (f s a) : Except Exception (S × R))
        else Except.error (e s a)) = Except.ok (s', r) := hp
    by_cases hpre : pre s a = true
    · exact hpre
    · rw [Bool.not_eq_true] at hpre; rw [hpre] at h1
      have h2 : (Except.error (e s a) : Except Exception (S × R)) = Except.ok (s', r) := h1
      simp at h2

/-! ## Strings ([defns.ntbs]) -/

/-- Whether `x` occurs in `cs` as a contiguous prefix of a suffix. -/
def isInfixAux (cs xs : List Char) : Bool :=
  match xs with
  | [] => true
  | _ :: _ =>
    match cs with
    | [] => false
    | _ :: rest => (cs.take xs.length = xs) || isInfixAux rest xs
termination_by cs.length
decreasing_by simp_all

/-- Whether `x` occurs in `s` as a contiguous substring; "an ntbs
incorporating `x`" means `x` is a substring of the ntbs. -/
def incorporates (s : String) (x : String) : Bool := isInfixAux s.toList x.toList

/-- Every ntbs incorporates itself. -/
theorem incorporates_refl (s : String) : incorporates s s = true := by
  suffices ∀ cs : List Char, isInfixAux cs cs = true by
    simp only [incorporates]; exact this s.toList
  intro cs
  induction cs with
  | nil => simp [isInfixAux]
  | cons c rest ih =>
    have h : List.take (List.length (c :: rest)) (c :: rest) = c :: rest := by
      simp
    simp only [isInfixAux, h]
    rw [show decide True = true from rfl, Bool.true_or]

end CppStd.Threads.Part07

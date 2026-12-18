import CppStd.Utilities.Part05.ObjectCons

/-!
# [expected.object.assign], [expected.object.swap]
-/

namespace CppStd.Utilities.Part05
open CppStd

/-! ## [expected.object.assign]/1: *reinit-expected* -/

/-- [expected.object.assign]/1: the three `if constexpr` branches of the
exposition-only function template *reinit-expected*. -/
inductive ReinitStrategy where
  /-- `is_nothrow_constructible_v<T, Args...>`: destroy `oldval`, construct
  `newval` in place. -/
  | direct
  /-- Otherwise `is_nothrow_move_constructible_v<T>`: construct a temporary
  first, then destroy `oldval` and move the temporary into `newval`. -/
  | viaTemporary
  /-- Otherwise: move `oldval` aside, destroy it, try to construct `newval`
  and restore `oldval` from the saved copy on failure. -/
  | guarded
  deriving Repr, DecidableEq

/-- [expected.object.assign]/1: branch selection of
`reinit-expected(T& newval, U& oldval, Args&&...)`. -/
def reinitStrategy (env : TypeEnv) (New : QualType) (Args : List QualType) : ReinitStrategy :=
  if env.nothrowConstructible New Args then .direct
  else if env.nothrowMoveConstructible New then .viaTemporary
  else .guarded

/-- [expected.object.assign]/1: the union of *val* and *unex* during and
after *reinit-expected*: the new member is alive, the old member is alive, or
neither is. -/
inductive Slot (N O : Type) where
  | new (n : N)
  | old (o : O)
  | empty
  deriving Repr, DecidableEq

/-- [expected.object.assign]/1: *reinit-expected*, executably. `construct` is
the construction of the new member from `args...`, `moveN`/`moveO` are the
move constructors of the two member types. Returns the resulting union and
whether the call returned normally or exited via an exception. -/
def reinitExpected {Exn N O : Type} (s : ReinitStrategy) (construct : Except Exn N)
    (moveN : N → Except Exn N) (moveO : O → Except Exn O) (oldval : O) :
    Slot N O × Except Exn Unit :=
  match s with
  | .direct =>
      -- destroy_at(addressof(oldval)); construct_at(addressof(newval), args...)
      match construct with
      | .ok n => (.new n, .ok ())
      | .error x => (.empty, .error x)
  | .viaTemporary =>
      -- T tmp(args...); destroy_at(addressof(oldval)); construct_at(addressof(newval), move(tmp))
      match construct with
      | .error x => (.old oldval, .error x)
      | .ok tmp =>
          match moveN tmp with
          | .ok n => (.new n, .ok ())
          | .error x => (.empty, .error x)
  | .guarded =>
      -- U tmp(move(oldval)); destroy_at(addressof(oldval));
      match moveO oldval with
      | .error x => (.old oldval, .error x)
      | .ok tmp =>
          -- try { construct_at(addressof(newval), args...) }
          match construct with
          | .ok n => (.new n, .ok ())
          | .error x =>
              -- catch (...) { construct_at(addressof(oldval), move(tmp)); throw; }
              match moveO tmp with
              | .ok o => (.old o, .error x)
              | .error y => (.empty, .error y)

/-- [expected.object.assign]/1: the run-time meaning of the trait that
selected the branch: the operation the branch relies on does not throw. -/
def ReinitStrategy.Honoured {Exn N O : Type} (s : ReinitStrategy) (construct : Except Exn N)
    (moveN : N → Except Exn N) (moveO : O → Except Exn O) : Prop :=
  match s with
  | .direct => ∃ n, construct = .ok n
  | .viaTemporary => ∀ t, ∃ n, moveN t = .ok n
  | .guarded => ∀ o, ∃ o', moveO o = .ok o'

/-- [expected.object.assign]/1: if *reinit-expected* returns normally, the
new member is alive. -/
theorem reinitExpected_ok {Exn N O : Type} (s : ReinitStrategy) (construct : Except Exn N)
    (moveN : N → Except Exn N) (moveO : O → Except Exn O) (oldval : O) (r : Slot N O)
    (h : reinitExpected s construct moveN moveO oldval = (r, .ok ())) : ∃ n, r = .new n := by
  cases s <;> simp only [reinitExpected] at h
  · cases construct <;> simp_all
    exact ⟨_, h.symm⟩
  · cases construct with
    | error x => simp at h
    | ok t => cases hm : moveN t <;> simp_all
              exact ⟨_, h.symm⟩
  · cases hm : moveO oldval with
    | error x => simp [hm] at h
    | ok t =>
      cases construct with
      | ok n => simp [hm] at h; exact ⟨_, h.symm⟩
      | error x => cases hm2 : moveO t <;> simp [hm, hm2] at h

/-- [expected.object.assign]/1: the purpose of the three branches. When the
trait that selected the branch is honoured, the union is never left without a
live member: if the call exits via an exception, the old member is alive. -/
theorem reinitExpected_error {Exn N O : Type} (s : ReinitStrategy) (construct : Except Exn N)
    (moveN : N → Except Exn N) (moveO : O → Except Exn O) (oldval : O) (r : Slot N O) (x : Exn)
    (hon : s.Honoured construct moveN moveO)
    (h : reinitExpected s construct moveN moveO oldval = (r, .error x)) : ∃ o, r = .old o := by
  cases s <;> simp only [reinitExpected, ReinitStrategy.Honoured] at h hon
  · obtain ⟨n, hn⟩ := hon; simp [hn] at h
  · cases construct with
    | error y => simp at h; exact ⟨_, h.1.symm⟩
    | ok t => obtain ⟨n, hn⟩ := hon t; simp [hn] at h
  · obtain ⟨t, ht⟩ := hon oldval
    cases construct with
    | ok n => simp [ht] at h
    | error y =>
      obtain ⟨o, ho⟩ := hon t
      simp [ht, ho] at h; exact ⟨_, h.1.symm⟩

/-! ## [expected.object.assign]: assignment effects -/

/-- [expected.object.assign]/2, /7, /12, /16: the member operations that an
assignment to `expected<T, E>` from a source holding a `U` or a `G` is
"equivalent to". For copy assignment `U = T`, `G = E` and the operations
copy; for move assignment they move. `assignT t u` is `val = u` and yields
the state of *val* afterwards together with the outcome. -/
structure AssignOps (Exn T E U G : Type) where
  /-- `val = std::forward<…>(*rhs)`. -/
  assignT : T → U → T × Except Exn Unit
  /-- `unex = std::forward<…>(rhs.error())`. -/
  assignE : E → G → E × Except Exn Unit
  /-- Construction of *val* from the source value. -/
  constructT : U → Except Exn T
  /-- Construction of *unex* from the source error. -/
  constructE : G → Except Exn E
  /-- Move construction of `T`. -/
  moveT : T → Except Exn T
  /-- Move construction of `E`. -/
  moveE : E → Except Exn E
  /-- Branch of *reinit-expected* taken when constructing *val*. -/
  stratT : ReinitStrategy
  /-- Branch of *reinit-expected* taken when constructing *unex*. -/
  stratE : ReinitStrategy

namespace AssignOps
variable {Exn T E U G : Type}

/-- [expected.object.assign]/2, /7, /12, /16 (*Effects*): the four cases of
assignment. The result is the state of `*this` afterwards (`none` if no
member is alive) and the outcome. On success `has_val = rhs.has_value()`. -/
def assign (ops : AssignOps Exn T E U G) (self : Expected T E) (rhs : Expected U G) :
    Option (Expected T E) × Except Exn Unit :=
  match self, rhs with
  | .val t, .val u =>
      let (t', r) := ops.assignT t u
      (some (.val t'), r)
  | .val t, .unex g =>
      match reinitExpected ops.stratE (ops.constructE g) ops.moveE ops.moveT t with
      | (.new e, r) => (some (.unex e), r)
      | (.old t', r) => (some (.val t'), r)
      | (.empty, r) => (none, r)
  | .unex e, .val u =>
      match reinitExpected ops.stratT (ops.constructT u) ops.moveT ops.moveE e with
      | (.new t, r) => (some (.val t), r)
      | (.old e', r) => (some (.unex e'), r)
      | (.empty, r) => (none, r)
  | .unex e, .unex g =>
      let (e', r) := ops.assignE e g
      (some (.unex e'), r)

/-- [expected.object.assign]/2, /7: "Then, if no exception was thrown,
equivalent to: `has_val = rhs.has_value(); return *this;`" — after a
successful assignment `*this` holds a value iff `rhs` does. -/
theorem assign_ok (ops : AssignOps Exn T E U G) (self : Expected T E) (rhs : Expected U G)
    (s : Option (Expected T E)) (h : ops.assign self rhs = (s, .ok ())) :
    ∃ y, s = some y ∧ y.hasValue = rhs.hasValue := by
  cases self with
  | val t =>
    cases rhs with
    | val u => simp only [assign, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
    | unex g =>
      simp only [assign] at h
      cases hr : reinitExpected ops.stratE (ops.constructE g) ops.moveE ops.moveT t with
      | mk sl r =>
        rw [hr] at h
        cases sl <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · exact ⟨_, rfl, rfl⟩
        · obtain ⟨n, hn⟩ := reinitExpected_ok _ _ _ _ _ _ hr; cases hn
        · obtain ⟨n, hn⟩ := reinitExpected_ok _ _ _ _ _ _ hr; cases hn
  | unex e =>
    cases rhs with
    | unex g => simp only [assign, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
    | val u =>
      simp only [assign] at h
      cases hr : reinitExpected ops.stratT (ops.constructT u) ops.moveT ops.moveE e with
      | mk sl r =>
        rw [hr] at h
        cases sl <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · exact ⟨_, rfl, rfl⟩
        · obtain ⟨n, hn⟩ := reinitExpected_ok _ _ _ _ _ _ hr; cases hn
        · obtain ⟨n, hn⟩ := reinitExpected_ok _ _ _ _ _ _ hr; cases hn

/-- [expected.object.assign]/1, /4, /6, /11, /15: the traits required by the
assignment operators are honoured at run time by the operations. -/
def Honoured (ops : AssignOps Exn T E U G) : Prop :=
  (∀ u, ops.stratT.Honoured (ops.constructT u) ops.moveT ops.moveE) ∧
  (∀ g, ops.stratE.Honoured (ops.constructE g) ops.moveE ops.moveT)

/-- [expected.object.assign]/2, /7, /12, /16 with /1: if an assignment exits
via an exception, `*this` still holds a member and `has_value()` is
unchanged. This is what the constraint "`is_nothrow_move_constructible_v<T>
|| is_nothrow_move_constructible_v<E>`" buys. -/
theorem assign_error (ops : AssignOps Exn T E U G) (hon : ops.Honoured) (self : Expected T E)
    (rhs : Expected U G) (s : Option (Expected T E)) (x : Exn)
    (h : ops.assign self rhs = (s, .error x)) :
    ∃ y, s = some y ∧ y.hasValue = self.hasValue := by
  cases self with
  | val t =>
    cases rhs with
    | val u => simp only [assign, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
    | unex g =>
      simp only [assign] at h
      cases hr : reinitExpected ops.stratE (ops.constructE g) ops.moveE ops.moveT t with
      | mk sl r =>
        rw [hr] at h
        cases sl <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · obtain ⟨n, hn⟩ := reinitExpected_error _ _ _ _ _ _ _ (hon.2 g) hr; cases hn
        · exact ⟨_, rfl, rfl⟩
        · obtain ⟨n, hn⟩ := reinitExpected_error _ _ _ _ _ _ _ (hon.2 g) hr; cases hn
  | unex e =>
    cases rhs with
    | unex g => simp only [assign, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
    | val u =>
      simp only [assign] at h
      cases hr : reinitExpected ops.stratT (ops.constructT u) ops.moveT ops.moveE e with
      | mk sl r =>
        rw [hr] at h
        cases sl <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · obtain ⟨n, hn⟩ := reinitExpected_error _ _ _ _ _ _ _ (hon.1 u) hr; cases hn
        · exact ⟨_, rfl, rfl⟩
        · obtain ⟨n, hn⟩ := reinitExpected_error _ _ _ _ _ _ _ (hon.1 u) hr; cases hn

end AssignOps

namespace Object
variable (env : TypeEnv) (T E : QualType)

/-- [expected.object.assign]/2, /3: `operator=(const expected& rhs)`; returns
`*this` (its new state). -/
def copyAssign {Exn T E : Type} (ops : AssignOps Exn T E T E) (self rhs : Expected T E) :
    Option (Expected T E) × Except Exn Unit := ops.assign self rhs

/-- [expected.object.assign]/7, /8: `operator=(expected&& rhs)`; the
operations of `ops` are the move operations. -/
def moveAssign {Exn T E : Type} (ops : AssignOps Exn T E T E) (self rhs : Expected T E) :
    Option (Expected T E) × Except Exn Unit := ops.assign self rhs

/-- [expected.object.assign]/12, /13: `operator=(U&& v)`: `val = forward<U>(v)`
if `has_value()`, otherwise `reinit-expected(val, unex, forward<U>(v));
has_val = true`. The source error type is irrelevant (`Empty`). -/
def valueAssign {Exn T E U : Type} (ops : AssignOps Exn T E U Empty) (self : Expected T E)
    (v : U) : Option (Expected T E) × Except Exn Unit := ops.assign self (.val v)

/-- [expected.object.assign]/16, /17: `operator=(const unexpected<G>&)` and
`operator=(unexpected<G>&&)`: `reinit-expected(unex, val,
forward<GF>(e.error())); has_val = false` if `has_value()`, otherwise
`unex = forward<GF>(e.error())`. -/
def unexpectedAssign {Exn T E G : Type} (ops : AssignOps Exn T E Empty G) (self : Expected T E)
    (e : G) : Option (Expected T E) × Except Exn Unit := ops.assign self (.unex e)

/-- [expected.object.assign]/12: after a successful `operator=(U&&)`,
`has_value()` is `true`. -/
theorem valueAssign_ok {Exn T E U : Type} (ops : AssignOps Exn T E U Empty)
    (self : Expected T E) (v : U) (s : Option (Expected T E))
    (h : valueAssign ops self v = (s, .ok ())) : ∃ y, s = some y ∧ y.hasValue = true :=
  ops.assign_ok self (.val v) s h

/-- [expected.object.assign]/16: after a successful assignment from
`unexpected<G>`, `has_value()` is `false`. -/
theorem unexpectedAssign_ok {Exn T E G : Type} (ops : AssignOps Exn T E Empty G)
    (self : Expected T E) (e : G) (s : Option (Expected T E))
    (h : unexpectedAssign ops self e = (s, .ok ())) : ∃ y, s = some y ∧ y.hasValue = false :=
  ops.assign_ok self (.unex e) s h

/-- [expected.object.assign]/4 (*Remarks*): the copy assignment operator is
defined as deleted unless all five conditions hold. -/
def copyAssignDeleted : Bool :=
  !(env.copyAssignable T && env.copyConstructible T &&
    env.copyAssignable E && env.copyConstructible E &&
    (env.nothrowMoveConstructible T || env.nothrowMoveConstructible E))

/-- [expected.object.assign]/5: the copy assignment operator is trivial if
all six conditions hold. -/
def copyAssignTrivialIf : Bool :=
  env.triviallyCopyConstructible T && env.triviallyCopyAssignable T &&
  env.triviallyDestructible T &&
  env.triviallyCopyConstructible E && env.triviallyCopyAssignable E &&
  env.triviallyDestructible E

/-- [expected.object.assign]/6 (*Constraints*) of the move assignment
operator. -/
def moveAssignConstraints : Bool :=
  env.moveConstructible T && env.moveAssignable T &&
  env.moveConstructible E && env.moveAssignable E &&
  (env.nothrowMoveConstructible T || env.nothrowMoveConstructible E)

/-- [expected.object.assign]/9 (*Remarks*): the exception specification of
the move assignment operator. -/
def moveAssignNoexcept : Bool :=
  env.nothrowMoveAssignable T && env.nothrowMoveConstructible T &&
  env.nothrowMoveAssignable E && env.nothrowMoveConstructible E

/-- [expected.object.assign]/10: the move assignment operator is trivial if
all six conditions hold. -/
def moveAssignTrivialIf : Bool :=
  env.triviallyMoveConstructible T && env.triviallyMoveAssignable T &&
  env.triviallyDestructible T &&
  env.triviallyMoveConstructible E && env.triviallyMoveAssignable E &&
  env.triviallyDestructible E

/-- [expected.object.assign]/11 (*Constraints*) of `operator=(U&& v)`. -/
def valueAssignConstraints (U : QualType) : Bool :=
  removeCVRef U != env.expectedTy T E &&
  !env.isUnexpectedSpec (removeCVRef U) &&
  env.constructible T [U] &&
  env.assignable (addLRef T) U &&
  (env.nothrowConstructible T [U] || env.nothrowMoveConstructible T ||
    env.nothrowMoveConstructible E)

/-- [expected.object.assign]/15 (*Constraints*) of the assignments from
`unexpected<G>`, with `GF` per /14. -/
def unexpectedAssignConstraints (f : Forwarding) (G : QualType) : Bool :=
  env.constructible E [f.apply G] &&
  env.assignable (addLRef E) (f.apply G) &&
  (env.nothrowConstructible E [f.apply G] || env.nothrowMoveConstructible T ||
    env.nothrowMoveConstructible E)

/-- [expected.object.assign]/18 (*Constraints*) of `emplace(Args&&...)`:
`is_nothrow_constructible_v<T, Args...>`. -/
def emplaceConstraints (Args : List QualType) : Bool := env.nothrowConstructible T Args

/-- [expected.object.assign]/20 (*Constraints*) of
`emplace(initializer_list<U>, Args&&...)`:
`is_nothrow_constructible_v<T, initializer_list<U>&, Args...>`. -/
def emplaceIlConstraints (U : QualType) (Args : List QualType) : Bool :=
  env.nothrowConstructible T (addLRef (env.initializerListTy U) :: Args)

/-- [expected.object.assign]/19, /21 (*Effects*): destroy the live member,
set `has_val = true`, construct *val* from the arguments and return a
reference to it. Construction cannot throw by the constraint, so it is given
as the constructed value. Returns the new state, the returned `T&` (the new
*val*) and the destroyed member. -/
def emplace {T E : Type} (self : Expected T E) (constructed : T) :
    Expected T E × T × (T ⊕ E) :=
  (.val constructed, constructed,
    match self with
    | .val v => .inl v
    | .unex e => .inr e)

/-- [expected.object.assign]/19, /21: after `emplace`, `has_value()` is
`true` and the returned reference denotes *val*. -/
theorem emplace_spec {T E : Type} (self : Expected T E) (c : T) :
    (emplace self c).1.hasValue = true ∧ (emplace self c).1 = .val (emplace self c).2.1 :=
  ⟨rfl, rfl⟩

/-- [expected.object.assign]/11 with /1: when the constraints of
`operator=(U&&)` hold, the branch of *reinit-expected* that is selected is
backed by a `true` nothrow trait: `guarded` is only selected when `E` is
nothrow move constructible. -/
theorem valueAssign_guarded (U : QualType) (h : valueAssignConstraints env T E U = true)
    (hs : reinitStrategy env T [U] = .guarded) : env.nothrowMoveConstructible E = true := by
  simp only [valueAssignConstraints, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [reinitStrategy] at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · rcases h.2 with (h1 | h1) | h1 <;> simp_all

/-! ### Checks -/

#guard !copyAssignDeleted Toy.env Toy.int Toy.long
#guard copyAssignDeleted Toy.env Toy.constInt Toy.long
#guard copyAssignTrivialIf Toy.env Toy.int Toy.long
#guard moveAssignConstraints Toy.env Toy.int Toy.long
#guard moveAssignNoexcept Toy.env Toy.int Toy.long
#guard moveAssignTrivialIf Toy.env Toy.int Toy.long
#guard valueAssignConstraints Toy.env Toy.int Toy.long Toy.long
#guard !valueAssignConstraints Toy.env Toy.int Toy.long (Toy.env.unexpectedTy Toy.long)
#guard !valueAssignConstraints Toy.env Toy.int Toy.long (Toy.env.expectedTy Toy.int Toy.long)
#guard unexpectedAssignConstraints Toy.env Toy.int Toy.long .copy Toy.int
#guard emplaceConstraints Toy.env Toy.int [Toy.long]
#guard reinitStrategy Toy.env Toy.int [Toy.long] == .direct

/-- [expected.object.assign]: a test instance in which every operation
succeeds (`Nat` values, `String` errors, no exceptions). -/
def natStringOps : AssignOps String Nat String Nat String where
  assignT _ u := (u, .ok ())
  assignE _ g := (g, .ok ())
  constructT u := .ok u
  constructE g := .ok g
  moveT t := .ok t
  moveE e := .ok e
  stratT := .direct
  stratE := .direct

/-- [expected.object.assign]/1: a test instance in which constructing the
error throws and the `guarded` branch must roll back. -/
def throwingOps : AssignOps String Nat String Nat String :=
  { natStringOps with constructE := fun _ => .error "bad_alloc", stratE := .guarded }

#guard copyAssign natStringOps (.val 1) (.val 2) == (some (.val 2), .ok ())
#guard copyAssign natStringOps (.val 1) (.unex "e") == (some (.unex "e"), .ok ())
#guard copyAssign natStringOps (.unex "e") (.val 2) == (some (.val 2), .ok ())
#guard copyAssign natStringOps (.unex "e") (.unex "f") == (some (.unex "f"), .ok ())
#guard copyAssign throwingOps (.val 1) (.unex "e") == (some (.val 1), .error "bad_alloc")
#guard copyAssign { throwingOps with stratE := .viaTemporary } (.val 1) (.unex "e")
  == (some (.val 1), .error "bad_alloc")
-- a dishonoured `direct` branch loses the object
#guard copyAssign { throwingOps with stratE := .direct } (.val 1) (.unex "e")
  == (none, .error "bad_alloc")
#guard emplace (.unex "e" : Expected Nat String) 7 == (.val 7, 7, .inr "e")

end Object

/-! ## [expected.object.swap] -/

/-- [expected.object.swap]/2, Table "`swap(expected&)` effects": the entries
of the table. -/
inductive SwapAction where
  /-- `using std::swap; swap(val, rhs.val);` -/
  | swapVal
  /-- calls `rhs.swap(*this)` -/
  | callRhsSwapThis
  /-- "see below": the exception-safe exchange of *val* and `rhs.unex`. -/
  | exchange
  /-- `using std::swap; swap(unex, rhs.unex);` -/
  | swapUnex
  deriving Repr, DecidableEq

/-- [expected.object.swap]/2, Table "`swap(expected&)` effects": rows are
`rhs.has_value()`, columns are `this->has_value()`. -/
def swapTable (rhsHasValue thisHasValue : Bool) : SwapAction :=
  match rhsHasValue, thisHasValue with
  | true, true => .swapVal
  | true, false => .callRhsSwapThis
  | false, true => .exchange
  | false, false => .swapUnex

#guard swapTable true true == .swapVal
#guard swapTable true false == .callRhsSwapThis
#guard swapTable false true == .exchange
#guard swapTable false false == .swapUnex

/-- [expected.object.swap]/2: the code after the table. Both `if constexpr`
branches have the same shape: the member `a` of object `H` is moved to a
temporary and destroyed; then, in a `try`, `H`'s other member is constructed
from the member `b` of object `K`, `b` is destroyed and `K`'s other member is
constructed from the temporary; the handler restores `a` from the temporary
and rethrows. In the first branch `a` is `rhs.unex` (and `H` is `rhs`), in
the second `a` is `this->val` (and `H` is `*this`). Returns the members alive
in `H` and in `K` afterwards and the outcome. -/
def swapExchange {Exn A B : Type} (moveA : A → Except Exn A) (moveB : B → Except Exn B)
    (a : A) (b : B) : Option (A ⊕ B) × Option (A ⊕ B) × Except Exn Unit :=
  match moveA a with
  | .error x => (some (.inl a), some (.inr b), .error x)
  | .ok tmp =>
      match moveB b with
      | .error x =>
          match moveA tmp with
          | .ok a' => (some (.inl a'), some (.inr b), .error x)
          | .error y => (none, some (.inr b), .error y)
      | .ok b' =>
          match moveA tmp with
          | .ok a' => (some (.inr b'), some (.inl a'), .ok ())
          | .error y => (none, none, .error y)

/-- [expected.object.swap]/2: if the type moved through the temporary is
nothrow move constructible (which is how the branch is chosen, given the
*Constraints* of /1), the exchange either succeeds and exchanges the members,
or fails and leaves each object holding a member of its original kind. -/
theorem swapExchange_spec {Exn A B : Type} (moveA : A → Except Exn A)
    (moveB : B → Except Exn B) (hA : ∀ a, ∃ a', moveA a = .ok a') (a : A) (b : B) :
    (∃ a' b', swapExchange moveA moveB a b = (some (.inr b'), some (.inl a'), .ok ())) ∨
    (∃ a' x, swapExchange moveA moveB a b = (some (.inl a'), some (.inr b), .error x)) := by
  obtain ⟨t, ht⟩ := hA a
  obtain ⟨a', ha'⟩ := hA t
  cases hb : moveB b with
  | ok b' => exact .inl ⟨a', b', by simp [swapExchange, ht, hb, ha']⟩
  | error x => exact .inr ⟨a', x, by simp [swapExchange, ht, hb, ha']⟩

/-- [expected.object.swap]/2: the operations `swap` is "equivalent to". -/
structure SwapOps (Exn T E : Type) where
  /-- `using std::swap; swap(val, rhs.val)`. -/
  swapT : T → T → (T × T) × Except Exn Unit
  /-- `using std::swap; swap(unex, rhs.unex)`. -/
  swapE : E → E → (E × E) × Except Exn Unit
  /-- Move construction of `T`. -/
  moveT : T → Except Exn T
  /-- Move construction of `E`. -/
  moveE : E → Except Exn E
  /-- `is_nothrow_move_constructible_v<E>`, the `if constexpr` condition. -/
  nothrowMoveE : Bool

namespace SwapOps
variable {Exn T E : Type}

/-- [expected.object.swap]/2: Injection of a live union member into the state of an `expected`. -/
def ofSum : T ⊕ E → Expected T E
  | .inl t => .val t
  | .inr e => .unex e

/-- [expected.object.swap]/2: the "see below" case, `this` holding `v` and
`rhs` holding `e`. Returns the states of `*this` and `rhs`. -/
def exchange (ops : SwapOps Exn T E) (v : T) (e : E) :
    Option (Expected T E) × Option (Expected T E) × Except Exn Unit :=
  if ops.nothrowMoveE then
    -- H = rhs (holding `e`), K = *this
    let (h, k, r) := swapExchange ops.moveE ops.moveT e v
    (k.map fun s => ofSum (Sum.swap s), h.map fun s => ofSum (Sum.swap s), r)
  else
    -- H = *this (holding `v`), K = rhs
    let (h, k, r) := swapExchange ops.moveT ops.moveE v e
    (h.map fun s => ofSum s, k.map fun s => ofSum s, r)

/-- [expected.object.swap]/2 (*Effects*): `this->swap(rhs)` per the table.
Returns the states of `*this` and of `rhs` afterwards, and the outcome
([expected.object.swap]/3: any exception thrown by the expressions in the
*Effects*). -/
def swap (ops : SwapOps Exn T E) (self rhs : Expected T E) :
    Option (Expected T E) × Option (Expected T E) × Except Exn Unit :=
  match self, rhs with
  | .val a, .val b =>
      let ((a', b'), r) := ops.swapT a b
      (some (.val a'), some (.val b'), r)
  | .unex e, .val v =>
      -- calls rhs.swap(*this)
      let (r', s', r) := ops.exchange v e
      (s', r', r)
  | .val v, .unex e => ops.exchange v e
  | .unex a, .unex b =>
      let ((a', b'), r) := ops.swapE a b
      (some (.unex a'), some (.unex b'), r)

/-- [expected.object.swap]/5: `swap(x, y)` is equivalent to `x.swap(y)`. -/
def friendSwap (ops : SwapOps Exn T E) (x y : Expected T E) :
    Option (Expected T E) × Option (Expected T E) × Except Exn Unit := ops.swap x y

/-- [expected.object.swap]/2: the action performed agrees with the table. -/
theorem swap_table (ops : SwapOps Exn T E) (self rhs : Expected T E) :
    ops.swap self rhs =
      match swapTable rhs.hasValue self.hasValue, self, rhs with
      | .swapVal, .val a, .val b =>
          (some (.val (ops.swapT a b).1.1), some (.val (ops.swapT a b).1.2), (ops.swapT a b).2)
      | .callRhsSwapThis, .unex e, .val v =>
          ((ops.swap (.val v) (.unex e)).2.1, (ops.swap (.val v) (.unex e)).1,
            (ops.swap (.val v) (.unex e)).2.2)
      | .exchange, .val v, .unex e => ops.exchange v e
      | .swapUnex, .unex a, .unex b =>
          (some (.unex (ops.swapE a b).1.1), some (.unex (ops.swapE a b).1.2), (ops.swapE a b).2)
      | _, _, _ => ops.swap self rhs := by
  cases self <;> cases rhs <;> rfl

/-- [expected.object.swap]/1, /2: the trait selecting the branch of the
exchange is honoured by the move operations: `E`'s move does not throw if
`is_nothrow_move_constructible_v<E>`, otherwise `T`'s does not (fourth bullet
of the *Constraints*). -/
def Honoured (ops : SwapOps Exn T E) : Prop :=
  if ops.nothrowMoveE then ∀ e, ∃ e', ops.moveE e = .ok e'
  else ∀ t, ∃ t', ops.moveT t = .ok t'

/-- [expected.object.swap]/2: the mixed case either succeeds, after which
`has_val == false` and `rhs.has_val == true`, or exits via an exception with
`has_value()` and `rhs.has_value()` unchanged. -/
theorem exchange_spec (ops : SwapOps Exn T E) (hon : ops.Honoured) (v : T) (e : E) :
    (∃ e' v', ops.exchange v e = (some (.unex e'), some (.val v'), .ok ())) ∨
    (∃ v' e' x, ops.exchange v e = (some (.val v'), some (.unex e'), .error x)) := by
  unfold Honoured at hon
  unfold exchange
  cases hb : ops.nothrowMoveE with
  | true =>
    simp only [hb, ite_true] at hon ⊢
    rcases swapExchange_spec ops.moveE ops.moveT hon e v with ⟨a', b', h⟩ | ⟨a', x, h⟩
    · exact .inl ⟨a', b', by simp [h, ofSum]⟩
    · exact .inr ⟨v, a', x, by simp [h, ofSum]⟩
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hon ⊢
    rcases swapExchange_spec ops.moveT ops.moveE hon v e with ⟨a', b', h⟩ | ⟨a', x, h⟩
    · exact .inl ⟨b', a', by simp [h, ofSum]⟩
    · exact .inr ⟨a', e, x, by simp [h, ofSum]⟩

/-- [expected.object.swap]/2: a successful `swap` exchanges `has_value()`. -/
theorem swap_ok (ops : SwapOps Exn T E) (hon : ops.Honoured) (self rhs : Expected T E)
    (s r : Option (Expected T E)) (h : ops.swap self rhs = (s, r, .ok ())) :
    ∃ s' r', s = some s' ∧ r = some r' ∧ s'.hasValue = rhs.hasValue ∧
      r'.hasValue = self.hasValue := by
  cases self with
  | val a =>
    cases rhs with
    | val b =>
      simp only [swap, Prod.mk.injEq] at h
      exact ⟨_, _, h.1.symm, h.2.1.symm, rfl, rfl⟩
    | unex e =>
      simp only [swap] at h
      rcases exchange_spec ops hon a e with ⟨e', v', h'⟩ | ⟨v', e', x, h'⟩
      · rw [h'] at h; simp only [Prod.mk.injEq] at h
        exact ⟨_, _, h.1.symm, h.2.1.symm, rfl, rfl⟩
      · rw [h'] at h; simp at h
  | unex e =>
    cases rhs with
    | unex b =>
      simp only [swap, Prod.mk.injEq] at h
      exact ⟨_, _, h.1.symm, h.2.1.symm, rfl, rfl⟩
    | val a =>
      simp only [swap] at h
      rcases exchange_spec ops hon a e with ⟨e', v', h'⟩ | ⟨v', e', x, h'⟩
      · rw [h'] at h; simp only [Prod.mk.injEq] at h
        exact ⟨_, _, h.1.symm, h.2.1.symm, rfl, rfl⟩
      · rw [h'] at h; simp at h

end SwapOps

namespace Object
variable (env : TypeEnv) (T E : QualType)

/-- [expected.object.swap]/1 (*Constraints*) of `swap(expected&)`. -/
def swapConstraints : Bool :=
  env.swappable T && env.swappable E &&
  (env.moveConstructible T && env.moveConstructible E) &&
  (env.nothrowMoveConstructible T || env.nothrowMoveConstructible E)

/-- [expected.object.swap]/4 (*Remarks*): the exception specification of
`swap(expected&)`. -/
def swapNoexcept : Bool :=
  env.nothrowMoveConstructible T && env.nothrowSwappable T &&
  env.nothrowMoveConstructible E && env.nothrowSwappable E

/-- [expected.object.swap]/5 (declaration): the friend `swap` is
`noexcept(noexcept(x.swap(y)))`. -/
def friendSwapNoexcept : Bool := swapNoexcept env T E

/-- [expected.object.swap]/1, /4: in a lawful environment a `noexcept(true)`
`swap` satisfies its constraints. -/
theorem swapConstraints_of_noexcept (h : env.Lawful) (hn : swapNoexcept env T E = true) :
    swapConstraints env T E = true := by
  simp only [swapNoexcept, swapConstraints, Bool.and_eq_true, Bool.or_eq_true] at *
  exact ⟨⟨⟨h.nothrow_swappable _ hn.1.1.2, h.nothrow_swappable _ hn.2⟩,
    TypeEnv.moveConstructible_of_nothrow h _ hn.1.1.1,
    TypeEnv.moveConstructible_of_nothrow h _ hn.1.2⟩, .inl hn.1.1.1⟩

#guard swapConstraints Toy.env Toy.int Toy.long
#guard swapNoexcept Toy.env Toy.int Toy.long
#guard !swapConstraints Toy.env Toy.constInt Toy.long

/-- [expected.object.swap]: a test instance without exceptions. -/
def natStringSwap : SwapOps String Nat String where
  swapT a b := ((b, a), .ok ())
  swapE a b := ((b, a), .ok ())
  moveT t := .ok t
  moveE e := .ok e
  nothrowMoveE := true

#guard natStringSwap.swap (.val 1) (.val 2) == (some (.val 2), some (.val 1), .ok ())
#guard natStringSwap.swap (.val 1) (.unex "e") == (some (.unex "e"), some (.val 1), .ok ())
#guard natStringSwap.swap (.unex "e") (.val 1) == (some (.val 1), some (.unex "e"), .ok ())
#guard natStringSwap.swap (.unex "e") (.unex "f") == (some (.unex "f"), some (.unex "e"), .ok ())
#guard { natStringSwap with nothrowMoveE := false }.swap (.val 1) (.unex "e")
  == (some (.unex "e"), some (.val 1), .ok ())
-- `T`'s move constructor throws while `E`'s is nothrow: both objects keep their state
#guard { natStringSwap with moveT := fun _ => .error "x" }.swap (.val 1) (.unex "e")
  == (some (.val 1), some (.unex "e"), .error "x")
#guard natStringSwap.friendSwap (.val 1) (.unex "e") == natStringSwap.swap (.val 1) (.unex "e")

end Object

end CppStd.Utilities.Part05

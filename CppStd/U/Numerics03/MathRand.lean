import CppStd.U.Numerics03.Classes

/-!
# [c.math.rand] Low-quality random number generation

`int rand(); void srand(unsigned int seed);` have the semantics of the C
standard library (C 7.24.3): `srand` sets the seed of the pseudo-random
sequence, `rand` returns the next pseudo-random integer in
`[0, RAND_MAX]` with `RAND_MAX ≥ 32767`, the sequence depends only on the
seed, and calling `rand` before any `srand` behaves as if `srand(1)` had
been called.

The underlying algorithm is unspecified, so it is modelled abstractly by an
engine structure: a state type, a transition `next : State → Int × State`
returning the next value and the new state, and a function `init : Nat →
State` modelling `srand`. Only the properties the C standard commits to are
postulated; "low-quality" and the unspecified distribution are not
formalized.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics03

open Lean Grind Std

/-- The seed that `rand` uses when no `srand` call has been made (C 7.24.3:
"as if `srand(1)`"). -/
def cRandDefaultSeed : Nat := 1

/-- The smallest value the C standard guarantees for `RAND_MAX`. -/
def cRandMaxMin : Int := 32767

/-- An engine for `rand`/`srand`: a state, the transition producing the next
value and state, and the initialization from a seed (`srand`). -/
structure CRandEngine (S : Type) where
  /-- The next value of `rand()` together with the updated state. -/
  next : S → Int × S
  /-- `srand(seed)`: the initial state for a seed. -/
  init : Nat → S

/-- The properties the C standard commits to for `rand`/`srand`. -/
structure CRandSpec (S : Type) (E : CRandEngine S) where
  /-- `RAND_MAX`: the largest value `rand()` may return. -/
  randMax : Int
  /-- `RAND_MAX ≥ 32767` (C 7.24.3). -/
  randMax_min : cRandMaxMin ≤ randMax
  /-- `rand()` returns a value in `[0, RAND_MAX]` from any state (C 7.24.3). -/
  within : ∀ s, 0 ≤ (E.next s).1 ∧ (E.next s).1 ≤ randMax

variable {S : Type}

/-- The sequence of the next `n` values of `rand()` starting from a state:
each value is produced by `next`, which also yields the state for the
following call. -/
def crandSeqFrom (E : CRandEngine S) (s : S) : Nat → List Int
  | 0 => []
  | n + 1 => (E.next s).1 :: crandSeqFrom E (E.next s).2 n

/-- The sequence of the first `n` values of `rand()` after `srand(seed)`. -/
def crandSeq (E : CRandEngine S) (seed : Nat) (n : Nat) : List Int :=
  crandSeqFrom E (E.init seed) n

theorem crandSeqFrom_length (E : CRandEngine S) (s : S) (n : Nat) :
    (crandSeqFrom E s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [crandSeqFrom, List.length_cons, ih]

/-- `n` calls of `rand()` produce `n` values. -/
theorem crandSeq_length (E : CRandEngine S) (seed : Nat) (n : Nat) :
    (crandSeq E seed n).length = n :=
  crandSeqFrom_length E _ n

/-- Every value returned by `rand()` lies in `[0, RAND_MAX]`. -/
theorem crandSeq_mem_bounds (E : CRandEngine S) (spec : CRandSpec S E) (s : S) (n : Nat) :
    ∀ v ∈ crandSeqFrom E s n, 0 ≤ v ∧ v ≤ spec.randMax := by
  induction n generalizing s with
  | zero => intro v hv; cases hv
  | succ n ih =>
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst h; exact spec.within s
    · exact ih (E.next s).2 v h

/-- The sequence of values produced by `rand()` after `srand(seed)` is
determined by the seed: two programs that call `srand(seed)` and then
`rand()` `n` times obtain the same values (C 7.24.3: the sequence depends
only on the seed). -/
theorem crandSeq_deterministic (E : CRandEngine S) (seed : Nat) (n : Nat) (s : S)
    (h : s = E.init seed) : crandSeqFrom E s n = crandSeq E seed n := by
  subst h; rfl

/-- `rand()` called without a prior `srand` behaves as after `srand(1)`. -/
theorem crandSeq_default (E : CRandEngine S) (n : Nat) :
    crandSeqFrom E (E.init cRandDefaultSeed) n = crandSeq E cRandDefaultSeed n := rfl

end CppStd.Numerics03

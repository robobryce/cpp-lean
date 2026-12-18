import CppStd.Numerics.Part03.Classes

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

namespace CppStd.Numerics.Part03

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

/-! ## [c.math.rand]/1: the header `<cstdlib>` -/

/-- The return type of a function type; the unqualified `void` type for a
type that is not a function type. -/
def fnReturnType : CppType → QualType
  | .function ret _ _ _ _ _ => ret
  | _ => .unqual (.fundamental .void)

/-- A declaration of a function of the C++ library: its name and its declared
type, which is a function type. -/
structure LibDecl where
  /-- The declared name. -/
  name : String
  /-- The declared type. -/
  type : CppType
  /-- The declaration declares a function. -/
  isFunction : type.isFunction = true

/-- The return type of the declared function. -/
def LibDecl.returnType (d : LibDecl) : QualType := fnReturnType d.type

/-- The parameter types of the declared function. -/
def LibDecl.paramTypes : CppType → List QualType
  | .function _ ps _ _ _ _ => ps
  | _ => []

/-- The parameter types of the declared function. -/
def LibDecl.params (d : LibDecl) : List QualType := LibDecl.paramTypes d.type

/-- [c.math.rand]/1: the header that declares the functions of this subclause. -/
def cstdlibHeader : String := "<cstdlib>"

/-- The declaration `int rand();` ([c.math.rand]/1). -/
def cRandDecl_rand : LibDecl :=
  ⟨"rand", .function (.unqual (.fundamental .int)) [] false CV.none none false, rfl⟩

/-- The declaration `void srand(unsigned int seed);` ([c.math.rand]/1). -/
def cRandDecl_srand : LibDecl :=
  ⟨"srand", .function (.unqual (.fundamental .void)) [.unqual (.fundamental .unsignedInt)] false
    CV.none none false, rfl⟩

/-- [c.math.rand]/1: `<cstdlib>` declares exactly the functions described in
this subclause. -/
def cRandDecls : List LibDecl := [cRandDecl_rand, cRandDecl_srand]

/-- The declared signatures: `rand` takes no arguments and returns `int`,
`srand` takes an `unsigned int` and returns nothing. -/
theorem cRandDecls_signatures :
    cRandDecls.map (fun d => (d.returnType, d.params))
      = [(.unqual (.fundamental .int), []), (.unqual (.fundamental .void),
          [.unqual (.fundamental .unsignedInt)])] := by
  simp [cRandDecls, cRandDecl_rand, cRandDecl_srand, LibDecl.returnType, LibDecl.params,
    LibDecl.paramTypes, fnReturnType]

/-- The `int` result of `rand` ([c.math.rand]/1) is the `Int` produced by the
engine: the engine's values are the mathematical values of the declared
result type. -/
theorem cRandDecl_rand_result_arithmetic : cRandDecl_rand.returnType.ty.isArithmetic = true := by
  decide

/-- Every value of the sequence lies in the range of `int` when `RAND_MAX` does
(the declared return type of `rand` is `int`, so `RAND_MAX` is representable
as `int`). -/
theorem crandSeq_representable (I : CppStd.Implementation) (E : CRandEngine S)
    (spec : CRandSpec S E) (hmax : I.representable .int spec.randMax) (s : S) (n : Nat) :
    ∀ v ∈ crandSeqFrom E s n, I.representable .int v := by
  intro v hv
  obtain ⟨h0, h1⟩ := crandSeq_mem_bounds E spec s n v hv
  unfold CppStd.Implementation.representable at hmax ⊢
  simp only [if_neg (show Fundamental.int ≠ Fundamental.bool from by decide),
    if_pos (show I.isSigned .int = true from rfl)] at hmax ⊢
  refine ⟨?_, ?_⟩
  · have hp : (0 : Int) ≤ 2 ^ (I.width .int - 1 : Nat) := Int.pow_nonneg (by decide)
    omega
  · omega

/-! ## [c.math.rand]/2: the Remarks on `rand` -/

/-- A library function with access to the `rand` engine: given its arguments
and the engine state, its evaluation returns its result and the engine state
it leaves. -/
structure LibFn (Arg Res S : Type) where
  /-- The identity of the function. -/
  id : CppStd.EntityId
  /-- The evaluation of a call, with the `rand` engine state it observes and
  leaves. -/
  run : Arg → S → Res × S

/-- `f` calls `rand`: some evaluation changes the engine state, or its result
depends on the engine state. -/
def LibFn.CallsRand (f : LibFn Arg Res S) : Prop :=
  ∃ (a : Arg) (s t : S), (f.run a s).2 ≠ s ∨ (f.run a s).1 ≠ (f.run a t).1

/-- The implementation-defined facts about `rand` of [c.math.rand]/2. -/
structure CRandImpl (S : Type) (E : CRandEngine S) where
  /-- The library functions that the implementation specifies may call `rand`
  ("The implementation may specify that particular library functions may call
  `rand`"). -/
  mayCallRand : CppStd.EntityId → Bool
  /-- A library function that the implementation does not specify to call
  `rand` does not observe the engine: its evaluation leaves the state unchanged
  and its result does not depend on it. -/
  notMayCall_not_calls : ∀ {Arg Res : Type} (f : LibFn Arg Res S),
      mayCallRand f.id = false → ¬ f.CallsRand
  /-- Whether `rand` may introduce data races ([res.on.data.races]); this is
  implementation-defined. -/
  randMayRace : Bool
  /-- The results and the final state of two unsynchronized concurrent calls
  of `rand()` starting from the state `s`. -/
  parNext : S → (Int × Int) × S
  /-- If `rand` may not introduce data races, then by [intro.races] the two
  concurrent calls do not race: they behave as some sequential execution, in
  either order. -/
  raceFree : randMayRace = false → ∀ s,
      parNext s = ⟨((E.next s).1, (E.next (E.next s).2).1), (E.next (E.next s).2).2⟩
        ∨ parNext s = ⟨((E.next (E.next s).2).1, (E.next s).1), (E.next (E.next s).2).2⟩

variable {S : Type}

/-- When `rand` does not introduce data races, both results of concurrent
calls lie in `[0, RAND_MAX]`, like the results of sequential calls. -/
theorem CRandImpl.parNext_within {E : CRandEngine S} (I : CRandImpl S E) (spec : CRandSpec S E)
    (h : I.randMayRace = false) (s : S) :
    (0 ≤ (I.parNext s).1.1 ∧ (I.parNext s).1.1 ≤ spec.randMax)
      ∧ (0 ≤ (I.parNext s).1.2 ∧ (I.parNext s).1.2 ≤ spec.randMax) := by
  rcases I.raceFree h s with h' | h'
  · rw [h']
    exact ⟨spec.within s, spec.within (E.next s).2⟩
  · rw [h']
    exact ⟨spec.within (E.next s).2, spec.within s⟩

/-- A function that does not call `rand` returns the same result from any two
engine states and leaves the state unchanged ([c.math.rand]/2). -/
theorem CRandImpl.notMayCall {E : CRandEngine S} (I : CRandImpl S E) {Arg Res : Type}
    (f : LibFn Arg Res S) (h : I.mayCallRand f.id = false) (a : Arg) (s t : S) :
    (f.run a s).2 = s ∧ (f.run a s).1 = (f.run a t).1 := by
  apply Classical.byContradiction
  intro hcon
  by_cases h1 : (f.run a s).2 = s
  · exact I.notMayCall_not_calls f h ⟨a, s, t, Or.inr (fun h' => hcon ⟨h1, h'⟩)⟩
  · exact I.notMayCall_not_calls f h ⟨a, s, t, Or.inl h1⟩

/-! ## The note of [c.math.rand]/2: the algorithm of `rand` is unspecified -/

/-- The engine that always returns the value `v` and keeps its state. -/
def cRandConstEngine (v : Int) : CRandEngine Unit where
  next := fun _ => (v, ())
  init := fun _ => ()

/-- A constant engine conforms to the C standard as long as its value is in
`[0, RAND_MAX]` for some `RAND_MAX ≥ 32767`. -/
def cRandConstEngine_spec (v : Int) (hv : 0 ≤ v ∧ v ≤ 32767) :
    CRandSpec Unit (cRandConstEngine v) where
  randMax := 32767
  randMax_min := le_refl _
  within := fun _ => hv

/-- "rand's underlying algorithm is unspecified" ([c.math.rand]/2): an engine
always returning `0` and an engine always returning `32767` both conform, so
no property of the distribution of the values of `rand()` follows from the
standard. -/
theorem cRandAlgorithm_unspecified :
    (∃ spec : CRandSpec Unit (cRandConstEngine 0), spec.randMax = 32767)
      ∧ (∃ spec : CRandSpec Unit (cRandConstEngine 32767), spec.randMax = 32767)
      ∧ ∀ s : Unit, ((cRandConstEngine 0).next s).1 = 0 ∧ ((cRandConstEngine 32767).next s).1 = 32767 :=
  ⟨⟨cRandConstEngine_spec 0 ⟨by decide, by decide⟩, rfl⟩,
    ⟨cRandConstEngine_spec 32767 ⟨by decide, by decide⟩, rfl⟩,
    fun _ => ⟨rfl, rfl⟩⟩

end CppStd.Numerics.Part03

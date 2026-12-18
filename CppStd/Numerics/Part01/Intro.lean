import CppStd.Numerics.Part01.Basic
import CppStd.Numerics.Part01.RandDist
import CppStd.Numerics.Part01.ComplexFns

/-!
# Introductory and scope paragraphs

Content for the paragraphs that state what a subclause covers rather than
a rule: [numerics.general]/1, [complex.numbers.general]/1, [rand.general]/1
and /4, and the distribution law of [rand.req.dist]/1.
-/

namespace CppStd.Numerics.Part01

/-! ## [numerics.general]/1 -/

/-- [numerics.general]/1: the kinds of operation a library clause's components
perform, as far as the draft distinguishes them here. The components of the
Numerics library are for *seminumerical* operations; the draft does not define
the term further. -/
inductive OperationKind where
  | numerical
  | seminumerical
  | nonNumerical
  deriving Repr, DecidableEq

/-- [numerics.general]/1: whom the components of a clause are for. -/
inductive ComponentUsers where
  | cppPrograms
  deriving Repr, DecidableEq

/-- [numerics.general]/1: the purpose of a clause as the paragraph states it:
the clause, who may use its components, whether using them is optional ("may
use"), and the kind of operations the components perform. -/
structure ClausePurpose where
  clause : String
  users : ComponentUsers
  useOptional : Bool
  operations : OperationKind
  deriving Repr, DecidableEq

/-- [numerics.general]/1: "This Clause describes components that C++ programs
may use to perform seminumerical operations." -/
def numericsPurpose : ClausePurpose :=
  ⟨"numerics", .cppPrograms, true, .seminumerical⟩

/-- [numerics.general]/1–2: the components this Clause describes are the
subclauses listed in the summary table, each with the headers of its row. -/
def NumericsClause.describes (s : String) : Bool :=
  (numericsSummary.map (·.subclause)).contains s

/-- [numerics.general]/1: a program may use a described component, and may
also use none: use is optional for every component. -/
theorem NumericsClause.useOptional : numericsPurpose.useOptional = true := rfl

/-- [numerics.general]/1–2: every header of the summary belongs to a described
component. -/
theorem NumericsClause.describes_of_header {h s : String}
    (hs : subclauseOfHeader h = some s) : NumericsClause.describes s = true := by
  unfold subclauseOfHeader at hs
  cases hf : numericsSummary.find? (·.headers.contains h) with
  | none => rw [hf] at hs; simp at hs
  | some c =>
    rw [hf] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    simp only [NumericsClause.describes, List.contains_eq_mem, List.mem_map]
    exact decide_eq_true (⟨c, List.mem_of_find?_eq_some hf, rfl⟩ :
      ∃ a, a ∈ numericsSummary ∧ a.subclause = c.subclause)

/-- [numerics.general]/1–2: a component that has headers is described by this
Clause. -/
theorem NumericsClause.describes_of_mem {c : SummaryRow} (h : c ∈ numericsSummary)
    (_hh : c.headers ≠ []) : NumericsClause.describes c.subclause = true := by
  simp only [NumericsClause.describes, List.contains_eq_mem, List.mem_map]
  exact decide_eq_true (⟨c, h, rfl⟩ : ∃ a, a ∈ numericsSummary ∧ a.subclause = c.subclause)

/-- [numerics.general]/1: the components' operations are seminumerical, not
purely numerical or non-numerical. -/
example : numericsPurpose.operations = .seminumerical := rfl

/-- [complex.numbers.general]/1: the kinds of entity the header `<complex>`
declares ([complex.syn]). -/
inductive ComplexHeaderEntityKind where
  /-- `template<class T> class complex;` — the class template the header
  defines. -/
  | classTemplate
  /-- the primary templates `tuple_size` and `tuple_element`, which the header
  only declares ([tuple.helper]); their specializations for `complex` are
  separate entities. -/
  | primaryClassTemplate
  /-- the class-template specializations `tuple_size<complex<T>>` and
  `tuple_element<I, complex<T>>` ([complex.tuple]/2–3). -/
  | classTemplateSpecialization
  /-- a function template (operators, value operations, transcendentals,
  `get`). -/
  | functionTemplate
  /-- a literal operator ([complex.literals]). -/
  | literalOperator
  deriving Repr, DecidableEq

/-- [complex.numbers.general]/1: what a function of the header is "for":
representing complex numbers (constructing them, accessing their parts,
converting their representation) or manipulating them (arithmetic,
comparison, I/O, mathematical functions). -/
inductive ComplexFunctionPurpose where
  | representing
  | manipulating
  deriving Repr, DecidableEq

/-- [complex.numbers.general]/1: an entity of the header `<complex>` by
overload-set name ([complex.syn]), with its kind, the subclause that specifies
it, the number of declarations of that name and, for functions, whether it
serves to represent or to manipulate complex numbers. -/
structure ComplexHeaderEntity where
  name : String
  kind : ComplexHeaderEntityKind
  owner : String
  declarations : Nat
  purpose : Option ComplexFunctionPurpose
  deriving Repr, DecidableEq

/-- [complex.numbers.general]/1, [complex.syn]: "The header `<complex>` defines
a class template, and numerous functions for representing and manipulating
complex numbers": the entities of the synopsis. -/
def complexHeaderEntities : List ComplexHeaderEntity := [
  ⟨"complex", .classTemplate, "complex", 1, none⟩,
  ⟨"operator+", .functionTemplate, "complex.ops", 4, some .manipulating⟩,
  ⟨"operator-", .functionTemplate, "complex.ops", 4, some .manipulating⟩,
  ⟨"operator*", .functionTemplate, "complex.ops", 3, some .manipulating⟩,
  ⟨"operator/", .functionTemplate, "complex.ops", 3, some .manipulating⟩,
  ⟨"operator==", .functionTemplate, "complex.ops", 2, some .manipulating⟩,
  ⟨"operator>>", .functionTemplate, "complex.ops", 1, some .manipulating⟩,
  ⟨"operator<<", .functionTemplate, "complex.ops", 1, some .manipulating⟩,
  ⟨"real", .functionTemplate, "complex.value.ops", 1, some .representing⟩,
  ⟨"imag", .functionTemplate, "complex.value.ops", 1, some .representing⟩,
  ⟨"abs", .functionTemplate, "complex.value.ops", 1, some .manipulating⟩,
  ⟨"arg", .functionTemplate, "complex.value.ops", 1, some .manipulating⟩,
  ⟨"norm", .functionTemplate, "complex.value.ops", 1, some .manipulating⟩,
  ⟨"conj", .functionTemplate, "complex.value.ops", 1, some .manipulating⟩,
  ⟨"proj", .functionTemplate, "complex.value.ops", 1, some .representing⟩,
  ⟨"polar", .functionTemplate, "complex.value.ops", 1, some .representing⟩,
  ⟨"acos", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"asin", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"atan", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"acosh", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"asinh", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"atanh", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"cos", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"cosh", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"exp", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"log", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"log10", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"pow", .functionTemplate, "complex.transcendentals", 3, some .manipulating⟩,
  ⟨"sin", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"sinh", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"sqrt", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"tan", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"tanh", .functionTemplate, "complex.transcendentals", 1, some .manipulating⟩,
  ⟨"tuple_size", .primaryClassTemplate, "complex.tuple", 1, none⟩,
  ⟨"tuple_size", .classTemplateSpecialization, "complex.tuple", 1, none⟩,
  ⟨"tuple_element", .primaryClassTemplate, "complex.tuple", 1, none⟩,
  ⟨"tuple_element", .classTemplateSpecialization, "complex.tuple", 1, none⟩,
  ⟨"get", .functionTemplate, "complex.tuple", 4, some .representing⟩,
  ⟨"operator\"\"il", .literalOperator, "complex.literals", 2, some .representing⟩,
  ⟨"operator\"\"i", .literalOperator, "complex.literals", 2, some .representing⟩,
  ⟨"operator\"\"if", .literalOperator, "complex.literals", 2, some .representing⟩]



/-- [complex.numbers.general]/1: the entities that are functions (function
templates or literal operators). -/
def ComplexHeaderEntity.isFunction (e : ComplexHeaderEntity) : Bool :=
  e.kind == .functionTemplate || e.kind == .literalOperator

/-- [complex.numbers.general]/1: "numerous functions": the number of function
declarations in the synopsis. -/
def complexHeaderFunctionCount : Nat :=
  (complexHeaderEntities.filter (·.isFunction)).foldl (fun acc e => acc + e.declarations) 0

/-- [complex.numbers.general]/1: "defines a class template": exactly one class
template is defined, and it is `complex`, the class modelled by `Complex T`. -/
theorem complexHeader_classTemplate :
    (complexHeaderEntities.filter (·.kind == .classTemplate)).map (·.name) = ["complex"] := by
  decide

/-- [complex.numbers.general]/1: the class template is the entity specified in
[complex] ([complex.syn]: `template<class T> class complex;`), with one
declaration. -/
theorem complexHeader_classTemplateOwner :
    (complexHeaderEntities.filter (·.kind == .classTemplate)).map (·.owner) = ["complex"] ∧
      (complexHeaderEntities.filter (·.kind == .classTemplate)).map (·.declarations) = [1] := by
  decide

/-- [complex.numbers.general]/1: "numerous functions": the 55 function
declarations of the synopsis (function templates and literal operators). -/
theorem complexHeaderFunctionCount_eq : complexHeaderFunctionCount = 55 := by decide

/-- [complex.numbers.general]/1: "for representing and manipulating complex
numbers": every function has one of the two purposes, and the class-template
entities have none. -/
theorem complexHeader_purpose_iff {e : ComplexHeaderEntity} (h : e ∈ complexHeaderEntities) :
    e.purpose.isSome = true ↔ e.isFunction = true :=
  of_decide_eq_true (List.all_eq_true.mp (by decide :
    complexHeaderEntities.all (fun e => e.purpose.isSome = true ↔ e.isFunction = true) = true) e h)

/-- [complex.numbers.general]/1: the number of declarations for representing
complex numbers (14: `real`, `imag`, `proj`, `polar`, `get`, the literals) and
for manipulating them (41: the operators, `abs`, `arg`, `norm`, `conj`, the
transcendentals); together they are all the functions. -/
theorem complexHeader_purposeCounts :
    ((complexHeaderEntities.filter (fun e => e.purpose == some .representing)).foldl
        (fun acc e => acc + e.declarations) 0,
     (complexHeaderEntities.filter (fun e => e.purpose == some .manipulating)).foldl
        (fun acc e => acc + e.declarations) 0) = (14, 41) ∧ 14 + 41 = complexHeaderFunctionCount := by
  refine ⟨by decide, ?_⟩
  rw [complexHeaderFunctionCount_eq]

/-- [complex.numbers.general]/1 with [complex.syn]: the defined entities by
name, specifying subclause and declaration count are exactly the declarations
of the synopsis; the two primary templates `tuple_size` and `tuple_element`
are declared in addition. -/
theorem complexHeaderEntities_agreeWithSynopsis :
    (complexHeaderEntities.filter (fun e => e.kind != .primaryClassTemplate)).map
      (fun e => (e.name, e.owner, e.declarations)) =
    complexSynopsis := by decide

/-- [complex.numbers.general]/1: the only entities not in the synopsis table
are the two primary templates, which are declared with one declaration each. -/
theorem complexHeaderEntities_primaryTemplates :
    (complexHeaderEntities.filter (·.kind == .primaryClassTemplate)).map
      (fun e => (e.name, e.owner, e.declarations)) =
    [("tuple_size", "complex.tuple", 1), ("tuple_element", "complex.tuple", 1)] := by decide

/-- [complex.numbers.general]/1: every entity of the header is specified by a
subclause of the complex numbers subclause ([complex.numbers]). -/
theorem complexHeader_owner_of_function {e : ComplexHeaderEntity}
    (h : e ∈ complexHeaderEntities) : e.owner ∈
      ["complex", "complex.ops", "complex.value.ops", "complex.transcendentals", "complex.tuple",
        "complex.literals"] := by
  exact of_decide_eq_true (List.all_eq_true.mp (by decide :
    complexHeaderEntities.all
      (fun e => decide (e.owner ∈
        ["complex", "complex.ops", "complex.value.ops", "complex.transcendentals", "complex.tuple",
          "complex.literals"])) = true) e h)


/-! ## [rand.general]/1 -/

/-- [rand.general]/1: "(pseudo-)random": the numbers the facility generates
are either pseudo-random (a deterministic function of a random number
engine's state, [rand.req.eng]) or random (from `random_device`,
[rand.device]). -/
inductive RandomKind where
  | pseudoRandom
  | random
  deriving Repr, DecidableEq

/-- [rand.general]/1: the source of the values a uniform random bit generator
hands to a distribution. -/
inductive RandSource where
  | engine
  | randomDevice
  deriving Repr, DecidableEq

/-- [rand.general]/1: an engine-driven generator produces pseudo-random
numbers; a `random_device` produces random numbers. -/
def RandSource.kind : RandSource → RandomKind
  | .engine => .pseudoRandom
  | .randomDevice => .random

namespace URBG

variable {G : Type} (U : URBG G)

/-- [rand.general]/1: the state of the generator after `k` invocations
(possibly through a distribution, which advances `g` by the number of its
invocations). -/
def after (g : G) : Nat → G := fun k => Nat.rec g (fun _ s => (U.call s).2) k

/-- [rand.general]/1: the initial state. -/
theorem after_zero (g : G) : U.after g 0 = g := rfl

/-- [rand.general]/1: one more invocation. -/
theorem after_succ (g : G) (k : Nat) : U.after g (k + 1) = (U.call (U.after g k)).2 := rfl

/-- [rand.general]/1: the infinite sequence of values that repeated future
calls to `g` return: the generator as the `Bits` a distribution consumes. -/
def stream (g : G) : Bits := fun i => (U.call (U.after g i)).1

/-- [rand.general]/1: advancing `m + n` times is advancing `m` times, then
`n` times. -/
theorem after_add (m n : Nat) (g : G) : U.after g (m + n) = U.after (U.after g m) n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have he : m + (n + 1) = (m + n) + 1 := rfl
    rw [he, U.after_succ, U.after_succ, ih]

/-- [rand.general]/1: the values the generator returns from its state after
`k` invocations are the values of the original stream after position `k`. -/
theorem stream_drop (g : G) (k : Nat) : (U.stream g).drop k = U.stream (U.after g k) := by
  funext i
  show (U.call (U.after g (i + k))).1 = (U.call (U.after (U.after g k) i)).1
  rw [← U.after_add, Nat.add_comm k i]

/-- [rand.general]/1: `stream` at offset `k` is the stream of the state after
`k` invocations. -/
theorem stream_add (g : G) (k i : Nat) : U.stream g (i + k) = U.stream (U.after g k) i := by
  simp only [stream]
  rw [← U.after_add, Nat.add_comm k i]

end URBG

namespace Distribution

variable {D P T Text G : Type} (Δ : Distribution D P T Text) (U : URBG G)

/-- [rand.general]/1 and the note in /2: "permit the binding of any uniform
random bit generator object `e` as the argument to any random number
distribution object `d`, thus producing a zero-argument function object such as
given by `bind(d, e)`": `n` invocations of `bind(d, e)` return the first `n`
values of `d` applied to `e` in its initial state. -/
def bind (d : D) (e : G) : Nat → List T := fun n => Δ.run d (U.stream e) n

/-- [rand.general]/1: the facility generates numbers one at a time. -/
theorem bind_zero (d : D) (e : G) : Δ.bind U d e 0 = [] := rfl

/-- [rand.general]/1: the first number is `d`'s value for the generator's
first values. -/
theorem bind_one (d : D) (e : G) :
    Δ.bind U d e 1 = [(Δ.sample d (U.stream e)).1] := rfl

/-- [rand.general]/1: the sequence produced by the facility: after one value
is produced, the next `n` values are those of the (possibly updated)
distribution applied to the generator in the state it reached after the
invocations the first value used. -/
theorem bind_succ (d : D) (e : G) (n : Nat) :
    Δ.bind U d e (n + 1) =
      (Δ.sample d (U.stream e)).1 ::
        Δ.run (Δ.sample d (U.stream e)).2.1
          (U.stream (U.after e (Δ.sample d (U.stream e)).2.2)) n := by
  show (Δ.sample d (U.stream e)).1 ::
      Δ.run (Δ.sample d (U.stream e)).2.1 ((U.stream e).drop _) n = _
  rw [U.stream_drop]

/-- [rand.general]/1: the facility is a function of the distribution and of the
generator's future values only. -/
theorem bind_congr {d : D} {e₁ e₂ : G} (h : U.stream e₁ = U.stream e₂) (n : Nat) :
    Δ.bind U d e₁ n = Δ.bind U d e₂ n := by simp [bind, h]

end Distribution

/-- [rand.general]/1: for an engine source, the stream of the generator is the
engine's sequence of generated values. -/
theorem Engine.toURBG_stream {E : Type} (N : Engine E) (e : E) (i : Nat) :
    N.toURBG.stream e i = N.stream e i := by
  have comm : ∀ k a, iter N.TA k (N.TA a) = N.TA (iter N.TA k a) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      show iter N.TA k (N.TA (N.TA a)) = N.TA (iter N.TA k (N.TA a))
      rw [ih (N.TA a)]
  have h : ∀ k, N.toURBG.after e k = iter N.TA k e := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [URBG.after_succ, ih]
      show N.TA (iter N.TA k e) = iter N.TA (k + 1) e
      rw [show iter N.TA (k + 1) e = iter N.TA k (N.TA e) from rfl]
      exact (comm k e).symm
  show (N.toURBG.call (N.toURBG.after e i)).1 = N.GA (iter N.TA i e)
  rw [h]
  rfl

/-- [rand.general]/1: with an engine as the generator the numbers are
*pseudo*-random: equal engines (equal infinite sequences, row `x == y` of
[rand.req.eng]) produce equal sequences of values for every distribution. -/
theorem Engine.bind_pseudo {E : Type} (N : Engine E) {D P T Text : Type}
    (Δ : Distribution D P T Text) {x y : E} (h : N.eq x y = true) (d : D) (n : Nat) :
    Δ.bind N.toURBG d x n = Δ.bind N.toURBG d y n := by
  refine Δ.bind_congr N.toURBG ?_ n
  funext i
  rw [Engine.toURBG_stream, Engine.toURBG_stream]
  show N.GA (iter N.TA i x) = N.GA (iter N.TA i y)
  exact (N.eq_iff x y).1 h i

#guard RandSource.kind .engine == .pseudoRandom && RandSource.kind .randomDevice == .random
-- minstd_rand0 bound to a distribution: the facility's first values are the
-- distribution's values on the engine's stream.
#guard (exDist.bind exMinstd0.toURBG (exDist.ofParam (1, 4)) exMinstd0.default 3) ==
  exDist.run (exDist.ofParam (1, 4)) (exMinstd0.stream exMinstd0.default) 3
#guard (exDist.bind exMinstd0.toURBG (exDist.ofParam (1, 4)) exMinstd0.default 1).length == 1

/-! ## [rand.general]/4 -/

/-- [rand.general]/4: "Unless otherwise specified, all descriptions of
calculations in [rand] use mathematical real numbers": the real numbers as a
parameter, with the laws of an ordered commutative ring with unit in which
`0 < 1` — the fragment of the mathematical reals the calculations in this unit
need (the integer-valued calculations, done in `Nat`, embed into it, see
`RealNumbers.toReal`). -/
structure RealNumbers (R : Type) [Add R] [Mul R] [Neg R] [Zero R] [One R] [LE R] : Prop where
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + -a = 0
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  zero_mul : ∀ a : R, 0 * a = 0
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  add_le_add : ∀ {a b c : R}, a ≤ b → a + c ≤ b + c
  /-- `0 < 1`. -/
  zero_lt_one : ¬ (1 : R) ≤ 0

namespace RealNumbers

variable {R : Type} [Add R] [Mul R] [Neg R] [Zero R] [One R] [LE R] (Rl : RealNumbers R)

include Rl

/-- [rand.general]/4: the mathematical integers as real numbers. -/
def toReal (_ : RealNumbers R) : Nat → R := fun n => Nat.rec 0 (fun _ r => r + 1) n

/-- [rand.general]/4: `0 < 1`. -/
theorem zero_le_one : (0 : R) ≤ 1 := (Rl.le_total 0 1).resolve_right Rl.zero_lt_one

/-- [rand.general]/4: the embedding of the integers preserves addition, so an
integer calculation read as a real calculation gives the same result. -/
theorem toReal_add (m n : Nat) : Rl.toReal (m + n) = Rl.toReal m + Rl.toReal n := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    show Rl.toReal m = Rl.toReal m + 0
    rw [Rl.add_comm, Rl.zero_add]
  | succ n ih =>
    have he : m + (n + 1) = (m + n) + 1 := rfl
    rw [he]
    show Rl.toReal (m + n) + 1 = Rl.toReal m + (Rl.toReal n + 1)
    rw [ih, Rl.add_assoc]

/-- [rand.general]/4: the embedding preserves multiplication. -/
theorem toReal_mul (m n : Nat) : Rl.toReal (m * n) = Rl.toReal m * Rl.toReal n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    show (0 : R) = Rl.toReal m * 0
    rw [Rl.mul_comm, Rl.zero_mul]
  | succ n ih =>
    rw [Nat.mul_succ, Rl.toReal_add, ih]
    show Rl.toReal m * Rl.toReal n + Rl.toReal m = Rl.toReal m * (Rl.toReal n + 1)
    rw [Rl.mul_comm (Rl.toReal m) (Rl.toReal n + 1), Rl.add_mul, Rl.one_mul,
      Rl.mul_comm (Rl.toReal m) (Rl.toReal n)]

/-- [rand.general]/4: the embedding preserves the order. -/
theorem toReal_le {m n : Nat} (h : m ≤ n) : Rl.toReal m ≤ Rl.toReal n := by
  have h1 : ∀ k : R, k ≤ k + 1 := by
    intro k
    have := Rl.add_le_add Rl.zero_le_one (c := k)
    simpa only [Rl.zero_add, Rl.add_comm (1 : R) k] using this
  induction n generalizing m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero h
    subst this
    exact Rl.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with hm | hm
    · exact Rl.le_trans (ih (Nat.le_of_lt_succ hm)) (h1 _)
    · have : m = k + 1 := Nat.le_antisymm h hm
      subst this
      exact Rl.le_refl _

/-- [rand.general]/4: the embedded integers are nonnegative. -/
theorem toReal_nonneg (n : Nat) : 0 ≤ Rl.toReal n := Rl.toReal_le (Nat.zero_le n)

end RealNumbers

/-! ## [rand.req.dist]/1 -/

/-- [rand.req.dist]/1: a *discrete probability function* `P(zᵢ | {p})` on the
result type `T`: each value `zᵢ` has probability `weight zᵢ / total`, with
`total > 0` and no weight exceeding `total`. -/
structure DiscreteProb (T : Type) where
  /-- The numerator of `P(zᵢ)`. -/
  weight : T → Nat
  /-- The common denominator of the `P(zᵢ)`. -/
  total : Nat
  pos : 0 < total
  weight_le : ∀ v, weight v ≤ total

/-- [rand.req.dist]/1: the probability function of a distribution that maps
each of the `m` equally likely values its single invocation of `g` can return
to the result `bucket x`: `P(zᵢ) = |{x < m : bucket x = zᵢ}| / m`. -/
def bucketProb {T : Type} [DecidableEq T] (bucket : Nat → T) (m : Nat) (hm : 0 < m) : DiscreteProb T where
  weight v := (List.range m).countP fun x => decide (bucket x = v)
  total := m
  pos := hm
  weight_le := by
    intro v
    have h := List.countP_le_length (p := fun x : Nat => decide (bucket x = v)) (l := List.range m)
    rwa [List.length_range] at h

/-- A generator stream that repeats with period `m`: the ideal cycle of an
`m`-valued uniform generator. -/
def Periodic (g : Bits) (m : Nat) : Prop := ∀ i, g (i + m) = g i

/-- [rand.req.urng]/2: "(ideally) equal probability of being returned": in
every window of `m` successive values, each value `0, …, m-1` occurs exactly
once. -/
def WindowBalanced (g : Bits) (m : Nat) : Prop :=
  ∀ s, List.Perm ((List.range m).map (fun i => g (s + i))) (List.range m)

/-- [rand.req.dist]/1: the values `d(g)` returns are *distributed according
to* the discrete probability function `prob`: for every starting point of the
generator and every positive number `n` of periods of length `total`, the
`n · total` values returned contain each value `zᵢ` exactly `n · weight zᵢ`
times, i.e. with frequency `weight zᵢ / total`. -/
def Distribution.DistributedAccordingTo {D P T Text : Type} [DecidableEq T]
    (Δ : Distribution D P T Text) (d : D) (g : Bits) (prob : DiscreteProb T) : Prop :=
  ∀ v s n, 0 < n → ((Δ.run d (g.drop s) (n * prob.total)).count v) = n * prob.weight v

theorem periodic_mul {g : Bits} {m : Nat} (h : Periodic g m) (k i : Nat) :
    g (i + k * m) = g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : i + (k * m + m) = i + k * m + m := (Nat.add_assoc i (k * m) m).symm
    rw [Nat.succ_mul, he, h, ih]

/-- Counting the results of `bucket` over a list is counting the elements of the
list in the preimage. -/
theorem count_map_bucket {T : Type} [DecidableEq T] {bucket : Nat → T} (v : T) :
    ∀ l : List Nat, (l.map bucket).count v = l.countP fun x => decide (bucket x = v) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : bucket a = v
    · simp [h, ih]
    · simp [h, ih]

/-- Splitting a range of generator positions into two consecutive pieces
splits the values produced from it. -/
theorem count_range_add {T : Type} [DecidableEq T] (f : Nat → T) (a b : Nat) (v : T) :
    (List.map f (List.range (a + b))).count v =
      (List.map f (List.range a)).count v +
        (List.map f ((List.range b).map (fun x => a + x))).count v := by
  rw [List.range_add, List.map_append, List.count_append]

/-- [rand.req.dist]/1: a distribution whose every invocation returns
`bucket (g())` for the single value `g` returns, fed by an ideal `m`-valued
cycling generator, returns values distributed according to `bucketProb bucket
m`. -/
theorem distributed_of_stateless {D P T Text : Type} [DecidableEq T]
    (Δ : Distribution D P T Text) (d : D) {bucket : Nat → T} {m : Nat} (hm : 0 < m)
    (h : ∀ g k, Δ.run d g k = (List.range k).map fun i => bucket (g i))
    {g : Bits} (per : Periodic g m) (bal : WindowBalanced g m) :
    Δ.DistributedAccordingTo d g (bucketProb bucket m hm) := by
  intro v s n hn
  have hrun : ∀ k, Δ.run d (g.drop s) k = (List.range k).map fun i => bucket (g (s + i)) := by
    intro k
    rw [h]
    exact List.map_congr_left fun i _ => by simp [Bits.drop, Nat.add_comm]
  -- one period starting at `s + n * m` produces the same values as one starting at `s`
  have h1 : ∀ n, ((List.range m).map (fun i => bucket (g (s + (n * m + i))))).count v
      = (bucketProb bucket m hm).weight v := by
    intro n
    have heq : ((List.range m).map (fun i => g (s + (n * m + i)))) =
        (List.range m).map (fun i => g (s + i)) := by
      refine List.map_congr_left fun i _ => ?_
      rw [show s + (n * m + i) = (s + i) + n * m by omega, periodic_mul per n (s + i)]
    have hexp : ((List.range m).map (fun i => bucket (g (s + (n * m + i))))) =
        ((List.range m).map (fun i => g (s + (n * m + i)))).map bucket := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => rfl
    rw [hexp, heq, (bal s).map bucket |>.count v, count_map_bucket]
    rfl
  have key : ∀ n, ((List.range (n * m)).map (fun i => bucket (g (s + i)))).count v
      = n * (bucketProb bucket m hm).weight v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, count_range_add, ih]
      simp only [List.map_map, Function.comp_def]
      rw [Nat.succ_mul]
      exact congrArg (fun c => n * (bucketProb bucket m hm).weight v + c) (h1 n)
  rw [hrun, show (bucketProb bucket m hm).total = m from rfl, key n]

/-- An example distribution: one invocation of `g` per value, with the result
depending only on that value: `0 ↦ 0`, `1..3 ↦ 1`, `4..7 ↦ 2`, otherwise `3`.
Its state is its (unused) parameter. -/
def exBucket : Nat → Nat :=
  fun x => if x = 0 then 0 else if x < 4 then 1 else if x < 8 then 2 else 3

/-- The example's results never exceed `3`. -/
theorem exBucket_le_three (x : Nat) : exBucket x ≤ 3 := by
  simp only [exBucket]
  split
  · decide
  · split
    · decide
    · split
      · decide
      · decide

/-- [rand.req.dist]/1: the example distribution as a `Distribution`. -/
def exBucketDist : Distribution Nat Nat Nat (List Nat) where
  default := 0
  ofParam := id
  reset := id
  param := id
  setParam := fun _ p => p
  sampleWith := fun d _ g => (exBucket (g 0), d, 1)
  min := fun _ => 0
  max := fun _ => 3
  le := fun a b => a ≤ b
  eq := fun x y => x == y
  write := fun d => [d]
  read := fun
    | [a] => some a
    | _ => none
  param_ofParam := fun _ => rfl
  param_setParam := fun _ _ => rfl
  param_sampleWith := fun _ _ _ => rfl
  param_reset := fun _ => rfl
  min_le := fun _ _ => decide_eq_true (Nat.zero_le _)
  le_max := fun _ _ => decide_eq_true (exBucket_le_three _)
  bounds_of_param := fun _ _ _ => ⟨rfl, rfl⟩

/-- [rand.req.dist]/1: the example is stateless: `k` successive values are
`bucket` of the `k` first generator values. -/
theorem exBucketDist_stateless (d : Nat) (g : Bits) (k : Nat) :
    exBucketDist.run d g k = (List.range k).map fun i => exBucket (g i) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    show exBucket (g 0) :: exBucketDist.run d (g.drop 1) k = _
    rw [ih, List.range_succ_eq_map]
    simp only [List.map_cons]
    congr 1
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun i _ => rfl

/-- The ideal 16-valued cycling generator (the stream of `counterURBG`). -/
def idealBits : Bits := fun i => i % 16

theorem idealBits_periodic : Periodic idealBits 16 := by
  intro i
  simp [idealBits]

theorem idealBits_windowBalanced : WindowBalanced idealBits 16 := by
  intro s
  have h : ∀ k ∈ List.range 16,
      List.Perm ((List.range 16).map fun i => idealBits (k + i)) (List.range 16) := by
    decide
  have hk : s % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have heq : ((List.range 16).map fun i => idealBits (s + i)) =
      (List.range 16).map fun i => idealBits (s % 16 + i) :=
    List.map_congr_left fun i _ => by
      show idealBits (s + i) = idealBits (s % 16 + i)
      simp only [idealBits]
      omega
  rw [heq]
  exact h _ hk

/-- [rand.req.dist]/1: the example distribution, fed by the ideal generator, is
distributed according to `P(0) = 1/16`, `P(1) = 3/16`, `P(2) = 4/16`,
`P(3) = 8/16`. -/
theorem exBucketDist_distributed :
    exBucketDist.DistributedAccordingTo 0 idealBits (bucketProb exBucket 16 (by decide)) :=
  distributed_of_stateless exBucketDist 0 (by decide) (fun g k => exBucketDist_stateless 0 g k)
    idealBits_periodic idealBits_windowBalanced

/-- [rand.req.dist]/1: the probabilities of the example. -/
theorem exBucketProb_weights :
    (bucketProb exBucket 16 (by decide)).weight 0 = 1 ∧ (bucketProb exBucket 16 (by decide)).weight 1 = 3 ∧
      (bucketProb exBucket 16 (by decide)).weight 2 = 4 ∧ (bucketProb exBucket 16 (by decide)).weight 3 = 8 ∧
      (bucketProb exBucket 16 (by decide)).total = 16 := by decide

/-- [rand.req.dist]/1: among the values returned from any starting point of
the generator over two periods (32 values), `1` occurs `2 · 3 = 6` times:
frequency `3/16`. -/
theorem exBucketDist_frequency_one (s : Nat) :
    ((exBucketDist.run 0 (idealBits.drop s) 32).count 1) = 2 * 3 := by
  have h := exBucketDist_distributed 1 s 2 (by decide)
  rw [show 2 * (bucketProb exBucket 16 (by decide)).total = 32 from rfl,
    exBucketProb_weights.2.1] at h
  exact h

-- The values over one period starting at 0: 0 once, 1 three times, 2 four
-- times, 3 eight times.
#guard (exBucketDist.run 0 idealBits 16).count 1 == 3
#guard (exBucketDist.run 0 (idealBits.drop 7) 16).count 2 == 4
#guard (exBucketDist.run 0 (idealBits.drop 3) 48).count 3 == 24
#guard exBucketDist.max 0 == 3 && exBucketDist.min 0 == 0

end CppStd.Numerics.Part01

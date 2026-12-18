import CppStd.Overloading.Part01.Base

/-!
# Viable functions ([over.match.viable])
-/

namespace CppStd.Overloading.Part01

/-! ## [over.match.viable]/2: number of arguments -/

/-- The distinct host scopes of the declarations of `c` considered by the
overload resolution. -/
def Candidate.hostScopes (c : Candidate) : List Scope :=
  (c.declarations.map (·.scope)).eraseDups

/-- Whether some declaration of `c` with host scope `X` specifies a default
argument for the `k`-th (1-based) parameter. -/
def Candidate.hasDefaultInScope (c : Candidate) (X : Scope) (k : Nat) : Bool :=
  c.declarations.any fun d => d.scope == X && d.defaults.contains k

/-- The set of scopes `G` of [over.match.viable]/2 for a candidate with more
than `m` parameters: every scope `X` such that a declaration of the candidate
with host scope `X` is considered and, for every `k`-th parameter with
`k > m`, a declaration with host scope `X` specifies a default argument. It is
empty when the candidate does not have more than `m` parameters. -/
def defaultScopes (m : Nat) (c : Candidate) : List Scope :=
  if m < c.params.length then
    c.hostScopes.filter fun X =>
      (List.range' (m + 1) (c.params.length - m)).all (c.hasDefaultInScope X)
  else []

/-- The default arguments (parameter indices beyond `m`) that are used in a
call of `c` when `S` is the selected scope ([over.match.viable]/2): those
specified by the considered declarations whose host scope is `S`. -/
def defaultsUsed (c : Candidate) (S : Scope) (m : Nat) : List Nat :=
  (((c.declarations.filter (·.scope == S)).flatMap (·.defaults)).filter (m < ·)).mergeSort (· ≤ ·)

/-- How the number of parameters of `c` compares with `m` arguments. -/
inductive Arity where
  /-- Exactly `m` parameters. -/
  | exact
  /-- Fewer than `m` parameters; viable only with a trailing ellipsis. -/
  | fewer
  /-- More than `m` parameters; viable only if some scope provides defaults
  for all the remaining parameters. -/
  | more
  deriving Repr, DecidableEq, Inhabited

def arityOf (m : Nat) (c : Candidate) : Arity :=
  if c.params.length = m then .exact
  else if m < c.params.length then .more
  else .fewer

/-- [over.match.viable]/2, first bullet: a candidate with exactly `m`
parameters (counting the implicit object parameter, if any) has enough
parameters. -/
theorem arity_exact_viable (m : Nat) (c : Candidate) (h : arityOf m c = .exact) :
    c.params.length = m := by
  unfold arityOf at h
  split at h
  · assumption
  · split at h <;> exact absurd h (by simp)

/-- The first condition of viability ([over.match.viable]/2): the candidate
has enough parameters to agree in number with the arguments. -/
def hasEnoughParameters (m : Nat) (c : Candidate) : Bool :=
  match arityOf m c with
  | .exact => true
  | .fewer => c.variadic
  | .more => !(defaultScopes m c).isEmpty

/-- Whether the default-argument rule of [over.match.viable]/2 is obeyed when a
candidate with default arguments is selected: the set of scopes `G` contains
exactly one scope and, if the candidates are denoted by a splice-expression,
that scope is not a block scope. -/
def defaultArgumentOk (m : Nat) (c : Candidate) (splice : Bool) : Bool :=
  match defaultScopes m c with
  | [S] => !(splice && S.isBlock)
  | _ => false

/-- If a candidate with default arguments is selected as the best viable
function, the set of scopes `G` shall contain exactly one scope; if the
candidates are denoted by a splice-expression, that scope shall not be a block
scope ([over.match.viable]/2). -/
def defaultArgumentRequirement (m : Nat) (c : Candidate) (splice : Bool) : Requirement :=
  { holds := defaultArgumentOk m c splice = true
    onViolation := .illFormed }

/-- If the set of scopes is a singleton, the requirement holds exactly when
the scope may be used. -/
theorem defaultArgumentRequirement_singleton (m : Nat) (c : Candidate) (S : Scope)
    (splice : Bool) (h : defaultScopes m c = [S]) :
    defaultArgumentOk m c splice = true ↔ ¬ (splice && S.isBlock) = true := by
  simp only [defaultArgumentOk, h]
  cases splice <;> cases S.isBlock <;> simp

/-- The unique scope `S` of [over.match.viable]/2 when there is exactly one. -/
def selectedDefaultScope? (m : Nat) (c : Candidate) : Option Scope :=
  match defaultScopes m c with
  | [S] => some S
  | _ => none

/-- For the purposes of overload resolution the parameter list is truncated on
the right, so that there are exactly `m` parameters ([over.match.viable]/2). -/
def truncatedParams (m : Nat) (c : Candidate) : List Param := c.params.take m

theorem truncatedParams_length (m : Nat) (c : Candidate) :
    (truncatedParams m c).length = min m c.params.length := by
  simp [truncatedParams, List.length_take]

/-- When the candidate has at least `m` parameters, truncation leaves exactly
`m` parameters. -/
theorem truncatedParams_length_of_enough (m : Nat) (c : Candidate) (hm : m ≤ c.params.length) :
    (truncatedParams m c).length = m := by
  rw [truncatedParams_length, Nat.min_eq_left hm]

/-- A candidate with more than `m` parameters has exactly `m` parameters after
truncation ([over.match.viable]/2). -/
theorem truncatedParams_length_of_more (m : Nat) (c : Candidate) (hm : m < c.params.length) :
    (truncatedParams m c).length = m :=
  truncatedParams_length_of_enough m c (Nat.le_of_lt hm)

/-! ## [over.match.viable]/3–4: constraints and conversions -/

/-- The implicit conversion sequence considered for the `i`-th argument of
`c`: the sequence to the corresponding (truncated) parameter or, for an
argument with no corresponding parameter, the "matches the ellipsis" sequence
([over.match.viable]/2, [over.ics.ellipsis]). -/
def conversionFor {ICS : Type} (o : Oracles ICS) (m : Nat) (c : Candidate) (i : Nat)
    (a : Argument) : Option ICS :=
  match (truncatedParams m c)[i]? with
  | some p => o.ics a p
  | none => if c.variadic then some o.ellipsis else none

/-- Whether there exists an implicit conversion sequence from `a` to the `i`-th
parameter of `c` ([over.match.viable]/4). -/
def hasConversion {ICS : Type} (o : Oracles ICS) (m : Nat) (c : Candidate) (i : Nat)
    (a : Argument) : Bool := (conversionFor o m c i a).isSome

/-- Whether every argument in the list, starting at index `i`, has an
implicit conversion sequence to the corresponding parameter of `c`
([over.match.viable]/4). -/
def conversionsExist {ICS : Type} (o : Oracles ICS) (m : Nat) (c : Candidate) :
    Nat → List Argument → Bool
  | _, [] => true
  | i, a :: as => hasConversion o m c i a && conversionsExist o m c (i + 1) as

/-- [over.match.viable]/1–4: `c` is a viable function for the argument list
`args` if it has enough parameters (/2), its associated constraints are
satisfied (/3) and there exists an implicit conversion sequence for each
argument to the corresponding parameter (/4). -/
def viable {ICS : Type} (o : Oracles ICS) (c : Candidate) (args : List Argument) : Bool :=
  hasEnoughParameters args.length c && o.satisfied c && conversionsExist o args.length c 0 args

theorem conversionsExist_iff {ICS : Type} (o : Oracles ICS) (m : Nat) (c : Candidate) (i : Nat)
    (args : List Argument) :
    conversionsExist o m c i args = true ↔
      ∀ (k : Nat) (a : Argument), args[k]? = some a → hasConversion o m c (i + k) a = true := by
  induction args generalizing i with
  | nil => simp [conversionsExist]
  | cons a as ih =>
    simp only [conversionsExist, Bool.and_eq_true]
    rw [ih (i + 1)]
    constructor
    · rintro ⟨h₁, h₂⟩ k b hk
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; rw [← hk]; exact h₁
      | succ k =>
        have := h₂ k b (by simpa using hk)
        have e : i + 1 + k = i + (k + 1) := by omega
        rwa [e] at this
    · intro h
      have e : ∀ (k : Nat) (b : Argument), as[k]? = some b → i + 1 + k = i + (k + 1) := by
        intro k b _; omega
      refine ⟨h 0 a (by simp), fun k b hb => ?_⟩
      rw [e k b hb]
      exact h (k + 1) b (by simpa using hb)

theorem viable_iff {ICS : Type} (o : Oracles ICS) (c : Candidate) (args : List Argument) :
    viable o c args = true ↔
      hasEnoughParameters args.length c = true ∧ o.satisfied c = true ∧
        ∀ (a : Argument) (i : Nat), args[i]? = some a → hasConversion o args.length c i a = true := by
  simp only [viable, Bool.and_eq_true, conversionsExist_iff, Nat.zero_add, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, fun a i hi => h₃ i a hi⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, fun i a hi => h₃ a i hi⟩

/-- [over.match.viable]/4: the reference-binding facts that determine whether an
implicit conversion sequence exists for a parameter of reference type: an
lvalue reference to non-`const` cannot bind to an rvalue and an rvalue
reference cannot bind to an lvalue. -/
def Oracles.respectsReferenceBinding {ICS : Type} (o : Oracles ICS) : Prop :=
  (∀ (a : Argument) (r : QualType) (res : ConversionRestriction),
      r.ty.isReference ∧
        (match r.ty with
          | .reference .lvalue q => !(q.cv.const)
          | _ => false) ∧
        a.category.isRvalue ∧ ¬ a.type.ty.isClass →
      o.ics a { type := r, restriction := res } = none) ∧
    (∀ (a : Argument) (r : QualType) (res : ConversionRestriction),
        (match r.ty with | .reference .rvalue _ => true | _ => false) ∧
        a.category = .lvalue ∧ ¬ a.type.ty.isClass →
      o.ics a { type := r, restriction := res } = none)

/-! ## Examples of [over.match.viable]/2 -/

namespace Example

/-- `int` as a parameter type. -/
def intT : QualType := .unqual (.fundamental .int)

/-- The function `f` of the example in [over.match.viable]/2, declared in
namespace `A` (twice) and in namespace `B`. -/
def f : Candidate :=
  { fn := { name := "f", params := [intT, intT] },
    params := [.ofType intT, .ofType intT],
    declarations := [{ scope := ⟨0, false⟩, defaults := [2] },
                     { scope := ⟨0, false⟩, defaults := [1] },
                     { scope := ⟨1, false⟩, defaults := [2] }] }

/-- `void g(int = 8);` declared in a block scope. -/
def g : Candidate :=
  { fn := { name := "g", params := [intT] },
    params := [.ofType intT],
    declarations := [{ scope := ⟨2, true⟩, defaults := [1] }] }

/-- The number of scopes providing defaults for the trailing parameters. -/
def nScopes (m : Nat) (c : Candidate) : Nat := (defaultScopes m c).length

-- `f(3, 4)`: OK, no default argument is needed.
#guard nScopes 2 f == 0
#guard hasEnoughParameters 2 f
-- `f(3)`: error, a default argument is provided by declarations from two scopes.
#guard nScopes 1 f == 2
#guard hasEnoughParameters 1 f
#guard !defaultArgumentOk 1 f false
-- `f()`: OK, default arguments provided by declarations in the scope of `A`.
#guard nScopes 0 f == 1
#guard defaultArgumentOk 0 f false
#guard selectedDefaultScope? 0 f == some ⟨0, false⟩
#guard defaultsUsed f ⟨0, false⟩ 0 == [1, 2]
#guard defaultsUsed f ⟨0, false⟩ 1 == [2]
-- `g()`: OK as a direct call, but the scope is a block scope, so a splice
-- cannot use the default argument.
#guard nScopes 0 g == 1
#guard defaultArgumentOk 0 g false
#guard !defaultArgumentOk 0 g true

/-- `template<typename... Ts> int k(int = 3, Ts...);` with `Ts = int`: the
parameter list is `(int = 3, int)` and the second parameter has no default. -/
def kInt : Candidate :=
  { fn := { name := "k", params := [intT, intT] },
    params := [.ofType intT, .ofType intT],
    declarations := [{ scope := ⟨3, false⟩, defaults := [1] }] }

/-- The same with `Ts` empty: the parameter list is `(int = 3)`. -/
def kEmpty : Candidate :=
  { fn := { name := "k", params := [intT] },
    params := [.ofType intT],
    declarations := [{ scope := ⟨3, false⟩, defaults := [1] }] }

-- `int i = k<int>();` error: no default argument for the second parameter.
#guard !(hasEnoughParameters 0 kInt)
-- `int j = k<>();` OK.
#guard hasEnoughParameters 0 kEmpty
#guard defaultArgumentOk 0 kEmpty false

/-- A candidate with fewer parameters than arguments is viable only with a
trailing ellipsis ([over.match.viable]/2, second bullet). -/
def printfLike (variadic : Bool) : Candidate :=
  { fn := { name := "print", params := [intT], variadic := variadic },
    params := [.ofType intT], variadic := variadic }

#guard hasEnoughParameters 1 (printfLike false)
#guard !(hasEnoughParameters 2 (printfLike false))
#guard hasEnoughParameters 2 (printfLike true)

end Example

end CppStd.Overloading.Part01

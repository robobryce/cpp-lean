import CppStd.Ifndr.Part01.Model

/-! # Overload resolution, as far as [over.match] is needed by
[temp.res.general.default.but.not.found] and
[temp.dep.candidate.different.lookup.different]. -/

namespace CppStd.Ifndr.Part01

/-- Argument types of the examples: integers and class types. -/
inductive ArgType where
  /-- `int`. -/
  | int
  /-- `long`. -/
  | long
  /-- `bool`. -/
  | bool
  /-- `S&` for class `S` with the given identity. -/
  | obj (cls : Nat)
  /-- `S*` for class `S`. -/
  | ptr (cls : Nat)
  /-- `void*`. -/
  | voidPtr
  deriving Repr, DecidableEq, Inhabited

/-- A function declaration visible to overload resolution. -/
structure FunSig where
  /-- Identity of the declaration. -/
  id : Nat := 0
  /-- Parameter types. -/
  params : List ArgType := []
  /-- Number of trailing parameters with default arguments. -/
  defaults : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- [over.ics.rank]: rank of the implicit conversion from argument type
`a` to parameter type `p`: 0 exact match, 1 integral conversion, 2 pointer
conversion; `none` if there is no conversion. -/
def conversionRank (p a : ArgType) : Option Nat :=
  if p == a then some 0
  else match p, a with
    | .long, .int => some 1
    | .int, .bool => some 1
    | .long, .bool => some 1
    | .voidPtr, .ptr _ => some 2
    | _, _ => none

/-- [over.match.func]: whether `f` is viable for the argument list `args`:
the arity matches, allowing for default arguments, and each argument
converts to its parameter. -/
def viable (f : FunSig) (args : List ArgType) : Bool :=
  args.length ≤ f.params.length && f.params.length - args.length ≤ f.defaults &&
    (f.params.zip args).all fun (p, a) => (conversionRank p a).isSome

/-- The conversion ranks of the arguments to the parameters of `f`. -/
def ranks (f : FunSig) (args : List ArgType) : List (Option Nat) :=
  List.zipWith conversionRank f.params args

/-- Whether every `some` in `a` is `≤` every `some` in `b`. -/
def rankLe : Option Nat → Option Nat → Bool
  | some x, some y => decide (x ≤ y)
  | _, _ => false

/-- Whether some `some` in `a` is `<` some `some` in `b`. -/
def rankLt : Option Nat → Option Nat → Bool
  | some x, some y => decide (x < y)
  | _, _ => false

/-- Pointwise `rankLe`. -/
def allRankLe : List (Option Nat) → List (Option Nat) → Bool
  | r :: r', s :: s' => rankLe r s && allRankLe r' s'
  | _, _ => true

/-- Pointwise `rankLt`, somewhere. -/
def someRankLt : List (Option Nat) → List (Option Nat) → Bool
  | r :: r', s :: s' => rankLt r s || someRankLt r' s'
  | _, _ => false

/-- [over.ics.rank]: `f` is a better match than `g` for `args` when both are
viable, for no argument the conversion to `f` is worse than to `g`, and for
some argument it is better. -/
def betterMatch (f g : FunSig) (args : List ArgType) : Bool :=
  viable f args && viable g args && allRankLe (ranks f args) (ranks g args) && someRankLt (ranks f args) (ranks g args)

/-- A conversion sequence cannot be worse than another that it is better than. -/
theorem rankLe_lt_asymm (a b : Option Nat) : rankLe b a = true → rankLt a b = true → False := by
  cases a <;> cases b <;> intro h₁ h₂ <;>
    simp only [rankLe, rankLt, decide_eq_true_eq, Bool.false_eq_true] at h₁ h₂ <;>
    first | omega | exact absurd (Nat.lt_of_le_of_lt h₁ h₂) (Nat.lt_irrefl _)

/-- A list of ranks that is pointwise `≤` another and somewhere `<` is not
also pointwise `≥` it and somewhere `>`. -/
theorem ranks_asymm (r s : List (Option Nat)) :
    allRankLe r s = true → someRankLt r s = true → allRankLe s r = true → someRankLt s r = true → False := by
  induction r generalizing s with
  | nil => intro _ h; simp [someRankLt] at h
  | cons a r ih =>
    cases s with
    | nil => intro _ h; simp [someRankLt] at h
    | cons b s =>
      simp only [allRankLe, someRankLt, Bool.and_eq_true, Bool.or_eq_true]
      rintro ⟨hle, hall⟩ hlt ⟨hle', hall'⟩ hlt'
      rcases hlt with hlt | hlt
      · rcases hlt' with hlt' | hlt'
        · exact rankLe_lt_asymm a b hle' hlt
        · exact rankLe_lt_asymm a b hle' hlt
      · rcases hlt' with hlt' | hlt'
        · exact rankLe_lt_asymm b a hle hlt'
        · exact ih s hall hlt hall' hlt'

/-- Being the better match is asymmetric ([over.ics.rank]). -/
theorem betterMatch_asymm (f g : FunSig) (args : List ArgType) :
    betterMatch f g args = true → betterMatch g f args = true → False := by
  intro h₁ h₂
  simp only [betterMatch, Bool.and_eq_true] at h₁ h₂
  exact ranks_asymm (ranks f args) (ranks g args) h₁.1.2 h₁.2 h₂.1.2 h₂.2

/-- The candidates that are not worse than any other viable candidate. -/
def bestCandidates (c : List FunSig) (args : List ArgType) : List FunSig :=
  (c.filter fun f => viable f args).filter fun f =>
    (c.filter fun g => viable g args).all fun g => !betterMatch g f args

/-- The result of overload resolution ([over.match]). -/
inductive Resolution where
  /-- No viable candidate. -/
  | noMatch
  /-- Two or more candidates are equally good. -/
  | ambiguous
  /-- The unique best candidate. -/
  | ok (f : FunSig)
  deriving Repr, DecidableEq, Inhabited

/-- Overload resolution from the best candidates and the viable candidates:
a unique best candidate is selected; several equally good ones make the call
ambiguous; none viable is no match. -/
def resolveLists : List FunSig → List FunSig → Resolution
  | [], viab => if viab.isEmpty then .noMatch else .ambiguous
  | [f], _ => .ok f
  | _ :: _ :: _, _ => .ambiguous

/-- [over.match]: overload resolution over the candidate set `c`. -/
def resolve (c : List FunSig) (args : List ArgType) : Resolution :=
  resolveLists (bestCandidates c args) (c.filter fun f => viable f args)

/-- Resolution selects a best candidate. -/
theorem resolve_ok_best (c : List FunSig) (args : List ArgType) (f : FunSig) (h : resolve c args = .ok f) :
    f ∈ bestCandidates c args := by
  rw [resolve] at h
  cases hb : bestCandidates c args with
  | nil => rw [hb, resolveLists] at h; split at h <;> simp at h
  | cons f' rest =>
    cases rest with
    | nil =>
      rw [hb, resolveLists] at h
      have hf : f' = f := by injection h
      rw [List.mem_singleton, hf]
    | cons _ _ => rw [hb, resolveLists] at h; cases h

/-- Resolution only returns candidates of the list. -/
theorem resolve_ok_mem (c : List FunSig) (args : List ArgType) (f : FunSig) (h : resolve c args = .ok f) :
    f ∈ c := by
  have hb := resolve_ok_best c args f h
  rw [bestCandidates, List.mem_filter] at hb
  exact (List.mem_filter.mp hb.1).1

/-- Resolution only returns viable candidates. -/
theorem resolve_ok_viable (c : List FunSig) (args : List ArgType) (f : FunSig) (h : resolve c args = .ok f) :
    viable f args = true := by
  have hb := resolve_ok_best c args f h
  rw [bestCandidates, List.mem_filter] at hb
  exact (List.mem_filter.mp hb.1).2

#guard conversionRank .long .int = some 1
#guard conversionRank .int .int = some 0
#guard conversionRank .int .long = none
#guard viable { params := [.int, .int], defaults := 1 } [.int] = true
#guard viable { params := [.int, .int] } [.int] = false
#guard betterMatch { id := 3, params := [.int, .int], defaults := 1 } { id := 1, params := [.long] } [.int] = true
#guard resolve [ { id := 1, params := [.long] }, { id := 2, params := [.int, .int] } ] [.int] = .ok { id := 1, params := [.long] }
#guard resolve [ { id := 1, params := [.long] }, { id := 2, params := [.int, .int] }, { id := 3, params := [.int, .int], defaults := 1 } ] [.int] = .ok { id := 3, params := [.int, .int], defaults := 1 }
#guard resolve [ { id := 3, params := [.obj 1, .long, .int] }, { id := 5, params := [.obj 1, .int, .long] } ] [.obj 1, .int, .int] = .ambiguous
#guard resolve [ { id := 4, params := [.obj 1, .int] }, { id := 6, params := [.obj 1, .long] } ] [.obj 1, .int] = .ok { id := 4, params := [.obj 1, .int] }
#guard resolve [ { id := 6, params := [.obj 1, .long] } ] [.obj 1, .int] = .ok { id := 6, params := [.obj 1, .long] }
#guard resolve [] [.int] = .noMatch

/-! ## [temp.dep.candidate.different.lookup.different] -/

/-- A function with external linkage declared in an associated namespace in
some translation unit ([temp.dep]/... "all function declarations"). -/
structure ExtFunDecl where
  /-- The declaration's signature. -/
  sig : FunSig := {}
  /-- Translation unit containing the declaration. -/
  unit : Tu := 0
  /-- Whether the declaration is found by the unqualified lookup performed
  from the definition of the template ([basic.lookup.unqual]). -/
  found : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Overload resolution over the declarations found by lookup from the
template definition. -/
def foundCandidates (ds : List ExtFunDecl) (args : List ArgType) : Resolution :=
  resolve ((ds.filter fun d => d.found).map (·.sig)) args

/-- Overload resolution considering all function declarations with external
linkage in the associated namespaces in all translation units. -/
def allCandidates (ds : List ExtFunDecl) (args : List ArgType) : Resolution :=
  resolve (ds.map (·.sig)) args

/-- [ifndr.temp]/35 [temp.dep.candidate.different.lookup.different]:
considering all function declarations with external linkage in the
associated namespaces in all translation units would make a dependent call
ill-formed (no match or ambiguous) or find a better match. -/
def depCallViolation (ds : List ExtFunDecl) (args : List ArgType) : Bool :=
  match allCandidates ds args, foundCandidates ds args with
  | .noMatch, _ => true
  | .ambiguous, _ => true
  | .ok g, .ok f => betterMatch g f args
  | .ok _, _ => false

/-- [temp.dep.candidate.different.lookup.different]: ill-formed, no
diagnostic required. -/
def depCallRule (ds : List ExtFunDecl) (args : List ArgType) : Requirement :=
  noDiagRule (depCallViolation ds args)

/-- Example [ifndr.temp]/36: `f(t, 1, 1)` and `g(t, 1)` in `h<T>`; the
declarations of translation unit \#1 are not found from \#2. -/
def depCallExample : List ExtFunDecl :=
  [ { sig := { id := 3, params := [.obj 1, .long, .int] }, unit := 0 },
    { sig := { id := 4, params := [.obj 1, .int] }, unit := 0 },
    { sig := { id := 5, params := [.obj 1, .int, .long] }, unit := 1, found := true },
    { sig := { id := 6, params := [.obj 1, .long] }, unit := 1, found := true } ]

#guard foundCandidates depCallExample [.obj 1, .int, .int] = .ok { id := 5, params := [.obj 1, .int, .long] }
#guard allCandidates depCallExample [.obj 1, .int, .int] = .ambiguous
#guard foundCandidates depCallExample [.obj 1, .int] = .ok { id := 6, params := [.obj 1, .long] }
#guard allCandidates depCallExample [.obj 1, .int] = .ok { id := 4, params := [.obj 1, .int] }
#guard depCallViolation depCallExample [.obj 1, .int] = true
#guard depCallViolation depCallExample [.obj 1, .int, .int] = true
#guard depCallViolation (depCallExample.map fun d => { d with found := true }) [.obj 1, .int] = false
#guard depCallViolation (depCallExample.filter fun d => d.found) [.obj 1, .int] = false

end CppStd.Ifndr.Part01

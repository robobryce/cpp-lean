import CppStd.Overloading.Part01.Funcs

/-!
# Overload resolution: general ([over.match.general]) and preamble ([over.pre])
-/

namespace CppStd.Overloading.Part01

/-! ## [over.pre] Preamble -/

/-- [over.pre]/1: an overload set: two or more entities with the same name in
the same scope; each is a function or a function template. -/
structure OverloadSet where
  /-- The shared name. -/
  name : String
  /-- Identity of the scope. -/
  scope : Nat
  /-- The functions and function templates of that name in that scope. -/
  members : List Function := []
  deriving Repr, Inhabited

/-- Two or more entities of the same name in the same scope. -/
def OverloadSet.isWellFormed (os : OverloadSet) : Prop :=
  2 ≤ os.members.length ∧ ∀ f ∈ os.members, f.name = os.name

/-- The forms of expression that denote an overload set ([over.pre]/2 note). -/
inductive OverloadSetForm where
  /-- An id-expression naming functions or function templates. -/
  | idExpression
  /-- A splice-expression designating functions or function templates. -/
  | spliceExpression
  deriving Repr, DecidableEq

variable {ICS : Type} (o : Oracles ICS)

/-! ## [over.match.general]/2: the two phases -/

/-- First phase ([over.match.general]/2): the subset of candidate functions
that are viable for the argument list. -/
def viableSet (cs : List Candidate) (args : List Argument) : List Candidate :=
  cs.filter fun c => viable o c args

/-- `c` is the best viable function ([over.match.best]): it is viable and no
other candidate is better than it. -/
def isBest (cs : List Candidate) (args : List Argument) (c : Candidate) : Bool :=
  viable o c args && cs.all fun d => d.id == c.id || !o.better d c args

/-- The best viable functions of the candidate set. -/
def bestViable (cs : List Candidate) (args : List Argument) : List Candidate :=
  (viableSet o cs args).filter fun c => isBest o cs args c

/-- [over.match.general]/3: overload resolution succeeds and produces the best
viable function if one exists and is unique (all best viable candidates are
the same candidate); otherwise it fails and the invocation is ill-formed. -/
def uniqueBest? : List Candidate → Option Candidate
  | [] => none
  | c :: rest => if rest.all fun d => d.id == c.id then some c else none

/-- Overload resolution in a context: the unique best viable function, if any
([over.match.general]/2–3). -/
def resolve (ctx : OverloadContext) : Option Candidate :=
  uniqueBest? (bestViable o ctx.candidates ctx.arguments)

/-- [over.pre]/2: overload resolution determines which function declaration a
call references, and the validity of the call, by comparing the types of the
arguments at the point of use with the types of the parameters in the
declarations of the overload set. -/
def overloadResolution (os : OverloadSet) (args : List Argument) : Option Candidate :=
  resolve o ⟨.callDesignated, os.members.map (toCandidate {} false), args⟩

/-- A best candidate that is in the candidate set is viable, hence in the
viable set. -/
theorem isBest_mem {cs : List Candidate} {args : List Argument} {c : Candidate}
    (hcm : c ∈ cs) (h : isBest o cs args c = true) : c ∈ viableSet o cs args :=
  List.mem_filter.mpr ⟨hcm, by
    simp only [isBest, Bool.and_eq_true] at h; exact h.1⟩

/-- A best candidate that is in the candidate set is among the best viable. -/
theorem isBest_mem_bestViable {cs : List Candidate} {args : List Argument} {c : Candidate}
    (hcm : c ∈ cs) (h : isBest o cs args c = true) : c ∈ bestViable o cs args :=
  List.mem_filter.mpr ⟨isBest_mem o hcm h, h⟩

/-- Every member of the best viable functions is viable and best. -/
theorem mem_bestViable {cs : List Candidate} {args : List Argument} {c : Candidate}
    (h : c ∈ bestViable o cs args) : c ∈ viableSet o cs args ∧ isBest o cs args c = true :=
  List.mem_filter.mp h

/-- Every member of the viable set is a candidate. -/
theorem viableSet_subset (cs : List Candidate) (args : List Argument) :
    ∀ c ∈ viableSet o cs args, c ∈ cs := fun _c h => List.mem_filter.mp h |>.1

/-- Every candidate resolution produces is viable. -/
theorem resolve_mem_viableSet {ctx : OverloadContext} {c : Candidate}
    (h : resolve o ctx = some c) : c ∈ viableSet o ctx.candidates ctx.arguments := by
  simp only [resolve] at h
  cases hF : bestViable o ctx.candidates ctx.arguments with
  | nil => rw [hF] at h; simp only [uniqueBest?] at h; simp at h
  | cons e rest =>
    rw [hF] at h
    simp only [uniqueBest?] at h
    cases hall : (rest.all fun d => d.id == e.id) with
    | true =>
      simp only [hall, ite_true, Option.some.injEq] at h
      subst h
      exact (mem_bestViable o (show _ ∈ bestViable o ctx.candidates ctx.arguments by
        rw [hF]; exact List.mem_cons_self)).1
    | false => simp only [hall] at h; simp at h

/-- A produced candidate is best. -/
theorem resolve_isBest {ctx : OverloadContext} {c : Candidate}
    (h : resolve o ctx = some c) : isBest o ctx.candidates ctx.arguments c = true := by
  simp only [resolve] at h
  cases hF : bestViable o ctx.candidates ctx.arguments with
  | nil => rw [hF] at h; simp only [uniqueBest?] at h; simp at h
  | cons e rest =>
    rw [hF] at h
    simp only [uniqueBest?] at h
    cases hall : (rest.all fun d => d.id == e.id) with
    | true =>
      simp only [hall, ite_true, Option.some.injEq] at h
      subst h
      exact (mem_bestViable o (show _ ∈ bestViable o ctx.candidates ctx.arguments by
        rw [hF]; exact List.mem_cons_self)).2
    | false => simp [hall] at h

/-- If no candidate is viable, overload resolution fails. -/
theorem resolve_none_of_viableSet_empty {ctx : OverloadContext}
    (h : viableSet o ctx.candidates ctx.arguments = []) : resolve o ctx = none := by
  simp only [resolve, bestViable, h, List.filter_nil, uniqueBest?]

/-- If the candidate set is empty, overload resolution fails. -/
theorem resolve_none_of_empty {ctx : OverloadContext} (h : ctx.candidates = []) :
    resolve o ctx = none :=
  resolve_none_of_viableSet_empty o (by simp [viableSet, h])

/-- [over.match.general]/1: the selection depends only on the candidate
functions and the argument list, not on the context that produced them. -/
theorem resolve_contextIndependent (ctx : OverloadContext) (kind : ResolutionKind) :
    resolve o ctx = resolve o { ctx with kind := kind } := rfl

/-! ## [over.match.general]/3: success, failure, accessibility -/

/-- [over.match.general]/3: the conformance of an invocation whose function is
selected by overload resolution. Resolution failing makes the invocation
ill-formed; when resolution succeeds and the selected function is not
accessible in the context, the program is ill-formed. -/
def invocationConformance (ctx : OverloadContext) : Conformance :=
  match resolve o ctx with
  | some c => if !c.isFunction || o.accessible c then .wellFormed else .illFormed
  | none => .illFormed

/-- The selected function is not guaranteed to be appropriate for the context:
an inaccessible function makes the program ill-formed ([over.match.general]/1
note, /3). -/
theorem invocationConformance_inaccessible {ctx : OverloadContext} {c : Candidate}
    (h : resolve o ctx = some c) (hf : c.isFunction) (ha : ¬ o.accessible c) :
    invocationConformance o ctx = .illFormed := by
  simp only [invocationConformance, h, hf, ha]
  rfl

theorem invocationConformance_failed {ctx : OverloadContext} (h : resolve o ctx = none) :
    invocationConformance o ctx = .illFormed := by simp [invocationConformance, h]

theorem invocationConformance_accessible {ctx : OverloadContext} {c : Candidate}
    (h : resolve o ctx = some c) (ha : o.accessible c) :
    invocationConformance o ctx = .wellFormed := by simp [invocationConformance, h, ha]

/-! ## [over.match.general]/4: usable candidates -/

/-- A candidate is usable: either not a function (a built-in candidate,
[over.built]) or a function that is not deleted and accessible from the
context ([over.match.general]/4). -/
def usableCandidate? (c : Candidate) : Option Candidate :=
  if !c.isFunction || (!c.fn.deleted && o.accessible c) then some c else none

/-- Applies `usableCandidate?` to the result of a resolution. -/
def usableOf? : Option Candidate → Option Candidate
  | none => none
  | some c => usableCandidate? o c

/-- [over.match.general]/4: overload resolution results in a usable candidate if
it succeeds and the selected candidate is usable. -/
def usable? (ctx : OverloadContext) : Option Candidate :=
  usableOf? o (resolve o ctx)

theorem usableCandidate?_some {c : Candidate} (h : usableCandidate? o c = some c) :
    !c.isFunction ∨ (¬ c.fn.deleted ∧ o.accessible c) := by
  unfold usableCandidate? at h
  cases hcond : (!c.isFunction || (!c.fn.deleted && o.accessible c)) with
  | true =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with hu | ⟨h₁, h₂⟩
    · exact Or.inl (by simp [hu])
    · exact Or.inr ⟨by simpa using h₁, by simpa using h₂⟩
  | false => simp [hcond] at h

theorem usable?_some {ctx : OverloadContext} {c : Candidate} (h : usable? o ctx = some c) :
    resolve o ctx = some c ∧ (!c.isFunction ∨ (¬ c.fn.deleted ∧ o.accessible c)) := by
  unfold usable? at h
  cases hr : resolve o ctx with
  | none => rw [hr] at h; simp only [usableOf?] at h; contradiction
  | some e =>
    rw [hr] at h
    simp only [usableOf?, usableCandidate?] at h
    cases hcond : (!e.isFunction || (!e.fn.deleted && o.accessible e)) with
    | true =>
      simp only [hcond, ite_true] at h
      obtain rfl := Option.some.inj h
      refine ⟨rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with hu | ⟨h₁, h₂⟩
      · exact Or.inl (by simp [hu])
      · exact Or.inr ⟨by simpa using h₁, by simpa using h₂⟩
    | false => simp [hcond] at h

theorem usable?_of {ctx : OverloadContext} {c : Candidate} (h : resolve o ctx = some c)
    (hu : !c.isFunction ∨ (¬ c.fn.deleted ∧ o.accessible c)) : usable? o ctx = some c := by
  unfold usable?
  rw [h]
  simp only [usableOf?, usableCandidate?]
  cases hf : c.isFunction <;> cases hd : c.fn.deleted <;> cases ha : o.accessible c <;>
    simp [hf, hd, ha] at hu ⊢

/-! ## Uniqueness of the best viable function -/

theorem exists_not_of_all_false {α : Type} (p : α → Bool) : ∀ (l : List α), l.all p = false →
    ∃ x, x ∈ l ∧ p x = false
  | [] => by simp
  | a :: as => by
      intro h
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · exact ⟨a, List.mem_cons_self, by simpa using h⟩
      · obtain ⟨x, hx, hx'⟩ := exists_not_of_all_false p as h
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩

/-- A best viable function is not beaten by any candidate: no other candidate
is better than it. -/
theorem isBest_not_better (args : List Argument) (cs : List Candidate) {c : Candidate}
    (hc : isBest o cs args c = true) : ∀ d ∈ cs, d.id = c.id ∨ o.better d c args = false := by
  simp only [isBest, Bool.and_eq_true] at hc
  obtain ⟨-, hc⟩ := hc
  intro d hd
  have h := List.all_eq_true.mp hc d hd
  simpa using h

/-- Two distinct best viable functions are tied: neither is better than the
other. Overload resolution then fails, i.e. the call is ambiguous. -/
theorem bestViable_tied (args : List Argument) (cs : List Candidate) {c d : Candidate}
    (hc : isBest o cs args c = true) (hd : isBest o cs args d = true)
    (hcd : c.id ≠ d.id) (hcm : c ∈ cs) (hdm : d ∈ cs) :
    o.better d c args = false ∧ o.better c d args = false := by
  obtain (h1 | h1) := isBest_not_better o args cs hc d hdm
  · exact absurd h1.symm hcd
  obtain (h2 | h2) := isBest_not_better o args cs hd c hcm
  · exact absurd h2 hcd
  exact ⟨h1, h2⟩

/-- The comparison of [over.match.best] is complete on a set of candidates if,
for any two distinct of them, one is better than the other. -/
def Oracles.betterComplete (o : Oracles ICS) (args : List Argument) (cs : List Candidate) : Prop :=
  ∀ c ∈ cs, ∀ d ∈ cs, c.id ≠ d.id → o.better c d args = true ∨ o.better d c args = true

/-- If the comparison is complete on the candidate set, at most one candidate
is best: a best viable function that exists is unique. -/
theorem isBest_unique_of_complete (args : List Argument) (cs : List Candidate)
    (hcomp : o.betterComplete args cs) {c d : Candidate}
    (hc : isBest o cs args c = true) (hcm : c ∈ cs)
    (hd : isBest o cs args d = true) (hdm : d ∈ cs) : c.id = d.id := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨h2, h2'⟩ := bestViable_tied o args cs hc hd hne hcm hdm
  rcases hcomp c hcm d hdm hne with h | h
  · rw [h] at h2'; simp at h2'
  · rw [h] at h2; simp at h2

/-- If the comparison is complete on the candidate set and some candidate is
best, a best viable function exists and is unique, so overload resolution
succeeds ([over.match.general]/3). -/
theorem resolve_isSome_of_complete (args : List Argument) (cs : List Candidate)
    (k : ResolutionKind) (hcomp : o.betterComplete args cs) {c : Candidate} (hcm : c ∈ cs)
    (hc : isBest o cs args c = true) : ∃ r, resolve o ⟨k, cs, args⟩ = some r := by
  have hmem : c ∈ bestViable o cs args := isBest_mem_bestViable o hcm hc
  simp only [resolve]
  cases hF : bestViable o cs args with
  | nil => rw [hF] at hmem; simp at hmem
  | cons e rest =>
    simp only [uniqueBest?]
    cases hall : (rest.all fun d => d.id == e.id) with
    | true => exact ⟨e, by simp⟩
    | false =>
      obtain ⟨d, hd, hid⟩ := exists_not_of_all_false _ rest hall
      have hdF : d ∈ bestViable o cs args := by rw [hF]; exact List.mem_cons_of_mem _ hd
      have hdb := (mem_bestViable o hdF).2
      have hem : e ∈ bestViable o cs args := by rw [hF]; exact List.mem_cons_self
      have heb := (mem_bestViable o hem).2
      have hde : d.id = e.id :=
        isBest_unique_of_complete o args cs hcomp hdb
          (viableSet_subset o cs args d (mem_bestViable o hdF).1)
          heb (viableSet_subset o cs args e (mem_bestViable o hem).1)
      simp at hid
      exact absurd hde hid

end CppStd.Overloading.Part01

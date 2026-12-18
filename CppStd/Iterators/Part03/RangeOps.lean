import CppStd.Iterators.Part03.Primitives

/-!
# [range.iter.ops]: `ranges::advance`, `ranges::distance`, `ranges::next`, `ranges::prev`
-/

set_option linter.deprecated false

namespace CppStd.Iterators.Part03

/-! ## Sentinels and ranges (owned by [iterator.concept.sentinel], [range.range]) -/

/-- [iterator.concept.sentinel], [iterator.concept.sizedsentinel] (owners):
the operations of a sentinel type `S` for an iterator type `I`, and which of
the optional concepts the pair models. -/
structure SentOps (I S : Type) where
  /-- `i == s`. -/
  eq : I → S → Bool
  /-- `assignable_from<I&, S>` is modeled: the value of `i` after
  `i = std::move(bound)`. `none` if not satisfied. -/
  assign : Option (S → I)
  /-- `sized_sentinel_for<S, I>` is modeled: `s - i`. `none` if not
  satisfied. -/
  diff : Option (S → I → Option Int)
  /-- `same_as<I, S>` is modeled: the identity conversion from `S` to `I`.
  `none` if the types differ. -/
  asIter : Option (S → I)

/-- [iterator.concept.sentinel] (owner): the sentinel operations of an
iterator type used as its own sentinel (`same_as<I, S>`); it is assignable
from itself, and `sized_sentinel_for<I, I>` is modeled exactly when the
iterator provides `-` (`sized = true`). -/
def SentOps.self {I : Type} [DecidableEq I] (M : IterOps I) (sized : Bool) : SentOps I I where
  eq a b := decide (a = b)
  assign := some id
  diff := if sized then some fun s i => M.diff s i else none
  asIter := some id

/-- [iterator.concept.sentinel] (owner): a sentinel type that is only
comparable with the iterator (neither assignable to it nor sized), reached
when the iterator equals position `s`. -/
def SentOps.unsized {I : Type} [DecidableEq I] : SentOps I I where
  eq a b := decide (a = b)
  assign := none
  diff := none
  asIter := none

/-- [iterator.requirements.general] (owner): "`[i, s)` denotes a range":
finitely many increments of `i` make `i == s` true. -/
def DenotesRange {I S : Type} (M : IterOps I) (Sn : SentOps I S) (i : I) (s : S) : Prop :=
  ∃ n j, ReachesAt M.inc (fun k => Sn.eq k s = true) i n j

/-- [iterator.requirements.general] (owner): "`[a, b)` denotes a range" for
two iterators. -/
def DenotesIterRange {I : Type} (M : IterOps I) (a b : I) : Prop :=
  ∃ n, ReachesAt M.inc (· = b) a n b

/-- [range.range], [range.sized] (owners): the operations of a range type
`R` with iterator type `I` and sentinel type `S`. -/
structure RangeOps (R I S : Type) where
  /-- `ranges::begin(r)` ([range.access.begin]). -/
  begin_ : R → I
  /-- `ranges::end(r)` ([range.access.end]). -/
  end_ : R → S
  /-- `sized_range<R>` is modeled: `ranges::size(r)` ([range.prim.size]).
  `none` if not. -/
  size : Option (R → Nat)

/-! ## [range.iter.ops.general] -/

/-- [range.iter.ops.general]/2, [alg.func.obj] (owner): how a library name
that is called like a function is specified: as a function template, or as
an *algorithm function object* (a customization point object specified as an
overload set of function templates). -/
inductive CallableKind where
  | functionTemplate
  | algorithmFunctionObject
  deriving Repr, DecidableEq

/-- [alg.func.obj]/2 note (owner): whether argument-dependent lookup can find
the name. Algorithm function objects are not found by ADL. -/
def CallableKind.foundByADL : CallableKind → Bool
  | .functionTemplate => true
  | .algorithmFunctionObject => false

/-- [alg.func.obj]/2 note (owner): whether finding the name by unqualified
lookup inhibits argument-dependent lookup. -/
def CallableKind.inhibitsADL : CallableKind → Bool
  | .functionTemplate => false
  | .algorithmFunctionObject => true

/-- An entry of a synopsis of callable library entities: qualified name, how
it is specified, and the number of overloads (function templates) the draft
gives for it. -/
structure CallableDecl where
  name : String
  kind : CallableKind
  overloads : Nat
  deriving Repr, DecidableEq

/-- [iterator.operations]/1–7: the function templates of
[iterator.operations]. -/
def stdIteratorOperations : List CallableDecl :=
  [ ⟨"std::advance", .functionTemplate, 1⟩,
    ⟨"std::distance", .functionTemplate, 1⟩,
    ⟨"std::next", .functionTemplate, 1⟩,
    ⟨"std::prev", .functionTemplate, 1⟩ ]

/-- [range.iter.ops.general]/1: "The library includes the function templates
`ranges::advance`, `ranges::distance`, `ranges::next`, and `ranges::prev`";
/2: they are algorithm function objects. The overload counts are those of
[range.iter.op.advance], [range.iter.op.distance], [range.iter.op.next] and
[range.iter.op.prev]. -/
def rangeIteratorOperations : List CallableDecl :=
  [ ⟨"std::ranges::advance", .algorithmFunctionObject, 3⟩,
    ⟨"std::ranges::distance", .algorithmFunctionObject, 3⟩,
    ⟨"std::ranges::next", .algorithmFunctionObject, 4⟩,
    ⟨"std::ranges::prev", .algorithmFunctionObject, 3⟩ ]

/-- [range.iter.ops.general]/2: every entity defined in [range.iter.ops] is
an algorithm function object, hence is not found by ADL and inhibits it. -/
theorem rangeIteratorOperations_afo :
    ∀ d ∈ rangeIteratorOperations,
      d.kind = .algorithmFunctionObject ∧ d.kind.foundByADL = false ∧
        d.kind.inhibitsADL = true := by decide

/-- [iterator.primitives.general]/1: "To simplify the use of iterators, the
library provides several classes and functions": the classes are the
iterator tags of [std.iterator.tags], the functions those of
[iterator.operations] and [range.iter.ops]. Each entry is a name and whether
it is a class (`none`) or a callable (`some kind`). -/
def iteratorPrimitives : List (String × Option CallableKind) :=
  IteratorTag.all.map (fun t => ("std::" ++ t.name, none)) ++
    (stdIteratorOperations ++ rangeIteratorOperations).map fun d => (d.name, some d.kind)

/-- [iterator.primitives.general]/1: the subclause provides six classes and
eight functions. -/
theorem iteratorPrimitives_count :
    (iteratorPrimitives.filter (·.2.isNone)).length = 6 ∧
      (iteratorPrimitives.filter (·.2.isSome)).length = 8 := by decide

namespace Ranges
variable {I S : Type}

/-! ## [range.iter.op.advance] -/

/-- [range.iter.op.advance]/1: *Preconditions* of `ranges::advance(i, n)`:
"If `I` does not model `bidirectional_iterator`, `n` is not negative." -/
def advancePre (M : IterOps I) (n : Int) : Prop :=
  M.concept_.models .bidirectional = false → 0 ≤ n

/-- [range.iter.op.advance]/1: the requirement is decidable. -/
instance (M : IterOps I) (n : Int) : Decidable (advancePre M n) := by
  unfold advancePre; infer_instance

/-- [range.iter.op.advance]/2: `ranges::advance(i, n)`:
* if `I` models `random_access_iterator`, equivalent to `i += n`;
* otherwise, if `n` is non-negative, increments `i` by `n`;
* otherwise, decrements `i` by `-n`.

The result is the new value of `i`; `none` is undefined behavior. -/
def advance (M : IterOps I) (i : I) (n : Int) : Option I :=
  if ¬ advancePre M n then none
  else if M.concept_.models .randomAccess then M.add i n
  else if 0 ≤ n then iterate M.inc n.toNat i
  else iterate M.dec (-n).toNat i

/-- [range.iter.ops.general]/1 (example): the number of iterator operations
`ranges::advance(i, n)` performs: one `+=` for a `random_access_iterator`
(constant time), `|n|` individual `++`/`--` otherwise. -/
def advanceCost (M : IterOps I) (n : Int) : Nat :=
  if M.concept_.models .randomAccess then 1 else n.natAbs

/-- [range.iter.op.advance]/1: a violated precondition is undefined
behavior. -/
theorem advance_pre_violated (M : IterOps I) (i : I) (n : Int) (h : ¬ advancePre M n) :
    behaviorOf (advance M i n) = .undefined := by
  simp [advance, h, behaviorOf]

/-- [range.iter.op.advance]/2: for lawful iterator operations all three
bullets describe the same final position: `n` increments if `n` is
non-negative, `-n` decrements otherwise. -/
theorem advance_eq_steps (M : IterOps I) (L : M.Lawful) (i : I) (n : Int)
    (hpre : advancePre M n) :
    advance M i n = if 0 ≤ n then iterate M.inc n.toNat i else iterate M.dec (-n).toNat i := by
  unfold advance
  rw [if_neg (by simpa using hpre)]
  by_cases hra : M.concept_.models .randomAccess = true
  · rw [if_pos hra]
    by_cases hn : 0 ≤ n
    · rw [if_pos hn]
      have := L.add_ofNat i n.toNat
      rwa [Int.toNat_of_nonneg hn] at this
    · rw [if_neg hn]
      have := L.add_neg i (-n).toNat
      rwa [Int.toNat_of_nonneg (by omega), Int.neg_neg] at this
  · rw [if_neg hra]

/-- [range.iter.op.advance]/3: *Preconditions* of `ranges::advance(i, bound)`:
"Either `assignable_from<I&, S> || sized_sentinel_for<S, I>` is modeled, or
`[i, bound)` denotes a range." -/
def advanceToPre (M : IterOps I) (Sn : SentOps I S) (i : I) (bound : S) : Prop :=
  (Sn.assign.isSome = true ∨ Sn.diff.isSome = true) ∨ DenotesRange M Sn i bound

/-- [range.iter.op.advance]/4: the value `i'` of `i` after
`ranges::advance(i, bound)`:
* if `assignable_from<I&, S>` is modeled, equivalent to `i = std::move(bound)`;
* otherwise, if `sized_sentinel_for<S, I>` is modeled, equivalent to
  `ranges::advance(i, bound - i)`;
* otherwise, while `bool(i != bound)` is `true`, increments `i`. -/
def AdvanceToSpec (M : IterOps I) (Sn : SentOps I S) (i : I) (bound : S) (i' : I) : Prop :=
  match Sn.assign, Sn.diff with
  | some f, _ => i' = f bound
  | none, some d => ∃ n, d bound i = some n ∧ advance M i n = some i'
  | none, none => ∃ n, ReachesAt M.inc (fun k => Sn.eq k bound = true) i n i'

/-- [range.iter.op.advance]/4: the final position is unique. -/
theorem AdvanceToSpec.unique {M : IterOps I} {Sn : SentOps I S} {i : I} {bound : S} {a b : I}
    (ha : AdvanceToSpec M Sn i bound a) (hb : AdvanceToSpec M Sn i bound b) : a = b := by
  unfold AdvanceToSpec at ha hb
  cases e1 : Sn.assign with
  | some f => simp only [e1] at ha hb; rw [ha, hb]
  | none =>
    cases e2 : Sn.diff with
    | some d =>
      simp only [e1, e2] at ha hb
      obtain ⟨n, h1, h2⟩ := ha
      obtain ⟨m, h3, h4⟩ := hb
      rw [h1] at h3; cases h3
      rw [h2] at h4; exact Option.some.inj h4
    | none =>
      simp only [e1, e2] at ha hb
      obtain ⟨n, h1⟩ := ha
      obtain ⟨m, h2⟩ := hb
      exact (h1.unique h2).2

/-- [range.iter.op.advance]/3–4: when the precondition holds because
`[i, bound)` denotes a range and neither optional concept is modeled, the
loop terminates at a position equal to `bound`. -/
theorem advanceTo_exists (M : IterOps I) (Sn : SentOps I S) (i : I) (bound : S)
    (ha : Sn.assign = none) (hd : Sn.diff = none) (h : DenotesRange M Sn i bound) :
    ∃ i', AdvanceToSpec M Sn i bound i' ∧ Sn.eq i' bound = true := by
  obtain ⟨n, j, hr⟩ := h
  refine ⟨j, ?_, hr.2.1⟩
  unfold AdvanceToSpec
  rw [ha, hd]
  exact ⟨n, hr⟩

/-- [range.iter.op.advance]/4: executable `ranges::advance(i, bound)`. Only
the third bullet (the increment loop) uses `fuel`; `none` is undefined
behavior or exhausted fuel. -/
def advanceTo (M : IterOps I) (Sn : SentOps I S) (fuel : Nat) (i : I) (bound : S) : Option I :=
  match Sn.assign, Sn.diff with
  | some f, _ => some (f bound)
  | none, some d => (d bound i).bind fun n => advance M i n
  | none, none => (firstHit M.inc (fun k => Sn.eq k bound) fuel i).map (·.2)

/-- [range.iter.op.advance]/4: the executable form satisfies the
specification. -/
theorem advanceTo_sound (M : IterOps I) (Sn : SentOps I S) (fuel : Nat) (i : I) (bound : S)
    (i' : I) (h : advanceTo M Sn fuel i bound = some i') : AdvanceToSpec M Sn i bound i' := by
  unfold advanceTo at h
  unfold AdvanceToSpec
  cases e1 : Sn.assign with
  | some f => simp only [e1] at h ⊢; cases h; rfl
  | none =>
    cases e2 : Sn.diff with
    | some d =>
      simp only [e1, e2] at h ⊢
      cases hd : d bound i with
      | none => simp [hd] at h
      | some n => exact ⟨n, rfl, by simpa [hd] using h⟩
    | none =>
      simp only [e1, e2, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨n, j⟩, hr, rfl⟩ := h
      exact ⟨n, firstHit_sound _ _ _ _ _ _ hr⟩

/-- [range.iter.op.advance]/4: when `assignable_from<I&, S>` or
`sized_sentinel_for<S, I>` is modeled, no loop runs: the result does not
depend on the fuel. -/
theorem advanceTo_fuel_irrelevant (M : IterOps I) (Sn : SentOps I S) (f₁ f₂ : Nat) (i : I)
    (bound : S) (h : Sn.assign.isSome = true ∨ Sn.diff.isSome = true) :
    advanceTo M Sn f₁ i bound = advanceTo M Sn f₂ i bound := by
  unfold advanceTo
  split
  · rfl
  · rfl
  · rename_i h1 h2; simp [h1, h2] at h

/-- [range.iter.op.advance]/5: *Preconditions* of
`ranges::advance(i, n, bound)`:
"If `n > 0`, `[i, bound)` denotes a range. If `n == 0`, `[i, bound)` or
`[bound, i)` denotes a range. If `n < 0`, `[bound, i)` denotes a range, `I`
models `bidirectional_iterator`, and `I` and `S` model `same_as<I, S>`."
`[bound, i)` is expressed through the `same_as` identity conversion, since
it uses `bound` as an iterator. -/
def advanceBoundedPre (M : IterOps I) (Sn : SentOps I S) (i : I) (n : Int) (bound : S) : Prop :=
  (0 < n → DenotesRange M Sn i bound) ∧
  (n = 0 → DenotesRange M Sn i bound ∨
    ∃ conv, Sn.asIter = some conv ∧ DenotesIterRange M (conv bound) i) ∧
  (n < 0 → (∃ conv, Sn.asIter = some conv ∧ DenotesIterRange M (conv bound) i) ∧
    M.concept_.models .bidirectional = true)

/-- [range.iter.op.advance]/6–7: `ranges::advance(i, n, bound)`. Returns the
new value of `i` and the function's return value.

Effects (/6):
* if `sized_sentinel_for<S, I>` is modeled: if `|n| ≥ |bound - i|`,
  equivalent to `ranges::advance(i, bound)`; otherwise equivalent to
  `ranges::advance(i, n)`;
* otherwise, if `n` is non-negative, while `bool(i != bound)` is `true`,
  increments `i` but at most `n` times;
* otherwise, while `bool(i != bound)` is `true`, decrements `i` but at most
  `-n` times.

Returns (/7): `n - M`, where `M` is the difference between the ending and
starting positions of `i`: `bound - i` in the first sub-bullet, `n` in the
second, the signed number of steps taken in the loops. -/
def advanceBounded (M : IterOps I) (Sn : SentOps I S) (i : I) (n : Int) (bound : S) :
    Option (I × Int) :=
  match Sn.diff with
  | some d =>
    (d bound i).bind fun D =>
      if D.natAbs ≤ n.natAbs then (advanceTo M Sn 0 i bound).map fun i' => (i', n - D)
      else (advance M i n).map fun i' => (i', 0)
  | none =>
    if 0 ≤ n then
      (stepWhile M.inc (fun j => !Sn.eq j bound) n.toNat i).map fun r => (r.1, n - (r.2 : Int))
    else
      (stepWhile M.dec (fun j => !Sn.eq j bound) (-n).toNat i).map fun r => (r.1, n + (r.2 : Int))

/-- [range.iter.op.advance]/6–7: without `sized_sentinel_for`, for
non-negative `n`: the return value `r` satisfies `0 ≤ r ≤ n`, exactly `n - r`
increments were performed, and either all `n` were (`r = 0`) or `i` now
equals `bound`. -/
theorem advanceBounded_forward (M : IterOps I) (Sn : SentOps I S) (i : I) (n : Int) (bound : S)
    (hd : Sn.diff = none) (hn : 0 ≤ n) (i' : I) (r : Int)
    (h : advanceBounded M Sn i n bound = some (i', r)) :
    0 ≤ r ∧ r ≤ n ∧ iterate M.inc (n - r).toNat i = some i' ∧
      (r = 0 ∨ Sn.eq i' bound = true) := by
  unfold advanceBounded at h
  rw [hd] at h
  simp only [if_pos hn, Option.map_eq_some_iff] at h
  obtain ⟨⟨j, c⟩, hs, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨h1, h2, h3⟩ := stepWhile_spec _ _ _ _ _ _ hs
  have e : (n - (n - (c : Int))).toNat = c := by omega
  refine ⟨by omega, by omega, by rw [e]; exact h2, ?_⟩
  rcases h3 with h3 | h3
  · exact Or.inl (by omega)
  · exact Or.inr (by simpa using h3)

/-- [range.iter.op.advance]/6–7: without `sized_sentinel_for`, for negative
`n`: the return value `r` satisfies `n ≤ r ≤ 0`, exactly `r - n` decrements
were performed, and either all `-n` were (`r = 0`) or `i` now equals
`bound`. -/
theorem advanceBounded_backward (M : IterOps I) (Sn : SentOps I S) (i : I) (n : Int) (bound : S)
    (hd : Sn.diff = none) (hn : n < 0) (i' : I) (r : Int)
    (h : advanceBounded M Sn i n bound = some (i', r)) :
    n ≤ r ∧ r ≤ 0 ∧ iterate M.dec (r - n).toNat i = some i' ∧
      (r = 0 ∨ Sn.eq i' bound = true) := by
  unfold advanceBounded at h
  rw [hd] at h
  simp only [if_neg (show ¬ 0 ≤ n by omega), Option.map_eq_some_iff] at h
  obtain ⟨⟨j, c⟩, hs, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨h1, h2, h3⟩ := stepWhile_spec _ _ _ _ _ _ hs
  have e : (n + (c : Int) - n).toNat = c := by omega
  refine ⟨by omega, by omega, by rw [e]; exact h2, ?_⟩
  rcases h3 with h3 | h3
  · exact Or.inl (by omega)
  · exact Or.inr (by simpa using h3)

/-- [range.iter.op.advance]/6–7: with `sized_sentinel_for`, when
`|n| < |bound - i|` the call is `ranges::advance(i, n)` and returns `0`. -/
theorem advanceBounded_sized_unclamped (M : IterOps I) (Sn : SentOps I S) (i : I) (n : Int)
    (bound : S) (d : S → I → Option Int) (hd : Sn.diff = some d) (D : Int)
    (hD : d bound i = some D) (hlt : n.natAbs < D.natAbs) :
    advanceBounded M Sn i n bound = (advance M i n).map fun i' => (i', 0) := by
  unfold advanceBounded
  rw [hd]
  simp [hD, Nat.not_le.2 hlt]

/-- [range.iter.op.advance]/6–7: with `sized_sentinel_for`, when
`|n| ≥ |bound - i|` the call is `ranges::advance(i, bound)` and returns
`n - (bound - i)`. -/
theorem advanceBounded_sized_clamped (M : IterOps I) (Sn : SentOps I S) (i : I) (n : Int)
    (bound : S) (d : S → I → Option Int) (hd : Sn.diff = some d) (D : Int)
    (hD : d bound i = some D) (hge : D.natAbs ≤ n.natAbs) (fuel : Nat) :
    advanceBounded M Sn i n bound = (advanceTo M Sn fuel i bound).map fun i' => (i', n - D) := by
  unfold advanceBounded
  rw [hd]
  simp only [hD, Option.bind_some, if_pos hge]
  rw [advanceTo_fuel_irrelevant M Sn 0 fuel i bound (Or.inr (by simp [hd]))]

/-! ## [range.iter.op.distance] -/

/-- [range.iter.op.distance]/1: *Preconditions* of the overload
`ranges::distance(I first, S last)` for sentinels that are not sized:
"`[first, last)` denotes a range." -/
def distancePre (M : IterOps I) (Sn : SentOps I S) (first : I) (last : S) : Prop :=
  DenotesRange M Sn first last

/-- [range.iter.op.distance]/2–3: the value `d` returned by
`ranges::distance(first, last)`. The first overload is constrained by
`!sized_sentinel_for<S, I>`: "Increments `first` until `last` is reached and
returns the number of increments." The second requires
`sized_sentinel_for<S, decay_t<I>>` and returns `last - first`. -/
def DistanceSpec (M : IterOps I) (Sn : SentOps I S) (first : I) (last : S) (d : Int) : Prop :=
  match Sn.diff with
  | some df => df last first = some d
  | none => ∃ (n : Nat) (j : I), ReachesAt M.inc (fun k => Sn.eq k last = true) first n j ∧ d = n

/-- [range.iter.op.distance]/2–3: the result is unique. -/
theorem DistanceSpec.unique {M : IterOps I} {Sn : SentOps I S} {first : I} {last : S}
    {d₁ d₂ : Int} (h₁ : DistanceSpec M Sn first last d₁) (h₂ : DistanceSpec M Sn first last d₂) :
    d₁ = d₂ := by
  unfold DistanceSpec at h₁ h₂
  cases e : Sn.diff with
  | some df =>
    simp only [e] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)
  | none =>
    simp only [e] at h₁ h₂
    obtain ⟨n₁, j₁, r₁, rfl⟩ := h₁
    obtain ⟨n₂, j₂, r₂, rfl⟩ := h₂
    rw [(r₁.unique r₂).1]

/-- [range.iter.op.distance]/1–2: under the precondition, the unsized
overload has a result, and it is non-negative. -/
theorem distance_exists (M : IterOps I) (Sn : SentOps I S) (first : I) (last : S)
    (hd : Sn.diff = none) (h : distancePre M Sn first last) :
    ∃ d, DistanceSpec M Sn first last d ∧ 0 ≤ d := by
  obtain ⟨n, j, hr⟩ := h
  refine ⟨n, ?_, Int.natCast_nonneg n⟩
  unfold DistanceSpec
  rw [hd]
  exact ⟨n, j, hr, rfl⟩

/-- [range.iter.op.distance]/2–3: executable `ranges::distance(first, last)`;
overload selection is by whether `sized_sentinel_for` is modeled. The loop of
the unsized overload is bounded by `fuel`. -/
def distance (M : IterOps I) (Sn : SentOps I S) (fuel : Nat) (first : I) (last : S) : Option Int :=
  match Sn.diff with
  | some df => df last first
  | none => (firstHit M.inc (fun k => Sn.eq k last) fuel first).map fun r => (r.1 : Int)

/-- [range.iter.op.distance]/2–3: the executable form satisfies the
specification. -/
theorem distance_sound (M : IterOps I) (Sn : SentOps I S) (fuel : Nat) (first : I) (last : S)
    (d : Int) (h : distance M Sn fuel first last = some d) : DistanceSpec M Sn first last d := by
  unfold distance at h
  unfold DistanceSpec
  split
  · rename_i df hdf; simpa [hdf] using h
  · rename_i hdf
    simp only [hdf, Option.map_eq_some_iff] at h
    obtain ⟨⟨n, j⟩, hr, rfl⟩ := h
    exact ⟨n, j, firstHit_sound _ _ _ _ _ _ hr, rfl⟩

/-- [range.iter.op.distance]/3: the sized overload
`ranges::distance(I&& first, S last)`, for an argument `first` of type `A`
with `decay_t<A> = I`:
```
if constexpr (!is_array_v<remove_reference_t<I>>) return last - first;
else return last - static_cast<decay_t<I>>(first);
```
`decay` is the array-to-pointer conversion used when the argument is an
array (`isArray`); `view` reads a non-array argument as the iterator. -/
def distanceSized {A : Type} (df : S → I → Option Int) (isArray : Bool) (decay : A → I)
    (view : A → I) (first : A) (last : S) : Option Int :=
  if !isArray then df last (view first) else df last (decay first)

/-- [range.iter.op.distance]/4: `ranges::distance(R&& r)`: if `R` models
`sized_range`, `static_cast<range_difference_t<R>>(ranges::size(r))`;
otherwise `ranges::distance(ranges::begin(r), ranges::end(r))`. `cast` is
the conversion of the size to `range_difference_t<R>` ([conv.integral]). -/
def distanceRange {R : Type} (M : IterOps I) (Sn : SentOps I S) (Rn : RangeOps R I S)
    (cast : Nat → Int) (fuel : Nat) (r : R) : Option Int :=
  match Rn.size with
  | some size => some (cast (size r))
  | none => distance M Sn fuel (Rn.begin_ r) (Rn.end_ r)

/-! ## [range.iter.op.next] -/

/-- [range.iter.op.next]/1: `ranges::next(x)`: "Equivalent to:
`++x; return x;`". -/
def next (M : IterOps I) (x : I) : Option I := M.inc x

/-- [range.iter.op.next]/2: `ranges::next(x, n)`: "Equivalent to:
`ranges::advance(x, n); return x;`". -/
def nextN (M : IterOps I) (x : I) (n : Int) : Option I := advance M x n

/-- [range.iter.op.next]/3: `ranges::next(x, bound)`: "Equivalent to:
`ranges::advance(x, bound); return x;`". -/
def nextTo (M : IterOps I) (Sn : SentOps I S) (fuel : Nat) (x : I) (bound : S) : Option I :=
  advanceTo M Sn fuel x bound

/-- [range.iter.op.next]/4: `ranges::next(x, n, bound)`: "Equivalent to:
`ranges::advance(x, n, bound); return x;`" (the value returned by `advance`
is discarded). -/
def nextBounded (M : IterOps I) (Sn : SentOps I S) (x : I) (n : Int) (bound : S) : Option I :=
  (advanceBounded M Sn x n bound).map (·.1)

/-- [range.iter.op.next]/1–2: for lawful operations, `ranges::next(x)` is
`ranges::next(x, 1)`. -/
theorem next_eq_nextN_one (M : IterOps I) (L : M.Lawful) (x : I) : next M x = nextN M x 1 := by
  unfold next nextN
  rw [advance_eq_steps M L x 1 (by intro _; omega)]
  simp [iterate]

/-! ## [range.iter.op.prev] -/

/-- [range.iter.op.prev]: the template constraint of every `ranges::prev`
overload: `bidirectional_iterator I`. -/
def prevConstraint (M : IterOps I) : Bool := M.concept_.models .bidirectional

/-- [range.iter.op.prev]/1: `ranges::prev(x)`: "Equivalent to:
`--x; return x;`". -/
def prev (M : IterOps I) (x : I) : Option I := M.dec x

/-- [range.iter.op.prev]/2: `ranges::prev(x, n)`: "Equivalent to:
`ranges::advance(x, -n); return x;`". -/
def prevN (M : IterOps I) (x : I) (n : Int) : Option I := advance M x (-n)

/-- [range.iter.op.prev]/3: `ranges::prev(x, n, bound)` with `bound` of the
iterator type: "Equivalent to: `ranges::advance(x, -n, bound); return x;`". -/
def prevBounded (M : IterOps I) (Sn : SentOps I I) (x : I) (n : Int) (bound : I) : Option I :=
  (advanceBounded M Sn x (-n) bound).map (·.1)

/-- [range.iter.op.prev]/1–2: for lawful operations on a type satisfying the
constraint, `ranges::prev(x)` is `ranges::prev(x, 1)`. -/
theorem prev_eq_prevN_one (M : IterOps I) (L : M.Lawful) (hc : prevConstraint M = true) (x : I) :
    prev M x = prevN M x 1 := by
  unfold prev prevN
  rw [advance_eq_steps M L x (-1) (by intro h; simp [prevConstraint, h] at hc)]
  simp [iterate]

/-- [range.iter.op.next]/2, [range.iter.op.prev]/2: for lawful bidirectional
operations, `ranges::prev(ranges::next(x, n), n)` is `x`. -/
theorem prevN_nextN (M : IterOps I) (L : M.Lawful) (hc : prevConstraint M = true)
    (x y : I) (n : Int) (h : nextN M x n = some y) : prevN M y n = some x := by
  have hp : ∀ k, advancePre M k := fun k hk => by simp [prevConstraint, hk] at hc
  unfold nextN at h
  unfold prevN
  rw [advance_eq_steps M L _ _ (hp _)] at h
  rw [advance_eq_steps M L _ _ (hp _)]
  by_cases hn : 0 ≤ n
  · rw [if_pos hn] at h
    by_cases h0 : n = 0
    · subst h0; simpa [iterate] using h.symm
    · rw [if_neg (by omega), Int.neg_neg]
      exact L.iterate_dec_inc _ _ _ h
  · rw [if_neg hn] at h
    rw [if_pos (by omega)]
    exact L.iterate_inc_dec _ _ _ h

/-! ## Checks in the sequence-position model (5 elements, positions 0…5) -/

section Checks

/-- [range.iter.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def fwd := seqIter 5 .forward .forward
/-- [range.iter.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def bidi := seqIter 5 .bidirectional .bidirectional
/-- [range.iter.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def ra := seqIter 5
/-- [range.iter.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def sized : SentOps Nat Nat := SentOps.self ra true
/-- [range.iter.ops]: fixture for the checks below (examples in the sequence-position model). -/
private def unsized : SentOps Nat Nat := SentOps.unsized

-- [range.iter.op.advance]/1–2
#guard advance ra 1 3 = some 4
#guard advance fwd 1 3 = some 4
#guard advance fwd 3 (-1) = none
#guard advance bidi 3 (-2) = some 1
-- [range.iter.ops.general]/1 (example)
#guard advanceCost ra 4 = 1
#guard advanceCost fwd 4 = 4
-- [range.iter.op.advance]/4: assignment, sized difference, loop
#guard advanceTo fwd (SentOps.self fwd false) 0 1 4 = some 4
#guard advanceTo ra { sized with assign := none } 0 1 4 = some 4
#guard advanceTo fwd unsized 10 1 4 = some 4
#guard advanceTo fwd unsized 2 1 4 = none                       -- fuel exhausted
-- [range.iter.op.advance]/6–7
#guard advanceBounded ra sized 1 2 4 = some (3, 0)
#guard advanceBounded ra sized 1 7 4 = some (4, 4)
#guard advanceBounded ra sized 4 (-7) 1 = some (1, -4)
#guard advanceBounded fwd unsized 1 2 4 = some (3, 0)
#guard advanceBounded fwd unsized 1 7 4 = some (4, 4)
#guard advanceBounded bidi unsized 4 (-7) 1 = some (1, -4)
#guard advanceBounded bidi unsized 4 (-2) 1 = some (2, 0)
-- [range.iter.op.distance]
#guard distance fwd unsized 10 1 4 = some 3
#guard distance ra sized 0 4 1 = some (-3)
#guard distanceSized (fun (s i : Nat) => ra.diff s i) true (fun (_ : Unit) => 0) (fun _ => 0) () 5
  = some 5
#guard distanceRange ra sized ⟨fun (_ : Unit) => 0, fun _ => 5, some fun _ => 5⟩ Int.ofNat 0 ()
  = some 5
#guard distanceRange fwd unsized ⟨fun (_ : Unit) => 0, fun _ => 5, none⟩ Int.ofNat 10 () = some 5
-- [range.iter.op.next], [range.iter.op.prev]
#guard next fwd 2 = some 3
#guard nextN ra 2 3 = some 5
#guard nextTo fwd unsized 10 2 5 = some 5
#guard nextBounded fwd unsized 2 10 5 = some 5
#guard prev bidi 2 = some 1
#guard prevN bidi 5 2 = some 3
#guard prevBounded bidi unsized 3 10 1 = some 1
#guard prevBounded bidi unsized 3 1 0 = some 2

end Checks

end Ranges

end CppStd.Iterators.Part03

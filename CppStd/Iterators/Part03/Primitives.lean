import CppStd.Core

/-!
# [iterator.primitives]: iterator tags and the abstract iterator model

This module holds the standard iterator tags ([std.iterator.tags]), the
abstract model of iterator operations that the rest of the unit is stated
against, and `std::advance`, `std::distance`, `std::next`, `std::prev`
([iterator.operations]).

Conventions used throughout the unit:

* An operation whose behavior is undefined for some argument (a violated
  *Preconditions* element, incrementing a past-the-end iterator, ...) returns
  `none`; `behaviorOf` maps that to `CppStd.BehaviorClass.undefined`.
* Iterator arithmetic uses `Int` for `difference_type` values.
-/

set_option linter.deprecated false

namespace CppStd.Iterators.Part03

/-! ## Outcomes -/

/-- [structure.specifications]/3.3 (*Preconditions*): the behavior class of an
operation result in this unit; `none` is a violated precondition, which is
undefined behavior. -/
def behaviorOf {α : Type} : Option α → BehaviorClass
  | some _ => .defined
  | none => .undefined

/-! ## [std.iterator.tags] -/

/-- [std.iterator.tags]/1: the *category tag* classes
`output_iterator_tag`, `input_iterator_tag`, `forward_iterator_tag`,
`bidirectional_iterator_tag`, `random_access_iterator_tag` and
`contiguous_iterator_tag`. -/
inductive IteratorTag where
  | output | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

namespace IteratorTag

/-- [std.iterator.tags]/1: every category tag, in the order of the synopsis. -/
def all : List IteratorTag :=
  [output, input, forward, bidirectional, randomAccess, contiguous]

/-- [std.iterator.tags]/1: every tag is listed in `all`. -/
theorem mem_all (t : IteratorTag) : t ∈ all := by cases t <;> decide

/-- [std.iterator.tags]/1 synopsis: the name of the tag class in namespace
`std`. -/
def name : IteratorTag → String
  | output => "output_iterator_tag"
  | input => "input_iterator_tag"
  | forward => "forward_iterator_tag"
  | bidirectional => "bidirectional_iterator_tag"
  | randomAccess => "random_access_iterator_tag"
  | contiguous => "contiguous_iterator_tag"

/-- [std.iterator.tags]/1 synopsis: the single public direct base class of
each tag (`struct forward_iterator_tag: public input_iterator_tag { };` ...);
`output_iterator_tag` and `input_iterator_tag` have none. -/
def directBase : IteratorTag → Option IteratorTag
  | output => none
  | input => none
  | forward => some input
  | bidirectional => some forward
  | randomAccess => some bidirectional
  | contiguous => some randomAccess

/-- [std.iterator.tags]/1 synopsis: the tag itself followed by its chain of
base classes, following `directBase` at most `fuel` times. -/
def baseChain : Nat → IteratorTag → List IteratorTag
  | 0, t => [t]
  | fuel + 1, t =>
    t :: match t.directBase with
      | some b => baseChain fuel b
      | none => []

/-- [std.iterator.tags]/1 with [concept.derived]: `derived_from<d, b>` for two
tag classes: `b` is `d` or a (public, unambiguous) base class of `d`. The
inheritance chain has at most five links. -/
def derivedFrom (d b : IteratorTag) : Bool := (baseChain 5 d).contains b

/-- [std.iterator.tags]/1: `derivedFrom` is reflexive. -/
theorem derivedFrom_refl (t : IteratorTag) : t.derivedFrom t = true := by
  cases t <;> decide

/-- [std.iterator.tags]/1: `derivedFrom` is transitive. -/
theorem derivedFrom_trans {a b c : IteratorTag} :
    a.derivedFrom b = true → b.derivedFrom c = true → a.derivedFrom c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- [std.iterator.tags]/1: `derivedFrom` is antisymmetric: the tag classes
are distinct types. -/
theorem derivedFrom_antisymm {a b : IteratorTag} :
    a.derivedFrom b = true → b.derivedFrom a = true → a = b := by
  cases a <;> cases b <;> decide

/-- [std.iterator.tags]/1 synopsis: `output_iterator_tag` is unrelated by
inheritance to every other tag. -/
theorem output_unrelated (t : IteratorTag) (h : t ≠ output) :
    t.derivedFrom output = false ∧ output.derivedFrom t = false := by
  cases t <;> first | (exact absurd rfl h) | decide

/-- [std.iterator.tags]/1 synopsis: the five tags other than
`output_iterator_tag` form a chain under inheritance. -/
theorem chain_total (a b : IteratorTag) (ha : a ≠ output) (hb : b ≠ output) :
    a.derivedFrom b = true ∨ b.derivedFrom a = true := by
  cases a <;> cases b <;> first | (exact absurd rfl ha) | (exact absurd rfl hb) | decide

/-- [std.iterator.tags]/1 synopsis: a derived tag has exactly its direct base
and that base's bases as proper bases. -/
theorem derivedFrom_iff (d b : IteratorTag) :
    d.derivedFrom b = true ↔
      d = b ∨ ∃ m, d.directBase = some m ∧ m.derivedFrom b = true := by
  cases d <;> cases b <;> simp [directBase] <;> decide

#guard contiguous.derivedFrom input
#guard randomAccess.derivedFrom bidirectional
#guard !forward.derivedFrom bidirectional
#guard !input.derivedFrom output
#guard baseChain 5 contiguous = [contiguous, randomAccess, bidirectional, forward, input]

end IteratorTag

/-- [std.iterator.tags]/1: the class types that the tag names denote. The
identity of each class is fixed by the implementation's library; distinct
tags are distinct classes. -/
structure TagEntities where
  /-- The class denoted by each tag. -/
  entity : IteratorTag → EntityId
  /-- Distinct tags are distinct classes. -/
  injective : ∀ a b, entity a = entity b → a = b

/-- [std.iterator.tags]/1: the type of a tag class. -/
def TagEntities.type (E : TagEntities) (t : IteratorTag) : CppType :=
  .class_ (E.entity t)

/-- [iterator.traits] (owner), as used by [std.iterator.tags]/1–2: the member
types of a specialization `iterator_traits<I>`. `iteratorConcept` is the
optional member `iterator_concept`. -/
structure IteratorTraits where
  iteratorCategory : CppType
  differenceType : CppType
  valueType : CppType
  pointer : CppType
  reference : CppType
  iteratorConcept : Option CppType := none
  deriving Inhabited

/-- [std.iterator.tags]/1: "For every iterator of type `I`,
`iterator_traits<I>::iterator_category` shall be declared to be a category
tag that describes the iterator's behavior": `iterator_category` denotes the
tag class `t`. -/
def IteratorTraits.CategoryIs (E : TagEntities) (tr : IteratorTraits) (t : IteratorTag) : Prop :=
  tr.iteratorCategory = E.type t

/-- [std.iterator.tags]/1: the requirement that `iterator_category` is a
category tag. -/
def IteratorTraits.CategoryIsTag (E : TagEntities) (tr : IteratorTraits) : Prop :=
  ∃ t, tr.CategoryIs E t

/-- [std.iterator.tags]/1: the tag denoted by `iterator_category` is unique,
so "the most specific category" of an iterator type is well defined. -/
theorem IteratorTraits.CategoryIs.unique {E : TagEntities} {tr : IteratorTraits}
    {t u : IteratorTag} (ht : tr.CategoryIs E t) (hu : tr.CategoryIs E u) : t = u := by
  unfold CategoryIs at ht hu
  rw [ht] at hu
  simp only [TagEntities.type, CppType.class_.injEq] at hu
  exact E.injective _ _ hu

/-- [std.iterator.tags]/1: "`iterator_traits<I>::iterator_concept` may be used
to indicate conformance to the iterator concepts": the optional member
`iterator_concept` is present and denotes the tag class `t`. -/
def IteratorTraits.ConceptIs (E : TagEntities) (tr : IteratorTraits) (t : IteratorTag) : Prop :=
  tr.iteratorConcept = some (E.type t)

/-- [std.iterator.tags]/2 (example): the specialization
`iterator_traits<BinaryTreeIterator<T>>` of the example, for a value type `T`
and the implementation's `ptrdiff_t`. -/
def binaryTreeIteratorTraits (E : TagEntities) (ptrdiffT : CppType) (T : CppType) :
    IteratorTraits where
  iteratorCategory := E.type .bidirectional
  differenceType := ptrdiffT
  valueType := T
  pointer := .pointer (.unqual T)
  reference := .reference .lvalue (.unqual T)

/-- [std.iterator.tags]/2 (example): the example's specialization puts
`BinaryTreeIterator` into the bidirectional iterator category. -/
theorem binaryTreeIteratorTraits_category (E : TagEntities) (p T : CppType) :
    (binaryTreeIteratorTraits E p T).CategoryIs E .bidirectional := rfl

/-- [std.iterator.tags]/3 (example): compile-time algorithm selection by tag.
Given the tag parameter types of the candidate overloads (`evolve(...,
bidirectional_iterator_tag)`, `evolve(..., random_access_iterator_tag)`) and
the category of the argument, overload resolution selects the viable
candidate (the argument tag is the parameter tag or derived from it) whose
parameter is the most derived, i.e. the first viable one along the base
chain of the argument's tag. -/
def selectByTag (overloads : List IteratorTag) (category : IteratorTag) : Option IteratorTag :=
  (IteratorTag.baseChain 5 category).find? fun t => overloads.contains t

/-- [std.iterator.tags]/3: the selected overload is viable. -/
theorem selectByTag_viable {overloads : List IteratorTag} {c t : IteratorTag}
    (h : selectByTag overloads c = some t) :
    t ∈ overloads ∧ c.derivedFrom t = true := by
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  refine ⟨by simpa using h1, ?_⟩
  simpa [IteratorTag.derivedFrom] using h2

-- [std.iterator.tags]/3 (example): `evolve` for bidirectional and random access iterators.
#guard selectByTag [.bidirectional, .randomAccess] .bidirectional = some .bidirectional
#guard selectByTag [.bidirectional, .randomAccess] .randomAccess = some .randomAccess
#guard selectByTag [.bidirectional, .randomAccess] .contiguous = some .randomAccess
#guard selectByTag [.bidirectional, .randomAccess] .forward = none

/-! ## Abstract iterator model -/

/-- [iterator.concepts] (owner): the iterator concepts that this unit's
specifications branch on, ordered by subsumption:
`input_or_output_iterator`, `input_iterator`, `forward_iterator`,
`bidirectional_iterator`, `random_access_iterator`, `contiguous_iterator`. -/
inductive IterConcept where
  | inputOrOutput | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

/-- [iterator.concepts] (owner): position of a concept in the subsumption
chain. -/
def IterConcept.rank : IterConcept → Nat
  | inputOrOutput => 0 | input => 1 | forward => 2
  | bidirectional => 3 | randomAccess => 4 | contiguous => 5

/-- [iterator.concepts] (owner): a type whose strongest modeled concept is `c`
models `target`. -/
def IterConcept.models (c target : IterConcept) : Bool := target.rank ≤ c.rank

/-- The operations of an iterator type `I`, as the subclauses
[iterator.cpp17] and [iterator.concepts] (owners) provide them. A result of
`none` means the operation's behavior is undefined for that value (for
/-- [iterator.operations]/1: the requirement is decidable. -/
instance `++` on a past-the-end iterator). -/
structure IterOps (I : Type) where
  /-- The strongest *Cpp17* iterator requirements ([iterator.cpp17]) the type
  meets, as a category tag. -/
  cpp17 : IteratorTag
  /-- The strongest iterator concept ([iterator.concepts]) the type models. -/
  concept_ : IterConcept
  /-- `++i`. -/
  inc : I → Option I
  /-- `--i` (bidirectional iterators). -/
  dec : I → Option I
  /-- `i + n` / `i += n` (random access iterators). -/
  add : I → Int → Option I
  /-- `diff a b` is `a - b` (random access iterators). -/
  diff : I → I → Option Int

namespace IterOps
variable {I : Type}

/-- The type meets the *Cpp17BidirectionalIterator* requirements. -/
def isCpp17Bidirectional (M : IterOps I) : Bool := M.cpp17.derivedFrom .bidirectional
/-- The type meets the *Cpp17RandomAccessIterator* requirements. -/
def isCpp17RandomAccess (M : IterOps I) : Bool := M.cpp17.derivedFrom .randomAccess

/-- `i - n`, defined as `i + (-n)` ([random.access.iterators]). -/
def sub (M : IterOps I) (i : I) (n : Int) : Option I := M.add i (-n)

end IterOps

/-- Apply a stepping operation (`++` or `--`) `n` times; undefined as soon as
one step is. -/
def iterate {I : Type} (step : I → Option I) : Nat → I → Option I
  | 0, i => some i
  | n + 1, i => (step i).bind (iterate step n)

/-- `iterate` splits over addition. -/
theorem iterate_add {I : Type} (step : I → Option I) (m n : Nat) (i : I) :
    iterate step (m + n) i = (iterate step m i).bind (iterate step n) := by
  induction m generalizing i with
  | zero => simp [iterate]
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [iterate]
    cases step i with
    | none => rfl
    | some j => simpa using ih j

/-- `iterate` with the extra step taken last. -/
theorem iterate_succ' {I : Type} (step : I → Option I) (n : Nat) (i : I) :
    iterate step (n + 1) i = (iterate step n i).bind step := by
  rw [iterate_add]
  congr 1
  funext j
  simp [iterate]

/-- Semantic requirements relating the operations of an iterator type
([random.access.iterators], [iterator.concept.random.access],
[bidirectional.iterators] (owners)): `+` agrees with repeated `++`/`--`,
`--` undoes `++` and conversely, and `b - a` is the `n` with `a + n == b`. -/
structure IterOps.Lawful {I : Type} (M : IterOps I) : Prop where
  add_ofNat : ∀ (i : I) (n : Nat), M.add i (n : Int) = iterate M.inc n i
  add_neg : ∀ (i : I) (n : Nat), M.add i (-(n : Int)) = iterate M.dec n i
  dec_inc : ∀ i j, M.inc i = some j → M.dec j = some i
  inc_dec : ∀ i j, M.dec i = some j → M.inc j = some i
  diff_add : ∀ a b n, M.diff b a = some n → M.add a n = some b

/-- [bidirectional.iterators] (owner): stepping back `n` times undoes
stepping forward `n` times. -/
theorem IterOps.Lawful.iterate_dec_inc {I : Type} {M : IterOps I} (L : M.Lawful)
    (n : Nat) (i j : I) (h : iterate M.inc n i = some j) : iterate M.dec n j = some i := by
  induction n generalizing i j with
  | zero => simp [iterate] at h ⊢; exact h.symm
  | succ n ih =>
    simp only [iterate] at h
    cases hk : M.inc i with
    | none => simp [hk] at h
    | some k =>
      rw [hk] at h
      have := ih k j (by simpa using h)
      rw [iterate_succ', this]
      simpa using L.dec_inc i k hk

/-- [bidirectional.iterators] (owner): stepping forward `n` times undoes
stepping back `n` times. -/
theorem IterOps.Lawful.iterate_inc_dec {I : Type} {M : IterOps I} (L : M.Lawful)
    (n : Nat) (i j : I) (h : iterate M.dec n i = some j) : iterate M.inc n j = some i := by
  induction n generalizing i j with
  | zero => simp [iterate] at h ⊢; exact h.symm
  | succ n ih =>
    simp only [iterate] at h
    cases hk : M.dec i with
    | none => simp [hk] at h
    | some k =>
      rw [hk] at h
      have := ih k j (by simpa using h)
      rw [iterate_succ', this]
      simpa using L.inc_dec i k hk

/-! ## Searching for a position -/

/-- [iterator.requirements.general] (owner), used by [iterator.operations]/5
and [range.iter.op.distance]/2: starting at `i`, applying `step` exactly `n`
times reaches `j`, `j` satisfies `stop`, and no earlier position does.
"Increments `first` until `last` is reached" ends at this `j` after these `n`
increments. -/
def ReachesAt {I : Type} (step : I → Option I) (stop : I → Prop) (i : I) (n : Nat) (j : I) :
    Prop :=
  iterate step n i = some j ∧ stop j ∧
    ∀ m, m < n → ∀ k, iterate step m i = some k → ¬ stop k

/-- [iterator.operations]/5: the number of increments and the final position
of "increment until reached" are unique. -/
theorem ReachesAt.unique {I : Type} {step : I → Option I} {stop : I → Prop} {i : I}
    {n₁ n₂ : Nat} {j₁ j₂ : I} (h₁ : ReachesAt step stop i n₁ j₁)
    (h₂ : ReachesAt step stop i n₂ j₂) : n₁ = n₂ ∧ j₁ = j₂ := by
  have hn : n₁ = n₂ := by
    rcases Nat.lt_trichotomy n₁ n₂ with h | h | h
    · exact absurd h₁.2.1 (h₂.2.2 n₁ h j₁ h₁.1)
    · exact h
    · exact absurd h₂.2.1 (h₁.2.2 n₂ h j₂ h₂.1)
  subst hn
  exact ⟨rfl, Option.some.inj (h₁.1.symm.trans h₂.1)⟩

/-- Executable form of `ReachesAt`: step until `stop` holds, giving up after
`fuel` steps. Returns the number of steps and the position reached. `none`
is either undefined behavior of a step or exhausted fuel. -/
def firstHit {I : Type} (step : I → Option I) (stop : I → Bool) : Nat → I → Option (Nat × I)
  | 0, i => if stop i then some (0, i) else none
  | fuel + 1, i =>
    if stop i then some (0, i)
    else (step i).bind fun j => (firstHit step stop fuel j).map fun r => (r.1 + 1, r.2)

/-- `firstHit` is sound for `ReachesAt`. -/
theorem firstHit_sound {I : Type} (step : I → Option I) (stop : I → Bool) (fuel : Nat) (i : I)
    (n : Nat) (j : I) (h : firstHit step stop fuel i = some (n, j)) :
    ReachesAt step (fun k => stop k = true) i n j := by
  induction fuel generalizing i n j with
  | zero =>
    simp only [firstHit] at h
    split at h
    · rename_i hs
      cases h
      exact ⟨rfl, hs, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · cases h
  | succ fuel ih =>
    simp only [firstHit] at h
    split at h
    · rename_i hs
      cases h
      exact ⟨rfl, hs, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · rename_i hs
      cases hk : step i with
      | none => simp [hk] at h
      | some k =>
        simp only [hk, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨⟨n', j'⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨a, b, c⟩ := ih k n' j' hr
        refine ⟨by simp [iterate, hk, a], b, ?_⟩
        intro m hm q hq
        cases m with
        | zero => simp [iterate] at hq; subst hq; exact hs
        | succ m =>
          simp only [iterate, hk, Option.bind_some] at hq
          exact c m (Nat.lt_of_succ_lt_succ hm) q hq

/-- `firstHit` finds every `ReachesAt` witness within the fuel. -/
theorem firstHit_complete {I : Type} (step : I → Option I) (stop : I → Bool) (i : I)
    (n : Nat) (j : I) (h : ReachesAt step (fun k => stop k = true) i n j) (fuel : Nat)
    (hf : n ≤ fuel) : firstHit step stop fuel i = some (n, j) := by
  induction n generalizing i fuel with
  | zero =>
    obtain ⟨a, b, _⟩ := h
    simp only [iterate, Option.some.injEq] at a
    subst a
    cases fuel <;> simp [firstHit, b]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := h
    have hs : stop i = false := by
      have := c 0 (Nat.succ_pos n) i rfl
      simpa using this
    cases fuel with
    | zero => exact absurd hf (Nat.not_succ_le_zero n)
    | succ fuel =>
      simp only [iterate] at a
      cases hk : step i with
      | none => simp [hk] at a
      | some k =>
        rw [hk] at a
        have hr : ReachesAt step (fun k => stop k = true) k n j := by
          refine ⟨by simpa using a, b, ?_⟩
          intro m hm q hq
          exact c (m + 1) (Nat.succ_lt_succ hm) q (by simp [iterate, hk, hq])
        have := ih k hr fuel (Nat.le_of_succ_le_succ hf)
        simp [firstHit, hs, hk, this]

/-- Step while `cont` holds, but at most `limit` times. Returns the final
position and the number of steps taken. Used for "while `bool(i != bound)` is
`true`, increments `i` but at most `n` times" ([range.iter.op.advance]/6). -/
def stepWhile {I : Type} (step : I → Option I) (cont : I → Bool) : Nat → I → Option (I × Nat)
  | 0, i => some (i, 0)
  | limit + 1, i =>
    if cont i then
      (step i).bind fun j => (stepWhile step cont limit j).map fun r => (r.1, r.2 + 1)
    else some (i, 0)

/-- `stepWhile` takes at most `limit` steps, the result is the position after
that many steps, and it stopped either at the limit or because the condition
became false. -/
theorem stepWhile_spec {I : Type} (step : I → Option I) (cont : I → Bool) (limit : Nat) (i : I)
    (j : I) (c : Nat) (h : stepWhile step cont limit i = some (j, c)) :
    c ≤ limit ∧ iterate step c i = some j ∧ (c = limit ∨ cont j = false) := by
  induction limit generalizing i j c with
  | zero =>
    simp only [stepWhile, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, rfl, Or.inl rfl⟩
  | succ limit ih =>
    simp only [stepWhile] at h
    split at h
    · cases hk : step i with
      | none => simp [hk] at h
      | some k =>
        simp only [hk, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨⟨j', c'⟩, hr, heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨a, b, d⟩ := ih k j' c' hr
        refine ⟨Nat.succ_le_succ a, by simp [iterate, hk, b], ?_⟩
        rcases d with d | d
        · exact Or.inl (by rw [d])
        · exact Or.inr d
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.zero_le _, rfl, Or.inr (by simpa using hc)⟩

/-! ## A concrete iterator model: positions in a sequence -/

/-- A concrete model used for the unit's checks: iterators into a sequence of
`len` elements are the positions `0 … len` (`len` is past-the-end), with the
given Cpp17 category and concept. Stepping outside `[0, len]` is undefined. -/
def seqIter (len : Nat) (cat : IteratorTag := .randomAccess)
    (c : IterConcept := .randomAccess) : IterOps Nat where
  cpp17 := cat
  concept_ := c
  inc p := if p < len then some (p + 1) else none
  dec p := if 0 < p ∧ p ≤ len then some (p - 1) else none
  add p n :=
    if n = 0 then some p
    else if p ≤ len ∧ 0 ≤ (p : Int) + n ∧ (p : Int) + n ≤ len then some ((p : Int) + n).toNat else none
  diff a b := if a ≤ len ∧ b ≤ len then some ((a : Int) - b) else none

/-- In `seqIter`, `n` increments from `p` reach `p + n` when that is within
the sequence. -/
theorem seqIter_iterate_inc (len : Nat) (cat : IteratorTag) (c : IterConcept) (n p : Nat) :
    iterate (seqIter len cat c).inc n p =
      if n = 0 ∨ p + n ≤ len then some (p + n) else none := by
  induction n generalizing p with
  | zero => simp [iterate]
  | succ n ih =>
    have e : iterate (seqIter len cat c).inc (n + 1) p =
        ((seqIter len cat c).inc p).bind (iterate (seqIter len cat c).inc n) := rfl
    rw [e]
    by_cases h : p < len
    · have e2 : (seqIter len cat c).inc p = some (p + 1) := by simp [seqIter, h]
      rw [e2, Option.bind_some, ih]
      by_cases h3 : p + (n + 1) ≤ len
      · rw [if_pos (Or.inr (by omega)), if_pos (Or.inr h3)]
        congr 1; omega
      · by_cases hn : n = 0
        · omega
        · rw [if_neg (by omega), if_neg (by omega)]
    · have e2 : (seqIter len cat c).inc p = none := by simp [seqIter, h]
      rw [e2, if_neg (by omega)]; rfl

/-- In `seqIter`, `n` decrements from `p` reach `p - n` when `n ≤ p ≤ len`. -/
theorem seqIter_iterate_dec (len : Nat) (cat : IteratorTag) (c : IterConcept) (n p : Nat) :
    iterate (seqIter len cat c).dec n p =
      if n = 0 ∨ (n ≤ p ∧ p ≤ len) then some (p - n) else none := by
  induction n generalizing p with
  | zero => simp [iterate]
  | succ n ih =>
    have e : iterate (seqIter len cat c).dec (n + 1) p =
        ((seqIter len cat c).dec p).bind (iterate (seqIter len cat c).dec n) := rfl
    rw [e]
    by_cases h : 0 < p ∧ p ≤ len
    · have e2 : (seqIter len cat c).dec p = some (p - 1) := by simp [seqIter, h]
      rw [e2, Option.bind_some, ih]
      by_cases h3 : n + 1 ≤ p
      · rw [if_pos (Or.inr (by omega)), if_pos (Or.inr (by omega))]
        congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega)]
    · have e2 : (seqIter len cat c).dec p = none := by simp [seqIter, h]
      rw [e2, if_neg (by omega)]; rfl

/-- The sequence-position model satisfies the semantic requirements
`IterOps.Lawful`. -/
theorem seqIter_lawful (len : Nat) (cat : IteratorTag) (c : IterConcept) :
    (seqIter len cat c).Lawful where
  add_ofNat i n := by
    rw [seqIter_iterate_inc]
    by_cases hn : n = 0
    · subst hn; simp [seqIter]
    · have e : (seqIter len cat c).add i (n : Int) =
          if i ≤ len ∧ 0 ≤ (i : Int) + n ∧ (i : Int) + n ≤ len then some ((i : Int) + n).toNat
          else none := by
        simp [seqIter]; omega
      rw [e]
      by_cases h : i + n ≤ len
      · rw [if_pos (by omega), if_pos (Or.inr h)]; congr 1
      · rw [if_neg (by omega), if_neg (by omega)]
  add_neg i n := by
    rw [seqIter_iterate_dec]
    by_cases hn : n = 0
    · subst hn; simp [seqIter]
    · have e : (seqIter len cat c).add i (-(n : Int)) =
          if i ≤ len ∧ 0 ≤ (i : Int) + -(n : Int) ∧ (i : Int) + -(n : Int) ≤ len
          then some ((i : Int) + -(n : Int)).toNat else none := by
        simp [seqIter]; omega
      rw [e]
      by_cases h : n ≤ i ∧ i ≤ len
      · rw [if_pos (by omega), if_pos (Or.inr h)]; congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega)]
  dec_inc i j h := by
    simp only [seqIter] at h ⊢
    split at h
    · cases h; simp; omega
    · cases h
  inc_dec i j h := by
    simp only [seqIter] at h ⊢
    split at h
    · cases h
      rename_i hh
      have : i - 1 < len := by omega
      simp [this]; omega
    · cases h
  diff_add a b n h := by
    simp only [seqIter] at h ⊢
    split at h
    · cases h
      rename_i hh
      by_cases h0 : (b : Int) - a = 0
      · rw [if_pos h0]; congr 1; omega
      · rw [if_neg h0, if_pos (by omega)]
        congr 1; omega
    · cases h

/-! ## [iterator.operations] -/

namespace Std
variable {I : Type}

/-- [iterator.operations]/2: *Preconditions* of `std::advance(i, n)`: "`n` is
negative only for bidirectional iterators". -/
def advancePre (M : IterOps I) (n : Int) : Prop :=
  n < 0 → M.isCpp17Bidirectional = true

/-- [iterator.operations]/1: the requirement is decidable. -/
instance (M : IterOps I) (n : Int) : Decidable (advancePre M n) := by
  unfold advancePre; infer_instance

/-- [iterator.operations]/1, /3: `std::advance(i, n)`: "Increments `i` by `n`
if `n` is non-negative, and decrements `i` by `-n` otherwise", using `+`
for random access iterators and repeated `++`/`--` otherwise. The result
is the new value of `i`; `none` is undefined behavior (violated
precondition of /2, or of a step). -/
def advance (M : IterOps I) (i : I) (n : Int) : Option I :=
  if ¬ advancePre M n then none
  else if M.isCpp17RandomAccess then M.add i n
  else if 0 ≤ n then iterate M.inc n.toNat i
  else iterate M.dec (-n).toNat i

/-- [iterator.operations]/1: the number of iterator operations `advance`
uses: one `+`/`-` for random access iterators ("constant time"), `|n|`
applications of `++`/`--` otherwise ("linear time"). -/
def advanceCost (M : IterOps I) (n : Int) : Nat :=
  if M.isCpp17RandomAccess then 1 else n.natAbs

/-- [iterator.operations]/1: `advance` is constant time for random access
iterators. -/
theorem advanceCost_randomAccess (M : IterOps I) (h : M.isCpp17RandomAccess = true) (n : Int) :
    advanceCost M n = 1 := by simp [advanceCost, h]

/-- [iterator.operations]/2: violating the precondition of `advance` is
undefined behavior. -/
theorem advance_pre_violated (M : IterOps I) (i : I) (n : Int) (h : ¬ advancePre M n) :
    behaviorOf (advance M i n) = .undefined := by
  simp [advance, h, behaviorOf]

/-- [iterator.operations]/1, /3: for an iterator type whose operations
satisfy the semantic requirements, the random-access path of `advance`
computes the same result as the linear one: `n` increments if `n` is
non-negative, `-n` decrements otherwise. -/
theorem advance_eq_steps (M : IterOps I) (L : M.Lawful) (i : I) (n : Int)
    (hpre : advancePre M n) :
    advance M i n = if 0 ≤ n then iterate M.inc n.toNat i else iterate M.dec (-n).toNat i := by
  unfold advance
  rw [if_neg (by simpa using hpre)]
  by_cases hra : M.isCpp17RandomAccess = true
  · rw [if_pos hra]
    by_cases hn : 0 ≤ n
    · rw [if_pos hn]
      have := L.add_ofNat i n.toNat
      rwa [Int.toNat_of_nonneg hn] at this
    · rw [if_neg hn]
      have := L.add_neg i (-n).toNat
      rwa [Int.toNat_of_nonneg (by omega), Int.neg_neg] at this
  · rw [if_neg hra]

/-- [iterator.operations]/3: advancing by zero leaves a (lawful) iterator
unchanged. -/
theorem advance_zero (M : IterOps I) (L : M.Lawful) (i : I) : advance M i 0 = some i := by
  rw [advance_eq_steps M L i 0 (by intro h; omega)]
  rfl

/-- [iterator.requirements.general] (owner), used by [iterator.operations]/4:
`b` is *reachable* from `a`: finitely many applications of `++a` make
`a == b`. -/
def Reachable (M : IterOps I) (a b : I) : Prop := ∃ n, iterate M.inc n a = some b

/-- [iterator.operations]/4: *Preconditions* of `std::distance(first, last)`:
"`last` is reachable from `first`, or `InputIterator` meets the
*Cpp17RandomAccessIterator* requirements and `first` is reachable from
`last`". -/
def distancePre (M : IterOps I) (first last : I) : Prop :=
  Reachable M first last ∨ (M.isCpp17RandomAccess = true ∧ Reachable M last first)

/-- [iterator.operations]/5: the value `d` returned by
`std::distance(first, last)`: `last - first` if the type meets the
*Cpp17RandomAccessIterator* requirements; "otherwise, increments `first`
until `last` is reached and returns the number of increments". -/
def DistanceSpec (M : IterOps I) (first last : I) (d : Int) : Prop :=
  if M.isCpp17RandomAccess then M.diff last first = some d
  else ∃ (n : Nat) (j : I), ReachesAt M.inc (· = last) first n j ∧ d = n

/-- [iterator.operations]/5: the result of `distance` is unique. -/
theorem DistanceSpec.unique {M : IterOps I} {first last : I} {d₁ d₂ : Int}
    (h₁ : DistanceSpec M first last d₁) (h₂ : DistanceSpec M first last d₂) : d₁ = d₂ := by
  unfold DistanceSpec at h₁ h₂
  by_cases hra : M.isCpp17RandomAccess = true
  · rw [if_pos hra] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)
  · rw [if_neg hra] at h₁ h₂
    obtain ⟨n₁, j₁, r₁, rfl⟩ := h₁
    obtain ⟨n₂, j₂, r₂, rfl⟩ := h₂
    rw [(r₁.unique r₂).1]

/-- [iterator.operations]/5: for an iterator that is not random access,
`distance` is non-negative. -/
theorem DistanceSpec.nonneg {M : IterOps I} {first last : I} {d : Int}
    (hra : M.isCpp17RandomAccess = false) (h : DistanceSpec M first last d) : 0 ≤ d := by
  unfold DistanceSpec at h
  rw [if_neg (by simp [hra])] at h
  obtain ⟨n, _, _, rfl⟩ := h
  exact Int.natCast_nonneg n

/-- [iterator.operations]/4–5: executable `std::distance`. The increment loop
is bounded by `fuel`; `none` is undefined behavior or exhausted fuel. -/
def distance [DecidableEq I] (M : IterOps I) (fuel : Nat) (first last : I) : Option Int :=
  if M.isCpp17RandomAccess then M.diff last first
  else (firstHit M.inc (fun k => decide (k = last)) fuel first).map fun r => (r.1 : Int)

/-- [iterator.operations]/5: the executable `distance` satisfies
`DistanceSpec`. -/
theorem distance_sound [DecidableEq I] (M : IterOps I) (fuel : Nat) (first last : I) (d : Int)
    (h : distance M fuel first last = some d) : DistanceSpec M first last d := by
  unfold distance at h
  unfold DistanceSpec
  split
  · rename_i hra; rwa [if_pos hra] at h
  · rename_i hra
    rw [if_neg hra] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨n, j⟩, hr, rfl⟩ := h
    have := firstHit_sound _ _ _ _ _ _ hr
    exact ⟨n, j, by simpa [ReachesAt] using this, rfl⟩

/-- [iterator.operations]/4–5: when the precondition holds through
reachability of `last` from `first`, an iterator that is not random access
has a distance, and enough fuel computes it. -/
theorem distance_complete [DecidableEq I] (M : IterOps I) (first last : I)
    (hra : M.isCpp17RandomAccess = false) (h : Reachable M first last) :
    ∃ d fuel, distance M fuel first last = some d := by
  obtain ⟨n, hn⟩ := h
  -- take the least number of increments that reaches `last`
  have key : ∀ n, iterate M.inc n first = some last →
      ∃ m j, ReachesAt M.inc (fun k => decide (k = last) = true) first m j := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases hex : ∃ m, m < n ∧ iterate M.inc m first = some last
      · obtain ⟨m, hm, hm'⟩ := hex
        exact ih m hm hm'
      · refine ⟨n, last, hn, by simp, ?_⟩
        intro m hm k hk hstop
        simp only [decide_eq_true_eq] at hstop
        subst hstop
        exact hex ⟨m, hm, hk⟩
  obtain ⟨m, j, hr⟩ := key n hn
  refine ⟨(m : Int), m, ?_⟩
  unfold distance
  rw [if_neg (by simp [hra]), firstHit_complete _ _ _ _ _ hr m (Nat.le_refl m)]
  rfl

/-- [iterator.operations]/6: `std::next(x, n = 1)`: "Equivalent to:
`advance(x, n); return x;`". -/
def next (M : IterOps I) (x : I) (n : Int := 1) : Option I := advance M x n

/-- [iterator.operations]/7: `std::prev(x, n = 1)`: "Equivalent to:
`advance(x, -n); return x;`". -/
def prev (M : IterOps I) (x : I) (n : Int := 1) : Option I := advance M x (-n)

/-- [iterator.operations]/6–7: `prev(x, n)` is `next(x, -n)`. -/
theorem prev_eq_next_neg (M : IterOps I) (x : I) (n : Int) : prev M x n = next M x (-n) := rfl

/-- [iterator.operations]/6–7: for a lawful bidirectional iterator,
`prev(next(x, n), n)` is `x` whenever `next(x, n)` is defined. -/
theorem prev_next (M : IterOps I) (L : M.Lawful) (hb : M.isCpp17Bidirectional = true)
    (x y : I) (n : Int) (h : next M x n = some y) : prev M y n = some x := by
  unfold next at h
  unfold prev
  rw [advance_eq_steps M L _ _ (fun _ => hb)] at h
  rw [advance_eq_steps M L _ _ (fun _ => hb)]
  by_cases hn : 0 ≤ n
  · rw [if_pos hn] at h
    by_cases h0 : n = 0
    · subst h0; simpa [iterate] using h.symm
    · rw [if_neg (by omega), Int.neg_neg]
      exact L.iterate_dec_inc _ _ _ h
  · rw [if_neg hn] at h
    rw [if_pos (by omega)]
    exact L.iterate_inc_dec _ _ _ h

-- Checks in the sequence-position model (a sequence of 5 elements).
#guard advance (seqIter 5 .forward .forward) 1 3 = some 4
#guard advance (seqIter 5 .forward .forward) 4 (-1) = none          -- precondition /2
#guard advance (seqIter 5 .bidirectional .bidirectional) 4 (-3) = some 1
#guard advance (seqIter 5) 4 (-3) = some 1
#guard advance (seqIter 5) 4 2 = none                               -- past the end
#guard advanceCost (seqIter 5 .forward .forward) 3 = 3
#guard advanceCost (seqIter 5) 3 = 1
#guard distance (seqIter 5 .input .input) 10 1 4 = some 3
#guard distance (seqIter 5) 0 4 1 = some (-3)                       -- random access: `last - first`
#guard distance (seqIter 5 .input .input) 10 4 1 = none             -- `last` not reachable
#guard next (seqIter 5 .forward .forward) 2 = some 3
#guard prev (seqIter 5 .bidirectional .bidirectional) 2 = some 1
#guard prev (seqIter 5 .bidirectional .bidirectional) 5 2 = some 3

end Std

end CppStd.Iterators.Part03

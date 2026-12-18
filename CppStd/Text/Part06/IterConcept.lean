import CppStd.Text.Part06.Results

/-!
# [re.alg.match]/1, [re.alg.search]/1: the `BidirectionalIterator` concept requirement

The iterator forms of `regex_match` and `regex_search` take a
`BidirectionalIterator` template argument and *expect* that it models
`libconcept{bidirectional_iterator}` ([iterator.concept.bidir]). This file
models that concept (owned by [iterator.concepts], outside this unit) as a
local structure of operations plus a proposition of semantic requirements, and
bridges it to the list-based model of `Results.lean`: the character sequence
`[first, last)` of any iterator modeling the concept is the list read by
repeated `++`, and for the position iterators into a list that list is the
list itself, so the iterator forms of the algorithms are exactly the list
forms.
-/

namespace CppStd.Text.Part06

/-! ## Decidable equality on outcomes (used by the checks of this unit) -/

/-- `Outcome` values are decidablely equal: equality of the values or of the
errors. -/
def Outcome.decEq {ε α : Type} [DecidableEq ε] [DecidableEq α] : (a b : Except ε α) → Decidable (a = b)
  | .ok a, .ok b => if h : a = b then isTrue (congrArg Except.ok h)
    else isFalse (fun he => h (Except.ok.inj he))
  | .error e, .error e' => if h : e = e' then isTrue (congrArg Except.error h)
    else isFalse (fun he => h (Except.error.inj he))
  | .ok _, .error _ => isFalse (fun he => nomatch he)
  | .error _, .ok _ => isFalse (fun he => nomatch he)

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := Outcome.decEq

/-! ## The `bidirectional_iterator` concept -/

/-- Iterator category tags ([iterator.tags], [iterator.concepts.general]). -/
inductive IteratorTag where
  /-- `input_iterator_tag`. -/
  | input
  /-- `output_iterator_tag`. -/
  | output
  /-- `forward_iterator_tag`. -/
  | forward
  /-- `bidirectional_iterator_tag`. -/
  | bidirectional
  /-- `random_access_iterator_tag`. -/
  | randomAccess
  /-- `contiguous_iterator_tag`. -/
  | contiguous
  deriving Repr, DecidableEq, Inhabited

/-- `derived_from<ITER_CONCEPT(I), T>` for the tag hierarchy: `forward` derives
from `input`, `bidirectional` from `forward`, `random_access` from
`bidirectional`, `contiguous` from `random_access`; `output` stands alone. -/
def IteratorTag.derivesFrom : IteratorTag → IteratorTag → Bool
  | .input, .input => true
  | .output, .output => true
  | .forward, .input | .forward, .forward => true
  | .bidirectional, .input | .bidirectional, .forward | .bidirectional, .bidirectional => true
  | .randomAccess, .input | .randomAccess, .forward | .randomAccess, .bidirectional |
    .randomAccess, .randomAccess => true
  | .contiguous, .input | .contiguous, .forward | .contiguous, .bidirectional |
    .contiguous, .randomAccess | .contiguous, .contiguous => true
  | _, _ => false

theorem IteratorTag.derivesFrom_refl (t : IteratorTag) : t.derivesFrom t = true := by
  cases t <;> rfl

theorem IteratorTag.derivesFrom_trans {a b c : IteratorTag} (hab : a.derivesFrom b = true)
    (hbc : b.derivesFrom c = true) : a.derivesFrom c = true := by
  cases a <;> cases b <;> cases c <;> simp [derivesFrom] at hab hbc ⊢

/-- The syntactic requirements of `libconcept{bidirectional_iterator}` ([iterator.concept.bidir]/1 together with the
expressions of [iterator.concept.forward]/1 and [iterator.concept.iterator]/1
that it builds on): the expressions `*i`, `++i`, `--i`, `i == j` on a type `I`
whose `iterator_traits<I>::value_type` is `charT` (the `charT` of the
`basic_regex<charT, traits>` argument), and the `iterator_category`. -/
structure IterOps (charT : Type) (I : Type) where
  /-- `*i`: the character designated by a dereferenceable iterator. -/
  deref : I → charT
  /-- `++i`. -/
  inc : I → I
  /-- `--i`. -/
  dec : I → I
  /-- `i == j`. -/
  eq : I → I → Bool
  /-- `ITER_CONCEPT(I)`: the `iterator_category`. -/
  category : IteratorTag
  /-- `derived_from<ITER_CONCEPT(I), bidirectional_iterator_tag>`. -/
  categoryDerives : category.derivesFrom .bidirectional = true

/-- [iterator.concept.bidir]/2: `r` is *decrementable* iff there is some `q`
with `++q == r` (with `q` dereferenceable, so that `++q` is well-defined). -/
def IteratorDecrementable {charT I : Type} (ops : IterOps charT I) (Deref : I → Prop) (r : I) : Prop :=
  ∃ q, Deref q ∧ ops.inc q = r

/-- The semantic requirements ([iterator.concept.bidir]/2–3, with the
multi-pass guarantee of [iterator.concept.forward]/4): `I` with the operations
`ops` and the set `Deref` of dereferenceable iterators *models*
`bidirectional_iterator`. -/
structure ModelsBidirectionalIterator {charT I : Type} (ops : IterOps charT I) (Deref : I → Prop) : Prop where
  /-- [iterator.concept.bidir]/2: decrementable iterators are in the domain of
  `--`, which yields a dereferenceable iterator. -/
  dec_deref : ∀ r, IteratorDecrementable ops Deref r → Deref (ops.dec r)
  /-- [iterator.concept.bidir]/3: if `a` is decrementable then `++(--a) == a`. -/
  inc_dec : ∀ a, IteratorDecrementable ops Deref a → ops.inc (ops.dec a) = a
  /-- [iterator.concept.bidir]/3: if `a` is incrementable (dereferenceable)
  then `--(++a) == a`. -/
  dec_inc : ∀ a, Deref a → ops.dec (ops.inc a) = a
  /-- [iterator.concept.forward]/4 with [concept.equalitycomparable]: `==`
  denotes equality of iterator values. -/
  eq_iff : ∀ a b, ops.eq a b = true ↔ a = b

section
variable {charT I : Type} {ops : IterOps charT I} {Deref : I → Prop} (h : ModelsBidirectionalIterator ops Deref)

/-- The multi-pass guarantee of [iterator.concept.forward]/4: `a == b` implies
`++a == ++b`. -/
theorem ModelsBidirectionalIterator.multipass (h : ModelsBidirectionalIterator ops Deref) (a b : I)
    (heq : ops.eq a b = true) : ops.eq (ops.inc a) (ops.inc b) = true := by
  rw [h.eq_iff] at heq ⊢
  exact congrArg ops.inc heq

/-- Every increment of a dereferenceable iterator is decrementable
([iterator.concept.bidir]/2), so `--` is in its domain. -/
theorem ModelsBidirectionalIterator.inc_decrementable (_h : ModelsBidirectionalIterator ops Deref) (a : I)
    (hd : Deref a) : IteratorDecrementable ops Deref (ops.inc a) :=
  ⟨a, hd, rfl⟩

/-- The predecessor of `++a` for dereferenceable `a` is dereferenceable. -/
theorem ModelsBidirectionalIterator.dec_inc_deref (h : ModelsBidirectionalIterator ops Deref) (a : I)
    (hd : Deref a) : Deref (ops.dec (ops.inc a)) :=
  h.dec_deref _ (h.inc_decrementable a hd)

/-- `--(++a) == a` and `++(--(++a)) == ++a`: moving forward then backward is
the identity, so iteration over `[first, last)` can be resumed. -/
theorem ModelsBidirectionalIterator.dec_inc_inc (h : ModelsBidirectionalIterator ops Deref) (a : I)
    (hd : Deref a) : ops.inc (ops.dec (ops.inc a)) = ops.inc a := by
  rw [h.dec_inc a hd]

end

/-- [re.alg.match]/1, [re.alg.search]/1 ("Expects: `BidirectionalIterator`
models `bidirectional_iterator`") as a requirement on the template argument:
the call is ill-formed unless the operations satisfy the semantic requirements. -/
def bidirectionalIteratorRequirement {charT I : Type} (ops : IterOps charT I) (Deref : I → Prop) :
    CppStd.Requirement :=
  ⟨ModelsBidirectionalIterator ops Deref, CppStd.Conformance.illFormed⟩

theorem bidirectionalIteratorRequirement_holds {charT I : Type} (ops : IterOps charT I) (Deref : I → Prop) :
    (bidirectionalIteratorRequirement ops Deref).holds ↔ ModelsBidirectionalIterator ops Deref := Iff.rfl

/-! ## Position iterators into a list model the concept -/

/-- `BidirectionalIterator` for the list model of `Results.lean`: positions
into a list `s`; `*i` is `s[i]`, `++` is `succ`, `--` is `pred`. -/
def positionOps [Inhabited charT] (s : List charT) : IterOps charT Nat where
  deref i := s[i]!
  inc i := i + 1
  dec i := i - 1
  eq a b := a == b
  category := .bidirectional
  categoryDerives := IteratorTag.derivesFrom_refl _

/-- The positions `[0, s.length)` of a list are exactly the dereferenceable
position iterators. -/
def positionDeref (s : List charT) (i : Nat) : Prop := i < s.length

/-- The position iterators into a list model `bidirectional_iterator`: `--(++i)`
is `i`, and the decrementable positions are those of `[1, s.length]`. -/
theorem positionOps_models [Inhabited charT] (s : List charT) :
    ModelsBidirectionalIterator (positionOps s) (positionDeref s) where
  dec_deref := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := hr
    show q + 1 - 1 < s.length
    simp only [positionDeref] at hq
    omega
  inc_dec := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := ha
    show (q + 1 - 1) + 1 = q + 1
    omega
  dec_inc := by
    intro a ha
    show (a + 1) - 1 = a
    omega
  eq_iff := by
    intro a b
    simp only [positionOps, beq_iff_eq]

instance (s : List charT) : DecidablePred (positionDeref s) := fun i => Nat.decLt i s.length

/-! ## The character sequence `[first, last)` of an iterator range -/

/-- The sequence designated by `[first, last)` for iterators with operations
`ops`: up to `fuel` steps of `++`, reading `*i` until `i == last`. -/
def toSeqF {charT I : Type} (ops : IterOps charT I) : I → Nat → I → List charT
  | _, 0, _ => []
  | first, fuel + 1, last =>
    if ops.eq first last then [] else ops.deref first :: toSeqF ops (ops.inc first) fuel last

/-- Walking one step: while `first ≠ last`, `*first` is the head of the
sequence and the rest is the sequence of `[++first, last)`. -/
theorem toSeqF_step {charT I : Type} (ops : IterOps charT I) {first last : I} (h : ¬ ops.eq first last = true)
    (fuel : Nat) :
    toSeqF ops first (fuel + 1) last = ops.deref first :: toSeqF ops (ops.inc first) fuel last := by
  simp only [toSeqF, ite_eq_right h]

/-- At the end of the range the sequence is empty. -/
theorem toSeqF_at_end {charT I : Type} (ops : IterOps charT I) {first last : I} (h : ops.eq first last = true)
    (fuel : Nat) : toSeqF ops first (fuel + 1) last = [] := by
  simp only [toSeqF, ite_eq_left h]

/-- For position iterators into `s`, `[i, j)` with `i ≤ j ≤ s.length)`
designates the slice `s[i..j)`, provided the fuel reaches `j`. -/
theorem toSeqF_position [Inhabited charT] (s : List charT) : ∀ (i j fuel : Nat), i ≤ j → j ≤ s.length → j + 1 - i ≤ fuel →
    toSeqF (positionOps s) i fuel j = (s.drop i).take (j - i) := by
  intro i j fuel hij hjle hfuel
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    by_cases heq : (positionOps s).eq i j = true
    · rw [toSeqF_at_end _ heq]
      simp only [positionOps, beq_iff_eq] at heq
      have hi : i = j := by simpa only [positionOps, beq_iff_eq] using heq
      subst hi
      simp
    · have hlt : i < j := by
        simp only [positionOps, beq_iff_eq] at heq
        omega
      rw [toSeqF_step (positionOps s) (fun h => heq h) fuel]
      have hi1 : j - i = (j - (i + 1)) + 1 := by omega
      rw [hi1, List.drop_eq_getElem_cons (Nat.lt_of_lt_of_le hlt hjle), List.take_succ_cons]
      rw [show (positionOps s).inc i = i + 1 from rfl, ih (i + 1) (by omega) (by omega),
        show (positionOps s).deref i = s[i]! from rfl, getElem!_pos s i (by omega)]

/-- `[0, s.length)` of the position iterators into `s` designates `s` itself. -/
theorem toSeqF_position_whole [Inhabited charT] (s : List charT) :
    toSeqF (positionOps s) 0 (s.length + 1) s.length = s := by
  have h := toSeqF_position s 0 s.length (s.length + 1) (Nat.zero_le _) (Nat.le_refl _) (by omega)
  simpa using h

/-- The sequence designated by `[first, last)` with enough fuel: the list
read by repeated `++` until `first == last`. For the position iterators into
`s`, `[0, s.length)` designates `s` itself, which links the iterator forms of
the algorithms to the list forms of `Results.lean`. -/
def toSeq {charT I : Type} (ops : IterOps charT I) (first last : I) (fuel : Nat) : List charT :=
  toSeqF ops first fuel last

theorem toSeq_position [Inhabited charT] (s : List charT) : toSeq (positionOps s) 0 s.length (s.length + 1) = s :=
  toSeqF_position_whole s

/-- A sub-range `[i, j)` of the position iterators into `s` designates the
slice `s[i..j)`. -/
theorem toSeq_position_slice [Inhabited charT] (s : List charT) (i j : Nat) (hi : i ≤ j) (hj : j ≤ s.length) :
    toSeq (positionOps s) i j (j + 1 - i) = (s.drop i).take (j - i) :=
  toSeqF_position s i j _ hi hj (by omega)

/-- Moving backward with `--` ([iterator.concept.bidir]/2–3): if `first` is
dereferenceable and not at `last`, the sequence of `[--(++first), last)` is
that of `[first, last)`; so a range can be re-read from the predecessor. -/
theorem toSeqF_dec_inc {charT I : Type} (ops : IterOps charT I) {Deref : I → Prop}
    (h : ModelsBidirectionalIterator ops Deref) {first last : I} (hd : Deref first)
    (hne : ¬ ops.eq first last = true) (fuel : Nat) :
    toSeqF ops (ops.dec (ops.inc first)) (fuel + 1) last =
      ops.deref first :: toSeqF ops (ops.inc first) fuel last := by
  rw [h.dec_inc first hd]
  exact toSeqF_step ops hne fuel

/-! ## The iterator forms of the algorithms -/

/-- The template arguments of the iterator forms of `regex_match` and
`regex_search` ([re.alg.match]/1, [re.alg.search]/1): `BidirectionalIterator`
(with the operations the concept requires), `Allocator` (the allocator of
`match_results`, which does not affect the matching), `charT`, `traits`
(the `basic_regex<charT, traits>` object, whose finite state machine is the
`Matcher` oracle). -/
structure AlgParams (charT : Type) where
  /-- `BidirectionalIterator`. -/
  Iter : Type
  /-- The iterator expressions and `iterator_category` of `BidirectionalIterator`. -/
  ops : IterOps charT Iter
  /-- The regular expression object `e` and its finite state machine. -/
  M : Matcher charT

/-- [re.alg.match]/1–3 for a `BidirectionalIterator` range `[first, last)`:
the abstract state of `m` after `regex_match(first, last, m, e, flags)`, which
is the list model applied to the character sequence `[first, last)`. -/
def regexMatchIter {charT : Type} (P : AlgParams charT) (e : P.M.Regex) (flags : MatchFlagType)
    (first last : P.Iter) (fuel : Nat) : Outcome (Option MatchResults) :=
  P.M.regexMatch e flags (toSeq P.ops first last fuel)

/-- [re.alg.search]/1–3 for a `BidirectionalIterator` range `[first, last)`:
the abstract state of `m` after `regex_search(first, last, m, e, flags)`. -/
def regexSearchIter {charT : Type} (P : AlgParams charT) (e : P.M.Regex) (flags : MatchFlagType)
    (first last : P.Iter) (fuel : Nat) : Outcome (Option MatchResults) :=
  P.M.regexSearch e flags (toSeq P.ops first last fuel) 0

/-- The position iterators into `s` with a matcher `M` form valid template
arguments. -/
abbrev positionParams [Inhabited charT] (M : Matcher charT) (s : List charT) : AlgParams charT :=
  { Iter := Nat, ops := positionOps s, M := M }

/-- For position iterators, the iterator form of `regex_match` over
`[0, s.length)` is the list form over `s`. -/
theorem regexMatchIter_position [Inhabited charT] (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    regexMatchIter (positionParams M s) e flags 0 s.length (s.length + 1) = M.regexMatch e flags s := by
  rw [regexMatchIter, toSeq_position]

/-- For position iterators, the iterator form of `regex_search` over
`[0, s.length)` is the list form over `s`. -/
theorem regexSearchIter_position [Inhabited charT] (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    regexSearchIter (positionParams M s) e flags 0 s.length (s.length + 1) = M.regexSearch e flags s 0 := by
  rw [regexSearchIter, toSeq_position]

end CppStd.Text.Part06

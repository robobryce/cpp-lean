import CppStd.Core

/-!
# [func.search] Searchers

Model. A range `[first, last)` is a `List`; an iterator into it is an offset
`0 ≤ i ≤ length` (`first` is `0`, `last` is `length`). A searcher stores the
pattern range `[pat_first_, pat_last_)` as a list and its function call
operator maps the range to be searched to a pair of offsets.
-/

namespace CppStd.Utilities.Part08

/-! ## [func.search.general] -/

/-- [func.search.general]/2: the named requirement sets that the subclause
imposes (owned by [utility.arg.requirements], [algorithms.general],
[iterator.cpp17], Table [tab:cpp17.hash]). -/
inductive NamedRequirement where
  | defaultConstructible | copyConstructible | copyAssignable | swappable
  | forwardIterator | randomAccessIterator | binaryPredicate | hash
  deriving Repr, DecidableEq

/-- [func.search.general]/2: the template parameter names that carry
requirements in [func.search]. -/
inductive TemplateParamName where
  | ForwardIterator | ForwardIterator1 | ForwardIterator2
  | RandomAccessIterator | RandomAccessIterator1 | RandomAccessIterator2
  | BinaryPredicate | Hash
  deriving Repr, DecidableEq

/-- [func.search.general]/2: the requirement each template parameter name
shall meet: the iterator and predicate names "the same requirements and
semantics as specified in [algorithms.general]", `Hash` the *Cpp17Hash*
requirements. -/
def TemplateParamName.requirement : TemplateParamName → NamedRequirement
  | .ForwardIterator | .ForwardIterator1 | .ForwardIterator2 => .forwardIterator
  | .RandomAccessIterator | .RandomAccessIterator1 | .RandomAccessIterator2 =>
    .randomAccessIterator
  | .BinaryPredicate => .binaryPredicate
  | .Hash => .hash

/-- [func.search.general]/2: every specialization of a class template of
[func.search] shall meet *Cpp17CopyConstructible* and *Cpp17CopyAssignable*. -/
def searcherSpecializationRequirements : List NamedRequirement :=
  [.copyConstructible, .copyAssignable]

/-- [func.search.general]/1, /3: the searcher class templates of the
subclause. -/
inductive SearcherKind where
  | default_ | boyerMoore | boyerMooreHorspool
  deriving Repr, DecidableEq

/-- [func.search.default], [func.search.bm], [func.search.bmh] synopses: the
template parameters of each searcher class template (the call operator's
`ForwardIterator2`/`RandomAccessIterator2` included). -/
def SearcherKind.templateParams : SearcherKind → List TemplateParamName
  | .default_ => [.ForwardIterator1, .BinaryPredicate, .ForwardIterator2]
  | .boyerMoore | .boyerMooreHorspool =>
    [.RandomAccessIterator1, .Hash, .BinaryPredicate, .RandomAccessIterator2]

/-- Synopses of [func.search.default] / [func.search.bm]: only
`default_searcher`'s members are `constexpr`. -/
def SearcherKind.isConstexpr : SearcherKind → Bool
  | .default_ => true
  | _ => false

/-! ## Matching -/

variable {α β : Type}

/-- [func.search.bm]/7: "for every non-negative integer `n` less than
`pat_last_ - pat_first_`: `pred(*(i + n), *(pat_first_ + n)) != false`", for
`i` the start of `s`; false when fewer than `pat.length` elements remain. -/
def prefixMatch (pred : β → α → Bool) : List α → List β → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, x :: xs => pred x p && prefixMatch pred ps xs

/-- [func.search.bm]/7: characterization of `prefixMatch` by indices. -/
theorem prefixMatch_iff (pred : β → α → Bool) (pat : List α) (s : List β) :
    prefixMatch pred pat s = true ↔
      pat.length ≤ s.length ∧
        ∀ (n : Nat) a b, s[n]? = some a → pat[n]? = some b → pred a b = true := by
  induction pat generalizing s with
  | nil => simp [prefixMatch]
  | cons p ps ih =>
    cases s with
    | nil => simp [prefixMatch]
    | cons x xs =>
      simp only [prefixMatch, Bool.and_eq_true, ih, List.length_cons]
      constructor
      · rintro ⟨h0, hl, h⟩
        refine ⟨by omega, ?_⟩
        intro n a b ha hb
        cases n with
        | zero => simp at ha hb; subst ha; subst hb; exact h0
        | succ n => simp at ha hb; exact h n a b ha hb
      · rintro ⟨hl, h⟩
        refine ⟨h 0 x p (by simp) (by simp), by omega, ?_⟩
        intro n a b ha hb
        exact h (n + 1) a b (by simpa using ha) (by simpa using hb)

/-- [func.search.bm]/7: the pattern occurs at offset `i` of `s`: `i` is in
`[first, last - (pat_last_ - pat_first_)]` and every pattern element matches. -/
def matchAt (pred : β → α → Bool) (pat : List α) (s : List β) (i : Nat) : Bool :=
  decide (i + pat.length ≤ s.length) && prefixMatch pred pat (s.drop i)

/-- [func.search.bm]/7: index form of `matchAt`. -/
theorem matchAt_iff (pred : β → α → Bool) (pat : List α) (s : List β) (i : Nat) :
    matchAt pred pat s i = true ↔
      i + pat.length ≤ s.length ∧
        ∀ (n : Nat) a b, s[i + n]? = some a → pat[n]? = some b → pred a b = true := by
  simp only [matchAt, Bool.and_eq_true, decide_eq_true_eq, prefixMatch_iff,
    List.getElem?_drop, List.length_drop]
  constructor
  · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by omega, h'⟩

/-- [func.search.bm]/7: "`i` is the first iterator ... such that ...". -/
def FirstMatch (pred : β → α → Bool) (pat : List α) (s : List β) (i : Nat) : Prop :=
  matchAt pred pat s i = true ∧ ∀ j, j < i → matchAt pred pat s j = false

/-- [func.search.bm] (auxiliary) The first match is unique. -/
theorem FirstMatch.unique {pred : β → α → Bool} {pat : List α} {s : List β} {i j : Nat}
    (hi : FirstMatch pred pat s i) (hj : FirstMatch pred pat s j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hj.2 i h; rw [hi.1] at this; cases this
  · exact h
  · have := hi.2 j h; rw [hj.1] at this; cases this

/-- [func.search.bm] (auxiliary) Bounded linear search: the least `r` in `[i, i + k)` with `p r`. -/
def findFirst (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, k + 1 => if p i then some i else findFirst p (i + 1) k

/-- [func.search.bm] Auxiliary lemma. -/
theorem findFirst_some {p : Nat → Bool} : ∀ {k i r}, findFirst p i k = some r →
    i ≤ r ∧ r < i + k ∧ p r = true ∧ ∀ j, i ≤ j → j < r → p j = false := by
  intro k
  induction k with
  | zero => intro i r h; simp [findFirst] at h
  | succ k ih =>
    intro i r h
    unfold findFirst at h
    by_cases hp : p i = true
    · simp [hp] at h; subst h
      exact ⟨Nat.le_refl _, by omega, hp, fun j h1 h2 => by omega⟩
    · simp [hp] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using hp
      · exact h4 j (by omega) hj2

/-- [func.search.bm] Auxiliary lemma. -/
theorem findFirst_none {p : Nat → Bool} : ∀ {k i}, findFirst p i k = none →
    ∀ j, i ≤ j → j < i + k → p j = false := by
  intro k
  induction k with
  | zero => intro i _ j h1 h2; omega
  | succ k ih =>
    intro i h j h1 h2
    unfold findFirst at h
    by_cases hp : p i = true
    · simp [hp] at h
    · simp [hp] at h
      by_cases hji : j = i
      · subst hji; simpa using hp
      · exact ih h j (by omega) (by omega)

/-- `std::search(first, last, pat_first, pat_last, pred)` ([alg.search],
minimal local definition): the offset of the first occurrence, or `none`
(the algorithm then returns `last`). -/
def search (pred : β → α → Bool) (pat : List α) (s : List β) : Option Nat :=
  findFirst (matchAt pred pat s) 0 (s.length + 1 - pat.length)

/-- [func.search.bm] (auxiliary) `search` finds the first match. -/
theorem search_some {pred : β → α → Bool} {pat : List α} {s : List β} {i : Nat}
    (h : search pred pat s = some i) : FirstMatch pred pat s i := by
  obtain ⟨-, -, h3, h4⟩ := findFirst_some h
  exact ⟨h3, fun j hj => h4 j (Nat.zero_le _) hj⟩

/-- [func.search.bm] (auxiliary) `search` fails only if there is no match anywhere. -/
theorem search_none {pred : β → α → Bool} {pat : List α} {s : List β}
    (h : search pred pat s = none) : ∀ j, matchAt pred pat s j = false := by
  intro j
  by_cases hj : j < 0 + (s.length + 1 - pat.length)
  · exact findFirst_none h j (Nat.zero_le _) hj
  · simp only [matchAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega

/-- [func.search.bm] (auxiliary) An empty pattern is found at `first`. -/
theorem search_nil (pred : β → α → Bool) (s : List β) : search pred [] s = some 0 := by
  simp [search, findFirst, matchAt, prefixMatch]

/-- The iterator pair a searcher returns for a search outcome: `(i, i + (pat_last_
- pat_first_))` on success and `(last, last)` on failure ([func.search.default]/3,
[func.search.bm]/7). -/
def resultPair (pat : List α) (s : List β) : Option Nat → Nat × Nat
  | some i => (i, i + pat.length)
  | none => (s.length, s.length)

/-! ## Exceptions -/

/-- Operations whose exceptions a searcher constructor may propagate
([func.search.default]/2, [func.search.bm]/4, [func.search.bmh]/4). -/
inductive ThrowSource where
  | iteratorCopyCtor
  | predicateCopyCtor | predicateCall
  | hashCopyCtor | hashCall
  | valueDefaultCtor | valueCopyCtor | valueCopyAssign
  /-- `bad_alloc`, "if additional memory needed for internal data structures
  cannot be allocated". -/
  | badAlloc
  deriving Repr, DecidableEq

/-- [func.search.default]/2, [func.search.bm]/4, [func.search.bmh]/4: the
*Throws:* element of each constructor. -/
def SearcherKind.ctorThrows : SearcherKind → List ThrowSource
  | .default_ => [.predicateCopyCtor, .iteratorCopyCtor]
  | .boyerMoore | .boyerMooreHorspool =>
    [.iteratorCopyCtor, .valueDefaultCtor, .valueCopyCtor, .valueCopyAssign,
     .predicateCopyCtor, .predicateCall, .hashCopyCtor, .hashCall, .badAlloc]

/-- [func.search.default] (auxiliary) A constructor outcome conforms to a *Throws:*/*Effects:* pair if it
either produced exactly the specified state or propagated an exception from a
permitted source. -/
def CtorOutcomeOk {S : Type} (k : SearcherKind) (expected : S) :
    Except ThrowSource S → Prop
  | .ok s => s = expected
  | .error e => e ∈ k.ctorThrows

/-- [func.search.default]/2: `default_searcher`'s constructor never throws
`bad_alloc` of its own nor calls the predicate. -/
example : ThrowSource.badAlloc ∉ SearcherKind.default_.ctorThrows ∧
    ThrowSource.predicateCall ∉ SearcherKind.default_.ctorThrows := by decide

/-! ## [func.search.default] -/

/-- [func.search.default] synopsis: the exposition-only members `pat_first_`,
`pat_last_` (together: the pattern range) and `pred_`. -/
structure DefaultSearcher (α β : Type) where
  pat : List α
  pred : β → α → Bool

namespace DefaultSearcher

/-- [func.search.default]/1: the constructor initializes `pat_first_`,
`pat_last_` and `pred_` with its arguments. -/
def mk' (pat : List α) (pred : β → α → Bool) : DefaultSearcher α β := ⟨pat, pred⟩

/-- [func.search.default]/1–2: conforming outcomes of the constructor. -/
def CtorOutcome (pat : List α) (pred : β → α → Bool) :
    Except ThrowSource (DefaultSearcher α β) → Prop :=
  CtorOutcomeOk .default_ (mk' pat pred)

/-- [func.search.default]/3: `operator()`. `i == search(first, last,
pat_first_, pat_last_, pred_)`; if `i == last` then `j == last`, otherwise
`j == next(i, distance(pat_first_, pat_last_))`. -/
def call (d : DefaultSearcher α β) (s : List β) : Nat × Nat :=
  let i := (search d.pred d.pat s).getD s.length
  let j := if i = s.length then s.length else i + d.pat.length
  (i, j)

/-- [func.search.default]/3: the literal specification agrees with
`resultPair`. -/
theorem call_eq (d : DefaultSearcher α β) (s : List β) :
    d.call s = resultPair d.pat s (search d.pred d.pat s) := by
  unfold call resultPair
  cases h : search d.pred d.pat s with
  | none => simp
  | some i =>
    have hm := (matchAt_iff _ _ _ _).1 (search_some h).1
    simp only [Option.getD_some]
    split
    · rename_i hi; simp only [Prod.mk.injEq, true_and]; omega
    · rfl

/-- [func.search.default]/3: the returned pair delimits a subrange of the
searched range. -/
theorem call_bounds (d : DefaultSearcher α β) (s : List β) :
    (d.call s).1 ≤ (d.call s).2 ∧ (d.call s).2 ≤ s.length := by
  rw [call_eq]
  cases h : search d.pred d.pat s with
  | none => simp [resultPair]
  | some i =>
    have hm := (matchAt_iff _ _ _ _).1 (search_some h).1
    simp only [resultPair]; omega

end DefaultSearcher

/-! ## [func.search.bm], [func.search.bmh]: common specification -/

/-- [func.search.bm]/2, [func.search.bmh]/2: "for any two values `A` and `B`
of type `V`, if `pred(A, B) == true`, then `hf(A) == hf(B)` is `true`". -/
def HashCompatible (hf : α → Nat) (pred : α → α → Bool) : Prop :=
  ∀ a b, pred a b = true → hf a = hf b

/-- [func.search.bm]/1, [func.search.bmh]/1: *Preconditions:* on the value
type of `RandomAccessIterator1`. -/
def bmValueTypePreconditions : List NamedRequirement :=
  [.defaultConstructible, .copyConstructible, .copyAssignable]

/-- [func.search.bm]/5, [func.search.bmh]/5 (*Mandates:*):
`RandomAccessIterator1` and `RandomAccessIterator2` have the same value type.
(In the model below this is enforced by using one element type.) -/
def bmCallMandate (valueType1 valueType2 : QualType) : Requirement where
  holds := valueType1.removeCV = valueType2.removeCV
  onViolation := .illFormed

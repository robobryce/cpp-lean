import CppStd.Utilities.Part08.Search

/-!
# [func.search.bm], [func.search.bmh] Boyer-Moore and Boyer-Moore-Horspool searchers
-/

namespace CppStd.Utilities.Part08

variable {α : Type}

/-! ## Instrumented window comparison and skip search -/

/-- `prefixMatch` together with the number of applications of the predicate
it performs ([func.search.bm]/8 counts these). -/
def prefixMatchC (pred : α → α → Bool) : List α → List α → Bool × Nat
  | [], _ => (true, 0)
  | _ :: _, [] => (false, 0)
  | p :: ps, x :: xs =>
    if pred x p then ((prefixMatchC pred ps xs).1, (prefixMatchC pred ps xs).2 + 1)
    else (false, 1)

/-- [func.search.bm] Auxiliary lemma. -/
theorem prefixMatchC_fst (pred : α → α → Bool) (pat s : List α) :
    (prefixMatchC pred pat s).1 = prefixMatch pred pat s := by
  induction pat generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases s with
    | nil => rfl
    | cons x xs =>
      simp only [prefixMatchC, prefixMatch]
      split <;> simp_all

/-- [func.search.bm] Auxiliary lemma. -/
theorem prefixMatchC_snd_le (pred : α → α → Bool) (pat s : List α) :
    (prefixMatchC pred pat s).2 ≤ pat.length := by
  induction pat generalizing s with
  | nil => simp [prefixMatchC]
  | cons p ps ih =>
    cases s with
    | nil => simp [prefixMatchC]
    | cons x xs =>
      simp only [prefixMatchC, List.length_cons]
      split
      · have := ih xs; simp only; omega
      · simp only; omega

/-- A search that examines the window at offset `i` and, on a mismatch,
advances by `max 1 (shift i)`. Returns the offset found (if any) and the
total number of predicate applications. The Boyer-Moore family are instances
with particular `shift` functions ([func.search.general]/3). -/
def skipSearchFrom (pred : α → α → Bool) (shift : Nat → Nat) (pat s : List α) :
    Nat → Nat → Option Nat × Nat
  | _, 0 => (none, 0)
  | i, fuel + 1 =>
    if i + pat.length ≤ s.length then
      let c := prefixMatchC pred pat (s.drop i)
      if c.1 then (some i, c.2)
      else
        let r := skipSearchFrom pred shift pat s (i + max 1 (shift i)) fuel
        (r.1, r.2 + c.2)
    else (none, 0)

/-- [func.search.bm] (auxiliary) Skip search over the whole range `[first, last)`. -/
def skipSearch (pred : α → α → Bool) (shift : Nat → Nat) (pat s : List α) :
    Option Nat × Nat :=
  skipSearchFrom pred shift pat s 0 (s.length + 1 - pat.length)

/-- [func.search.bm] (auxiliary) A shift function is *safe* if it never jumps over an occurrence: any
occurrence strictly after window `i` lies at least `shift i` further on. -/
def SafeShift (pred : α → α → Bool) (shift : Nat → Nat) (pat s : List α) : Prop :=
  ∀ i k, 1 ≤ k → matchAt pred pat s (i + k) = true → shift i ≤ k

/-- What a searcher's result must be: the first match if there is one,
otherwise the indication that no match exists ([func.search.bm]/7). -/
def SearchOutcome (pred : α → α → Bool) (pat s : List α) : Option Nat → Prop
  | some r => FirstMatch pred pat s r
  | none => ∀ j, matchAt pred pat s j = false

/-- [func.search.bm] Auxiliary lemma. -/
theorem search_outcome (pred : α → α → Bool) (pat s : List α) :
    SearchOutcome pred pat s (search pred pat s) := by
  cases h : search pred pat s with
  | none => exact search_none h
  | some i => exact search_some h

/-- [func.search.bm] (auxiliary) The outcome is determined uniquely by the specification. -/
theorem SearchOutcome.unique {pred : α → α → Bool} {pat s : List α} {a b : Option Nat}
    (ha : SearchOutcome pred pat s a) (hb : SearchOutcome pred pat s b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => have := ha j; rw [hb.1] at this; cases this
  | some i =>
    cases b with
    | none => have := hb i; rw [ha.1] at this; cases this
    | some j => rw [FirstMatch.unique ha hb]

/-- [func.search.bm] Auxiliary lemma. -/
theorem skipSearchFrom_outcome {pred : α → α → Bool} {shift : Nat → Nat} {pat s : List α}
    (hsafe : SafeShift pred shift pat s) :
    ∀ fuel i, (∀ j, j < i → matchAt pred pat s j = false) →
      s.length + 1 ≤ i + fuel + pat.length →
      SearchOutcome pred pat s (skipSearchFrom pred shift pat s i fuel).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hlt hfuel j
    by_cases hj : j < i
    · exact hlt j hj
    · simp only [matchAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
  | succ fuel ih =>
    intro i hlt hfuel
    unfold skipSearchFrom
    by_cases hfit : i + pat.length ≤ s.length
    · simp only [hfit, ite_true, prefixMatchC_fst]
      by_cases hm : prefixMatch pred pat (s.drop i) = true
      · simp only [hm, ite_true]
        exact ⟨by simp [matchAt, hfit, hm], hlt⟩
      · simp only [hm]
        have hmi : matchAt pred pat s i = false := by
          simp only [matchAt, Bool.and_eq_false_iff]; right; simpa using hm
        apply ih
        · intro j hj
          by_cases hji : j < i
          · exact hlt j hji
          · by_cases hje : j = i
            · subst hje; exact hmi
            · cases hc : matchAt pred pat s j with
              | false => rfl
              | true =>
                have hk := hsafe i (j - i) (by omega) (by
                  have : i + (j - i) = j := by omega
                  rw [this]; exact hc)
                omega
        · omega
    · simp only [hfit, ite_false]
      intro j
      by_cases hj : j < i
      · exact hlt j hj
      · simp only [matchAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega

/-- [func.search.bm] (auxiliary) Correctness of skip search: with a safe shift it finds exactly what
`std::search` finds. -/
theorem skipSearch_eq_search {pred : α → α → Bool} {shift : Nat → Nat} {pat s : List α}
    (hsafe : SafeShift pred shift pat s) :
    (skipSearch pred shift pat s).1 = search pred pat s :=
  SearchOutcome.unique
    (skipSearchFrom_outcome hsafe _ 0 (fun j hj => by omega) (by omega))
    (search_outcome pred pat s)

/-- [func.search.bm] Auxiliary lemma. -/
theorem skipSearchFrom_count (pred : α → α → Bool) (shift : Nat → Nat) (pat s : List α) :
    ∀ fuel i, (skipSearchFrom pred shift pat s i fuel).2 ≤ fuel * pat.length := by
  intro fuel
  induction fuel with
  | zero => intro i; simp [skipSearchFrom]
  | succ fuel ih =>
    intro i
    unfold skipSearchFrom
    have hc := prefixMatchC_snd_le pred pat (s.drop i)
    have hi := ih (i + max 1 (shift i))
    rw [Nat.succ_mul]
    split
    · simp only
      split
      · simp only; omega
      · simp only; omega
    · simp

/-- [func.search.bm]/8, [func.search.bmh]/8 (*Complexity:*): at most
`(last - first) * (pat_last_ - pat_first_)` applications of the predicate,
for every shift function. -/
theorem skipSearch_complexity (pred : α → α → Bool) (shift : Nat → Nat) (pat s : List α) :
    (skipSearch pred shift pat s).2 ≤ s.length * pat.length := by
  have h := skipSearchFrom_count pred shift pat s (s.length + 1 - pat.length) 0
  refine Nat.le_trans h ?_
  cases hp : pat.length with
  | zero => simp
  | succ m => exact Nat.mul_le_mul_right _ (by omega)

/-! ## The bad-character rule -/

/-- The bad-character shift for a text element with hash `h` aligned with
pattern position `j`: the least `d ≥ 1` such that pattern position `j - d`
has hash `h`, or `j + 1` if no earlier pattern element has that hash. The
table is keyed by the hash function, which is what `Hash` is for
([func.search.bm] synopsis). -/
def badCharShift (hf : α → Nat) (pat : List α) (j h : Nat) : Nat :=
  (findFirst (fun d => match pat[j - d]? with
    | some b => hf b == h
    | none => false) 1 j).getD (j + 1)

/-- [func.search.bm] Auxiliary lemma. -/
theorem badCharShift_le (hf : α → Nat) (pat : List α) (j h : Nat) :
    badCharShift hf pat j h ≤ j + 1 := by
  unfold badCharShift
  cases hff : findFirst _ 1 j with
  | none => simp
  | some r => have := findFirst_some hff; simp only [Option.getD_some]; omega

/-- [func.search.bm]/2: under the hash/predicate compatibility precondition
the bad-character rule never skips an occurrence, whatever pattern position
`j` it is applied at. -/
theorem badCharShift_safe {hf : α → Nat} {pred : α → α → Bool}
    (hcompat : HashCompatible hf pred) (pat s : List α) (j : Nat) (hj : j < pat.length)
    (i k : Nat) (hk : 1 ≤ k) (hm : matchAt pred pat s (i + k) = true) (a : α)
    (ha : s[i + j]? = some a) : badCharShift hf pat j (hf a) ≤ k := by
  by_cases hkj : k ≤ j
  · obtain ⟨-, hall⟩ := (matchAt_iff _ _ _ _).1 hm
    have hlt : j - k < pat.length := by omega
    have hb : pat[j - k]? = some pat[j - k] := List.getElem?_eq_getElem hlt
    have hidx : i + k + (j - k) = i + j := by omega
    have hp := hall (j - k) a pat[j - k] (by rw [hidx]; exact ha) hb
    have hh := hcompat _ _ hp
    unfold badCharShift
    cases hff : findFirst _ 1 j with
    | none =>
      have := findFirst_none hff k hk (by omega)
      simp [hb, hh] at this
    | some r =>
      obtain ⟨-, -, -, hmin⟩ := findFirst_some hff
      simp only [Option.getD_some]
      apply Nat.le_of_not_lt
      intro hlt'
      have := hmin k hk hlt'
      simp [hb, hh] at this
  · have := badCharShift_le hf pat j (hf a); omega

/-! ## [func.search.bmh] -/

/-- [func.search.bmh] synopsis: exposition-only members `pat_first_`,
`pat_last_`, `hash_`, `pred_`. -/
structure BoyerMooreHorspoolSearcher (α : Type) where
  pat : List α
  hash : α → Nat
  pred : α → α → Bool

namespace BoyerMooreHorspoolSearcher

/-- [func.search.bmh]/3: the constructor initializes the four members with
its arguments. -/
def mk' (pat : List α) (hf : α → Nat) (pred : α → α → Bool) :
    BoyerMooreHorspoolSearcher α := ⟨pat, hf, pred⟩

/-- [func.search.bmh]/2: the constructor's precondition relating `hf` and
`pred`; violating a *Preconditions:* element is undefined behavior
([structure.specifications]). -/
def ctorBehavior (hf : α → Nat) (pred : α → α → Bool) [Decidable (HashCompatible hf pred)] :
    BehaviorClass :=
  if HashCompatible hf pred then .defined else .undefined

/-- [func.search.bmh]/3–4: conforming outcomes of the constructor. -/
def CtorOutcome (pat : List α) (hf : α → Nat) (pred : α → α → Bool) :
    Except ThrowSource (BoyerMooreHorspoolSearcher α) → Prop :=
  CtorOutcomeOk .boyerMooreHorspool (mk' pat hf pred)

/-- [func.search.general]/3: the Horspool shift: the bad-character rule
applied to the text element aligned with the last pattern position. -/
def shift (b : BoyerMooreHorspoolSearcher α) (s : List α) (i : Nat) : Nat :=
  match s[i + (b.pat.length - 1)]? with
  | some a => badCharShift b.hash b.pat (b.pat.length - 1) (b.hash a)
  | none => 1

/-- [func.search.general]/3: the Boyer-Moore-Horspool search; result offset
and number of predicate applications. -/
def run (b : BoyerMooreHorspoolSearcher α) (s : List α) : Option Nat × Nat :=
  skipSearch b.pred (b.shift s) b.pat s

/-- [func.search.bmh]/7: `operator()`. -/
def call (b : BoyerMooreHorspoolSearcher α) (s : List α) : Nat × Nat :=
  resultPair b.pat s (b.run s).1

/-- [func.search.bmh] Auxiliary lemma. -/
theorem shift_safe (b : BoyerMooreHorspoolSearcher α) (hc : HashCompatible b.hash b.pred)
    (s : List α) : SafeShift b.pred (b.shift s) b.pat s := by
  intro i k hk hm
  unfold shift
  split
  · rename_i a ha
    by_cases hlen : 0 < b.pat.length
    · exact badCharShift_safe hc b.pat s _ (by omega) i k hk hm a ha
    · have h0 : b.pat.length - 1 = 0 := by omega
      rw [h0]
      have := badCharShift_le b.hash b.pat 0 (b.hash a)
      omega
  · exact hk

/-- [func.search.bmh]/6–7: under the constructor's precondition the
Horspool search returns exactly the first occurrence. -/
theorem run_eq_search (b : BoyerMooreHorspoolSearcher α) (hc : HashCompatible b.hash b.pred)
    (s : List α) : (b.run s).1 = search b.pred b.pat s :=
  skipSearch_eq_search (b.shift_safe hc s)

/-- [func.search.bmh]/8 (*Complexity:*). -/
theorem run_complexity (b : BoyerMooreHorspoolSearcher α) (s : List α) :
    (b.run s).2 ≤ s.length * b.pat.length :=
  skipSearch_complexity _ _ _ _

end BoyerMooreHorspoolSearcher

/-! ## [func.search.bm] -/

/-- [func.search.bm] synopsis: exposition-only members `pat_first_`,
`pat_last_`, `hash_`, `pred_`. -/
structure BoyerMooreSearcher (α : Type) where
  pat : List α
  hash : α → Nat
  pred : α → α → Bool

namespace BoyerMooreSearcher

/-- [func.search.bm]/3: the constructor initializes the four members with its
arguments. -/
def mk' (pat : List α) (hf : α → Nat) (pred : α → α → Bool) : BoyerMooreSearcher α :=
  ⟨pat, hf, pred⟩

/-- [func.search.bm]/2: the precondition relating `hf` and `pred`; its
violation is undefined behavior ([structure.specifications]). -/
def ctorBehavior (hf : α → Nat) (pred : α → α → Bool) [Decidable (HashCompatible hf pred)] :
    BehaviorClass :=
  if HashCompatible hf pred then .defined else .undefined

/-- [func.search.bm]/3–4: conforming outcomes of the constructor. -/
def CtorOutcome (pat : List α) (hf : α → Nat) (pred : α → α → Bool) :
    Except ThrowSource (BoyerMooreSearcher α) → Prop :=
  CtorOutcomeOk .boyerMoore (mk' pat hf pred)

/-- [func.search.bm] (auxiliary) The rightmost pattern position at which window `i` mismatches (Boyer-Moore
compares right to left); `0` if there is none. -/
def mismatchPos (b : BoyerMooreSearcher α) (s : List α) (i : Nat) : Nat :=
  let m := b.pat.length
  match findFirst (fun t => match s[i + (m - 1 - t)]?, b.pat[m - 1 - t]? with
      | some a, some p => !b.pred a p
      | _, _ => false) 0 m with
  | some t => m - 1 - t
  | none => 0

/-- [func.search.bm] Auxiliary lemma. -/
theorem mismatchPos_lt (b : BoyerMooreSearcher α) (s : List α) (i : Nat)
    (h : 0 < b.pat.length) : b.mismatchPos s i < b.pat.length := by
  unfold mismatchPos
  simp only
  split <;> omega

/-- [func.search.general]/3: the bad-character shift of the Boyer-Moore
algorithm at the mismatch position. -/
def badCharacterShift (b : BoyerMooreSearcher α) (s : List α) (i : Nat) : Nat :=
  let j := b.mismatchPos s i
  match s[i + j]? with
  | some a => badCharShift b.hash b.pat j (b.hash a)
  | none => 1

/-- [func.search.general]/3: the good-suffix shift of the Boyer-Moore
algorithm for a mismatch at pattern position `j` (positions after `j` have
matched): the least `d ≥ 1` such that the pattern shifted right by `d` agrees
(under `pred`) with the matched suffix wherever they overlap. -/
def goodSuffixShift (b : BoyerMooreSearcher α) (j : Nat) : Nat :=
  let m := b.pat.length
  (findFirst (fun d => (List.range m).all (fun t =>
      decide (t ≤ j) || decide (t < d) ||
        (match b.pat[t]?, b.pat[t - d]? with
         | some x, some y => b.pred x y
         | _, _ => false))) 1 m).getD m

/-- [func.search.general]/3: the full Boyer-Moore shift: the larger of the
bad-character and good-suffix shifts. -/
def fullShift (b : BoyerMooreSearcher α) (s : List α) (i : Nat) : Nat :=
  max (b.badCharacterShift s i) (b.goodSuffixShift (b.mismatchPos s i))

/-- [func.search.general]/3: the Boyer-Moore search (both rules); result
offset and number of predicate applications. -/
def run (b : BoyerMooreSearcher α) (s : List α) : Option Nat × Nat :=
  skipSearch b.pred (b.fullShift s) b.pat s

/-- [func.search.general] (auxiliary) The Boyer-Moore search using the bad-character rule only. -/
def runBadCharacter (b : BoyerMooreSearcher α) (s : List α) : Option Nat × Nat :=
  skipSearch b.pred (b.badCharacterShift s) b.pat s

/-- [func.search.bm]/7: `operator()`. -/
def call (b : BoyerMooreSearcher α) (s : List α) : Nat × Nat :=
  resultPair b.pat s (b.run s).1

/-- [func.search.bm] Auxiliary lemma. -/
theorem badCharacterShift_safe (b : BoyerMooreSearcher α)
    (hc : HashCompatible b.hash b.pred) (s : List α) :
    SafeShift b.pred (b.badCharacterShift s) b.pat s := by
  intro i k hk hm
  unfold badCharacterShift
  simp only
  split
  · rename_i a ha
    by_cases hlen : 0 < b.pat.length
    · exact badCharShift_safe hc b.pat s _ (b.mismatchPos_lt s i hlen) i k hk hm a ha
    · have h0 : b.mismatchPos s i = 0 := by
        unfold mismatchPos; simp only; split <;> omega
      rw [h0]
      have := badCharShift_le b.hash b.pat 0 (b.hash a)
      omega
  · exact hk

/-- [func.search.bm]/6–7: under the constructor's precondition ([func.search.bm]/2)
the bad-character Boyer-Moore search returns exactly the first occurrence. -/
theorem runBadCharacter_eq_search (b : BoyerMooreSearcher α)
    (hc : HashCompatible b.hash b.pred) (s : List α) :
    (b.runBadCharacter s).1 = search b.pred b.pat s :=
  skipSearch_eq_search (b.badCharacterShift_safe hc s)

/-- [func.search.bm]/8 (*Complexity:*). -/
theorem run_complexity (b : BoyerMooreSearcher α) (s : List α) :
    (b.run s).2 ≤ s.length * b.pat.length :=
  skipSearch_complexity _ _ _ _

end BoyerMooreSearcher

/-! ## The *Returns:* element as a relation -/

/-- [func.search.bm]/7, [func.search.bmh]/7 (*Returns:*) as a relation between
the stored pattern, the searched range and the returned pair `(i, j)`. -/
structure BMReturns (pred : α → α → Bool) (pat s : List α) (r : Nat × Nat) : Prop where
  /-- "`i` is the first iterator in `[first, last - (pat_last_ - pat_first_))`
  such that ..." and "`j == next(i, distance(pat_first_, pat_last_))`". -/
  found : ∀ i, FirstMatch pred pat s i → r = (i, i + pat.length)
  /-- "Returns `make_pair(first, first)` if `[pat_first_, pat_last_)` is
  empty". -/
  empty : pat = [] → r = (0, 0)
  /-- "otherwise returns `make_pair(last, last)` if no such iterator is
  found". -/
  notFound : pat ≠ [] → (∀ i, matchAt pred pat s i = false) → r = (s.length, s.length)

/-- [func.search.bm]/7: the pair derived from `std::search` satisfies the
*Returns:* element. -/
theorem bmReturns_search (pred : α → α → Bool) (pat s : List α) :
    BMReturns pred pat s (resultPair pat s (search pred pat s)) := by
  have ho := search_outcome pred pat s
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have : search pred pat s = some i := SearchOutcome.unique ho (b := some i) hi
    rw [this]; rfl
  · intro hp; subst hp; rw [search_nil]; rfl
  · intro _ hno
    have : search pred pat s = none := SearchOutcome.unique ho (b := none) hno
    rw [this]; rfl

/-- [func.search.bm]/7: the *Returns:* element determines the result. -/
theorem BMReturns.unique {pred : α → α → Bool} {pat s : List α} {r r' : Nat × Nat}
    (h : BMReturns pred pat s r) (h' : BMReturns pred pat s r') : r = r' := by
  cases hs : search pred pat s with
  | some i => rw [h.found i (search_some hs), h'.found i (search_some hs)]
  | none =>
    have hne : pat ≠ [] := by
      intro hp; subst hp; rw [search_nil] at hs; cases hs
    rw [h.notFound hne (search_none hs), h'.notFound hne (search_none hs)]

/-- [func.search.bmh]/7: `boyer_moore_horspool_searcher::operator()` meets its
*Returns:* element whenever the constructor's precondition held. -/
theorem BoyerMooreHorspoolSearcher.call_returns (b : BoyerMooreHorspoolSearcher α)
    (hc : HashCompatible b.hash b.pred) (s : List α) :
    BMReturns b.pred b.pat s (b.call s) := by
  unfold BoyerMooreHorspoolSearcher.call
  rw [b.run_eq_search hc]
  exact bmReturns_search _ _ _

/-- [func.search.bm]/7 and [func.search.default]/3 agree: a Boyer-Moore
searcher that meets its *Returns:* element returns what `default_searcher`
returns for the same pattern and predicate. -/
theorem BMReturns.eq_default {pred : α → α → Bool} {pat s : List α} {r : Nat × Nat}
    (h : BMReturns pred pat s r) : r = (DefaultSearcher.mk' pat pred).call s := by
  rw [DefaultSearcher.call_eq]
  exact h.unique (bmReturns_search pred pat s)

/-! ## Checks -/

section Checks

/-- [func.search.bm] Test fixture for the checks below. -/
private def bmh (p : String) : BoyerMooreHorspoolSearcher Char :=
  .mk' p.toList (fun c => c.toNat % 7) (· == ·)
/-- [func.search.bm] Test fixture for the checks below. -/
private def bm (p : String) : BoyerMooreSearcher Char :=
  .mk' p.toList (fun c => c.toNat % 7) (· == ·)
/-- [func.search.bm] Test fixture for the checks below. -/
private def dflt (p : String) : DefaultSearcher Char Char :=
  .mk' p.toList (· == ·)

/-- [func.search.bm] Test fixture for the checks below. -/
private def corpus : List String :=
  ["", "a", "abracadabra", "here is a simple example", "aaaaaaaaab", "GCATCGCAGAGAGTATACAGTACG",
   "abababababab", "mississippi"]
/-- [func.search.bm] Test fixture for the checks below. -/
private def patterns : List String :=
  ["", "a", "b", "abra", "cad", "example", "aab", "GCAGAGAG", "abab", "bab", "ssip", "ppi", "xyz",
   "abracadabrax"]

/-- All three searchers agree on a corpus (the Boyer-Moore searcher with both
shift rules included). -/
example : corpus.all (fun s => patterns.all (fun p =>
    (bmh p).call s.toList == (dflt p).call s.toList &&
    (bm p).call s.toList == (dflt p).call s.toList &&
    ((bm p).runBadCharacter s.toList).1 == search (· == ·) p.toList s.toList)) = true := by
  decide +kernel

#guard (dflt "cad").call "abracadabra".toList == (4, 7)
#guard (bm "cad").call "abracadabra".toList == (4, 7)
#guard (bmh "cad").call "abracadabra".toList == (4, 7)
-- [func.search.bm]/7: empty pattern gives `(first, first)`; no match gives `(last, last)`.
#guard (bm "").call "abc".toList == (0, 0)
#guard (bm "x").call "abc".toList == (3, 3)
#guard (bmh "").call "abc".toList == (0, 0)
#guard (bmh "abcd").call "abc".toList == (3, 3)
-- The skip rules save comparisons relative to the bound of [func.search.bm]/8.
#guard ((bm "example").run "here is a simple example".toList).2 < 24

end Checks

end CppStd.Utilities.Part08

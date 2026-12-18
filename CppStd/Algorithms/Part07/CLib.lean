import CppStd.Algorithms.Part07.Memory

/-!
# [alg.c.library] C library algorithms: `bsearch`, `qsort`

The draft gives the declarations, one precondition and the exception
behavior, and delegates the semantics to the C standard library
(ISO C 7.24.6, "Searching and sorting utilities"). The delegated semantics
are stated here as postcondition predicates (`BsearchPost`, `QsortPost`),
together with reference functions proved to meet them.
-/

namespace CppStd.Algorithms.Part07

/-- Language linkage of a function type ([dcl.link], owning subclause).
*`c-compare-pred`* is `extern "C" int(const void*, const void*)`,
*`compare-pred`* is `extern "C++" int(const void*, const void*)`
([cstdlib.syn], owning subclause). -/
inductive LanguageLinkage where
  | c | cpp
  deriving Repr, DecidableEq

/-- One of the declarations in the synopsis of [alg.c.library]. -/
structure CLibDecl where
  entity : Entity
  /-- Whether `base` is declared `const void*` (else `void*`). -/
  baseConst : Bool
  /-- Return type: `none` for `void`, `some c` for `void*` (`c = false`) or
  `const void*` (`c = true`). -/
  returnsConst : Option Bool
  /-- Language linkage of the function `compar` points to. -/
  compar : LanguageLinkage
  deriving Repr, DecidableEq

/-- [alg.c.library]: the six declarations, in the order of the synopsis. -/
def cLibDecls : List CLibDecl :=
  [ ⟨.bsearch, false, some false, .c⟩,
    ⟨.bsearch, false, some false, .cpp⟩,
    ⟨.bsearch, true, some true, .c⟩,
    ⟨.bsearch, true, some true, .cpp⟩,
    ⟨.qsort, false, none, .c⟩,
    ⟨.qsort, false, none, .cpp⟩ ]

/-- [alg.c.library]: unlike the single C declaration, the `bsearch`
overloads are const-correct: the result is `const void*` exactly when
`base` is. -/
theorem bsearch_const_correct :
    ∀ d ∈ cLibDecls, d.entity = .bsearch → d.returnsConst = some d.baseConst := by decide

/-- [alg.c.library]: each function is declared once for each language
linkage of the comparison function. -/
theorem cLibDecls_both_linkages :
    ∀ d ∈ cLibDecls, ∀ l : LanguageLinkage, { d with compar := l } ∈ cLibDecls := by
  intro d hd l
  cases l <;> revert d <;> decide

/-- [alg.c.library]: `qsort` requires a non-const `base` and returns `void`. -/
theorem qsort_decls :
    ∀ d ∈ cLibDecls, d.entity = .qsort → d.baseConst = false ∧ d.returnsConst = none := by
  decide

/-- The comparison function `compar`: returns an integer less than, equal
to, or greater than zero (ISO C 7.24.6), or exits via an exception
([alg.c.library]/4). For `bsearch` the first argument is the key. -/
abbrev Compar (ε κ α : Type) := κ → α → Except ε Int

/-! ## `bsearch` -/

/-- ISO C 7.24.6.2 (delegated by [alg.c.library]/3): the array "shall
consist of: all the elements that compare less than, all the elements that
compare equal to, and all the elements that compare greater than the key
object, in that order". `c i` is the result of comparing the key with the
element at index `i`; a positive result means the element compares less
than the key. -/
def BsearchPartitioned (c : Nat → Int) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → (c j > 0 → c i > 0) ∧ (c i < 0 → c j < 0)

/-- ISO C 7.24.6.2 (delegated by [alg.c.library]/3): `bsearch` "returns a
pointer to a matching element of the array, or a null pointer if no match
is found"; which of several matching elements is unspecified. The result
is modelled as the index of the element. -/
def BsearchPost (c : Nat → Int) (n : Nat) (result : Option Nat) : Prop :=
  match result with
  | some i => i < n ∧ c i = 0
  | none => ∀ i, i < n → c i ≠ 0

/-- Binary search over indices `[lo, hi)` of `base`; `cmp` is the
comparison with the key already supplied. -/
def bsearchGo (cmp : α → Except ε Int) (base : List α) :
    Nat → Nat → Nat → Except ε (Option Nat)
  | 0, _, _ => .ok none
  | fuel + 1, lo, hi =>
    if lo < hi then
      match base[(lo + hi) / 2]? with
      | none => .ok none
      | some x =>
        match cmp x with
        | .error e => .error e
        | .ok c =>
          if c < 0 then bsearchGo cmp base fuel lo ((lo + hi) / 2)
          else if c > 0 then bsearchGo cmp base fuel ((lo + hi) / 2 + 1) hi
          else .ok (some ((lo + hi) / 2))
    else .ok none

/-- [alg.c.library]/3: a reference `bsearch(key, base, nmemb, size, compar)`
with the semantics of the C standard library: `base` is the array of
`nmemb` elements. Returns the index of a matching element (the pointer
returned), `none` for a null pointer, or propagates an exception thrown by
`compar` ([alg.c.library]/4). -/
def bsearch (key : κ) (base : List α) (compar : Compar ε κ α) : Except ε (Option Nat) :=
  bsearchGo (compar key) base base.length 0 base.length

theorem bsearchGo_sound (cmp : α → Except ε Int) (base : List α) (fuel lo hi i : Nat)
    (h : bsearchGo cmp base fuel lo hi = .ok (some i)) :
    ∃ x, base[i]? = some x ∧ cmp x = .ok 0 := by
  induction fuel generalizing lo hi with
  | zero => simp [bsearchGo] at h
  | succ fuel ih =>
    unfold bsearchGo at h
    split at h
    · cases hx : base[(lo + hi) / 2]? with
      | none => simp [hx] at h
      | some x =>
        cases hc : cmp x with
        | error e => simp [hx, hc] at h
        | ok c =>
          simp only [hx, hc] at h
          split at h
          · exact ih _ _ h
          · split at h
            · exact ih _ _ h
            · simp only [Except.ok.injEq, Option.some.injEq] at h
              subst h
              exact ⟨x, hx, by rw [hc]; congr 1; omega⟩
    · simp at h

/-- [alg.c.library]/3: a non-null result of `bsearch` points to an element
of the array that compares equal to the key. -/
theorem bsearch_sound (key : κ) (base : List α) (compar : Compar ε κ α) (i : Nat)
    (h : bsearch key base compar = .ok (some i)) :
    ∃ x, base[i]? = some x ∧ compar key x = .ok 0 :=
  bsearchGo_sound _ _ _ _ _ _ h

theorem bsearchGo_throws (cmp : α → Except ε Int) (base : List α) (fuel lo hi : Nat) (e : ε)
    (h : bsearchGo cmp base fuel lo hi = .error e) : ∃ x ∈ base, cmp x = .error e := by
  induction fuel generalizing lo hi with
  | zero => simp [bsearchGo] at h
  | succ fuel ih =>
    unfold bsearchGo at h
    split at h
    · cases hx : base[(lo + hi) / 2]? with
      | none => simp [hx] at h
      | some x =>
        cases hc : cmp x with
        | error e' =>
          simp only [hx, hc, Except.error.injEq] at h
          exact ⟨x, List.mem_of_getElem? hx, by rw [hc, h]⟩
        | ok c =>
          simp only [hx, hc] at h
          split at h
          · exact ih _ _ h
          · split at h
            · exact ih _ _ h
            · cases h
    · cases h

/-- [alg.c.library]/4 (*Throws*): the only exceptions `bsearch` throws are
those thrown by `compar`, called with the key and an element of the
array. -/
theorem bsearch_throws (key : κ) (base : List α) (compar : Compar ε κ α) (e : ε)
    (h : bsearch key base compar = .error e) : ∃ x ∈ base, compar key x = .error e :=
  bsearchGo_throws _ _ _ _ _ _ h

theorem bsearchGo_complete (cmp : α → Except ε Int) (base : List α) (c : Nat → Int)
    (hc : ∀ i x, base[i]? = some x → cmp x = .ok (c i))
    (hp : BsearchPartitioned c base.length) (fuel lo hi : Nat)
    (hfuel : hi - lo ≤ fuel) (hhi : hi ≤ base.length)
    (hex : ∃ i, lo ≤ i ∧ i < hi ∧ c i = 0) :
    ∃ j, bsearchGo cmp base fuel lo hi = .ok (some j) := by
  induction fuel generalizing lo hi with
  | zero => obtain ⟨i, h1, h2, _⟩ := hex; omega
  | succ fuel ih =>
    obtain ⟨i, h1, h2, h3⟩ := hex
    have hlt : lo < hi := by omega
    have hmid : (lo + hi) / 2 < base.length := by omega
    unfold bsearchGo
    simp only [hlt, ↓reduceIte]
    have hx : base[(lo + hi) / 2]? = some base[(lo + hi) / 2] := List.getElem?_eq_getElem hmid
    simp only [hx, hc _ _ hx]
    by_cases hneg : c ((lo + hi) / 2) < 0
    · simp only [hneg, ↓reduceIte]
      apply ih _ _ (by omega) (by omega)
      refine ⟨i, h1, ?_, h3⟩
      apply Classical.byContradiction
      intro hge
      have := (hp ((lo + hi) / 2) i (by omega) (by omega)).2 hneg
      omega
    · simp only [hneg, ↓reduceIte]
      by_cases hpos : c ((lo + hi) / 2) > 0
      · simp only [hpos, ↓reduceIte]
        apply ih _ _ (by omega) hhi
        refine ⟨i, ?_, h2, h3⟩
        apply Classical.byContradiction
        intro hge
        have := (hp i ((lo + hi) / 2) (by omega) hmid).1 hpos
        omega
      · simp only [hpos, ↓reduceIte]
        exact ⟨_, rfl⟩

/-- [alg.c.library]/3 (ISO C 7.24.6.2): for a comparison function that
does not throw and an array partitioned with respect to the key as C
requires, the reference `bsearch` meets the C postcondition: it returns a
matching element if there is one, and a null pointer only if there is
none. -/
theorem bsearch_post (key : κ) (base : List α) (compar : Compar ε κ α) (c : Nat → Int)
    (hc : ∀ i x, base[i]? = some x → compar key x = .ok (c i))
    (hp : BsearchPartitioned c base.length) :
    ∃ r, bsearch key base compar = .ok r ∧ BsearchPost c base.length r := by
  cases hr : bsearch key base compar with
  | error e =>
    obtain ⟨x, hx, he⟩ := bsearch_throws key base compar e hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have := hc i base[i] (List.getElem?_eq_getElem hi)
    rw [this] at he; cases he
  | ok r =>
    refine ⟨r, rfl, ?_⟩
    cases r with
    | some i =>
      obtain ⟨x, hx, h0⟩ := bsearch_sound key base compar i hr
      have hi : i < base.length := by
        apply Classical.byContradiction
        intro hge
        rw [List.getElem?_eq_none (by omega)] at hx; cases hx
      have := hc i x hx
      rw [this] at h0
      exact ⟨hi, by simpa using h0⟩
    | none =>
      intro i hi h0
      obtain ⟨j, hj⟩ := bsearchGo_complete (compar key) base c hc hp base.length 0 base.length
        (by omega) (Nat.le_refl _) ⟨i, Nat.zero_le _, hi, h0⟩
      unfold bsearch at hr
      rw [hj] at hr; cases hr

/-! ## `qsort` -/

/-- [alg.c.library]/2 (*Preconditions*): for `qsort`, the objects in the
array pointed to by `base` are of trivially copyable type
([basic.types.general], owning subclause; a parameter here). Otherwise the
behavior is undefined. -/
def qsortBehavior (triviallyCopyable : Bool) : BehaviorClass :=
  if triviallyCopyable then .defined else .undefined

/-- `a` does not compare greater than `b`: `compar(a, b)` returns a value
`≤ 0`. -/
def ComparLE (compar : Compar ε α α) (a b : α) : Prop := ∃ c, compar a b = .ok c ∧ c ≤ 0

/-- ISO C 7.24.6.3 (delegated by [alg.c.library]/3): `qsort` "sorts an
array": the contents of the array afterwards are the same objects
(a permutation), "sorted into ascending order according to a comparison
function". The order of elements that compare equal is unspecified, so
this is a relation, not a function. -/
structure QsortPost (compar : Compar ε α α) (input output : List α) : Prop where
  perm : output.Perm input
  sorted : output.Pairwise (ComparLE compar)

/-- ISO C 7.24.6 (delegated by [alg.c.library]/3): the comparison function
shall be consistent: here, a total preorder on the elements. -/
structure ComparConsistent (compar : Compar ε α α) : Prop where
  total : ∀ a b c, compar a b = .ok c → 0 < c → ComparLE compar b a
  trans : ∀ a b c, ComparLE compar a b → ComparLE compar b c → ComparLE compar a c

/-- Insert `x` into a sorted list. -/
def insertSorted (compar : Compar ε α α) (x : α) : List α → Except ε (List α)
  | [] => .ok [x]
  | y :: ys =>
    match compar x y with
    | .error e => .error e
    | .ok c =>
      if c ≤ 0 then .ok (x :: y :: ys)
      else
        match insertSorted compar x ys with
        | .error e => .error e
        | .ok r => .ok (y :: r)

/-- [alg.c.library]/3: a reference `qsort(base, nmemb, size, compar)` with
the semantics of the C standard library (an insertion sort; C does not
prescribe the algorithm): the new contents of the array, or the exception
thrown by `compar` ([alg.c.library]/4). -/
def qsort (compar : Compar ε α α) : List α → Except ε (List α)
  | [] => .ok []
  | x :: xs =>
    match qsort compar xs with
    | .error e => .error e
    | .ok s => insertSorted compar x s

theorem insertSorted_perm (compar : Compar ε α α) (x : α) (l r : List α)
    (h : insertSorted compar x l = .ok r) : r.Perm (x :: l) := by
  induction l generalizing r with
  | nil => simp [insertSorted] at h; subst h; exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSorted at h
    cases hc : compar x y with
    | error e => simp [hc] at h
    | ok c =>
      simp only [hc] at h
      split at h
      · cases h; exact List.Perm.refl _
      · cases hr : insertSorted compar x ys with
        | error e => simp [hr] at h
        | ok r' =>
          simp only [hr, Except.ok.injEq] at h
          subst h
          exact ((ih r' hr).cons y).trans (List.Perm.swap x y ys)

/-- [alg.c.library]/3: `qsort` permutes the array. -/
theorem qsort_perm (compar : Compar ε α α) (l r : List α) (h : qsort compar l = .ok r) :
    r.Perm l := by
  induction l generalizing r with
  | nil => simp [qsort] at h; subst h; exact List.Perm.refl _
  | cons x xs ih =>
    unfold qsort at h
    cases hs : qsort compar xs with
    | error e => simp [hs] at h
    | ok s =>
      simp only [hs] at h
      exact (insertSorted_perm compar x s r h).trans ((ih s hs).cons x)

theorem insertSorted_throws (compar : Compar ε α α) (x : α) (l : List α) (e : ε)
    (h : insertSorted compar x l = .error e) : ∃ y ∈ l, compar x y = .error e := by
  induction l with
  | nil => simp [insertSorted] at h
  | cons y ys ih =>
    unfold insertSorted at h
    cases hc : compar x y with
    | error e' =>
      simp only [hc, Except.error.injEq] at h
      exact ⟨y, by simp, by rw [hc, h]⟩
    | ok c =>
      simp only [hc] at h
      split at h
      · cases h
      · cases hr : insertSorted compar x ys with
        | error e' =>
          simp only [hr, Except.error.injEq] at h
          obtain ⟨z, hz, hz'⟩ := ih (by rw [hr, h])
          exact ⟨z, by simp [hz], hz'⟩
        | ok r' => simp [hr] at h

/-- [alg.c.library]/4 (*Throws*): the only exceptions `qsort` throws are
those thrown by `compar`, called on two elements of the array. -/
theorem qsort_throws (compar : Compar ε α α) (l : List α) (e : ε)
    (h : qsort compar l = .error e) : ∃ a ∈ l, ∃ b ∈ l, compar a b = .error e := by
  induction l with
  | nil => simp [qsort] at h
  | cons x xs ih =>
    unfold qsort at h
    cases hs : qsort compar xs with
    | error e' =>
      simp only [hs, Except.error.injEq] at h
      obtain ⟨a, ha, b, hb, hab⟩ := ih (by rw [hs, h])
      exact ⟨a, by simp [ha], b, by simp [hb], hab⟩
    | ok s =>
      simp only [hs] at h
      obtain ⟨y, hy, hxy⟩ := insertSorted_throws compar x s e h
      have : y ∈ xs := (qsort_perm compar xs s hs).mem_iff.mp hy
      exact ⟨x, by simp, y, by simp [this], hxy⟩

theorem insertSorted_sorted (compar : Compar ε α α) (hc : ComparConsistent compar) (x : α)
    (l r : List α) (hl : l.Pairwise (ComparLE compar)) (h : insertSorted compar x l = .ok r) :
    r.Pairwise (ComparLE compar) := by
  induction l generalizing r with
  | nil => simp [insertSorted] at h; subst h; simp
  | cons y ys ih =>
    have hl' := List.pairwise_cons.mp hl
    unfold insertSorted at h
    cases hxy : compar x y with
    | error e => simp [hxy] at h
    | ok c =>
      simp only [hxy] at h
      split at h
      · rename_i hle
        cases h
        refine List.pairwise_cons.mpr ⟨?_, hl⟩
        intro z hz
        have hxy' : ComparLE compar x y := ⟨c, hxy, hle⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy'
        · exact hc.trans _ _ _ hxy' (hl'.1 z hz)
      · rename_i hgt
        cases hr : insertSorted compar x ys with
        | error e => simp [hr] at h
        | ok r' =>
          simp only [hr, Except.ok.injEq] at h
          subst h
          refine List.pairwise_cons.mpr ⟨?_, ih r' hl'.2 hr⟩
          intro z hz
          have := (insertSorted_perm compar x ys r' hr).mem_iff.mp hz
          rcases List.mem_cons.mp this with rfl | hz'
          · exact hc.total _ _ c hxy (by omega)
          · exact hl'.1 z hz'

/-- [alg.c.library]/3 (ISO C 7.24.6.3): with a consistent comparison
function, whenever the reference `qsort` returns, its result meets the C
postcondition: a permutation of the array in ascending order. -/
theorem qsort_post (compar : Compar ε α α) (hc : ComparConsistent compar) (l r : List α)
    (h : qsort compar l = .ok r) : QsortPost compar l r := by
  refine ⟨qsort_perm compar l r h, ?_⟩
  induction l generalizing r with
  | nil => simp [qsort] at h; subst h; simp
  | cons x xs ih =>
    unfold qsort at h
    cases hs : qsort compar xs with
    | error e => simp [hs] at h
    | ok s =>
      simp only [hs] at h
      exact insertSorted_sorted compar hc x s r (ih s hs) h

/-- [alg.c.library]/3–4: if `compar` never throws on elements of the
array, `qsort` returns normally. -/
theorem qsort_returns (compar : Compar ε α α) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, ∃ c, compar a b = .ok c) : ∃ r, qsort compar l = .ok r := by
  cases hr : qsort compar l with
  | ok r => exact ⟨r, rfl⟩
  | error e =>
    obtain ⟨a, ha, b, hb, hab⟩ := qsort_throws compar l e hr
    obtain ⟨c, hc⟩ := h a ha b hb
    rw [hc] at hab; cases hab

/-! ### Examples -/

/-- The usual three-way comparison of integers; never throws. -/
def intCompar : Compar String Int Int := fun a b => .ok (a - b)

/-- A comparison that throws when it sees the value 13. -/
def unluckyCompar : Compar String Int Int :=
  fun a b => if a = 13 ∨ b = 13 then .error "unlucky" else .ok (a - b)

/-- Project the result of a call for comparison in checks. -/
def exceptToSum : Except ε α → ε ⊕ α
  | .error e => .inl e
  | .ok a => .inr a

#guard exceptToSum (qsort intCompar [3, 1, 2, 5, 4]) = .inr [1, 2, 3, 4, 5]
#guard exceptToSum (qsort intCompar ([] : List Int)) = .inr []
#guard exceptToSum (qsort unluckyCompar [3, 13, 2]) = .inl "unlucky"
#guard exceptToSum (bsearch 4 [1, 2, 4, 8, 16] intCompar) = .inr (some 2)
#guard exceptToSum (bsearch 16 [1, 2, 4, 8, 16] intCompar) = .inr (some 4)
#guard exceptToSum (bsearch 5 [1, 2, 4, 8, 16] intCompar) = .inr none
#guard exceptToSum (bsearch 5 ([] : List Int) intCompar) = .inr none
#guard exceptToSum (bsearch 13 [1, 2, 4] unluckyCompar) = .inl "unlucky"
#guard qsortBehavior false = .undefined

/-- `intCompar` is a consistent comparison function. -/
theorem intCompar_consistent : ComparConsistent intCompar := by
  constructor
  · intro a b c h hc
    simp only [intCompar, Except.ok.injEq] at h
    exact ⟨b - a, rfl, by omega⟩
  · rintro a b c ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    simp only [intCompar, Except.ok.injEq] at hx hy
    exact ⟨a - c, rfl, by omega⟩

end CppStd.Algorithms.Part07

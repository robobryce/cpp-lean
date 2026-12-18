import CppStd.Core
import CppStd.Containers.Part02.Order
import CppStd.Containers.Part02.ListLemmas
import CppStd.Containers.Part02.NodeHandle

/-!
# Associative containers ([associative.reqmts], [associative.reqmts.general])

An associative container is modeled by its abstract state: the elements in
iteration order, the key function, the comparison object (a strict weak order
on keys) and whether the container supports unique keys. Iterators are
positions (`Nat`), `end()` is the length of the element sequence. Every
operation of the summary table ([associative.reqmts.general]/8) is given as a
function on this state together with its specification; the container invariant
(elements are in key order, and keys are unique for unique-key containers) is
stated and shown to be preserved where tractable.
-/

namespace CppStd.Containers.Part02

open List
open firstIdx

variable {κ V : Type}

/-- An element given by position is a member. -/
theorem mem_of_getElem? {V : Type} {l : List V} {i : Nat} {v : V} (h : l[i]? = some v) : v ∈ l := by
  rw [List.getElem?_eq_some_iff] at h
  exact h.choose_spec ▸ List.getElem_mem (α := V) (l := l) (n := i) h.choose

/-- A member is given by some position. -/
theorem getElem?_of_mem {V : Type} {l : List V} {v : V} (h : v ∈ l) : ∃ i : Nat, l[i]? = some v :=
  (List.mem_iff_getElem? : v ∈ l ↔ ∃ i : Nat, l[i]? = some v).mp h

/-- The abstract state of an associative container (`X`, `a` in the notation
table of [associative.reqmts.general]/7). -/
structure AssocContainer (κ V : Type) where
  /-- The elements, in iteration order. -/
  elems : List V
  /-- `X::key_type` extraction (`key_type` and `value_type` are parameters of
  the model; for `set` the key is the value, for `map` it is `pair::first`). -/
  key : V → κ
  /-- The comparison object, `key_comp()`: a strict weak order on keys
  ([associative.reqmts.general]/2). -/
  ord : StrictWeakOrder κ
  /-- Whether the container supports unique keys ([associative.reqmts.general]/4). -/
  unique : Bool

/-- The comparison object of `a` (`a.key_comp()`, [associative.reqmts.general]/13). -/
def AssocContainer.comp (a : AssocContainer κ V) : κ → κ → Bool := a.ord.comp

/-- `value_comp()(x, y)` ([associative.reqmts.general]/14): the comparison
object applied to the keys of the elements. -/
def AssocContainer.valueComp (a : AssocContainer κ V) (x y : V) : Bool :=
  a.comp (a.key x) (a.key y)

/-- The element at position `i`, if in range (`a.begin() + i`, `*it`). -/
def AssocContainer.at? (a : AssocContainer κ V) (i : Nat) : Option V := a.elems[i]?

/-- Whether the key of `v` is equivalent to `k`
([associative.reqmts.general]/3: `comp(k1, k2) == false && comp(k2, k1) == false`). -/
def AssocContainer.keyEqb (a : AssocContainer κ V) (k : κ) (v : V) : Bool :=
  a.ord.equivb k (a.key v)

/-- Whether `v` is less than `k` under the comparison object. -/
def AssocContainer.ltKey (a : AssocContainer κ V) (k : κ) (v : V) : Bool := a.comp (a.key v) k

/-- The elements are in key order: no element is less than an earlier element
under `value_comp` ([associative.reqmts.general]/23: for `i` before `j`,
`value_comp(*j, *i) == false`). -/
def AssocContainer.InOrder (a : AssocContainer κ V) : Prop :=
  ∀ i j : Nat, i < j → j < a.elems.length → ∀ x y,
    a.elems[i]? = some x → a.elems[j]? = some y → a.valueComp y x = false

/-- For unique-key containers, no two elements have equivalent keys
([associative.reqmts.general]/4: at most one element for each key). -/
def AssocContainer.UniqueKeys (a : AssocContainer κ V) : Prop :=
  ∀ i j : Nat, i < j → j < a.elems.length → ∀ x y,
    a.elems[i]? = some x → a.elems[j]? = some y → ¬ a.ord.Equiv (a.key x) (a.key y)

/-- The container invariant. -/
def AssocContainer.Valid (a : AssocContainer κ V) : Prop :=
  a.InOrder ∧ (a.unique = true → a.UniqueKeys)

/-! ### Lookup operations -/

/-- `b.find(k)` ([associative.reqmts.general]/40): the first element whose
key is equivalent to `k`, or `end()`. -/
def AssocContainer.find (a : AssocContainer κ V) (k : κ) : Nat :=
  firstIdx (a.keyEqb k) a.elems

/-- `b.count(k)` ([associative.reqmts.general]/42): the number of elements with
keys equivalent to `k`. -/
def AssocContainer.count (a : AssocContainer κ V) (k : κ) : Nat :=
  (a.elems.filter (a.keyEqb k)).length

/-- `b.contains(k)` ([associative.reqmts.general]/44): `true` iff `find(k)`
is not `end()`. -/
def AssocContainer.contains (a : AssocContainer κ V) (k : κ) : Bool :=
  a.find k < a.elems.length

/-- `b.lower_bound(k)` ([associative.reqmts.general]/46): the first element
whose key is not less than `k`. -/
def AssocContainer.lower_bound (a : AssocContainer κ V) (k : κ) : Nat :=
  firstIdx (fun v => !a.comp (a.key v) k) a.elems

/-- `b.upper_bound(k)` ([associative.reqmts.general]/48): the first element
whose key is greater than `k`. -/
def AssocContainer.upper_bound (a : AssocContainer κ V) (k : κ) : Nat :=
  firstIdx (fun v => a.comp k (a.key v)) a.elems

/-- `b.equal_range(k)` ([associative.reqmts.general]/50): equivalent to
`make_pair(lower_bound(k), upper_bound(k))`. -/
def AssocContainer.equal_range (a : AssocContainer κ V) (k : κ) : Nat × Nat :=
  (a.lower_bound k, a.upper_bound k)

/-- [associative.reqmts.general]/40: `find` returns an element whose key is
equivalent to `k`, when it does not return `end()`. -/
theorem AssocContainer.find_returns (a : AssocContainer κ V) (k : κ) (h : a.find k < a.elems.length) :
    ∃ v, a.elems[a.find k]? = some v ∧ a.keyEqb k v = true := by
  obtain ⟨v, hv, hk⟩ := firstIdx.found' _ _ h
  exact ⟨v, hv, hk⟩

/-- Elements before `find(k)` do not have keys equivalent to `k`, so the
returned element is the first one. -/
theorem AssocContainer.find_before (a : AssocContainer κ V) (k : κ) (j : Nat) (v : V)
    (h : j < a.find k) (hv : a.elems[j]? = some v) : a.keyEqb k v = false :=
  firstIdx.before _ _ _ _ h hv

/-- `count(k)` is positive exactly when `contains(k)` is true. -/
theorem AssocContainer.count_pos_iff_contains (a : AssocContainer κ V) (k : κ) :
    0 < a.count k ↔ a.contains k = true := by
  constructor
  · intro h
    have h' : 0 < (a.elems.filter (a.keyEqb k)).length := h
    match hl : a.elems.filter (a.keyEqb k) with
    | [] => rw [hl] at h'; simp at h'
    | x :: t =>
        rw [hl] at h'
        have hx : x ∈ a.elems.filter (a.keyEqb k) := hl ▸ (List.mem_cons_self : x ∈ x :: t)
        have hx := List.mem_filter.mp hx
        obtain ⟨i, hi⟩ := getElem?_of_mem hx.1
        have := firstIdx.of_some (a.keyEqb k) _ _ _ hi hx.2
        have hi' : i < a.elems.length := (List.getElem?_eq_some_iff.mp hi).choose
        simp only [contains]
        exact decide_eq_true (p := a.find k < a.elems.length) (Nat.lt_of_le_of_lt this hi')
  · intro h
    obtain ⟨v, hv, hk⟩ := a.find_returns k (by simpa [contains] using h)
    have : v ∈ a.elems.filter (a.keyEqb k) := List.mem_filter.mpr ⟨mem_of_getElem? hv, hk⟩
    exact List.length_pos_of_mem this

/-- `contains(k)` is `true` exactly when some element has a key equivalent to `k`. -/
theorem AssocContainer.contains_iff (a : AssocContainer κ V) (k : κ) :
    a.contains k = true ↔ ∃ v, v ∈ a.elems ∧ a.keyEqb k v = true := by
  constructor
  · intro h
    obtain ⟨v, hv, hk⟩ := a.find_returns k (by simpa [contains] using h)
    exact ⟨v, mem_of_getElem? hv, hk⟩
  · intro ⟨v, hv, hk⟩
    obtain ⟨i, hi⟩ := getElem?_of_mem hv
    have := firstIdx.of_some _ _ _ _ hi hk
    have hi' : i < a.elems.length := (List.getElem?_eq_some_iff.mp hi).choose
    simp only [contains]
    exact decide_eq_true (p := a.find k < a.elems.length) (Nat.lt_of_le_of_lt this hi')

/-- `lower_bound` and `upper_bound` are positions in `a` or `end()`. -/
theorem AssocContainer.bounds_le_length (a : AssocContainer κ V) (k : κ) :
    a.lower_bound k ≤ a.elems.length ∧ a.upper_bound k ≤ a.elems.length :=
  ⟨firstIdx.le_length _ _, firstIdx.le_length _ _⟩

/-- The element at `lower_bound(k)`, when any, has a key not less than `k`. -/
theorem AssocContainer.lower_bound_found (a : AssocContainer κ V) (k : κ) (v : V)
    (h : a.elems[a.lower_bound k]? = some v) : a.comp (a.key v) k = false := by
  simp only [lower_bound] at h
  simpa using firstIdx.found (fun v => !a.comp (a.key v) k) _ _ h

/-- The element at `upper_bound(k)`, when any, has a key greater than `k`. -/
theorem AssocContainer.upper_bound_found (a : AssocContainer κ V) (k : κ) (v : V)
    (h : a.elems[a.upper_bound k]? = some v) : a.comp k (a.key v) = true := by
  simp only [upper_bound] at h
  exact firstIdx.found (fun v => a.comp k (a.key v)) _ _ h

/-- Elements before `lower_bound(k)` have keys less than `k`. -/
theorem AssocContainer.lower_bound_before (a : AssocContainer κ V) (k : κ) (j : Nat) (v : V)
    (h : j < a.lower_bound k) (hv : a.elems[j]? = some v) : a.comp (a.key v) k = true := by
  simp only [lower_bound] at h
  have := firstIdx.before (fun v => !a.comp (a.key v) k) _ _ _ h hv
  cases hb : a.comp (a.key v) k with
  | true => rfl
  | false => rw [hb] at this; simp at this

/-- Elements before `upper_bound(k)` have keys not greater than `k`. -/
theorem AssocContainer.upper_bound_before (a : AssocContainer κ V) (k : κ) (j : Nat) (v : V)
    (h : j < a.upper_bound k) (hv : a.elems[j]? = some v) : a.comp k (a.key v) = false := by
  simp only [upper_bound] at h
  exact firstIdx.before (fun v => a.comp k (a.key v)) _ _ _ h hv

/-- In an ordered container every element at or after `upper_bound(k)` has a
key greater than `k`: the equivalent range ends at `upper_bound`. -/
theorem AssocContainer.upper_bound_after (a : AssocContainer κ V) (h : a.InOrder) (k : κ)
    (hp : a.upper_bound k < a.elems.length) (j : Nat) (hj : a.upper_bound k ≤ j)
    (hj' : j < a.elems.length) (v : V) (hv : a.elems[j]? = some v) :
    a.comp k (a.key v) = true := by
  simp only [upper_bound] at hp hj ⊢
  obtain ⟨p, hpv, hpk⟩ := firstIdx.found' (fun v => a.comp k (a.key v)) _ hp
  cases hb : a.comp k (a.key v) with
  | true => rfl
  | false =>
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · -- `v` is equivalent to `k`, `p` is above `k`, so `v` is below `p`: contradicts order.
        have hvk : a.comp (a.key v) k = false := by
          cases hx : a.comp (a.key v) k with
          | true =>
              exfalso
              have ht := a.ord.trans (a.key v) k (a.key p) hx hpk
              have ho := h _ _ hlt hj' p v hpv hv
              simp only [valueComp, AssocContainer.comp] at ho
              rw [ho] at ht
              simp at ht
          | false => rfl
        have hlt' := a.ord.comp_of_equiv_left (a := k) (b := a.key p) (c := a.key v) hpk ⟨hb, hvk⟩
        have ho := h _ _ hlt hj' p v hpv hv
        simp only [valueComp, AssocContainer.comp] at ho
        rw [ho] at hlt'
        simp at hlt'
      · -- `v` is the element at `upper_bound`, whose key is above `k`.
        subst heq
        rw [hpv] at hv
        cases hv
        exact absurd hpk (by rw [hb]; simp)

/-! ### Insertion -/

/-- Inserting `v` at position `p` preserves the key order provided every
element before `p` is not greater than `v` and every element at or after `p`
is not less than `v`. -/
theorem insertAt_inOrder (a : AssocContainer κ V) (h : a.InOrder) (p : Nat) (hp : p ≤ a.elems.length)
    (v : V) (hb : ∀ j x, j < p → a.elems[j]? = some x → a.comp (a.key v) (a.key x) = false)
    (ha : ∀ j x, p ≤ j → j < a.elems.length → a.elems[j]? = some x → a.comp (a.key x) (a.key v) = false) :
    ∀ i j : Nat, i < j → j < (insertAt p v a.elems).length → ∀ x y,
      (insertAt p v a.elems)[i]? = some x → (insertAt p v a.elems)[j]? = some y → a.valueComp y x = false := by
  intro i j hij hjl x y hx hy
  have hl : (insertAt p v a.elems).length = a.elems.length + 1 := insertAt.length p v a.elems
  have hpv : (insertAt p v a.elems)[p]? = some v := insertAt.at_pos p v a.elems hp
  have hjl' : j < a.elems.length + 1 := by rw [← hl]; exact hjl
  rcases Nat.lt_or_ge i p with hip | hip
  · -- i < p
    rw [insertAt.before p v a.elems i hp hip] at hx
    rcases Nat.lt_or_ge j p with hjp | hjp
    · rw [insertAt.before p v a.elems j hp hjp] at hy
      exact h i j hij (by omega) x y hx hy
    · rcases Nat.lt_or_eq_of_le hjp with hjp | hjp
      · rw [insertAt.after p v a.elems j hjp] at hy
        exact h i (j - 1) (by omega) (by omega) x y hx hy
      · subst hjp
        rw [hpv] at hy
        cases hy
        exact hb i x hip hx
  · -- p ≤ i, hence p < j
    have hpj : p < j := Nat.lt_of_le_of_lt hip hij
    rw [insertAt.after p v a.elems j hpj] at hy
    rcases Nat.lt_or_eq_of_le hip with hip | hip
    · rw [insertAt.after p v a.elems i hip] at hx
      exact h (i - 1) (j - 1) (by omega) (by omega) x y hx hy
    · subst hip
      rw [hpv] at hx
      cases hx
      exact ha (j - 1) y (by omega) (by omega) hy

/-- `a_eq.insert(t)` and the unique-key insertion position
([associative.reqmts.general]/19, /20): the element is inserted at the end of
the equivalent range (`upper_bound`). -/
def AssocContainer.insertEquiv (a : AssocContainer κ V) (v : V) : Nat × AssocContainer κ V :=
  (a.upper_bound (a.key v), { a with elems := insertAt (a.upper_bound (a.key v)) v a.elems })

/-- `a_uniq.insert(t)` ([associative.reqmts.general]/19): if the container
already has an element with an equivalent key, nothing is inserted and the
node holds that element; otherwise the element is inserted and the node is
empty. -/
def AssocContainer.insertUnique (a : AssocContainer κ V) (v : V) :
    InsertReturnType Nat (NodeHandle Unit V) × AssocContainer κ V :=
  if a.contains (a.key v) then
    let p := a.find (a.key v)
    (⟨p, false, match a.at? p with | some x => NodeHandle.own () x | none => NodeHandle.empty⟩, a)
  else
    let r := a.insertEquiv v
    (⟨r.1, true, NodeHandle.empty⟩, r.2)

/-- The hint `p` lies in the equivalent range of the key of `v`: the element
is inserted as close as possible to the position just prior to `p`. -/
def AssocContainer.hintInRange (a : AssocContainer κ V) (p : Nat) (v : V) : Prop :=
  a.lower_bound (a.key v) ≤ p ∧ p ≤ a.upper_bound (a.key v)

/-- `a.insert(p, t)` ([associative.reqmts.general]/21): inserts `t` if and only
if no element with an equivalent key exists (unique keys), as close as possible
to the position just prior to `p` when the hint lies in the equivalent range;
otherwise as `insert(t)`. The returned iterator points to the element with
key equivalent to the key of `t`. -/
def AssocContainer.insertHint (a : AssocContainer κ V) (p : Nat) (v : V) : Nat × AssocContainer κ V :=
  if a.lower_bound (a.key v) ≤ p && p ≤ a.upper_bound (a.key v) then
    if a.unique = true then
      if a.contains (a.key v) then (a.find (a.key v), a)
      else (p, { a with elems := insertAt p v a.elems })
    else (p, { a with elems := insertAt p v a.elems })
  else if a.unique = true then ((a.insertUnique v).1.position, (a.insertUnique v).2)
  else a.insertEquiv v

/-- `a_uniq.emplace(args)`, `a_eq.emplace(args)` ([associative.reqmts.general]/16, /17):
`emplace` constructs the value from `args` and inserts it like `insert`. -/
def AssocContainer.emplace (a : AssocContainer κ V) (f : α → V) (args : α) :
    InsertReturnType Nat (NodeHandle Unit V) × AssocContainer κ V :=
  if a.unique = true then a.insertUnique (f args)
  else
    let r := a.insertEquiv (f args)
    (⟨r.1, true, NodeHandle.empty⟩, r.2)

/-- `a.emplace_hint(p, args)` ([associative.reqmts.general]/18). -/
def AssocContainer.emplaceHint (a : AssocContainer κ V) (p : Nat) (f : α → V) (args : α) :
    Nat × AssocContainer κ V :=
  a.insertHint p (f args)

/-- `a.insert(i, j)`, `a.insert_range(rg)`, `a.insert(il)`
([associative.reqmts.general]/22–/24): each element of the range is inserted
in turn; the complexity is `N log(size + N)` (linearithmic), see
[associative.reqmts.general]/23. -/
def AssocContainer.insertRange (a : AssocContainer κ V) (l : List V) : AssocContainer κ V :=
  l.foldl (fun acc v => if acc.unique = true then (acc.insertUnique v).2 else (acc.insertEquiv v).2) a

/-- The position returned by `a_eq.insert(t)` is the end of the equivalent
range of the key. -/
theorem AssocContainer.insertEquiv_pos (a : AssocContainer κ V) (v : V) :
    (a.insertEquiv v).1 = a.upper_bound (a.key v) := rfl

/-- Insertion increases the size by one. -/
theorem AssocContainer.insertEquiv_length (a : AssocContainer κ V) (v : V) :
    ((a.insertEquiv v).2).elems.length = a.elems.length + 1 := by
  simp only [insertEquiv]
  exact insertAt.length _ _ _

/-- The inserted element is at the returned position. -/
theorem AssocContainer.insertEquiv_at (a : AssocContainer κ V) (v : V) :
    ((a.insertEquiv v).2).elems[(a.insertEquiv v).1]? = some v := by
  simp only [insertEquiv]
  exact insertAt.at_pos _ _ _ (firstIdx.le_length _ _)

/-- Insertion into an ordered container keeps the order. -/
theorem AssocContainer.insertEquiv_inOrder (a : AssocContainer κ V) (h : a.InOrder) (v : V) :
    (a.insertEquiv v).2.InOrder := by
  refine insertAt_inOrder a h _ (firstIdx.le_length _ _) v ?_ ?_
  · intro j x hj hx
    exact a.upper_bound_before (a.key v) j x hj hx
  · intro j x hj hj' hx
    have hp : a.upper_bound (a.key v) < a.elems.length := Nat.lt_of_le_of_lt hj hj'
    exact a.ord.asym (a.upper_bound_after h (a.key v) hp j hj hj' x hx)

/-- Unique-key insertion: when the key is not present, the element is inserted
(`inserted == true`, the node is empty) and the order is kept. -/
theorem AssocContainer.insertUnique_new (a : AssocContainer κ V) (h : a.InOrder) (v : V)
    (hnc : a.contains (a.key v) = false) :
    (a.insertUnique v).1.inserted = true ∧ (a.insertUnique v).1.node = NodeHandle.empty ∧
      ((a.insertUnique v).2).elems.length = a.elems.length + 1 ∧ (a.insertUnique v).2.InOrder := by
  rw [insertUnique, hnc, if_neg (by simp)]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show ((a.insertEquiv v).2).elems.length = a.elems.length + 1
    exact insertEquiv_length a v
  · exact insertEquiv_inOrder a h v

/-- Unique-key insertion: when an equivalent key is present, nothing is
inserted (`inserted == false`), the position is `find(k)` and the container
is unchanged. -/
theorem AssocContainer.insertUnique_present (a : AssocContainer κ V) (v : V)
    (hc : a.contains (a.key v) = true) :
    (a.insertUnique v).1.inserted = false ∧ (a.insertUnique v).1.position = a.find (a.key v) ∧
      (a.insertUnique v).2.elems = a.elems := by
  rw [insertUnique, hc, if_pos rfl]
  simp

/-! ### Erasure, extraction and merge -/

/-- `a.erase(k)` ([associative.reqmts.general]/31): erases all elements with
keys equivalent to `k`; returns the number erased. -/
def AssocContainer.eraseKey (a : AssocContainer κ V) (k : κ) : Nat × AssocContainer κ V :=
  (a.count k, { a with elems := a.elems.filter (fun x => !a.keyEqb k x) })

/-- `a.erase(q)` ([associative.reqmts.general]/33): erases the element at `q`
and returns an iterator to the following element. -/
def AssocContainer.erasePos (a : AssocContainer κ V) (q : Nat) : Nat × AssocContainer κ V :=
  (q, { a with elems := eraseAt q a.elems })

/-- `a.erase(q1, q2)` ([associative.reqmts.general]/34): erases the range and returns `q1`. -/
def AssocContainer.eraseIterators (a : AssocContainer κ V) (q1 q2 : Nat) : Nat × AssocContainer κ V :=
  (q1, { a with elems := eraseRange q1 q2 a.elems })

/-- `a.clear()` ([associative.reqmts.general]/35): empties the container. -/
def AssocContainer.clear (a : AssocContainer κ V) : AssocContainer κ V := { a with elems := [] }

/-- `a.extract(k)` ([associative.reqmts.general]/28): removes the element with
key equivalent to `k` (if any) and returns it in a node handle. -/
def AssocContainer.extractKey (a : AssocContainer κ V) (k : κ) : NodeHandle Unit V × AssocContainer κ V :=
  match h : a.contains k with
  | true => (NodeHandle.own () (a.elems[a.find k]'(by simpa [contains] using h)), (a.erasePos (a.find k)).2)
  | false => (NodeHandle.empty, a)

/-- `a.extract(q)` ([associative.reqmts.general]/30): removes the element at
`q` and returns it in a node handle. -/
def AssocContainer.extractPos (a : AssocContainer κ V) (q : Nat) : NodeHandle Unit V × AssocContainer κ V :=
  match a.at? q with
  | some x => (NodeHandle.own () x, (a.erasePos q).2)
  | none => (NodeHandle.empty, a)

/-- `a.merge(a2)` ([associative.reqmts.general]/29): each element of `a2` is
transferred into `a` unless `a` already has an element with an equivalent key
(unique keys); the remaining elements stay in `a2`. -/
def AssocContainer.merge (a a2 : AssocContainer κ V) : AssocContainer κ V × AssocContainer κ V :=
  if a.unique = true then
    (a.insertRange (a2.elems.filter (fun v => !a.contains (a.key v))),
     { a2 with elems := a2.elems.filter (fun v => a.contains (a.key v)) })
  else (a.insertRange a2.elems, { a2 with elems := [] })

/-- The number of elements kept and removed by a Boolean test adds up to the
length of the sequence. -/
theorem filter_length_add {V : Type} (p : V → Bool) : ∀ l : List V,
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.filter_cons]
      cases px : p x with
      | true => simp [px]; omega
      | false => simp [px]; omega

/-- `a.erase(k)` removes `count(k)` elements. -/
theorem AssocContainer.eraseKey_length (a : AssocContainer κ V) (k : κ) :
    ((a.eraseKey k).2).elems.length + a.count k = a.elems.length := by
  simp only [eraseKey, count]
  rw [Nat.add_comm]
  exact filter_length_add (a.keyEqb k) a.elems

/-- The elements kept by `a.erase(k)` are exactly those whose keys are not
equivalent to `k`. -/
theorem AssocContainer.eraseKey_elems (a : AssocContainer κ V) (k : κ) :
    ((a.eraseKey k).2).elems = a.elems.filter (fun x => !a.keyEqb k x) := rfl

/-- `a.erase(q)` shortens the container by one when `q` is dereferenceable. -/
theorem AssocContainer.erasePos_length (a : AssocContainer κ V) (q : Nat) (hq : q < a.elems.length) :
    ((a.erasePos q).2).elems.length = a.elems.length - 1 := by
  simp only [erasePos]
  exact eraseAt.length_lt q a.elems hq

/-- `a.erase(q)` returns `q`, the position of the element following the erased one. -/
theorem AssocContainer.erasePos_pos (a : AssocContainer κ V) (q : Nat) : (a.erasePos q).1 = q := rfl

/-- `a.clear()` leaves no elements. -/
theorem AssocContainer.clear_length (a : AssocContainer κ V) : (a.clear).elems = [] := rfl

/-- `a.extract(q)` yields the element at `q` and removes it. -/
theorem AssocContainer.extractPos_spec (a : AssocContainer κ V) (q : Nat) (x : V) (hx : a.at? q = some x) :
    (a.extractPos q).1.ptr = some x ∧ ((a.extractPos q).2).elems = (a.erasePos q).2.elems := by
  simp [extractPos, hx, NodeHandle.own_ptr]

/-- `a.extract(k)` yields an empty node when no element has an equivalent key. -/
theorem AssocContainer.extractKey_absent (a : AssocContainer κ V) (k : κ) (h : a.contains k = false) :
    (a.extractKey k).1 = NodeHandle.empty ∧ (a.extractKey k).2.elems = a.elems := by
  rw [extractKey]
  split
  · next heq => exact absurd heq (by rw [h]; simp)
  · exact ⟨rfl, rfl⟩

/-! ### Construction -/

/-- `X(i, j)`, `X(i, j, c)`, `X(from_range, rg)`, `X(from_range, rg, c)`
([associative.reqmts.general]/3–/6): constructs an empty container with the
comparison object and inserts the range. Complexity: `N log(N)` (`N` is the
distance from `i` to `j`), linear in `N` if the range is already sorted. -/
def AssocContainer.ofRange (key : V → κ) (ord : StrictWeakOrder κ) (unique : Bool) (l : List V) :
    AssocContainer κ V :=
  ({ elems := [], key := key, ord := ord, unique := unique } : AssocContainer κ V).insertRange l

/-- `X(il)`, `X(il, c)`: construction from an `initializer_list`. -/
def AssocContainer.ofInitializerList (key : V → κ) (ord : StrictWeakOrder κ) (unique : Bool) (il : List V) :
    AssocContainer κ V := AssocContainer.ofRange key ord unique il

/-- `a = il` ([associative.reqmts.general]/7): assigns the elements of `il` to
`a`, replacing its elements. -/
def AssocContainer.assignList (a : AssocContainer κ V) (il : List V) : AssocContainer κ V :=
  a.clear.insertRange il

/-- `a = il` yields exactly the construction from `il`. -/
theorem AssocContainer.assignList_eq (a : AssocContainer κ V) (il : List V) :
    a.assignList il = AssocContainer.ofRange a.key a.ord a.unique il := by
  unfold AssocContainer.assignList AssocContainer.clear AssocContainer.ofRange
  rfl

/-- The empty container is ordered. -/
theorem AssocContainer.empty_inOrder (key : V → κ) (ord : StrictWeakOrder κ) (unique : Bool) :
    ({ elems := [], key := key, ord := ord, unique := unique } : AssocContainer κ V).InOrder := by
  intro i j hij hjl
  simp at hjl

/-- Unique-key insertion keeps the order. -/
theorem AssocContainer.insertUnique_inOrder (a : AssocContainer κ V) (h : a.InOrder) (v : V) :
    (a.insertUnique v).2.InOrder := by
  rw [insertUnique]
  split
  · exact h
  · exact insertEquiv_inOrder a h v

/-- Inserting at `p` preserves uniqueness of keys provided no element has a
key equivalent to the inserted one. -/
theorem insertAt_uniqueKeys (a : AssocContainer κ V) (h : a.UniqueKeys) (p : Nat) (hp : p ≤ a.elems.length)
    (v : V) (hv : ∀ j x, j < a.elems.length → a.elems[j]? = some x → ¬ a.ord.Equiv (a.key v) (a.key x)) :
    ∀ i j : Nat, i < j → j < (insertAt p v a.elems).length → ∀ x y,
      (insertAt p v a.elems)[i]? = some x → (insertAt p v a.elems)[j]? = some y →
      ¬ a.ord.Equiv (a.key x) (a.key y) := by
  intro i j hij hjl x y hx hy
  have hl : (insertAt p v a.elems).length = a.elems.length + 1 := insertAt.length p v a.elems
  have hpv : (insertAt p v a.elems)[p]? = some v := insertAt.at_pos p v a.elems hp
  have hjl' : j < a.elems.length + 1 := by rw [← hl]; exact hjl
  rcases Nat.lt_or_ge i p with hip | hip
  · rw [insertAt.before p v a.elems i hp hip] at hx
    rcases Nat.lt_or_ge j p with hjp | hjp
    · rw [insertAt.before p v a.elems j hp hjp] at hy
      exact h i j hij (by omega) x y hx hy
    · rcases Nat.lt_or_eq_of_le hjp with hjp | hjp
      · rw [insertAt.after p v a.elems j hjp] at hy
        exact h i (j - 1) (by omega) (by omega) x y hx hy
      · subst hjp
        rw [hpv] at hy
        cases hy
        exact fun e => hv i x (by omega) hx e.symm
  · have hpj : p < j := Nat.lt_of_le_of_lt hip hij
    rw [insertAt.after p v a.elems j hpj] at hy
    rcases Nat.lt_or_eq_of_le hip with hip | hip
    · rw [insertAt.after p v a.elems i hip] at hx
      exact h (i - 1) (j - 1) (by omega) (by omega) x y hx hy
    · subst hip
      rw [hpv] at hx
      cases hx
      exact hv (j - 1) y (by omega) hy

/-- When no element has an equivalent key, every element's key is not
equivalent to `k`. -/
theorem AssocContainer.keyEqb_false_of_find_length (a : AssocContainer κ V) (k : κ)
    (hl : a.find k = a.elems.length) (j : Nat) (x : V) (hj : j < a.elems.length)
    (hx : a.elems[j]? = some x) : a.keyEqb k x = false := by
  cases hb : a.keyEqb k x with
  | true =>
      have := firstIdx.of_some (a.keyEqb k) _ _ _ hx hb
      change a.find k ≤ j at this
      rw [hl] at this
      omega
  | false => rfl

/-- When no equivalent key is present, unique-key insertion is exactly
`insert(t)` for equivalent-key containers. -/
theorem AssocContainer.insertUnique_eq_insertEquiv (a : AssocContainer κ V) (v : V)
    (hnc : a.contains (a.key v) = false) : (a.insertUnique v).2 = (a.insertEquiv v).2 := by
  rw [insertUnique, hnc]
  rfl

/-- Unique-key insertion preserves the container invariant. -/
theorem AssocContainer.insertUnique_valid (a : AssocContainer κ V) (h : a.Valid) (v : V) :
    (a.insertUnique v).2.Valid := by
  rw [insertUnique]
  split
  · exact h
  · next hnc =>
      have hnc0 : a.contains (a.key v) = false := by
        cases hb : a.contains (a.key v) with
        | true => exact absurd hb hnc
        | false => rfl
      show ((a.insertEquiv v).2).Valid
      refine ⟨insertEquiv_inOrder a h.1 v, ?_⟩
      have hnc' : ¬ (a.find (a.key v) < a.elems.length) := by
        simpa [contains, decide_eq_false_iff_not] using hnc0
      have hl : a.find (a.key v) = a.elems.length :=
        Nat.le_antisymm (firstIdx.le_length _ _) (Nat.le_of_not_lt hnc')
      cases hu : a.unique with
      | false => intro h'; exact absurd (show a.unique = true from h') (by rw [hu]; simp)
      | true =>
          intro _
          refine insertAt_uniqueKeys a (h.2 hu) (a.upper_bound (a.key v)) (firstIdx.le_length _ _) v ?_
          intro j x hj hx e
          have hk := a.keyEqb_false_of_find_length (a.key v) hl j x hj hx
          simp only [keyEqb] at hk
          rw [a.ord.equivb_iff.mpr e] at hk
          simp at hk

/-- Inserting a range preserves the container invariant. -/
theorem AssocContainer.insertRange_valid (a : AssocContainer κ V) (h : a.Valid) :
    ∀ l : List V, (a.insertRange l).Valid := by
  intro l
  induction l generalizing a with
  | nil => exact h
  | cons v l ih =>
      simp only [insertRange, List.foldl_cons]
      refine ih _ ?_
      split
      · exact insertUnique_valid _ h v
      · next hu' =>
          refine ⟨insertEquiv_inOrder _ h.1 v, ?_⟩
          intro hu
          rw [show ((a.insertEquiv v).2).unique = a.unique from rfl] at hu
          rw [show a.unique = false from Bool.eq_false_iff.mpr hu'] at hu
          exact absurd hu (by simp)

/-- Inserting a range preserves the key order. -/
theorem AssocContainer.insertRange_inOrder (a : AssocContainer κ V) (h : a.InOrder) :
    ∀ l : List V, (a.insertRange l).InOrder := by
  intro l
  induction l generalizing a with
  | nil => exact h
  | cons v l ih =>
    simp only [insertRange, List.foldl_cons]
    refine ih _ ?_
    split
    · exact insertUnique_inOrder _ h v
    · exact insertEquiv_inOrder _ h v

/-- Constructing from a range preserves the key order. -/
theorem AssocContainer.ofRange_inOrder (key : V → κ) (ord : StrictWeakOrder κ) (unique : Bool) (l : List V) :
    (AssocContainer.ofRange key ord unique l).InOrder :=
  AssocContainer.insertRange_inOrder _ (AssocContainer.empty_inOrder key ord unique) l

/-- Constructing from a range yields a valid container. -/
theorem AssocContainer.ofRange_valid (key : V → κ) (ord : StrictWeakOrder κ) (unique : Bool) (l : List V) :
    (AssocContainer.ofRange key ord unique l).Valid := by
  refine ⟨AssocContainer.ofRange_inOrder key ord unique l, ?_⟩
  have hv : ({ elems := [], key := key, ord := ord, unique := unique } : AssocContainer κ V).Valid :=
    ⟨AssocContainer.empty_inOrder key ord unique, fun _ i j hij hjl => by simp at hjl⟩
  intro hu
  exact (AssocContainer.insertRange_valid _ hv l).2 hu

end CppStd.Containers.Part02

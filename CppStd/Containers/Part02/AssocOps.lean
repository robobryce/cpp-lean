import CppStd.Core
import CppStd.Containers.Part02.Order
import CppStd.Containers.Part02.ListLemmas
import CppStd.Containers.Part02.NodeHandle
import CppStd.Containers.Part02.Assoc

/-!
# Further operations of associative containers ([associative.reqmts.general])

The remaining expressions of the summary table: construction with a comparison
object, insertion of node handles and of initializer lists, the hint
overloads, the result types (`iterator` or `const_iterator`), the
heterogeneous (`a_tran`) overloads, the effect of `erase` and `clear` on the
container invariant, and the complexity column as data.
-/

namespace CppStd.Containers.Part02

open List firstIdx

variable {κ V : Type}

/-! ### Construction with a comparison object ([associative.reqmts.general]/3, /4) -/

/-- `X(c)`: constructs an empty container using a copy of `c` as the
comparison object. -/
def AssocContainer.emptyWith (c : StrictWeakOrder κ) (key : V → κ) (unique : Bool) : AssocContainer κ V :=
  ⟨[], key, c, unique⟩

/-- [associative.reqmts.general]/3, /4: the container is empty and uses `c`
as comparison object. -/
theorem AssocContainer.emptyWith_spec (c : StrictWeakOrder κ) (key : V → κ) (unique : Bool) :
    (AssocContainer.emptyWith c key unique).elems = [] ∧
      (AssocContainer.emptyWith c key unique).comp = c.comp ∧ (AssocContainer.emptyWith c key unique).Valid :=
  ⟨rfl, rfl, ⟨AssocContainer.empty_inOrder key c unique, fun _ i j hij hjl => absurd hjl (by simp [AssocContainer.emptyWith])⟩⟩

/-- `X()` and `X u = X();`: an empty container with a default comparison
object (a parameter of the model, `defaultCompare`). -/
def AssocContainer.emptyDefault (defaultCompare : StrictWeakOrder κ) (key : V → κ) (unique : Bool) :
    AssocContainer κ V := AssocContainer.emptyWith defaultCompare key unique

theorem AssocContainer.emptyDefault_spec (defaultCompare : StrictWeakOrder κ) (key : V → κ) (unique : Bool) :
    (AssocContainer.emptyDefault defaultCompare key unique).elems = [] ∧
      (AssocContainer.emptyDefault defaultCompare key unique).comp = defaultCompare.comp ∧
      (AssocContainer.emptyDefault defaultCompare key unique).Valid :=
  AssocContainer.emptyWith_spec defaultCompare key unique

/-- `X(i, j, c)` and `X(from_range, rg, c)`: an empty container with `c` into
which the range is inserted. -/
def AssocContainer.ofRangeWith (c : StrictWeakOrder κ) (key : V → κ) (unique : Bool) (l : List V) :
    AssocContainer κ V := (AssocContainer.emptyWith c key unique).insertRange l

theorem AssocContainer.ofRangeWith_eq (c : StrictWeakOrder κ) (key : V → κ) (unique : Bool) (l : List V) :
    AssocContainer.ofRangeWith c key unique l = AssocContainer.ofRange key c unique l := rfl

/-! ### Insertion of initializer lists and node handles -/

/-- `a.insert(il)` ([associative.reqmts.general]/24): inserts the elements of
the initializer list. -/
def AssocContainer.insertList (a : AssocContainer κ V) (il : List V) : AssocContainer κ V := a.insertRange il

theorem AssocContainer.insertList_eq (a : AssocContainer κ V) (il : List V) :
    a.insertList il = a.insertRange il := rfl

/-- A handle that is not empty is non-empty: its owned element can be read. -/
theorem NodeHandle.nonempty_of_isEmpty_false {A V : Type} (nh : NodeHandle A V) (h : nh.isEmpty = false) :
    nh.nonempty = true := by
  rw [NodeHandle.isEmpty_eq] at h
  cases hb : nh.nonempty with
  | true => rfl
  | false => rw [hb] at h; simp at h

/-- The element owned by a non-empty handle, without a proof argument. -/
def NodeHandle.value' {A V : Type} (nh : NodeHandle A V) (h : nh.isEmpty = false) : V :=
  nh.value (nh.nonempty_of_isEmpty_false h)

theorem NodeHandle.value'_eq {A V : Type} (nh : NodeHandle A V) (h : nh.isEmpty = false) :
    nh.value' h = nh.value (nh.nonempty_of_isEmpty_false h) := rfl

/-- [associative.reqmts.general]/25–/27: the precondition on a node handle
passed to `insert`: `nh` is empty, or the allocators of the container and of
the node compare equal. -/
def insertNodePrecondition (t : AllocTraits A) (alloc : A) (nh : NodeHandle A V) : Prop :=
  nh.isEmpty = true ∨ ∃ x, nh.alloc = some x ∧ t.allocEq x alloc = true

/-- A node handle with an allocator satisfies the precondition when the
container's allocator is that allocator. -/
theorem insertNodePrecondition_of_alloc (t : AllocTraits A) (nh : NodeHandle A V) (_h : nh.nonempty = true)
    (alloc : A) (ha : nh.alloc = some alloc) : insertNodePrecondition t alloc nh :=
  Or.inr ⟨alloc, ha, t.allocEq_refl alloc⟩

/-- `a_uniq.insert(nh)` ([associative.reqmts.general]/25): an empty handle has
no effect; otherwise the owned element is inserted iff no equivalent key is
present. -/
def AssocContainer.insertNodeUnique (a : AssocContainer κ V) (nh : NodeHandle Unit V) :
    InsertReturnType Nat (NodeHandle Unit V) × AssocContainer κ V :=
  match h : nh.isEmpty with
  | true => (⟨a.elems.length, false, NodeHandle.empty⟩, a)
  | false =>
      if a.contains (a.key (nh.value' h)) then
        (⟨a.find (a.key (nh.value' h)), false, nh⟩, a)
      else
        (⟨(a.insertEquiv (nh.value' h)).1, true, NodeHandle.empty⟩, (a.insertEquiv (nh.value' h)).2)

/-- `a_eq.insert(nh)` ([associative.reqmts.general]/26): an empty handle has no
effect and returns `end()`; otherwise the owned element is inserted at the end
of its equivalent range and the handle is left empty. -/
def AssocContainer.insertNodeEquiv (a : AssocContainer κ V) (nh : NodeHandle Unit V) :
    Nat × NodeHandle Unit V × AssocContainer κ V :=
  match h : nh.isEmpty with
  | true => (a.elems.length, NodeHandle.empty, a)
  | false => ((a.insertEquiv (nh.value' h)).1, NodeHandle.empty, (a.insertEquiv (nh.value' h)).2)

/-- `a.insert(p, nh)` ([associative.reqmts.general]/27): as `insert(nh)`, but
the element is inserted at the hint `p` when it lies in the equivalent range. -/
def AssocContainer.insertNodeHint (a : AssocContainer κ V) (p : Nat) (nh : NodeHandle Unit V) :
    Nat × NodeHandle Unit V × AssocContainer κ V :=
  match h : nh.isEmpty with
  | true => (a.elems.length, NodeHandle.empty, a)
  | false =>
      if a.unique = true then
        if a.contains (a.key (nh.value' h)) then (a.find (a.key (nh.value' h)), nh, a)
        else ((a.insertHint p (nh.value' h)).1, NodeHandle.empty, (a.insertHint p (nh.value' h)).2)
      else ((a.insertHint p (nh.value' h)).1, NodeHandle.empty, (a.insertHint p (nh.value' h)).2)

/-- [associative.reqmts.general]/25: an empty node has no effect: `inserted` is
`false`, `position` is `end()` and `node` is empty. -/
theorem AssocContainer.insertNodeUnique_empty (a : AssocContainer κ V) (nh : NodeHandle Unit V)
    (h : nh.isEmpty = true) :
    (a.insertNodeUnique nh).1.inserted = false ∧ (a.insertNodeUnique nh).1.position = a.elems.length ∧
      (a.insertNodeUnique nh).1.node = NodeHandle.empty ∧ (a.insertNodeUnique nh).2 = a := by
  rw [AssocContainer.insertNodeUnique]
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · next h' => exact absurd h' (by rw [h]; simp)

/-- [associative.reqmts.general]/25: if the insertion took place, `inserted`
is `true`, `position` points to the inserted element and `node` is empty. -/
theorem AssocContainer.insertNodeUnique_inserted (a : AssocContainer κ V) (nh : NodeHandle Unit V) (v : V)
    (hne : nh.isEmpty = false) (hv : nh.value' hne = v) (hnc : a.contains (a.key v) = false) :
    (a.insertNodeUnique nh).1.inserted = true ∧ (a.insertNodeUnique nh).1.node = NodeHandle.empty ∧
      ((a.insertNodeUnique nh).2).elems[(a.insertNodeUnique nh).1.position]? = some v ∧
      ((a.insertNodeUnique nh).2).elems.length = a.elems.length + 1 := by
  rw [AssocContainer.insertNodeUnique]
  split
  · next h' => exact absurd h' (by rw [hne]; simp)
  · next h' =>
      have hv' : nh.value' h' = v := hv
      rw [hv', hnc]
      split
      · next hc => exact absurd hc (by simp)
      · exact ⟨rfl, rfl, AssocContainer.insertEquiv_at a v, AssocContainer.insertEquiv_length a v⟩

/-- [associative.reqmts.general]/25: if the insertion failed, `inserted` is
`false`, `node` keeps the previous value of `nh` and `position` points to an
element with an equivalent key. -/
theorem AssocContainer.insertNodeUnique_failed (a : AssocContainer κ V) (nh : NodeHandle Unit V) (v : V)
    (hne : nh.isEmpty = false) (hv : nh.value' hne = v)
    (hc : a.contains (a.key v) = true) :
    (a.insertNodeUnique nh).1.inserted = false ∧ (a.insertNodeUnique nh).1.node = nh ∧
      (a.insertNodeUnique nh).2 = a ∧ ∃ x, ((a.insertNodeUnique nh).2).elems[(a.insertNodeUnique nh).1.position]? = some x ∧
        a.keyEqb (a.key v) x = true := by
  rw [AssocContainer.insertNodeUnique]
  split
  · next h' => exact absurd h' (by rw [hne]; simp)
  · next h' =>
      have hv' : nh.value' h' = v := hv
      rw [hv', hc]
      split
      · refine ⟨rfl, rfl, rfl, ?_⟩
        obtain ⟨x, hx, hk⟩ := a.find_returns _ (by simpa [AssocContainer.contains] using hc)
        exact ⟨x, hx, hk⟩
      · next hc => exact absurd hc (by simp)

/-- [associative.reqmts.general]/26: an empty node has no effect and the result
is `end()`; otherwise the element is inserted at the end of the equivalent range
and the handle is left empty. -/
theorem AssocContainer.insertNodeEquiv_spec (a : AssocContainer κ V) (nh : NodeHandle Unit V) (v : V)
    (hne : nh.isEmpty = false) (hv : nh.value' hne = v) :
    (nh.isEmpty = true → (a.insertNodeEquiv nh).1 = a.elems.length ∧ (a.insertNodeEquiv nh).2.2 = a) ∧
      (a.insertNodeEquiv nh).1 = a.upper_bound (a.key v) ∧ (a.insertNodeEquiv nh).2.1 = NodeHandle.empty ∧
      ((a.insertNodeEquiv nh).2.2).elems[(a.insertNodeEquiv nh).1]? = some v := by
  rw [AssocContainer.insertNodeEquiv]
  split
  · next h => exact ⟨fun _ => ⟨rfl, rfl⟩, absurd (h.symm.trans hne) (by simp), absurd (h.symm.trans hne) (by simp), absurd (h.symm.trans hne) (by simp)⟩
  · next h' =>
      have hv' : nh.value' h' = v := hv
      rw [hv']
      exact ⟨fun h => absurd (h.symm.trans h') (by simp), rfl, rfl, AssocContainer.insertEquiv_at a v⟩

/-- [associative.reqmts.general]/27: with a hint, the handle is empty if the
insertion succeeds and unchanged if it fails (unique keys); in containers with
equivalent keys the insertion always succeeds. -/
theorem AssocContainer.insertNodeHint_spec (a : AssocContainer κ V) (p : Nat) (nh : NodeHandle Unit V) (v : V)
    (hne : nh.isEmpty = false) (hv : nh.value' hne = v) :
    (a.unique = false → (a.insertNodeHint p nh).2.1 = NodeHandle.empty ∧
      (a.insertNodeHint p nh).1 = (a.insertHint p v).1) ∧
    (a.unique = true → (a.contains (a.key v) = true ∧ (a.insertNodeHint p nh).2.1 = nh) ∨
      (a.contains (a.key v) = false ∧ (a.insertNodeHint p nh).2.1 = NodeHandle.empty)) := by
  rw [AssocContainer.insertNodeHint]
  split
  · next h' => exact absurd h' (by rw [hne]; simp)
  · next h' =>
      have hv' : nh.value' h' = v := hv
      rw [hv']
      split
      · next hu =>
        split
        · next hc =>
          exact ⟨fun h => absurd (h.symm.trans hu) (by simp), fun _ => Or.inl ⟨hc, rfl⟩⟩
        · next hc =>
          have hc' : a.contains (a.key v) = false := by cases hb : a.contains (a.key v) with | true => exact absurd hb hc | false => rfl
          exact ⟨fun h => absurd (h.symm.trans hu) (by simp), fun _ => Or.inr ⟨hc', rfl⟩⟩
      · next hu =>
        have hu' : a.unique = false := by cases hb : a.unique with | true => exact absurd hb hu | false => rfl
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h hu⟩

/-! ### Hints ([associative.reqmts.general]/21, /18) -/

/-- [associative.reqmts.general]/21: when the hint lies in the equivalent
range of the key of `t`, `a.insert(p, t)` inserts `t` right before `p` (unless
an element with an equivalent key exists in a container with unique keys, in
which case nothing is inserted and the existing element is returned). -/
theorem AssocContainer.insertHint_spec (a : AssocContainer κ V) (p : Nat) (v : V) :
    ((a.unique = false ∨ a.contains (a.key v) = false) → a.hintInRange p v →
        (a.insertHint p v).1 = p ∧ ((a.insertHint p v).2).elems[p]? = some v) ∧
    (a.unique = true → a.contains (a.key v) = true → a.hintInRange p v →
        (a.insertHint p v).1 = a.find (a.key v) ∧ (a.insertHint p v).2 = a) ∧
    (¬ a.hintInRange p v → (a.unique = false ∧ (a.insertHint p v) = a.insertEquiv v) ∨
      (a.unique = true ∧ (a.insertHint p v) = ((a.insertUnique v).1.position, (a.insertUnique v).2))) := by
  simp only [AssocContainer.hintInRange]
  rw [insertHint]
  by_cases hr : a.lower_bound (a.key v) ≤ p ∧ p ≤ a.upper_bound (a.key v)
  · rw [if_pos (by simp [hr])]
    refine ⟨?_, ?_, fun h => absurd hr h⟩
    · intro huc _
      cases hu : a.unique with
      | false =>
          rw [if_neg (by simp [hu])]
          exact ⟨rfl, insertAt.at_pos p v a.elems (Nat.le_trans hr.2 (firstIdx.le_length _ _))⟩
      | true =>
          have hc : a.contains (a.key v) = false := by
            rcases huc with h | h
            · rw [hu] at h; simp at h
            · exact h
          rw [if_pos rfl, if_neg (by rw [hc]; simp)]
          exact ⟨rfl, insertAt.at_pos p v a.elems (Nat.le_trans hr.2 (firstIdx.le_length _ _))⟩
    · intro hu hc _
      rw [if_pos hu, if_pos hc]
      exact ⟨rfl, rfl⟩
  · rw [if_neg (by simp [hr])]
    refine ⟨fun _ h => absurd h hr, fun _ _ h => absurd h hr, fun _ => ?_⟩
    cases hu : a.unique with
    | false =>
        rw [if_neg (by simp)]
        exact Or.inl ⟨rfl, rfl⟩
    | true =>
        rw [if_pos rfl]
        exact Or.inr ⟨rfl, rfl⟩

/-- [associative.reqmts.general]/18: `emplace_hint(p, args)` is `emplace(args)`
inserted as close as possible to the position just prior to `p`: the result is
that of `insert(p, t)` for the constructed value. -/
theorem AssocContainer.emplaceHint_eq (a : AssocContainer κ V) (p : Nat) (f : α → V) (args : α) :
    (a.emplaceHint p f args) = (a.insertHint p (f args)) := rfl

/-- [associative.reqmts.general]/16, /17: `emplace(args)` constructs the value
from `args` and inserts it like `insert(t)`. -/
theorem AssocContainer.emplace_unique (a : AssocContainer κ V) (f : α → V) (args : α) (hu : a.unique = true) :
    a.emplace f args = a.insertUnique (f args) := by
  rw [AssocContainer.emplace, hu]
  split
  · rfl
  · next h => exact absurd h (by simp)

theorem AssocContainer.emplace_equiv (a : AssocContainer κ V) (f : α → V) (args : α) (hu : a.unique = false) :
    ∃ r, a.emplace f args = (⟨r.1, true, NodeHandle.empty⟩, r.2) ∧ r = a.insertEquiv (f args) := by
  rw [AssocContainer.emplace, hu]
  split
  · next h => exact absurd h (by simp)
  · exact ⟨_, rfl, rfl⟩

/-- [associative.reqmts.general]/16: the `bool` component is `true` iff the
insertion takes place, and the position points to an element with an
equivalent key. -/
theorem AssocContainer.insertUnique_spec (a : AssocContainer κ V) (v : V) :
    ((a.insertUnique v).1.inserted = true ↔ a.contains (a.key v) = false) ∧
      ∃ x, ((a.insertUnique v).2).elems[(a.insertUnique v).1.position]? = some x ∧
        a.keyEqb (a.key v) x = true := by
  constructor
  · rw [AssocContainer.insertUnique]
    split
    · next h => exact ⟨fun h' => absurd h' (by simp [h]), fun h' => absurd h' (by simp [h])⟩
    · next h => exact ⟨fun _ => by simpa [AssocContainer.contains] using h, fun h' => by simp [h']⟩
  · rw [AssocContainer.insertUnique]
    split
    · next h =>
        obtain ⟨x, hx, hk⟩ := a.find_returns _ (by simpa [AssocContainer.contains] using h)
        exact ⟨x, hx, hk⟩
    · exact ⟨v, AssocContainer.insertEquiv_at a v, a.ord.equivb_iff.mpr (StrictWeakOrder.Equiv.refl a.ord (a.key v))⟩

/-- [associative.reqmts.general]/19: `a_eq.insert(t)` inserts at the end of the
existing equivalent range. -/
theorem AssocContainer.insertEquiv_endOfRange (a : AssocContainer κ V) (v : V) :
    (a.insertEquiv v).1 = a.upper_bound (a.key v) ∧ ∀ j x, j < (a.insertEquiv v).1 →
      a.elems[j]? = some x → a.comp (a.key v) (a.key x) = false := ⟨rfl, fun j x hj hx => a.upper_bound_before _ j x hj hx⟩

/-! ### Erasure and the container invariant -/

/-- Erasing the element at position `q` preserves the key order. -/
theorem eraseAt_inOrder (a : AssocContainer κ V) (h : a.InOrder) (q : Nat) (hq : q < a.elems.length) :
    ∀ i j : Nat, i < j → j < (eraseAt q a.elems).length → ∀ x y,
      (eraseAt q a.elems)[i]? = some x → (eraseAt q a.elems)[j]? = some y → a.valueComp y x = false := by
  intro i j hij hjl x y hx hy
  have hl : (eraseAt q a.elems).length = a.elems.length - 1 := eraseAt.length_lt q a.elems hq
  rcases Nat.lt_or_ge j q with hjq | hjq
  · rw [eraseAt.before q a.elems j hjq] at hy
    rcases Nat.lt_or_ge i q with hiq | hiq
    · rw [eraseAt.before q a.elems i hiq] at hx
      exact h i j hij (by omega) x y hx hy
    · exact absurd hij (by omega)
  · rcases Nat.lt_or_ge i q with hiq | hiq
    · rw [eraseAt.before q a.elems i hiq] at hx
      rw [eraseAt.after q a.elems j hjq] at hy
      exact h i (j + 1) (by omega) (by omega) x y hx hy
    · rw [eraseAt.after q a.elems i hiq] at hx
      rw [eraseAt.after q a.elems j hjq] at hy
      exact h (i + 1) (j + 1) (by omega) (by omega) x y hx hy

/-- Erasing the element at `q` preserves uniqueness of keys. -/
theorem eraseAt_uniqueKeys (a : AssocContainer κ V) (h : a.UniqueKeys) (q : Nat) (hq : q < a.elems.length) :
    ∀ i j : Nat, i < j → j < (eraseAt q a.elems).length → ∀ x y,
      (eraseAt q a.elems)[i]? = some x → (eraseAt q a.elems)[j]? = some y →
      ¬ a.ord.Equiv (a.key x) (a.key y) := by
  intro i j hij hjl x y hx hy
  have hl : (eraseAt q a.elems).length = a.elems.length - 1 := eraseAt.length_lt q a.elems hq
  rcases Nat.lt_or_ge j q with hjq | hjq
  · rw [eraseAt.before q a.elems j hjq] at hy
    rcases Nat.lt_or_ge i q with hiq | hiq
    · rw [eraseAt.before q a.elems i hiq] at hx
      exact h i j hij (by omega) x y hx hy
    · exact absurd hij (by omega)
  · rcases Nat.lt_or_ge i q with hiq | hiq
    · rw [eraseAt.before q a.elems i hiq] at hx
      rw [eraseAt.after q a.elems j hjq] at hy
      exact h i (j + 1) (by omega) (by omega) x y hx hy
    · rw [eraseAt.after q a.elems i hiq] at hx
      rw [eraseAt.after q a.elems j hjq] at hy
      exact h (i + 1) (j + 1) (by omega) (by omega) x y hx hy

/-- `a.erase(q)` and `a.erase(r)` ([associative.reqmts.general]/33, /34) keep
the container valid; the element following `q` takes its place. -/
theorem AssocContainer.erasePos_valid (a : AssocContainer κ V) (h : a.Valid) (q : Nat) (hq : q < a.elems.length) :
    ((a.erasePos q).2).Valid ∧ ((a.erasePos q).2).elems[q]? = a.elems[q + 1]? :=
  ⟨⟨eraseAt_inOrder a h.1 q hq, fun hu => eraseAt_uniqueKeys a (h.2 hu) q hq⟩,
    eraseAt.after q a.elems q (Nat.le_refl q)⟩

/-- Erasing the whole range empties the sequence. -/
theorem eraseRange_all {V : Type} : ∀ l : List V, eraseRange 0 l.length l = [] := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

/-- `a.clear()` ([associative.reqmts.general]/35) is equivalent to
`erase(begin(), end())` and leaves an empty, valid container. -/
theorem AssocContainer.clear_valid (a : AssocContainer κ V) :
    ((a.eraseIterators 0 a.elems.length).2).elems = [] ∧ (a.clear).elems = [] ∧ (a.clear).Valid :=
  ⟨eraseRange_all a.elems, rfl, ⟨AssocContainer.empty_inOrder a.key a.ord a.unique, fun _ i j hij hjl => absurd hjl (by simp [AssocContainer.clear])⟩⟩

/-- [associative.reqmts.general]/34: `a.erase(q1, q2)` returns an iterator to
the element previously at `q2` (or `end()`), and erases the range. -/
theorem AssocContainer.eraseIterators_spec (a : AssocContainer κ V) (q1 q2 : Nat) (h1 : q1 ≤ q2)
    (h2 : q2 ≤ a.elems.length) :
    (a.eraseIterators q1 q2).1 = q1 ∧
      ((a.eraseIterators q1 q2).2).elems[q1]? = a.elems[q2]? ∧
      ((a.eraseIterators q1 q2).2).elems.length = a.elems.length - (q2 - q1) := by
  refine ⟨rfl, ?_, eraseRange.length q1 q2 a.elems h1 h2⟩
  show (eraseRange q1 q2 a.elems)[q1]? = a.elems[q2]?
  rw [eraseRange.after q1 q2 a.elems q1 h1 (Nat.le_refl q1)]
  congr 1
  omega

/-! ### Result types ([associative.reqmts.general]) -/

/-- Whether the container operand is `const X` (`b`, `a_tran` may be const). -/
inductive Constness where
  /-- `X` - mutable. -/
  | mutable
  /-- `const X`. -/
  | const
  deriving Repr, DecidableEq, Inhabited

/-- The iterator type of a result. -/
inductive IteratorKind where
  /-- `X::iterator`. -/
  | iterator
  /-- `X::const_iterator`. -/
  | constIterator
  deriving Repr, DecidableEq, Inhabited

/-- `Result: const_iterator if b is of type const X; iterator otherwise`
([associative.reqmts.general]/40, /42, /44, /46, /48, /50). -/
def lookupResult (b : Constness) : IteratorKind :=
  match b with
  | .const => .constIterator
  | .mutable => .iterator

/-- The lookup operations and their result types: `find`, `lower_bound`,
`upper_bound` return an iterator of kind `lookupResult b`; `count` returns
`size_type`; `contains` returns `bool`; `equal_range` returns a pair of such
iterators. -/
def LookupResult (_b : Constness) : Type :=
  Nat × IteratorKind

/-- `b.find(k)` returns `lookupResult b`. -/
theorem lookupResult_find (b : Constness) : (lookupResult b) = IteratorKind.constIterator ↔ b = Constness.const := by
  cases b <;> simp [lookupResult]

/-! ### Heterogeneous overloads (`a_tran`, [associative.reqmts.general]/52) -/

/-- The `_tran` overloads take a key `k` of a type `K` that `Compare` can
compare (`Compare::is_transparent`); the key is converted to `key_type` by the
comparison's handling of `K`, modelled as a function. -/
structure TransparentKey (κ K : Type) where
  /-- `Compare::is_transparent` is valid and denotes a type. -/
  is_transparent : Bool
  /-- Conversion of the heterogeneous key to `key_type` for the comparison. -/
  toKey : K → κ
  /-- The conversion is only used when `is_transparent` holds. -/
  participates : is_transparent = true

/-- `a_tran.find(ke)`: `find` with the converted key. -/
def AssocContainer.findTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (ke : K) : Nat :=
  a.find (tk.toKey ke)

/-- `a_tran.count(ke)`. -/
def AssocContainer.countTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (ke : K) : Nat :=
  a.count (tk.toKey ke)

/-- `a_tran.contains(ke)`. -/
def AssocContainer.containsTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (ke : K) : Bool :=
  a.contains (tk.toKey ke)

/-- `a_tran.lower_bound(kl)`. -/
def AssocContainer.lower_boundTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (kl : K) : Nat :=
  a.lower_bound (tk.toKey kl)

/-- `a_tran.upper_bound(ku)`. -/
def AssocContainer.upper_boundTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (ku : K) : Nat :=
  a.upper_bound (tk.toKey ku)

/-- `a_tran.equal_range(ke)`. -/
def AssocContainer.equal_rangeTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (ke : K) :
    Nat × Nat := a.equal_range (tk.toKey ke)

/-- `a_tran.erase(kx)`: only participates when `kx` is not convertible to an
iterator ([associative.reqmts.general]/52). -/
def AssocContainer.eraseKeyTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (kx : K) :
    Nat × AssocContainer κ V := a.eraseKey (tk.toKey kx)

/-- `a_tran.extract(kx)`. -/
def AssocContainer.extractKeyTran (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (kx : K) :
    NodeHandle Unit V × AssocContainer κ V := a.extractKey (tk.toKey kx)

/-- The heterogeneous overloads are the homogeneous ones on the converted key. -/
theorem AssocContainer.tran_eq (a : AssocContainer κ V) (K : Type) (tk : TransparentKey κ K) (k : K) :
    a.findTran K tk k = a.find (tk.toKey k) ∧ a.countTran K tk k = a.count (tk.toKey k) ∧
      a.containsTran K tk k = a.contains (tk.toKey k) ∧ a.lower_boundTran K tk k = a.lower_bound (tk.toKey k) ∧
      a.upper_boundTran K tk k = a.upper_bound (tk.toKey k) ∧ a.equal_rangeTran K tk k = a.equal_range (tk.toKey k) ∧
      a.eraseKeyTran K tk k = a.eraseKey (tk.toKey k) ∧ a.extractKeyTran K tk k = a.extractKey (tk.toKey k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- [associative.reqmts.general]/23: an ordered container is partitioned with
respect to `!c(k, x)`: every element with a key less than `k` precedes every
element whose key is not less than `k` ([alg.sorting]); the partition point is
`lower_bound(k)`. -/
theorem AssocContainer.partitioned_lower {κ V : Type} (a : AssocContainer κ V) (h : a.InOrder) (k : κ) :
    IsPartitioned (fun x => !a.comp k (a.key x)) a.elems := by
  intro i j hij vj hvj hp vi hvi
  have hi' : i < a.elems.length := (List.getElem?_eq_some_iff.mp hvi).choose
  have hj' : j < a.elems.length := (List.getElem?_eq_some_iff.mp hvj).choose
  have h1 : a.comp k (a.key vj) = false := by
    cases hx : a.comp k (a.key vj) with
    | true => simp only [hx] at hp; simp at hp
    | false => rfl
  cases hb : a.comp k (a.key vi) with
  | false => simp [hb]
  | true =>
      exfalso
      have hvk : a.comp (a.key vj) k = false := by
        cases hx : a.comp (a.key vj) k with
        | false => rfl
        | true =>
            exfalso
            have ht := a.ord.trans (a.key vj) k (a.key vi) hx hb
            have ho := h i j hij hj' vi vj hvi hvj
            simp only [valueComp, AssocContainer.comp] at ho
            rw [ho] at ht
            simp at ht
      have hlt := a.ord.comp_of_equiv_left (a := k) (b := a.key vi) (c := a.key vj) hb ⟨h1, hvk⟩
      have ho := h i j hij hj' vi vj hvi hvj
      simp only [valueComp, AssocContainer.comp] at ho
      rw [ho] at hlt
      simp at hlt

/-- The partition conditions of [associative.reqmts.general]/7 for the
heterogeneous keys: an ordered container is partitioned with respect to
`!c(k, x)` for `ku` and `kx` (and `ke`, whose extra condition `c(x, ke)` implies
`!c(ke, x)`); the partition point is `lower_bound`. -/
theorem AssocContainer.partition_conditions (a : AssocContainer κ V) (h : a.InOrder) (K : Type)
    (tk : TransparentKey κ K) (ku ke kx : K) :
    IsPartitioned (fun x => !a.comp (tk.toKey ku) (a.key x)) a.elems ∧
      IsPartitioned (fun x => !a.comp (tk.toKey ke) (a.key x)) a.elems ∧
      IsPartitioned (fun x => !a.comp (tk.toKey kx) (a.key x)) a.elems ∧
      IsPartitioned (fun x => !a.comp (tk.toKey ku) (a.key x)) a.elems ∧
      IsPartitioned (fun x => !a.comp (tk.toKey kx) (a.key x)) a.elems :=
  ⟨a.partitioned_lower h _, a.partitioned_lower h _, a.partitioned_lower h _, a.partitioned_lower h _,
    a.partitioned_lower h _⟩

/-- For `kl`, `a` is partitioned with respect to `c(x, kl)`: every element
before `upper_bound(kl)` has a key not greater than `kl` and the element at
`upper_bound(kl)` (if any) is greater. -/
theorem AssocContainer.partition_conditions_kl (a : AssocContainer κ V) (h : a.InOrder) (K : Type)
    (tk : TransparentKey κ K) (kl : K) :
    (∀ j x, j < a.upper_bound (tk.toKey kl) → a.elems[j]? = some x → a.comp (tk.toKey kl) (a.key x) = false) ∧
      ∀ x, a.elems[a.upper_bound (tk.toKey kl)]? = some x → a.comp (tk.toKey kl) (a.key x) = true :=
  ⟨fun j x hj hx => a.upper_bound_before _ j x hj hx, fun x hx => a.upper_bound_found _ x hx⟩

/-! ### Complexity ([associative.reqmts.general]) -/

/-- The complexity classes used in the summary table. -/
inductive Complexity where
  /-- Constant. -/
  | constant
  /-- `log(size)`. -/
  | logarithmic
  /-- `log(size) + count(k)`. -/
  | logPlusCount
  /-- Amortized constant. -/
  | amortizedConstant
  /-- Linear in `size`. -/
  | linear
  /-- `N log(size + N)`, `N` the number of inserted elements. -/
  | linearithmic
  /-- `log(size) + N`, `N` the length of the erased range. -/
  | logPlusN
  /-- Logarithmic in general, amortized constant when the hint is correct. -/
  | logarithmicOrAmortized
  deriving Repr, DecidableEq, Inhabited

/-- The operations of the summary table, as an index for the complexity column. -/
inductive Operation where
  /-- `X(c)`, `X()`. -/
  | constructEmpty
  /-- `X(i, j)`, `X(from_range, rg)`, `X(il)`. -/
  | constructRange
  /-- `a = il`. -/
  | assignList
  /-- `b.key_comp()`, `b.value_comp()`. -/
  | comparators
  /-- `emplace`, `insert(t)`, `insert(nh)`. -/
  | insertSingle
  /-- `emplace_hint`, `insert(p, t)`, `insert(p, nh)`. -/
  | insertHint
  /-- `insert(i, j)`, `insert_range`, `insert(il)`. -/
  | insertRange
  /-- `extract(k)`, `extract(q)`. -/
  | extract
  /-- `merge`. -/
  | merge
  /-- `erase(k)`. -/
  | eraseKey
  /-- `erase(q)`, `erase(r)`. -/
  | erasePos
  /-- `erase(q1, q2)`. -/
  | eraseRange
  /-- `clear`. -/
  | clear
  /-- `find`, `count`, `contains`, `lower_bound`, `upper_bound`, `equal_range`. -/
  | lookup
  deriving Repr, DecidableEq, Inhabited

/-- The complexity column of the summary table ([associative.reqmts.general]/3–/50). -/
def complexityOf : Operation → Complexity
  | .constructEmpty => .constant
  | .constructRange => .linearithmic
  | .assignList => .linearithmic
  | .comparators => .constant
  | .insertSingle => .logarithmic
  | .insertHint => .logarithmicOrAmortized
  | .insertRange => .linearithmic
  | .extract => .logarithmic
  | .merge => .linearithmic
  | .eraseKey => .logPlusCount
  | .erasePos => .amortizedConstant
  | .eraseRange => .logPlusN
  | .clear => .linear
  | .lookup => .logarithmic

/-- Every operation of the summary table has an entry in the complexity column. -/
theorem complexityOf_total (op : Operation) : ∃ c, complexityOf op = c := ⟨_, rfl⟩

/-- The lookup operations are logarithmic, as stated in each of
[associative.reqmts.general]/40–/50. -/
theorem complexityOf_lookup : complexityOf .lookup = Complexity.logarithmic := rfl

/-- `a.erase(k)` is `log(size) + count(k)`. -/
theorem complexityOf_eraseKey : complexityOf .eraseKey = Complexity.logPlusCount := rfl

/-- Insertion of a single element is logarithmic; with a correct hint it is
amortized constant. -/
theorem complexityOf_insert : complexityOf .insertSingle = Complexity.logarithmic ∧
    complexityOf .insertHint = Complexity.logarithmicOrAmortized := ⟨rfl, rfl⟩

/-- `X(i, j)`, `a = il`, `insert(i, j)`, `insert_range`, `merge` are
`N log(size + N)`; `clear` is linear; `erase(q1, q2)` is `log(size) + N`. -/
theorem complexityOf_ranges : complexityOf .constructRange = Complexity.linearithmic ∧
    complexityOf .assignList = Complexity.linearithmic ∧ complexityOf .insertRange = Complexity.linearithmic ∧
    complexityOf .merge = Complexity.linearithmic ∧ complexityOf .clear = Complexity.linear ∧
    complexityOf .eraseRange = Complexity.logPlusN := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The number of elements erased by `a.erase(k)` is `count(k)`, the additive
term of its complexity bound. -/
theorem eraseKey_complexityTerm (a : AssocContainer κ V) (k : κ) : (a.eraseKey k).1 = a.count k := rfl

/-- The `N` of the `insert` and `merge` bounds is the length of the inserted
range, which is also the growth of the container when every element is inserted
into a container with equivalent keys. -/
theorem insertRange_growth (a : AssocContainer κ V) (hu : a.unique = false) (l : List V) :
    ((a.insertRange l)).elems.length = a.elems.length + l.length := by
  have gen : ∀ (l : List V) (a : AssocContainer κ V), a.unique = false →
      (a.insertRange l).elems.length = a.elems.length + l.length := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons v l ih =>
      intro a hu
      show (((v :: l).foldl (fun acc v => if acc.unique = true then (acc.insertUnique v).2 else (acc.insertEquiv v).2) a)).elems.length = _
      rw [List.foldl_cons]
      rw [show (if a.unique = true then (a.insertUnique v).2 else (a.insertEquiv v).2) = (a.insertEquiv v).2 by
        simp [hu]]
      change ((a.insertEquiv v).2.insertRange l).elems.length = _
      rw [ih (a.insertEquiv v).2 hu, AssocContainer.insertEquiv_length, List.length_cons]
      omega
  exact gen l a hu

end CppStd.Containers.Part02

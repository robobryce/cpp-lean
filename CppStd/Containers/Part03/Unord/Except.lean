import CppStd.Containers.Part03.Unord.Reqs

/-!
# Exception safety guarantees ([unord.req.except])

`clear()` does not throw; `erase(k)` throws only through `Hash` or `Pred`;
an exception thrown from `insert`/`emplace` (other than by the hash function)
leaves the container unchanged; `swap` throws only through the swap of `Hash`
or `Pred`; an exception from `rehash()` (other than by the hash or comparison
function) leaves the container unchanged.

The equality of two unordered containers ([unord.req.general]/5) is also
formalized here: `a == b` iff the sizes agree and every equivalent-key group
of `a` is a permutation of an equivalent-key group of `b`, with the
complexity bounds and the undefined-behaviour conditions.
-/

namespace CppStd.Containers.Part03

namespace UState

variable {A K V : Type u}

/-! ## Exceptional outcomes -/

/-- The sources of an exception during an unordered container operation. -/
inductive Exception where
  /-- Thrown by the container's `Hash` object. -/
  | hashEx
  /-- Thrown by the container's `Pred` object. -/
  | predEx
  /-- Thrown by the allocation of a node, or by the element's constructor. -/
  | allocEx
  /-- Any other exception. -/
  | otherEx
  deriving Repr, DecidableEq, Inhabited

/-- Whether a source of exceptions is the container's hash function. -/
def Exception.isHash : Exception → Bool
  | .hashEx => true
  | _ => false

/-- Whether a source of exceptions is the container's hash or predicate. -/
def Exception.isHashOrPred : Exception → Bool
  | .hashEx | .predEx => true
  | _ => false

/-- The outcome of an operation: a value, or an exception. -/
abbrev Outcome (α : Type u) := Except Exception α

/-- The operation throws. -/
def Throws {α : Type u} (f : Outcome α) : Prop := ∃ e : Exception, f = Except.error e

/-- The operation does not throw ([unord.req.except]/1: "no `clear()`
function throws an exception"). -/
def NoThrow {α : Type u} (f : Outcome α) : Prop := ∃ a : α, f = Except.ok a

theorem NoThrow.not_throws {α : Type u} {f : Outcome α} (h : NoThrow f) : ¬ Throws f := by
  obtain ⟨a, rfl⟩ := h
  rintro ⟨e, h⟩
  exact absurd h (by simp)

/-- [unord.req.except]/1: `clear()` does not throw. -/
def clearExcept (s : UState A K V) : Outcome (UState A K V) := Except.ok s.clear

theorem clear_noThrow (s : UState A K V) : NoThrow (clearExcept s) := ⟨s.clear, rfl⟩

/-- [unord.req.except]/1: `erase(k)` throws only through `Hash` or `Pred`: the
model's erasure consults the predicate once per group, and rethrows whatever
the predicate throws. -/
def eraseKeyExcept (s : UState A K V) (k : K) (predThrows : Bool) : Outcome (UState A K V × Nat) :=
  if predThrows then Except.error Exception.predEx else Except.ok (s.eraseKey k)

theorem eraseKey_throws_only_pred (s : UState A K V) (k : K) (predThrows : Bool)
    (h : Throws (eraseKeyExcept s k predThrows)) : predThrows = true := by
  unfold eraseKeyExcept at h
  split at h
  · assumption
  · exact (NoThrow.not_throws ⟨_, rfl⟩ h).elim

/-- [unord.req.except]/2: if an exception is thrown by any operation other than
the container's hash function from within an `insert` or `emplace` function
inserting a single element, the insertion has no effect. -/
def insertExcept (s : UState A K V) (v : V) (hashThrows : Bool) (otherThrows : Bool) :
    Outcome (InsertResult A K V) :=
  if hashThrows then Except.error Exception.hashEx
  else if otherThrows then Except.error Exception.otherEx
  else Except.ok (s.insertEquiv v)

theorem insert_no_effect (s : UState A K V) (v : V) (hashThrows otherThrows : Bool) {e : Exception}
    (h : insertExcept s v hashThrows otherThrows = Except.error e) (he : e ≠ Exception.hashEx) :
    otherThrows = true := by
  unfold insertExcept at h
  split at h
  · rw [Except.error.injEq] at h
    exact absurd h.symm he
  · split at h
    · assumption
    · exact absurd h (by simp)

/-- The insertion with unique keys, as an outcome. -/
def insertUniqueExcept (s : UState A K V) (v : V) (hashThrows otherThrows : Bool) :
    Outcome (InsertResult A K V) :=
  if hashThrows then Except.error Exception.hashEx
  else if otherThrows then Except.error Exception.otherEx
  else Except.ok (s.insertUnique v)

/-- [unord.req.except]/3: no `swap` function throws unless the exception is
thrown by the swap of the container's `Hash` or `Pred` object. -/
def swapExcept (s s2 : UState A K V) (hpThrows : Bool) : Outcome (UState A K V × UState A K V) :=
  if hpThrows then Except.error Exception.otherEx else Except.ok (s2, s)

theorem swap_throws_only_hp (s s2 : UState A K V) (hpThrows : Bool)
    (h : Throws (swapExcept s s2 hpThrows)) : hpThrows = true := by
  unfold swapExcept at h
  split at h
  · assumption
  · exact (NoThrow.not_throws ⟨_, rfl⟩ h).elim

/-- [unord.req.except]/4: if an exception is thrown from within a `rehash()`
function other than by the container's hash function or comparison function,
the `rehash()` function has no effect. -/
def rehashExcept (s : UState A K V) (n : Nat) (hpThrows otherThrows : Bool) : Outcome (UState A K V) :=
  if otherThrows then Except.ok s
  else if hpThrows then Except.error Exception.hashEx
  else Except.ok (s.rehash n)

theorem rehash_no_effect (s : UState A K V) (n : Nat) (hpThrows otherThrows : Bool)
    (h : ∃ e, rehashExcept s n hpThrows otherThrows = Except.error e) : hpThrows = true := by
  unfold rehashExcept at h
  split at h
  · exact (NoThrow.not_throws ⟨_, rfl⟩ h).elim
  · split at h
    · assumption
    · exact absurd h (by simp)

/-! ## Equality of unordered containers -/

/-- [unord.req.general]/5: two unordered containers `a` and `b` compare equal
if `a.size() == b.size()` and, for every equivalent-key group obtained from
`a.equal_range(Ea1)`, there exists an equivalent-key group obtained from
`b.equal_range(Ea1)` such that `is_permutation(Ea1, Ea2, Eb1, Eb2)` returns
`true`. -/
def UnordEqual (a b : UState A K V) : Prop :=
  a.size = b.size ∧
    ∀ g ∈ a.groups, ∃ g' ∈ b.groups, b.eq g'.key g.key = true ∧ List.Perm g.elems g'.elems

/-- Reflexivity of equality (for well-formed containers). -/
theorem UnordEqual.refl (s : UState A K V) (h : s.WF) : s.UnordEqual s := by
  refine ⟨rfl, fun g hg => ⟨g, hg, ?_, List.Perm.rfl⟩⟩
  exact s.hp.refl g.key

/-- The b-group matched to an a-group by the equality condition (a choice
function: for each group of `a` some group of `b` with equivalent key and a
permutation of the elements). -/
noncomputable def matchGroup {a b : UState A K V} (h : a.UnordEqual b) (g : KeyGroup K V) (hg : g ∈ a.groups) :
    KeyGroup K V :=
  Classical.choose (h.2 g hg)

theorem matchGroup_mem {a b : UState A K V} (h : a.UnordEqual b) {g : KeyGroup K V}
    (hg : g ∈ a.groups) : matchGroup h g hg ∈ b.groups :=
  (Classical.choose_spec (h.2 g hg)).1

theorem matchGroup_key {a b : UState A K V} (h : a.UnordEqual b) {g : KeyGroup K V}
    (hg : g ∈ a.groups) : b.eq (matchGroup h g hg).key g.key = true :=
  (Classical.choose_spec (h.2 g hg)).2.1

theorem matchGroup_perm {a b : UState A K V} (h : a.UnordEqual b) {g : KeyGroup K V}
    (hg : g ∈ a.groups) : List.Perm g.elems (matchGroup h g hg).elems :=
  (Classical.choose_spec (h.2 g hg)).2.2

/-- Sums over filtered lists are bounded by the sum over the whole list. -/
theorem sum_filter_le {α : Type u} (f : α → Nat) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · exact Nat.add_le_add (Nat.le_refl _) ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Filtering out an element with positive weight strictly decreases the sum. -/
theorem sum_filter_lt_of_mem {α : Type u} (f : α → Nat) (p : α → Bool) {l : List α}
    (hp : ∀ x ∈ l, 0 < f x) {x : α} (hx : x ∈ l) (hpx : p x = false) :
    ((l.filter p).map f).sum < (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · rename_i hpa
      cases List.mem_cons.mp hx with
      | inl h => exact absurd (h ▸ hpa) (by rw [hpx]; simp)
      | inr h => exact Nat.add_lt_add_left (ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) h) _
    · cases List.mem_cons.mp hx with
      | inl h =>
        exact Nat.lt_of_le_of_lt (sum_filter_le f p l)
          (Nat.lt_add_of_pos_left (h ▸ hp a List.mem_cons_self))
      | inr h =>
        exact Nat.lt_of_le_of_lt (Nat.le_of_lt (ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) h))
          (Nat.lt_add_of_pos_left (hp a List.mem_cons_self))

/-- Injective images of nodup lists are nodup. -/
theorem nodup_map_of_inj {α β : Type u} (f : α → β) {l : List α} (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hl).2 (fun x hx y hy => hinj _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hmem
    have : a = y := hinj a (List.mem_cons_self) y (List.mem_cons_of_mem _ hy) hEq.symm
    exact (List.nodup_cons.mp hl).1 (this ▸ hy)

/-- The list of groups of a container is a list of non-empty lists whose
total length is the size. -/
theorem size_eq_sum_lengths (s : UState A K V) :
    s.size = (s.groups.map (fun g : KeyGroup K V => g.elems.length)).sum := by
  unfold size elems
  rw [List.length_flatMap]

/-- Filtering preserves nodupness. -/
theorem nodup_filter {α : Type u} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hc => (List.nodup_cons.mp hl).1 ((List.filter_sublist (p := p) (l := l)).subset hc),
        ih (List.nodup_cons.mp hl).2⟩
    · exact ih (List.nodup_cons.mp hl).2

/-- Nodup is preserved by injective maps on a sublist. -/
theorem nodup_pmap_of_inj {α : Type u} {β : Type v} {P : α → Prop} (f : ∀ a, P a → β) :
    ∀ (l : List α) (H : ∀ a ∈ l, P a), l.Nodup →
      (∀ x (hx : x ∈ l) y (hy : y ∈ l), f x (H x hx) = f y (H y hy) → x = y) →
      (List.pmap f l H).Nodup := by
  intro l
  induction l with
  | nil => intro H _ _; exact List.nodup_nil
  | cons a l ih =>
    intro H hl hinj
    rw [List.pmap_cons H]
    have hnd := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih _ hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    obtain ⟨y, hy, hEq⟩ := List.mem_pmap.mp hmem
    have hay : a = y := hinj a List.mem_cons_self y (List.mem_cons_of_mem _ hy) hEq.symm
    exact hnd.1 (hay ▸ hy)

/-- The a-groups transported into `b` by the equality condition. -/
noncomputable def transported (a b : UState A K V) (h : a.UnordEqual b) : List (KeyGroup K V) :=
  List.pmap (fun g (hg : g ∈ a.groups) => matchGroup h g hg) a.groups (fun g hg => hg)

theorem transported_mem {a b : UState A K V} (h : a.UnordEqual b) {x : KeyGroup K V}
    (hx : x ∈ transported a b h) : x ∈ b.groups := by
  rw [transported] at hx
  obtain ⟨g, hg, rfl⟩ := List.mem_pmap.mp hx
  exact matchGroup_mem h hg

theorem transported_length_aux {a b : UState A K V} (h : a.UnordEqual b) :
    ∀ (l : List (KeyGroup K V)) (H : ∀ g ∈ l, g ∈ a.groups),
      ((List.pmap (fun g (hg : g ∈ a.groups) => matchGroup h g hg) l H).map (fun g : KeyGroup K V => g.elems.length)).sum =
        (l.map (fun g : KeyGroup K V => g.elems.length)).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons g gs ih =>
    intro H
    rw [List.pmap_cons H, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.Perm.length_eq (matchGroup_perm h (H g List.mem_cons_self))]
    exact congrArg _ (ih (fun g' hg' => H g' (List.mem_cons_of_mem _ hg')))

theorem transported_length {a b : UState A K V} (h : a.UnordEqual b) :
    ((transported a b h).map (fun g : KeyGroup K V => g.elems.length)).sum = a.size := by
  rw [transported, size_eq_sum_lengths]
  exact transported_length_aux h _ (fun g hg => hg)

/-- Every group of a well-formed container is non-empty. -/
theorem nonempty_group {s : UState A K V} (h : s.WF) {g : KeyGroup K V} (hg : g ∈ s.groups) :
    0 < g.elems.length := by
  have hne := (h.groups_hom g hg).1
  cases hE : g.elems with
  | nil => rw [hE] at hne; exact absurd rfl hne
  | cons z zs => exact Nat.succ_pos _

/-- Symmetry of equality: for well-formed containers whose predicates agree,
`a == b` implies `b == a` ([unord.req.general]/5). -/
theorem UnordEqual.symm {a b : UState A K V} (ha : a.WF) (hb : b.WF)
    (hsame : ∀ k1 k2, a.eq k1 k2 = b.eq k1 k2) (h : a.UnordEqual b) : b.UnordEqual a := by
  classical
  refine ⟨h.1.symm, fun g' hg' => ?_⟩
  -- the transport is injective: distinct a-groups have inequivalent keys
  have hinj : ∀ x (hx : x ∈ a.groups) y (hy : y ∈ a.groups),
      matchGroup h x hx = matchGroup h y hy → x = y := by
    intro x hx y hy hEq
    apply Classical.byContradiction
    intro hne
    have hxy : a.eq x.key y.key = true := by
      rw [hsame]
      exact HashPred.Equiv.trans b.hp (HashPred.Equiv.symm b.hp
        (hEq ▸ (matchGroup_key h hx : b.hp.Equiv _ _))) (matchGroup_key h hy)
    have hd := ha.groups_disj x hx y hy hne
    rw [hxy] at hd
    cases hd
  have hLnodup : (transported a b h).Nodup := by
    rw [transported]
    exact nodup_pmap_of_inj _ _ _ ha.groups_nodup hinj
  -- every b-group is the image of some a-group
  have hhit : ∀ y ∈ b.groups, y ∈ transported a b h := by
    intro y hy
    apply Classical.byContradiction
    intro hny
    have hperm : List.Perm (transported a b h) (b.groups.filter (fun x => decide (x ∈ transported a b h))) :=
      (List.perm_ext_iff_of_nodup hLnodup (nodup_filter _ hb.groups_nodup)).mpr
        (fun z => ⟨fun hz => List.mem_filter.mpr ⟨transported_mem h hz, decide_eq_true hz⟩,
          fun hz => decide_eq_true_iff.mp (List.mem_filter.mp hz).2⟩)
    have h1 : ((b.groups.filter (fun x => decide (x ∈ transported a b h))).map (fun g : KeyGroup K V => g.elems.length)).sum =
        (b.groups.map (fun g : KeyGroup K V => g.elems.length)).sum := by
      rw [← List.Perm.sum_nat (List.Perm.map _ hperm), transported_length h, ← size_eq_sum_lengths, ← h.1]
    have hylen : 0 < y.elems.length := nonempty_group hb hy
    have hf : decide (y ∈ transported a b h) = false := by
      cases hc : decide (y ∈ transported a b h) with
      | false => rfl
      | true => exact absurd (of_decide_eq_true hc) hny
    have hstrict := sum_filter_lt_of_mem (fun g : KeyGroup K V => g.elems.length) (p := fun x => decide (x ∈ transported a b h))
      (fun g hg => nonempty_group hb hg) hy
      hf
    rw [h1] at hstrict
    exact absurd hstrict (Nat.lt_irrefl _)
  obtain ⟨g, hg, hgy⟩ := List.mem_pmap.mp (hhit g' hg')
  refine ⟨g, hg, ?_, List.Perm.symm (hgy ▸ matchGroup_perm h hg)⟩
  rw [hsame]
  exact HashPred.Equiv.symm b.hp (hgy ▸ (matchGroup_key h hg : b.hp.Equiv _ _))

/-- `a != b` is `!(a == b)`. -/
def UnordNotEqual (a b : UState A K V) : Prop := ¬ a.UnordEqual b

/-- The sizes of equivalent-key groups of `a` (the `E_i` of the complexity
clause). -/
def groupSizes (a : UState A K V) : List Nat := a.groups.map (fun g => g.elems.length)

/-- The number of calls to `operator==` in the average case and in the worst
case for `unordered_set`/`unordered_map`: proportional to `N` and to `N²`,
where `N` is `a.size()` (each group has one element, so `is_permutation`
compares at most one pair per group). -/
def equalityCostUnique (a b : UState A K V) : Nat × Nat := (a.size, a.size * a.size)

/-- The cost of comparing one equivalent-key group `Ea` of `a` with its
counterpart `Eb` of `b`: when the elements are in the same order, a single
pass over the `E` elements suffices; otherwise `is_permutation` may need up
to `E²` comparisons. -/
noncomputable def permCost (g g' : KeyGroup K V) : Nat :=
  @ite _ (g.elems = g'.elems) (Classical.propDecidable _) g'.elems.length (g'.elems.length * g'.elems.length)

/-- For `unordered_multiset`/`unordered_multimap`, the number of calls to
`operator==` in the average case is the sum, over the equivalent-key groups
`Ea_i` of `a`, of the cost of comparing `Ea_i` with its counterpart `Eb_i`; in
the worst case it is proportional to `N²`, where `N` is `a.size()`. -/
noncomputable def equalityCostMulti (a b : UState A K V) (h : a.UnordEqual b) : Nat × Nat :=
  ((List.pmap (fun g (hg : g ∈ a.groups) => permCost g (matchGroup h g hg)) a.groups (fun g hg => hg)).sum,
    a.size * a.size)

theorem cost_le_aux {a b : UState A K V} (h : a.UnordEqual b) (ha : a.WF) :
    ∀ (l : List (KeyGroup K V)) (H : ∀ g ∈ l, g ∈ a.groups),
      (List.pmap (fun g (hg : g ∈ a.groups) => permCost g (matchGroup h g hg)) l H).sum ≤
        (l.map (fun g : KeyGroup K V => g.elems.length * g.elems.length)).sum := by
  intro l
  induction l with
  | nil => intro _; exact Nat.le_refl _
  | cons g gs ih =>
    intro H
    rw [List.pmap_cons H, List.map_cons, List.sum_cons, List.sum_cons]
    refine Nat.add_le_add ?_ (ih (fun g' hg' => H g' (List.mem_cons_of_mem _ hg')))
    have hl := List.Perm.length_eq (matchGroup_perm h (H g List.mem_cons_self))
    unfold permCost
    split
    · rw [← hl]
      exact Nat.le_mul_of_pos_left _ (nonempty_group ha (H g List.mem_cons_self))
    · rw [hl]; exact Nat.le_refl _

/-- Without any assumption on the order of the elements, the average-case cost
is at most `Σ E_i²`. -/
theorem equalityCostMulti_le (a b : UState A K V) (h : a.UnordEqual b) (ha : a.WF) :
    (equalityCostMulti a b h).1 ≤ (a.groupSizes.map (fun n => n * n)).sum := by
  unfold equalityCostMulti
  show (List.pmap (fun g (hg : g ∈ a.groups) => permCost g (matchGroup h g hg)) a.groups (fun g hg => hg)).sum ≤
    (a.groupSizes.map (fun n => n * n)).sum
  unfold groupSizes
  rw [List.map_map]
  exact cost_le_aux h ha _ (fun g hg => hg)

/-- The respective elements of corresponding pairs of equivalent-key groups
are arranged in the same order (as is commonly the case, e.g., for unmodified
copies of the same container). -/
def SameOrder (a b : UState A K V) (h : a.UnordEqual b) : Prop :=
  ∀ g (hg : g ∈ a.groups), (matchGroup h g hg).elems = g.elems

theorem cost_eq_aux {a b : UState A K V} (h : a.UnordEqual b) (hs : SameOrder a b h) :
    ∀ (l : List (KeyGroup K V)) (H : ∀ g ∈ l, g ∈ a.groups),
      (List.pmap (fun g (hg : g ∈ a.groups) => permCost g (matchGroup h g hg)) l H).sum =
        (l.map (fun g : KeyGroup K V => g.elems.length)).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons g gs ih =>
    intro H
    rw [List.pmap_cons H, List.map_cons, List.sum_cons, List.sum_cons]
    have he := hs g (H g List.mem_cons_self)
    unfold permCost
    rw [← he, if_pos rfl, he]
    exact congrArg _ (ih (fun g' hg' => H g' (List.mem_cons_of_mem _ hg')))

/-- If the respective elements of corresponding groups are in the same order,
the average-case complexity for multi containers is proportional to `N`: the
cost is exactly `Σ E_i = a.size()`. -/
theorem equalityCostMulti_sameOrder (a b : UState A K V) (h : a.UnordEqual b) (hs : SameOrder a b h) :
    (equalityCostMulti a b h).1 = a.size := by
  unfold equalityCostMulti
  rw [cost_eq_aux h hs _ (fun g hg => hg), ← size_eq_sum_lengths]

/-- The behaviour of a program that uses `operator==` or `operator!=` on
unordered containers is undefined unless the `Pred` function object has the
same behaviour for both containers and the equality comparison function for
`Key` is a refinement of the partition into equivalent-key groups produced by
`Pred` ("no two objects that compare equal fall into different partitions"). -/
def EqualityDefined (a b : UState A K V) (keyEqual : K → K → Bool) : Prop :=
  (∀ k1 k2, a.eq k1 k2 = b.eq k1 k2) ∧
    ∀ k1 k2, keyEqual k1 k2 = true → a.eq k1 k2 = true

end UState

namespace UnordKind

/-- The iterator traits of an unordered associative container
([unord.req.general]/6): `iterator` and `const_iterator` are of at least the
forward iterator category; where the key type and value type are the same,
both are constant iterators. -/
def iteratorTraits (k : UnordKind) (V : Type u) : IteratorTraits V where
  category := IteratorCategory.forward
  valueType := V
  constant := k.iteratorIsConstant

/-- [unord.req.general]/6: the iterators are at least forward. -/
theorem iterator_atLeastForward (k : UnordKind) (V : Type u) :
    (k.iteratorTraits V).category.atLeastForward = true := by
  rfl

/-- [unord.req.general]/6: for `unordered_set` and `unordered_map` (key type
and value type the same) both iterators are constant iterators. -/
theorem iterator_constant_of_valueIsKey (k : UnordKind) (V : Type u)
    (h : k.valueIsKey = true) : (k.iteratorTraits V).constant = true := h

end UnordKind
end CppStd.Containers.Part03

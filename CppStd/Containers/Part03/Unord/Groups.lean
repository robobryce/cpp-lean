import CppStd.Containers.Part03.Unord.Model

/-!
# Consequences of the grouping invariant ([unord.req.general]/5, /6, /9)

Equivalent keys are equivalent-key groups: `find`, `count` and `equal_range`
see exactly the elements whose keys are equivalent to the argument, equivalent
keys land in the same bucket, and a container with unique keys has at most one
element per key.
-/

namespace CppStd.Containers.Part03

open List

/-! ## List helpers -/

theorem List.takeWhile_append_of_forall {α : Type u} {p : α → Bool} (l₁ l₂ : List α)
    (h : ∀ x ∈ l₁, p x = true) : takeWhile p (l₁ ++ l₂) = l₁ ++ takeWhile p l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    rw [cons_append, takeWhile_cons, h x (List.mem_cons_self (a := x)), ih (fun y hy => h y (mem_cons_of_mem _ hy))]
    rfl

theorem List.takeWhile_eq_nil_of_forall {α : Type u} {p : α → Bool} (l : List α)
    (h : ∀ x ∈ l, p x = false) : takeWhile p l = [] := by
  cases l with
  | nil => rfl
  | cons x xs => rw [takeWhile_cons, h x (List.mem_cons_self (a := x))]; simp

theorem List.takeWhile_eq_self_of_forall {α : Type u} {p : α → Bool} (l : List α)
    (h : ∀ x ∈ l, p x = true) : takeWhile p l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [takeWhile_cons, h x (List.mem_cons_self (a := x)), ih (fun y hy => h y (mem_cons_of_mem _ hy))]
    rfl

theorem List.drop_append_of_length {α : Type u} (l₁ l₂ : List α) :
    drop l₁.length (l₁ ++ l₂) = l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem List.drop_append_add_length {α : Type u} (l₁ l₂ : List α) (m : Nat) :
    drop (l₁.length + m) (l₁ ++ l₂) = drop m l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have heq : (x :: xs).length + m = xs.length + m + 1 := by
      simp only [List.length_cons]
      omega
    rw [heq]
    show drop (xs.length + m) (xs ++ l₂) = drop m l₂
    exact ih

namespace UState

variable {A K V : Type u}

/-- Unfold the state's hash function and predicate. -/
theorem eq_def (s : UState A K V) : s.eq = s.hp.eq := rfl
theorem hash_def (s : UState A K V) : s.hash = s.hp.hash := rfl

/-- The invariants are inherited by the tail of the group list. -/
theorem WF.of_cons {s : UState A K V} (h : s.WF) {g : KeyGroup K V} {gs : List (KeyGroup K V)}
    (hg : s.groups = g :: gs) : ({ s with groups := gs }).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have he : s.elems = g.elems ++ gs.flatMap (·.elems) := by simp [UState.elems, hg, flatMap_cons]
  have hids' : s.ids = (g.elems.map Elem.id) ++ ((gs.flatMap (·.elems)).map Elem.id) := by
    simp [UState.ids, he, List.map_append]
  refine ⟨fun g' hg' => h1 g' (hg ▸ List.mem_cons_of_mem _ hg'),
    fun g1 hg1 g2 hg2 hne => h2 g1 (hg ▸ List.mem_cons_of_mem _ hg1) g2 (hg ▸ List.mem_cons_of_mem _ hg2) hne,
    (List.nodup_append.mp (hids' ▸ h3)).2.1, h4, h5, ?_⟩
  intro id hid
  have hid' : id ∈ (gs.flatMap (·.elems)).map Elem.id := hid
  exact h6 id (hids' ▸ List.mem_append_right _ hid')

/-- Distinct groups are distinct list elements: a group listed twice would list
its elements' identities twice. -/
theorem WF.groups_nodup_aux : ∀ (l : List (KeyGroup K V)) (s : UState A K V), s.WF → s.groups = l →
    l.Nodup := by
  intro l
  induction l with
  | nil => intro _ _ _; exact nodup_nil
  | cons g gs ih =>
    intro s h hg
    rw [nodup_cons]
    constructor
    · intro hmem
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil g.elems (h.groups_hom g (hg ▸ (List.mem_cons_self (a := g)))).1
      have helems : s.elems = g.elems ++ gs.flatMap (·.elems) := by
        simp [UState.elems, hg, flatMap_cons]
      have hids : s.ids = (g.elems.map Elem.id) ++ (gs.flatMap (·.elems)).map Elem.id := by
        simp [UState.ids, helems, List.map_append]
      obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp (hids ▸ h.ids_nodup)
      have h₁ : Elem.id e ∈ g.elems.map Elem.id := List.mem_map.mpr ⟨e, he, rfl⟩
      have h₂ : Elem.id e ∈ (gs.flatMap (·.elems)).map Elem.id :=
        List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨g, hmem, he⟩, rfl⟩
      exact hdisj _ h₁ _ h₂ rfl
    · exact ih { s with groups := gs } (WF.of_cons h hg) rfl

/-- Groups are distinct list elements. -/
theorem WF.groups_nodup {s : UState A K V} (h : s.WF) : s.groups.Nodup :=
  WF.groups_nodup_aux _ s h rfl

/-- Every element belongs to a group whose key it is equivalent to. -/
theorem WF.elem_group {s : UState A K V} (h : s.WF) {e : Elem V} (he : e ∈ s.elems) :
    ∃ g ∈ s.groups, e ∈ g.elems ∧ s.eq (s.key e) g.key = true := by
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp he
  exact ⟨g, hg, hm, (h.groups_hom g hg).2 e hm⟩

/-- Elements with equivalent keys are in the same group ([unord.req.general]/6:
elements with equivalent keys are grouped together). -/
theorem WF.same_group_of_equiv {s : UState A K V} (h : s.WF) {e1 e2 : Elem V}
    (he1 : e1 ∈ s.elems) (he2 : e2 ∈ s.elems) (heq : s.eq (s.key e1) (s.key e2) = true) :
    ∃ g ∈ s.groups, e1 ∈ g.elems ∧ e2 ∈ g.elems := by
  obtain ⟨g1, hg1, hm1, hk1⟩ := WF.elem_group h he1
  obtain ⟨g2, hg2, hm2, hk2⟩ := WF.elem_group h he2
  by_cases hne : g1 = g2
  · exact ⟨g1, hg1, hm1, hne ▸ hm2⟩
  · exfalso
    have hk1' : s.hp.eq g1.key (s.key e1) = true := Eq.trans (s.hp.symm g1.key (s.key e1)) hk1
    have h12 : s.eq g1.key g2.key = true :=
      s.hp.trans g1.key (s.key e1) g2.key hk1' (s.hp.trans (s.key e1) (s.key e2) g2.key heq hk2)
    rw [h.groups_disj g1 hg1 g2 hg2 hne] at h12
    exact Bool.noConfusion h12

/-- An element of a group `g'` that is not the group matching `k` has a key
not equivalent to `k`. -/
theorem WF.key_notEquiv_of_ne {s : UState A K V} (h : s.WF) {g g' : KeyGroup K V}
    (hg : g ∈ s.groups) (hg' : g' ∈ s.groups) (hne : g' ≠ g) (hk : s.eq g.key k = true)
    {e : Elem V} (he : e ∈ g'.elems) : s.eq (s.key e) k = false := by
  have hk' : s.eq g'.key g.key = false := h.groups_disj g' hg' g hg hne
  have hke : s.eq (s.key e) g'.key = true := (h.groups_hom g' hg').2 e he
  cases hc : s.eq (s.key e) k with
  | false => rfl
  | true =>
    exfalso
    have : s.eq g'.key k = true := s.hp.trans g'.key (s.key e) k (s.hp.symm g'.key (s.key e) ▸ hke) hc
    have : s.eq g'.key g.key = true := s.hp.trans g'.key k g.key this (s.hp.symm k g.key ▸ hk)
    rw [hk'] at this
    exact Bool.noConfusion this

/-- [unord.req.general]/6: the elements with keys equivalent to `k` form exactly
one equivalent-key group. -/
theorem withKey_eq_group : ∀ (l : List (KeyGroup K V)) (s : UState A K V) (k : K), s.WF → s.groups = l →
    s.withKey k = ((l.find? (fun g => s.eq g.key k)).map (·.elems) |>.getD []) := by
  intro l
  induction l with
  | nil => intro s k _ hg; simp only [withKey, UState.elems, hg]; rfl
  | cons g gs ih =>
    intro s k h hg
    have helems : s.elems = g.elems ++ gs.flatMap (·.elems) := by simp [UState.elems, hg, flatMap_cons]
    have htail := WF.of_cons h hg
    have hg0 : g ∈ s.groups := hg ▸ List.mem_cons_self (a := g)
    rw [withKey, helems, List.filter_append]
    cases hk : s.eq g.key k with
    | true =>
      rw [find?_cons, hk]
      simp only [Option.map_some, Option.getD_some]
      have hall : ∀ a ∈ g.elems, s.eq (s.key a) k = true := fun a ha =>
        s.hp.trans (s.key a) g.key k ((h.groups_hom g hg0).2 a ha : s.hp.eq _ _ = true) hk
      have hnil' : (gs.flatMap (·.elems)).filter (fun e => s.eq (s.key e) k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he hke
        obtain ⟨g', hg', hme'⟩ := List.mem_flatMap.mp he
        have hne : g' ≠ g := fun hEq =>
          (List.nodup_cons.mp (hg ▸ WF.groups_nodup h)).1 (hEq ▸ hg')
        rw [WF.key_notEquiv_of_ne h hg0 (hg ▸ List.mem_cons_of_mem _ hg') hne hk hme'] at hke
        exact Bool.noConfusion hke
      rw [List.filter_eq_self.mpr hall, hnil', List.append_nil]
    | false =>
      have hnil : g.elems.filter (fun e => s.eq (s.key e) k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he hke
        have hke' : s.hp.eq g.key (s.key e) = true :=
          Eq.trans (s.hp.symm g.key (s.key e)) ((h.groups_hom g hg0).2 e he)
        have hk' : s.hp.eq g.key k = false := hk
        have := s.hp.trans g.key (s.key e) k hke' hke
        rw [hk'] at this
        exact Bool.noConfusion this
      rw [find?_cons, hk]
      simp only [List.filter_append, hnil, List.nil_append]
      exact ih { s with groups := gs } k htail rfl

end UState

/-- Elements of `takeWhile p l` are in `l` and satisfy `p`. -/
theorem List.mem_takeWhile {α : Type u} {p : α → Bool} {l : List α} {x : α} (h : x ∈ takeWhile p l) :
    x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [takeWhile_cons] at h
    split at h
    · rename_i hy
      rcases List.mem_cons.mp h with h | h
      · subst h; exact ⟨by simp, hy⟩
      · obtain ⟨h1, h2⟩ := ih h; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · exact absurd h (by simp)

/-- The first element left by `dropWhile p l` fails `p`. -/
theorem List.dropWhile_head {α : Type u} {p : α → Bool} {l : List α} {x : α}
    (h : (dropWhile p l).head? = some x) : p x = false := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [dropWhile_cons] at h
    split at h
    · exact ih h
    · rename_i hpy
      simp only [List.head?_cons, Option.some.injEq] at h
      rw [← h]
      cases hy : p y with
      | false => rfl
      | true => exact absurd hy hpy

namespace UState

variable {A K V : Type u}

/-- [unord.req.general] `b.count(k)`: the number of elements with key equivalent
to `k` is the size of the equivalent-key group of `k`, zero if there is none. -/
theorem count_eq_group_length {s : UState A K V} (h : s.WF) (k : K) :
    s.count k = ((s.group? k).map (·.elems.length) |>.getD 0) := by
  rw [count, List.countP_eq_length_filter]
  have hw : s.withKey k = ((s.group? k).map (·.elems) |>.getD []) := withKey_eq_group _ s k h rfl
  unfold withKey at hw
  rw [hw]
  cases s.group? k with
  | none => rfl
  | some g => simp

/-- `group? k` is the first group whose key is equivalent to `k`. -/
theorem group?_find {s : UState A K V} (k : K) :
    s.group? k = s.groups.find? (fun g => s.eq g.key k) := rfl

/-- [unord.req.general] `b.find(k)`: the iterator refers to the first element
whose key is equivalent to `k`. -/
theorem find_eq_withKey_head {s : UState A K V} (h : s.WF) (k : K) :
    s.find k = ((s.withKey k).head? |>.map Elem.id) := by
  have : s.find k = ((s.group? k).bind (·.elems.head?) |>.map Elem.id) := rfl
  rw [this, withKey_eq_group _ s k h rfl]
  cases hg : s.groups.find? (fun g => s.eq g.key k) with
  | none => simp [UState.group?, hg]
  | some g =>
    have hg' : s.group? k = some g := hg
    rw [hg']
    simp

/-- If `find(k)` is dereferenceable, its element has a key equivalent to `k`. -/
theorem find_some {s : UState A K V} (h : s.WF) {k : K} {id : Nat} (hf : s.find k = some id) :
    ∃ e ∈ s.elems, e.id = id ∧ s.eq (s.key e) k = true := by
  rw [find_eq_withKey_head h] at hf
  cases hw : (s.withKey k).head? with
  | none => rw [hw] at hf; simp at hf
  | some e =>
    rw [hw] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    have he : e ∈ s.withKey k := by
      obtain ⟨es, hes⟩ := List.head?_eq_some_iff.mp hw
      rw [hes]
      exact List.mem_cons_self (a := e)
    obtain ⟨he', hp⟩ := List.mem_filter.mp he
    exact ⟨e, he', hf, hp⟩

/-- `find(k) == end()` exactly when no element has an equivalent key. -/
theorem find_eq_none_iff_count_zero {s : UState A K V} (h : s.WF) (k : K) :
    s.find k = none ↔ s.count k = 0 := by
  rw [find_eq_withKey_head h]
  have hc : s.count k = (s.withKey k).length := List.countP_eq_length_filter
  rw [hc]
  cases hw : s.withKey k <;> simp [hw]

/-- [unord.req.general] `b.contains(k)` is `b.find(k) != b.end()`. -/
theorem contains_eq {s : UState A K V} (k : K) : s.contains k = (s.find k != none) := rfl

/-- [unord.req.general]/9: keys with the same hash code appear in the same
bucket; by [unord.req.general]/5 equivalent keys do. -/
theorem bucketOf_equiv {s : UState A K V} (h : s.WF) {k1 k2 : K} (heq : s.eq k1 k2 = true) :
    s.bucketOf k1 = s.bucketOf k2 := by
  show s.hp.hash k1 % s.bucketCount = s.hp.hash k2 % s.bucketCount
  rw [h.agrees k1 k2 heq]

/-- The elements of bucket `n` are the elements of the groups whose key hashes
into bucket `n`. -/
theorem mem_bucketElems_iff {s : UState A K V} (n : Nat) (e : Elem V) :
    e ∈ s.bucketElems n ↔ ∃ g ∈ s.groups, e ∈ g.elems ∧ s.bucketOf g.key = n := by
  simp only [bucketElems, bucketGroups, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, he⟩; exact ⟨a, ha, he, beq_iff_eq.mp hb⟩
  · rintro ⟨g, hg, he, hb⟩; exact ⟨g, ⟨hg, beq_iff_eq.mpr hb⟩, he⟩

/-- [unord.req.general]/6: in a container with unique keys, at most one element
has a key equivalent to a given key. -/
theorem UnordKind.UniqueKeys.count_le_one {s : UState A K V} (h : s.WF) (hu : UnordKind.UniqueKeys s) (k : K) :
    s.count k ≤ 1 := by
  rw [count_eq_group_length h]
  cases hg : s.group? k with
  | none => exact Nat.zero_le _
  | some g =>
    have hg' : s.groups.find? (fun g => s.eq g.key k) = some g := hg
    have hmem : g ∈ s.groups := List.mem_of_find?_eq_some hg'
    simp [hu g hmem]

/-- [unord.req.general] `b.equal_range(k)`: the elements in the returned range
are exactly those with keys equivalent to `k`. -/
theorem equalElems_eq_withKey_aux : ∀ (l : List (KeyGroup K V)) (s : UState A K V) (k : K),
    s.WF → s.groups = l → s.equalElems k = s.withKey k := by
  intro l
  induction l with
  | nil => intro s k _ hg; simp [equalElems, withKey, UState.elems, hg, List.flatMap_nil, count, rangeStart, nonMatch]
  | cons g gs ih =>
    intro s k h hg
    have htail := WF.of_cons h hg
    have hg0 : g ∈ s.groups := hg ▸ List.mem_cons_self (a := g)
    have helems : s.elems = g.elems ++ gs.flatMap (·.elems) := by simp [UState.elems, hg, flatMap_cons]
    simp only [equalElems, rangeStart, count, helems, withKey, List.filter_append]
    cases hk : s.eq g.key k with
    | true =>
      have hall : ∀ a ∈ g.elems, s.eq (s.key a) k = true := fun a ha =>
        s.hp.trans (s.key a) g.key k ((h.groups_hom g hg0).2 a ha : s.hp.eq _ _ = true) hk
      have hgf : g.elems.filter (fun e => s.eq (s.key e) k) = g.elems := List.filter_eq_self.mpr hall
      have hRnil : (gs.flatMap (·.elems)).filter (fun e => s.eq (s.key e) k) = [] :=
        List.filter_eq_nil_iff.mpr (fun e he hke => by
          obtain ⟨g', hg', hme'⟩ := List.mem_flatMap.mp he
          have hne : g' ≠ g := fun hEq => (List.nodup_cons.mp (hg ▸ WF.groups_nodup h)).1 (hEq ▸ hg')
          rw [WF.key_notEquiv_of_ne h hg0 (hg ▸ List.mem_cons_of_mem _ hg') hne hk hme'] at hke
          exact Bool.noConfusion hke)
      have htake : (g.elems ++ gs.flatMap (·.elems)).takeWhile (s.nonMatch k) = [] := by
        cases hg0' : g.elems with
        | nil => exact absurd hg0' (h.groups_hom g hg0).1
        | cons e es =>
          rw [cons_append, takeWhile_cons, show s.nonMatch k e = false from by
            simp only [nonMatch, hall e (by rw [hg0']; exact List.mem_cons_self (a := e)), Bool.not_true]]
          rfl
      rw [htake, List.length_nil, List.drop_zero, List.countP_append, List.countP_eq_length_filter, hgf,
        List.countP_eq_length_filter, hRnil]
      simp only [List.length_nil, Nat.add_zero]
      rw [List.take_append, List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
    | false =>
      have hgf : g.elems.filter (fun e => s.eq (s.key e) k) = [] :=
        List.filter_eq_nil_iff.mpr (fun e he hke => by
          have hke' : s.hp.eq g.key (s.key e) = true :=
            Eq.trans (s.hp.symm g.key (s.key e)) ((h.groups_hom g hg0).2 e he)
          have hk' : s.hp.eq g.key k = false := hk
          have := s.hp.trans g.key (s.key e) k hke' hke
          rw [hk'] at this
          exact Bool.noConfusion this)
      have htake : (g.elems ++ gs.flatMap (·.elems)).takeWhile (s.nonMatch k) =
          g.elems ++ (gs.flatMap (·.elems)).takeWhile (s.nonMatch k) := by
        rw [List.takeWhile_append_of_forall]
        intro e he
        have hne : s.eq (s.key e) k = false := by
          have hke' : s.hp.eq g.key (s.key e) = true :=
            Eq.trans (s.hp.symm g.key (s.key e)) ((h.groups_hom g hg0).2 e he)
          cases hc : s.eq (s.key e) k with
          | false => rfl
          | true =>
            have hk' : s.hp.eq g.key k = false := hk
            have := s.hp.trans g.key (s.key e) k hke' hc
            rw [hk'] at this
            exact Bool.noConfusion this
        simp only [nonMatch, hne, Bool.not_false]
      rw [htake, List.length_append, List.drop_append_add_length, hgf, List.nil_append,
        List.countP_append, List.countP_eq_length_filter, hgf]
      simp only [List.length_nil, Nat.add_zero, Nat.zero_add]
      exact ih { s with groups := gs } k htail rfl

/-- The elements in `equal_range(k)` are exactly the elements with keys
equivalent to `k`. -/
theorem equalElems_eq_withKey {s : UState A K V} (h : s.WF) (k : K) :
    s.equalElems k = s.withKey k := equalElems_eq_withKey_aux _ s k h rfl

/-- [unord.req.general] `b.equal_range(k)`: `make_pair(b.end(), b.end())` if no
such elements exist, and the elements at positions `[rangeStart, rangeEnd)` are
those with equivalent keys. -/
theorem equalRange_of_find_none {s : UState A K V} (h : s.WF) {k : K} (hf : s.find k = none) :
    s.rangeStart k = s.size ∧ s.rangeEnd k = s.size := by
  have hc : (s.withKey k).length = 0 := by
    have := (find_eq_none_iff_count_zero h k).mp hf
    rw [count, List.countP_eq_length_filter] at this
    exact this
  have hw : s.withKey k = [] := List.eq_nil_of_length_eq_zero hc
  have hc' : s.count k = 0 := by rw [count, List.countP_eq_length_filter]; exact hc
  have hpre : s.elems.takeWhile (s.nonMatch k) = s.elems :=
    List.takeWhile_eq_self_of_forall _ (fun e he => by
      have hne : e ∉ s.withKey k := by rw [hw]; simp
      show !s.eq (s.key e) k = true
      cases hke : s.eq (s.key e) k with
      | false => rfl
      | true => exact absurd (List.mem_filter.mpr ⟨he, hke⟩) hne)
  constructor
  · rw [rangeStart, hpre]; rfl
  · rw [rangeEnd, rangeStart, hpre, hc']
    exact (Nat.add_zero _).trans rfl

end UState

end CppStd.Containers.Part03

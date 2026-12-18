import CppStd.Containers.Part03.Unord.Ops

/-!
# Well-formedness is preserved by the operations

Construction, insertion (with or without a rehash), erasure, extraction and
`clear()` keep the state well-formed ([unord.req.general]/5, /6, /9), and the
insertion preserves the validity of iterators when no rehash is needed.
-/

namespace CppStd.Containers.Part03

namespace UState

variable {A K V : Type u}

theorem idsOf_cons (g : KeyGroup K V) (gs : List (KeyGroup K V)) :
    idsOf (g :: gs) = g.elems.map Elem.id ++ idsOf gs := by
  simp [idsOf, List.flatMap_cons, List.map_append]

theorem mem_idsOf_iff {l : List (KeyGroup K V)} {x : Nat} :
    x ∈ idsOf l ↔ ∃ g ∈ l, ∃ e ∈ g.elems, e.id = x := by
  simp only [idsOf, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨e, ⟨g, hg, he⟩, rfl⟩; exact ⟨g, hg, e, he, rfl⟩
  · rintro ⟨g, hg, e, he, rfl⟩; exact ⟨e, ⟨g, hg, he⟩, rfl⟩

/-- Membership in a list modified by `replaceFirst`: a group is either the
image of the first group satisfying `p`, or an original group. -/
theorem mem_replaceFirst {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    {l : List (KeyGroup K V)} {g' : KeyGroup K V} (h : g' ∈ replaceFirst p f l) :
    (∃ g ∈ l, p g = true ∧ g' = f g) ∨ g' ∈ l := by
  induction l with
  | nil => simp [replaceFirst] at h
  | cons g gs ih =>
    rw [replaceFirst] at h
    split at h
    · rename_i hp
      rcases List.mem_cons.mp h with h1 | h1
      · exact Or.inl ⟨g, List.mem_cons_self (a := g), hp, h1⟩
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.mp h with h1 | h1
      · exact Or.inr (h1 ▸ List.mem_cons_self (a := g))
      · rcases ih h1 with ⟨g', hg', hp', hEq⟩ | h2
        · exact Or.inl ⟨g', List.mem_cons_of_mem _ hg', hp', hEq⟩
        · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- `replaceFirst` with a function that keeps the keys keeps the keys. -/
theorem map_key_replaceFirst {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    (hf : ∀ g, (f g).key = g.key) (l : List (KeyGroup K V)) :
    (replaceFirst p f l).map (·.key) = l.map (·.key) := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    rw [replaceFirst]
    split
    · simp [hf g, ih]
    · simp [ih]

/-- Membership in the identities of a list modified by `replaceFirst`. -/
theorem mem_idsOf_replaceFirst {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    {l : List (KeyGroup K V)} {e : Elem V}
    (hf : ∀ g, (f g).elems = g.elems ++ [e])
    {x : Nat} (h : x ∈ idsOf (replaceFirst p f l)) : x ∈ idsOf l ∨ x = e.id := by
  rw [mem_idsOf_iff] at h
  obtain ⟨g', hg', e', he', hxE⟩ := h
  rcases mem_replaceFirst hg' with ⟨g, hg, _, hEq⟩ | h2
  · rw [hEq, hf g] at he'
    rcases List.mem_append.mp he' with h1 | h1
    · exact Or.inl (mem_idsOf_iff.mpr ⟨g, hg, e', h1, hxE⟩)
    · rw [List.mem_singleton] at h1
      exact Or.inr (by rw [← hxE, h1])
  · exact Or.inl (mem_idsOf_iff.mpr ⟨g', h2, e', he', hxE⟩)

/-- The identities of a list whose first group had `e` appended. -/
theorem idsOf_cons_append {f : KeyGroup K V → KeyGroup K V} {e : Elem V}
    (hf : ∀ g, (f g).elems = g.elems ++ [e]) (g : KeyGroup K V) (gs : List (KeyGroup K V)) :
    idsOf (f g :: gs) = ((g.elems.map Elem.id) ++ [e.id]) ++ idsOf gs := by
  unfold idsOf
  rw [List.flatMap_cons, hf g, List.map_append, List.map_append]
  rfl

/-- Nodup of identities is preserved by appending a fresh element inside a
group of the list. -/
theorem nodup_idsOf_replaceFirst {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    {l : List (KeyGroup K V)} {e : Elem V}
    (hf : ∀ g, (f g).elems = g.elems ++ [e])
    (hnd : (idsOf l).Nodup) (hfresh : ∀ x ∈ idsOf l, x ≠ e.id) :
    (idsOf (replaceFirst p f l)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons g gs ih =>
    rw [idsOf_cons] at hnd
    obtain ⟨h1, h2, hdisj⟩ := List.nodup_append.mp hnd
    have hfresh' : ∀ x ∈ idsOf gs, x ≠ e.id := fun x hx =>
      hfresh x (show x ∈ idsOf (g :: gs) by rw [idsOf_cons]; exact List.mem_append_right _ hx)
    rw [replaceFirst]
    split
    · rw [idsOf_cons_append hf g gs, List.nodup_append]
      refine ⟨?_, h2, ?_⟩
      · refine List.nodup_append.mpr ⟨h1, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        intro hEq
        obtain ⟨y, hy, hEy⟩ := List.mem_map.mp ha
        exact hfresh _ (mem_idsOf_iff.mpr ⟨g, List.mem_cons_self (a := g), y, hy, hEq ▸ hEy⟩) rfl
      · intro a ha b hb
        rcases List.mem_append.mp ha with h1' | h1'
        · exact hdisj _ h1' _ hb
        · rw [List.mem_singleton] at h1'
          intro hEq
          exact hfresh' _ hb (by rw [← hEq]; exact h1')
    · rw [idsOf_cons, List.nodup_append]
      refine ⟨h1, ih h2 hfresh', ?_⟩
      intro a ha b hb
      rcases mem_idsOf_replaceFirst hf hb with h1' | h1'
      · exact hdisj _ ha _ h1'
      · subst h1'
        intro hEq
        obtain ⟨y, hy, hEy⟩ := List.mem_map.mp ha
        exact hfresh _ (mem_idsOf_iff.mpr ⟨g, List.mem_cons_self (a := g), y, hy, hEy ▸ hEq⟩) rfl

end UState

namespace UState

variable {A K V : Type u} (s : UState A K V)

/-- Membership in `replaceFirst p f (g :: gs)` when `p g`. -/
theorem mem_replaceFirst_cons_true {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    {g : KeyGroup K V} {gs : List (KeyGroup K V)} {x : KeyGroup K V} (hp : p g = true)
    (h : x ∈ replaceFirst p f (g :: gs)) : x = f g ∨ x ∈ gs := by
  rw [replaceFirst, hp] at h
  simp only [if_true] at h
  exact List.mem_cons.mp h

/-- Membership in `replaceFirst p f (g :: gs)` when `¬ p g`. -/
theorem mem_replaceFirst_cons_false {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    {g : KeyGroup K V} {gs : List (KeyGroup K V)} {x : KeyGroup K V} (hp : p g = false)
    (h : x ∈ replaceFirst p f (g :: gs)) : x = g ∨ x ∈ replaceFirst p f gs := by
  rw [replaceFirst, hp] at h
  simp only [Bool.false_eq_true, if_false] at h
  exact List.mem_cons.mp h

/-- Every group of a modified list has the key of an original group. -/
theorem orig_key_replaceFirst {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    (hf : ∀ g, (f g).key = g.key) {l : List (KeyGroup K V)} {x : KeyGroup K V}
    (h : x ∈ replaceFirst p f l) : ∃ o ∈ l, x.key = o.key := by
  rcases mem_replaceFirst h with ⟨g, hg, _, hEq⟩ | h2
  · exact ⟨g, hg, by rw [hEq, hf g]⟩
  · exact ⟨x, h2, rfl⟩

/-- A pairwise statement about the keys of distinct groups of a list is
inherited by `replaceFirst` (given the keys are kept and `f g ≠ g`). -/
theorem pair_replaceFirst {p : KeyGroup K V → Bool} {f : KeyGroup K V → KeyGroup K V}
    (hf : ∀ g, (f g).key = g.key) (hfne : ∀ g, f g ≠ g) {l : List (KeyGroup K V)} (hnodup : l.Nodup)
    {Q : K → K → Prop} (hQ : ∀ g1 ∈ l, ∀ g2 ∈ l, g1 ≠ g2 → Q g1.key g2.key)
    {g1' g2' : KeyGroup K V} (h1 : g1' ∈ replaceFirst p f l) (h2 : g2' ∈ replaceFirst p f l)
    (hne : g1' ≠ g2') : Q g1'.key g2'.key := by
  induction l with
  | nil => simp [replaceFirst] at h1
  | cons g gs ih =>
    rw [List.nodup_cons] at hnodup
    have hQ' : ∀ g1 ∈ gs, ∀ g2 ∈ gs, g1 ≠ g2 → Q g1.key g2.key :=
      fun g1 hg1 g2 hg2 hne' => hQ g1 (List.mem_cons_of_mem _ hg1) g2 (List.mem_cons_of_mem _ hg2) hne'
    cases hp : p g with
    | true =>
      rcases mem_replaceFirst_cons_true hp h1 with hEq1 | hMem1 <;>
        rcases mem_replaceFirst_cons_true hp h2 with hEq2 | hMem2
      · exact absurd (hEq1.trans hEq2.symm) hne
      · have hk1 : g1'.key = g.key := by rw [hEq1, hf g]
        have hk2 : g2'.key = g2'.key := rfl
        show Q g1'.key g2'.key
        rw [hk1]
        exact hQ g (List.mem_cons_self (a := g)) g2' (List.mem_cons_of_mem _ hMem2)
          (fun hEq => hnodup.1 (hEq ▸ hMem2))
      · have hk2 : g2'.key = g.key := by rw [hEq2, hf g]
        show Q g1'.key g2'.key
        rw [hk2]
        exact hQ g1' (List.mem_cons_of_mem _ hMem1) g (List.mem_cons_self (a := g))
          (fun hEq => hnodup.1 (hEq ▸ hMem1))
      · exact hQ' g1' hMem1 g2' hMem2 hne
    | false =>
      rcases mem_replaceFirst_cons_false hp h1 with hEq1 | hMem1 <;>
        rcases mem_replaceFirst_cons_false hp h2 with hEq2 | hMem2
      · exact absurd (hEq1.trans hEq2.symm) hne
      · obtain ⟨g2, hg2, hk2⟩ := orig_key_replaceFirst hf hMem2
        have hk1 : g1'.key = g.key := by rw [hEq1]
        show Q g1'.key g2'.key
        rw [hk1, hk2]
        exact hQ g (List.mem_cons_self (a := g)) g2 (List.mem_cons_of_mem _ hg2)
          (fun hEq => hnodup.1 (hEq ▸ hg2))
      · obtain ⟨g1, hg1, hk1⟩ := orig_key_replaceFirst hf hMem1
        have hk2 : g2'.key = g.key := by rw [hEq2]
        show Q g1'.key g2'.key
        rw [hk1, hk2]
        exact hQ g1 (List.mem_cons_of_mem _ hg1) g (List.mem_cons_self (a := g))
          (fun hEq => hnodup.1 (hEq ▸ hg1))
      · exact ih hnodup.2 hQ' hMem1 hMem2

/-- Bumping the counter keeps the state well-formed. -/
theorem WF.bump (h : s.WF) : s.bump.WF := by
  refine ⟨h.groups_hom, h.groups_disj, h.ids_nodup, h.buckets_pos, h.agrees, ?_⟩
  intro id hid
  exact Nat.lt_succ_of_lt (h.ids_lt_next id hid)

/-- Rehashing keeps the state well-formed. -/
theorem WF.rehashTo (h : s.WF) {B : Nat} (hB : 0 < B) : (s.rehashTo B).WF :=
  ⟨h.groups_hom, h.groups_disj, h.ids_nodup, hB, h.agrees, h.ids_lt_next⟩

/-- Appending a fresh element to the group of an equivalent key keeps the state
well-formed. -/
theorem WF.appendToGroup (h : s.WF) {k : K} {e : Elem V} (he : s.key e = k)
    (hfresh : e.id = s.nextId)
    (hp : anyGroup (fun g => s.eq g.key k) s.groups = true) :
    (s.bump.appendToGroup k e).WF := by
  have hf : ∀ g : KeyGroup K V, ({ g with elems := g.elems ++ [e] } : KeyGroup K V).elems = g.elems ++ [e] :=
    fun _ => rfl
  have hfk : ∀ g : KeyGroup K V, ({ g with elems := g.elems ++ [e] } : KeyGroup K V).key = g.key :=
    fun _ => rfl
  have hgroups : (s.bump.appendToGroup k e).groups =
      replaceFirst (fun g => s.eq g.key k) (fun g => { g with elems := g.elems ++ [e] }) s.groups := rfl
  have hids : (s.bump.appendToGroup k e).ids = idsOf (replaceFirst (fun g => s.eq g.key k) (fun g => { g with elems := g.elems ++ [e] }) s.groups) := rfl
  have hfresh' : ∀ x ∈ s.ids, x ≠ e.id := fun x hx => by
    intro hEq
    have := h.ids_lt_next x hx
    rw [hEq, hfresh] at this
    exact absurd this (Nat.lt_irrefl _)
  have hidsl : ∀ x ∈ idsOf s.groups, x < s.nextId := h.ids_lt_next
  refine ⟨?_, ?_, ?_, h.buckets_pos, h.agrees, ?_⟩
  · intro g' hg'
    rcases mem_replaceFirst (hgroups ▸ hg') with ⟨g, hg, hpg, hEq⟩ | h2
    · subst hEq
      refine ⟨by cases hg0 : g.elems with
        | nil => exact absurd hg0 (h.groups_hom g hg).1
        | cons x xs => simp, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact (h.groups_hom g hg).2 x hx'
      · have hx'' : x = e := List.mem_singleton.mp hx'
        rw [hx'']
        show s.hp.eq (s.keyOf e.value) g.key = true
        rw [s.hp.symm (s.keyOf e.value) g.key]
        have he' : s.keyOf e.value = k := he
        rw [he']
        exact hpg
    · exact h.groups_hom g' h2
  · intro g1' hg1 g2' hg2 hne
    have hfne : ∀ g : KeyGroup K V, { g with elems := g.elems ++ [e] } ≠ g := fun g hEq => by
      have := congrArg KeyGroup.elems hEq
      simp at this
    show s.eq g1'.key g2'.key = false
    exact pair_replaceFirst (Q := fun a b => s.eq a b = false) hfk hfne (WF.groups_nodup h) h.groups_disj
      (h1 := hgroups ▸ hg1) (h2 := hgroups ▸ hg2) hne
  · rw [hids]
    refine nodup_idsOf_replaceFirst hf h.ids_nodup hfresh'
  · intro x hx
    have hnext : (s.bump.appendToGroup k e).nextId = s.nextId + 1 := rfl
    rw [hnext]
    rcases mem_idsOf_replaceFirst hf (hids ▸ hx) with h1' | h1'
    · exact Nat.lt_succ_of_lt (hidsl x h1')
    · rw [h1']
      exact hfresh ▸ Nat.lt_succ_self s.nextId

/-- If some group satisfies `p`, `anyGroup p l` is true. -/
theorem anyGroup_of_mem {p : KeyGroup K V → Bool} {l : List (KeyGroup K V)} {g : KeyGroup K V}
    (hg : g ∈ l) (hp : p g = true) : anyGroup p l = true := by
  unfold anyGroup
  induction l with
  | nil => cases hg
  | cons x xs ih =>
    rw [List.find?_cons]
    split
    · rfl
    · rename_i hpx
      rcases List.mem_cons.mp hg with hEq | hg'
      · rw [hEq] at hp
        rw [hpx] at hp
        exact Bool.noConfusion hp
      · exact ih hg'

/-- Adding a fresh single-element group whose key is equivalent to no existing
group's key keeps the state well-formed. -/
theorem WF.addGroup (h : s.WF) {k : K} {e : Elem V} (he : s.key e = k)
    (hfresh : e.id = s.nextId) (hp : anyGroup (fun g => s.eq g.key k) s.groups = false) :
    (s.bump.addGroup k e).WF := by
  have hp' : ∀ g ∈ s.groups, s.eq g.key k = false := by
    intro g hg
    cases hb : s.eq g.key k with
    | false => rfl
    | true =>
      exfalso
      rw [anyGroup_of_mem hg hb] at hp
      exact Bool.noConfusion hp
  have hfresh' : ∀ x ∈ s.ids, x ≠ e.id := fun x hx => by
    intro hEq
    have := h.ids_lt_next x hx
    rw [hEq, hfresh] at this
    exact absurd this (Nat.lt_irrefl _)
  have hids : (s.bump.addGroup k e).ids = s.ids ++ [e.id] := by
    simp [UState.addGroup, UState.ids, UState.elems, List.flatMap_append, List.map_append, List.map_singleton]
    rfl
  have hnext : (s.bump.addGroup k e).nextId = s.nextId + 1 := rfl
  refine ⟨?_, ?_, ?_, h.buckets_pos, h.agrees, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact h.groups_hom g' hg'
    · have hg'' : g' = ⟨k, [e]⟩ := List.mem_singleton.mp hg'
      rw [hg'']
      refine ⟨by simp, fun x hx => ?_⟩
      have hx' : x = e := List.mem_singleton.mp hx
      rw [hx']
      show s.hp.eq (s.keyOf e.value) k = true
      have he' : s.keyOf e.value = k := he
      rw [he']
      exact s.hp.refl k
  · intro g1' hg1 g2' hg2 hne
    rcases List.mem_append.mp hg1 with hg1 | hg1 <;> rcases List.mem_append.mp hg2 with hg2 | hg2
    · exact h.groups_disj g1' hg1 g2' hg2 hne
    · have hg2' : g2' = ⟨k, [e]⟩ := List.mem_singleton.mp hg2
      rw [hg2']
      show s.eq g1'.key k = false
      exact hp' g1' hg1
    · have hg1' : g1' = ⟨k, [e]⟩ := List.mem_singleton.mp hg1
      rw [hg1']
      show s.hp.eq k g2'.key = false
      rw [s.hp.symm k g2'.key]
      exact hp' g2' hg2
    · have hg1' : g1' = ⟨k, [e]⟩ := List.mem_singleton.mp hg1
      have hg2' : g2' = ⟨k, [e]⟩ := List.mem_singleton.mp hg2
      exact absurd (hg1'.trans hg2'.symm) hne
  · rw [hids]
    exact List.nodup_append.mpr ⟨h.ids_nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
      fun a ha _ hb => by rw [List.mem_singleton] at hb; subst hb; exact hfresh' a ha⟩
  · rw [hnext]
    intro x hx
    rw [hids] at hx
    rcases List.mem_append.mp hx with h1' | h1'
    · exact Nat.lt_succ_of_lt (h.ids_lt_next x h1')
    · have h1'' : x = e.id := List.mem_singleton.mp h1'
      rw [h1'', hfresh]
      omega

end UState

namespace UState

variable {A K V : Type u} (s : UState A K V)

/-- The new bucket count after a rehash is positive. -/
theorem growBuckets_pos (s : UState A K V) : 0 < s.growBuckets :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_max_left _ _)

/-- Insertion into a container with equivalent keys keeps the state well-formed. -/
theorem WF.insertEquiv (h : s.WF) (v : V) : (s.insertEquiv v).state.WF := by
  simp only [UState.insertEquiv]
  split
  · split
    · exact WF.appendToGroup s h rfl rfl ‹_›
    · exact WF.addGroup s h rfl rfl (by rw [Bool.not_eq_true] at ‹¬anyGroup (fun g => s.eq g.key (s.keyOf v)) s.groups = true›; assumption)
  · have h1 : (s.rehashTo s.growBuckets).WF := WF.rehashTo _ h (growBuckets_pos s)
    split
    · exact WF.appendToGroup _ h1 rfl rfl ‹_›
    · exact WF.addGroup _ h1 rfl rfl (by rw [Bool.not_eq_true] at ‹¬anyGroup (fun g => s.eq g.key (s.keyOf v)) (s.rehashTo s.growBuckets).groups = true›; assumption)

/-- Insertion into a container with unique keys keeps the state well-formed. -/
theorem WF.insertUnique (h : s.WF) (v : V) : (s.insertUnique v).state.WF := by
  simp only [UState.insertUnique]
  split
  · exact h
  · exact WF.insertEquiv s h v

/-- Inserting a range of elements keeps the state well-formed. -/
theorem WF.insertAll (unique : Bool) : ∀ (l : List V) (s : UState A K V), s.WF → (s.insertAll unique l).1.WF := by
  intro l
  induction l with
  | nil => intro s h; exact h
  | cons v vs ih =>
    intro s h
    simp only [UState.insertAll]
    rcases (by cases unique <;> simp : unique = true ∨ unique = false) with rfl | rfl
    · rw [if_pos rfl]
      exact ih _ (WF.insertUnique _ h v)
    · rw [if_neg (by simp)]
      exact ih _ (WF.insertEquiv _ h v)

/-- `a.clear()` leaves an empty, well-formed container. -/
theorem WF.clear (h : s.WF) : s.clear.WF := by
  refine ⟨fun g hg => absurd hg (by simp [UState.clear]), ?_, List.nodup_nil, h.buckets_pos, h.agrees,
    fun x hx => absurd hx (by simp [UState.clear, UState.ids, UState.elems])⟩
  intro g1 hg1 g2 hg2
  simp [UState.clear] at hg1

/-- `a.rehash(n)` keeps the state well-formed. -/
theorem WF.rehash (h : s.WF) (n : Nat) : (s.rehash n).WF :=
  WF.rehashTo s h (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_max_left _ _))

/-- `a.reserve(n)` keeps the state well-formed. -/
theorem WF.reserve (h : s.WF) (n : Nat) : (s.reserve n).WF :=
  WF.rehash s h _

end UState

namespace UState

/-! ## Invariants of insertion -/

variable {A K V : Type u}

/-- Insertion keeps the hash function and predicate, the maximum load factor,
the key function and the allocator. -/
theorem insertEquiv_hp (s : UState A K V) (v : V) : (s.insertEquiv v).state.hp = s.hp := by
  simp only [insertEquiv]
  split <;> split <;> rfl

theorem insertEquiv_maxLF (s : UState A K V) (v : V) : (s.insertEquiv v).state.maxLF = s.maxLF := by
  simp only [insertEquiv]
  split <;> split <;> rfl

theorem insertEquiv_keyOf (s : UState A K V) (v : V) : (s.insertEquiv v).state.keyOf = s.keyOf := by
  simp only [insertEquiv]
  split <;> split <;> rfl

theorem insertEquiv_alloc (s : UState A K V) (v : V) : (s.insertEquiv v).state.alloc = s.alloc := by
  simp only [insertEquiv]
  split <;> split <;> rfl

/-- Insertion keeps the iterators, or invalidates all of them when it rehashes
([unord.req.general]/9). -/
theorem insertEquiv_iters (s : UState A K V) (v : V) :
    (s.insertEquiv v).state.iters = s.iters ∨ (s.insertEquiv v).state.iters = [] := by
  simp only [insertEquiv]
  split
  · split <;> exact Or.inl rfl
  · split <;> exact Or.inr rfl

/-- Insertion with unique keys keeps the hash function and predicate. -/
theorem insertUnique_hp (s : UState A K V) (v : V) : (s.insertUnique v).state.hp = s.hp := by
  simp only [insertUnique]
  split
  · rfl
  · exact insertEquiv_hp s v

/-! ## Elements of the modified containers -/

variable {A K V : Type u}

/-- `l ++ [a]` is a permutation of `a :: l`. -/
theorem perm_append_singleton {α : Type u} (a : α) (l : List α) : List.Perm (l ++ [a]) (a :: l) := by
  induction l with
  | nil => exact List.Perm.rfl
  | cons x xs ih =>
    refine List.Perm.trans (List.Perm.cons x ih) ?_
    exact List.Perm.swap a x xs

theorem anyGroup_cons_false {p : KeyGroup K V → Bool} (g : KeyGroup K V) (gs : List (KeyGroup K V))
    (hpg : p g = false) : anyGroup p (g :: gs) = anyGroup p gs := by
  simp [anyGroup, hpg]

/-- The elements of a list of groups modified by `replaceFirst` with the
append function: the new element is added to the elements. -/
theorem elems_replaceFirst_append {p : KeyGroup K V → Bool} {e : Elem V}
    {l : List (KeyGroup K V)} (hp : anyGroup p l = true) :
    List.Perm (replaceFirst p (fun g => { g with elems := g.elems ++ [e] }) l |>.flatMap (·.elems))
      (e :: l.flatMap (·.elems)) := by
  induction l with
  | nil => rw [anyGroup] at hp; exact Bool.noConfusion hp
  | cons g gs ih =>
    rw [replaceFirst]
    split
    · rename_i hpg
      have hc : List.Perm (g.elems ++ [e]) (e :: g.elems) := perm_append_singleton _ _
      simp only [List.flatMap_cons]
      show List.Perm ((g.elems ++ [e]) ++ List.flatMap (fun x => x.elems) gs)
        (e :: g.elems ++ List.flatMap (fun x => x.elems) gs)
      rw [List.cons_append]
      exact List.Perm.append_right _ hc
    · rename_i hpg
      rw [Bool.not_eq_true] at hpg
      simp only [List.flatMap_cons]
      rw [anyGroup_cons_false g gs hpg] at hp
      have hc : List.Perm (g.elems ++ [e]) (e :: g.elems) := perm_append_singleton _ _
      have hstep : g.elems ++ (e :: List.flatMap (fun x => x.elems) gs) = (g.elems ++ [e]) ++ List.flatMap (fun x => x.elems) gs := by
        simp only [List.append_assoc, List.singleton_append]
      refine List.Perm.trans (List.Perm.append_left _ (ih hp)) ?_
      rw [hstep]
      exact List.Perm.append_right _ hc

/-- The elements after `appendToGroup`: the new element is added to the elements. -/
theorem elems_appendToGroup (s : UState A K V) (k : K) (e : Elem V)
    (hp : anyGroup (fun g => s.eq g.key k) s.groups = true) :
    List.Perm (s.bump.appendToGroup k e).elems (e :: s.elems) :=
  elems_replaceFirst_append hp

/-- The elements after `addGroup`: the new element is added to the elements. -/
theorem elems_addGroup (s : UState A K V) (k : K) (e : Elem V) :
    List.Perm (s.bump.addGroup k e).elems (e :: s.elems) := by
  simp only [elems, addGroup, List.flatMap_append]
  exact perm_append_singleton _ _

/-- The elements after an insertion: the new element is added to the elements. -/
theorem elems_insertEquiv (s : UState A K V) (v : V) :
    ∃ id : Nat, List.Perm (s.insertEquiv v).state.elems (⟨id, v⟩ :: s.elems) := by
  simp only [insertEquiv]
  split
  · split
    · exact ⟨_, elems_appendToGroup _ _ _ ‹_›⟩
    · exact ⟨_, elems_addGroup _ _ _⟩
  · split
    · exact ⟨_, elems_appendToGroup _ _ _ ‹_›⟩
    · exact ⟨_, elems_addGroup _ _ _⟩

/-- The elements after an insertion are the old elements plus the new one. -/
theorem mem_insertEquiv (s : UState A K V) (v : V) {x : Elem V}
    (hx : x ∈ (s.insertEquiv v).state.elems) : x ∈ s.elems ∨ x.value = v := by
  obtain ⟨id, hE⟩ := elems_insertEquiv s v
  rcases List.mem_cons.mp ((List.Perm.mem_iff hE).mp hx) with h1 | h1
  · exact Or.inr (by subst h1; rfl)
  · exact Or.inl h1

/-- The values after inserting a range with equivalent keys: the values are
added in reverse order of insertion. -/
theorem elems_insertAll : ∀ (l : List V) (s : UState A K V),
    List.Perm ((s.insertAll false l).1.elems.map Elem.value) (l.reverse ++ s.elems.map Elem.value) := by
  intro l
  induction l with
  | nil => intro s; simp only [insertAll, List.reverse_nil, List.nil_append]; exact List.Perm.rfl
  | cons v vs ih =>
    intro s
    simp only [insertAll, Bool.false_eq_true, if_false]
    obtain ⟨id, hE⟩ := elems_insertEquiv s v
    rw [List.reverse_cons]
    refine List.Perm.trans (ih (s.insertEquiv v).state) ?_
    refine List.Perm.trans (List.Perm.append_left _ (List.Perm.map _ hE)) ?_
    rw [List.append_assoc]
    exact List.Perm.rfl

/-- The elements after inserting a range: the elements of the result are the
elements of `s` together with elements of the range. -/
theorem mem_insertAll (unique : Bool) : ∀ (l : List V) (s : UState A K V),
    ∀ x ∈ (s.insertAll unique l).1.elems, x ∈ s.elems ∨ x.value ∈ l := by
  intro l
  induction l with
  | nil => intro s x hx; exact Or.inl hx
  | cons v vs ih =>
    intro s x
    simp only [insertAll]
    split
    · rename_i hu
      simp only [insertUnique]
      split
      · intro hx
        rcases ih _ x hx with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro hx
        rcases ih _ x hx with h1 | h2
        · rcases mem_insertEquiv s v h1 with h1' | h1'
          · exact Or.inl h1'
          · exact Or.inr (by rw [h1']; exact List.mem_cons_self (a := v))
        · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro hx
      rcases ih _ x hx with h1 | h2
      · rcases mem_insertEquiv s v h1 with h1' | h1'
        · exact Or.inl h1'
        · exact Or.inr (by rw [h1']; exact List.mem_cons_self (a := v))
      · exact Or.inr (List.mem_cons_of_mem _ h2)

end UState

end CppStd.Containers.Part03

namespace CppStd.Containers.Part03
namespace UState

variable {A K V : Type u}

/-- The fields of the state that a sequence of insertions leaves unchanged. -/
structure InsertInvariants (A K V : Type u) (s s' : UState A K V) : Prop where
  /-- The hash function and predicate. -/
  hp : s'.hp = s.hp
  /-- The maximum load factor. -/
  maxLF : s'.maxLF = s.maxLF
  /-- The key function. -/
  keyOf : s'.keyOf = s.keyOf
  /-- The allocator. -/
  alloc : s'.alloc = s.alloc
  /-- The iterators: insertion does not invalidate them when no rehash happens,
  and invalidates all of them when it does ([unord.req.general]/9). -/
  iters : s'.iters = s.iters ∨ s'.iters = []

/-- Insertion of one element keeps the invariant fields. -/
theorem insertEquiv_invariants (s : UState A K V) (v : V) : InsertInvariants A K V s (s.insertEquiv v).state where
  hp := insertEquiv_hp s v
  maxLF := insertEquiv_maxLF s v
  keyOf := insertEquiv_keyOf s v
  alloc := insertEquiv_alloc s v
  iters := insertEquiv_iters s v

/-- Insertion with unique keys keeps the invariant fields. -/
theorem insertUnique_invariants (s : UState A K V) (v : V) : InsertInvariants A K V s (s.insertUnique v).state := by
  simp only [insertUnique]
  split
  · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · exact insertEquiv_invariants s v

/-- A sequence of insertions keeps the invariant fields. -/
theorem insertAll_invariants (unique : Bool) : ∀ (l : List V) (s : UState A K V),
    InsertInvariants A K V s (s.insertAll unique l).1 := by
  intro l
  induction l with
  | nil => intro s; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | cons v vs ih =>
    intro s
    simp only [insertAll]
    split
    · rename_i hu
      have h1 := insertUnique_invariants s v
      have h2 := ih (s.insertUnique v).state
      refine ⟨h2.hp.trans h1.hp, h2.maxLF.trans h1.maxLF, h2.keyOf.trans h1.keyOf, h2.alloc.trans h1.alloc, ?_⟩
      rcases h2.iters with h | h
      · rcases h1.iters with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (h.trans h')
      · exact Or.inr h
    · rename_i hu
      have h1 := insertEquiv_invariants s v
      have h2 := ih (s.insertEquiv v).state
      refine ⟨h2.hp.trans h1.hp, h2.maxLF.trans h1.maxLF, h2.keyOf.trans h1.keyOf, h2.alloc.trans h1.alloc, ?_⟩
      rcases h2.iters with h | h
      · rcases h1.iters with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (h.trans h')
      · exact Or.inr h

end UState
end CppStd.Containers.Part03

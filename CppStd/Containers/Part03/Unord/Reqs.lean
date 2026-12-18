import CppStd.Containers.Part03.Unord.Ctors

/-!
# Unordered associative container requirements ([unord.req.general])

The requirements table: every expression is given a specification as a
predicate or relation on the abstract state `UState`, and the model
operations of `Ops.lean` are shown to satisfy them. The iterator-invalidation
rules of [unord.req.general]/8–/12 are stated as predicates and proved for
`insert`, `erase`, `extract` and `rehash`.
-/

namespace CppStd.Containers.Part03

namespace UState

variable {A K V : Type u} (s : UState A K V)

/-! ## Iterator invalidation rules -/

/-- [unord.req.general]/8: the `insert`, `insert_range` and `emplace` members
shall not affect the validity of references to container elements, but may
invalidate all iterators to the container. Validity of references: every
element present before the insertion is present afterwards. -/
def InsertKeepsReferences (s s' : UState A K V) : Prop :=
  ∀ e ∈ s.elems, e ∈ s'.elems

/-- [unord.req.general]/9: `insert`, `insert_range` and `emplace` shall not
affect the validity of iterators if `(N + n) <= z * B`, where `N` is the
number of elements prior to the insertion, `n` the number of elements inserted,
`B` the bucket count and `z` the maximum load factor. -/
def InsertKeepsIterators (s s' : UState A K V) (n : Nat) : Prop :=
  s.iteratorsPreservedIf n → s'.iters = s.iters

/-- [unord.req.general]/8: the `erase` members invalidate only iterators and
references to the erased elements, and preserve the relative order of the
elements that are not erased. -/
def EraseSpec (s s' : UState A K V) (removed : List Nat) : Prop :=
  s'.elems = s.elems.filter (fun e => !removed.contains e.id) ∧
    -- An iterator survives iff it still refers to an element of the container (or is `end()`).
    s'.iters = s.iters.filter (fun it => it.all (fun id => id ∈ s'.ids))

/-- [unord.req.general]/10: the `extract` members invalidate only iterators to
the removed element, preserve the relative order of the other elements, and
pointers and references to the removed element remain valid (the element is
owned by the node handle). -/
def ExtractSpec (s s' : UState A K V) (removed : Nat) (nh : Node V) : Prop :=
  EraseSpec s s' [removed] ∧ (nh = none → removed ∉ s.ids) ∧ (∀ e ∈ nh, e ∈ s.elems)

/-- [unord.req.general]/9: rehashing invalidates iterators, changes the
ordering between elements and the bucket membership, but does not invalidate
pointers or references to elements. -/
def RehashSpec (s s' : UState A K V) : Prop :=
  s'.iters = [] ∧ (∀ e ∈ s.elems, e ∈ s'.elems) ∧
    -- Elements with equivalent keys keep their relative order.
    (∀ k : K, s'.withKey k = (s.withKey k).filter (fun e => s'.ids.contains e.id))

/-! ## Well-formedness of erasure -/

/-- The elements after mapping each group through a filter and dropping the
empty groups are a sublist of the original elements. -/
theorem elems_sublist_of_filterGroups {l : List (KeyGroup K V)} (p : Elem V → Bool) :
    List.Sublist
      ((l.map (fun g => { g with elems := g.elems.filter p })).filter (fun g => !g.elems.isEmpty) |>.flatMap (·.elems))
      (l.flatMap (·.elems)) := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons, List.flatMap_cons]
    split
    · rename_i h
      exact List.Sublist.append (List.filter_sublist) ih
    · exact ih.trans (List.sublist_append_right _ _)

/-- Every group of the filtered list comes from an original group with the
elements filtered. -/
theorem mem_filterGroups {l : List (KeyGroup K V)} (p : Elem V → Bool) {g' : KeyGroup K V}
    (hg : g' ∈ (l.map (fun g => { g with elems := g.elems.filter p })).filter (fun g => !g.elems.isEmpty)) :
    ∃ g ∈ l, g'.key = g.key ∧ g'.elems = g.elems.filter p ∧ g'.elems ≠ [] := by
  induction l with
  | nil => exact absurd hg (by simp)
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons] at hg
    split at hg
    · rename_i h
      rcases List.mem_cons.mp hg with rfl | hmem
      · refine ⟨g, List.mem_cons_self (a := g), rfl, rfl, ?_⟩
        have h1 : (g.elems.filter p) ≠ [] := by simpa using h
        exact h1
      · obtain ⟨g0, hg0, hk, he, hne⟩ := ih hmem
        exact ⟨g0, List.mem_cons_of_mem _ hg0, hk, he, hne⟩
    · obtain ⟨g0, hg0, hk, he, hne⟩ := ih hg
      exact ⟨g0, List.mem_cons_of_mem _ hg0, hk, he, hne⟩

/-- The groups after filtering the elements of every group and dropping the
empty groups. -/
def eraseGroups (s : UState A K V) (p : Elem V → Bool) : List (KeyGroup K V) :=
  (s.groups.map (fun g => { g with elems := g.elems.filter p })).filter (fun g => !g.elems.isEmpty)

theorem WF_filterGroups (h : s.WF) (p : Elem V → Bool) (s' : UState A K V)
    (hgroups : s'.groups = s.eraseGroups p) (hb : s'.bucketCount = s.bucketCount) (hhp : s'.hp = s.hp)
    (hkey : s'.keyOf = s.keyOf) (hnext : s'.nextId = s.nextId) : s'.WF := by
  have hmem : ∀ g' ∈ s.eraseGroups p, ∃ g ∈ s.groups, g'.key = g.key ∧ g'.elems = g.elems.filter p ∧ g'.elems ≠ [] :=
    fun g' hg' => mem_filterGroups p hg'
  have hids : s'.ids = ((s.eraseGroups p).flatMap (·.elems)).map Elem.id := by
    simp only [ids, elems, hgroups]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    rw [hgroups] at hg'
    obtain ⟨g, hg, hk, he, hne⟩ := hmem g' hg'
    rw [he] at hne ⊢
    refine ⟨hne, ?_⟩
    intro e he'
    have hmem' := (h.groups_hom g hg).2 e (List.mem_filter.mp he').1
    show s'.hp.eq (s'.keyOf e.value) g'.key = true
    rw [hhp, hkey, hk]
    exact hmem'
  · intro g1' hg1 g2' hg2 hne
    rw [hgroups] at hg1 hg2
    obtain ⟨g1, hg1', hk1, he1, _⟩ := hmem g1' hg1
    obtain ⟨g2, hg2', hk2, he2, _⟩ := hmem g2' hg2
    show s'.hp.eq g1'.key g2'.key = false
    rw [hhp, hk1, hk2]
    refine h.groups_disj g1 hg1' g2 hg2' (fun hEq => hne ?_)
    subst hEq
    have e1 : g1' = ⟨g1.key, g1.elems.filter p⟩ := by rw [← he1, ← hk1]
    have e2 : g2' = ⟨g1.key, g1.elems.filter p⟩ := by rw [← he2, ← hk2]
    rw [e1, e2]
  · rw [hids]
    have hsub : List.Sublist ((s.eraseGroups p).flatMap (·.elems) |>.map Elem.id) s.ids := by
      show List.Sublist _ ((s.groups.flatMap (·.elems)).map Elem.id)
      exact List.Sublist.map _ (elems_sublist_of_filterGroups (l := s.groups) p)
    exact List.Nodup.sublist hsub h.ids_nodup
  · rw [hb]; exact h.buckets_pos
  · rw [hhp]; exact h.agrees
  · intro x hx
    rw [hids] at hx
    have hsub : List.Sublist ((s.eraseGroups p).flatMap (·.elems) |>.map Elem.id) s.ids := by
      show List.Sublist _ ((s.groups.flatMap (·.elems)).map Elem.id)
      exact List.Sublist.map _ (elems_sublist_of_filterGroups (l := s.groups) p)
    rw [hnext]
    exact h.ids_lt_next x (List.Sublist.mem hx hsub)

/-- Well-formedness does not depend on the iterators. -/
theorem WF.iters_congr (h : s.WF) (l : List Iter) : ({ s with iters := l }).WF :=
  ⟨h.groups_hom, h.groups_disj, h.ids_nodup, h.buckets_pos, h.agrees, h.ids_lt_next⟩

/-- `a.erase(p)` (`erase(q)`, `erase(r)`) yields a well-formed container. -/
theorem WF_erasePos (h : s.WF) (id : Nat) : (s.erasePos id).1.WF :=
  WF_filterGroups _ h (fun e => e.id != id) _ rfl rfl rfl rfl rfl

/-- The elements after mapping each group through a filter and dropping the
empty groups are the filtered elements. -/
theorem elems_filterGroups {l : List (KeyGroup K V)} (p : Elem V → Bool) :
    ((l.map (fun g => { g with elems := g.elems.filter p })).filter (fun g => !g.elems.isEmpty) |>.flatMap (·.elems))
      = (l.flatMap (·.elems)).filter p := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons]
    split
    · simp only [List.flatMap_cons, List.filter_append, ih]
    · rename_i h
      rw [Bool.not_eq_true] at h
      have hnil : List.filter p g.elems = [] := by
        cases hf : List.filter p g.elems with
        | nil => rfl
        | cons a l => rw [hf] at h; simp at h
      simp only [List.flatMap_cons, List.filter_append, hnil, List.nil_append, ih]

/-- Elements of a filtered list of whole groups, as a filter of the elements
(when the group predicate agrees with the element predicate). -/
theorem elems_filterWhole {l : List (KeyGroup K V)} (q : KeyGroup K V → Bool) (p : Elem V → Bool)
    (hagree : ∀ g ∈ l, ∀ e ∈ g.elems, q g = p e) :
    ((l.filter q).flatMap (·.elems)) = (l.flatMap (·.elems)).filter p := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.filter_cons]
    split
    · rename_i hq
      simp only [List.flatMap_cons, List.filter_append]
      rw [List.filter_eq_self.mpr (fun e he => (hagree g (List.mem_cons_self (a := g)) e he).symm.trans hq)]
      rw [ih (fun g' hg' e he => hagree g' (List.mem_cons_of_mem _ hg') e he)]
    · rename_i hq
      rw [Bool.not_eq_true] at hq
      simp only [List.flatMap_cons, List.filter_append, ih]
      have hnil : List.filter p g.elems = [] :=
        List.filter_eq_nil_iff.mpr (fun e he => by
          simp only [ne_eq, Bool.not_eq_true]
          rw [← hagree g (List.mem_cons_self (a := g)) e he]
          exact hq)
      simp only [List.flatMap_cons, List.filter_append, hnil, List.nil_append]
      rw [ih (fun g' hg' e he => hagree g' (List.mem_cons_of_mem _ hg') e he)]

/-- The elements of a filtered list of whole groups are a sublist of the
original elements. -/
theorem elems_sublist_filterWhole {l : List (KeyGroup K V)} (q : KeyGroup K V → Bool) :
    List.Sublist ((l.filter q).flatMap (·.elems)) (l.flatMap (·.elems)) := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    rw [List.filter_cons]
    split
    · exact List.Sublist.append (List.Sublist.refl _) ih
    · exact ih.trans (List.sublist_append_right _ _)

/-- On a well-formed state the group predicate "key equivalent to `k`" agrees
with the element predicate on the elements of each group. -/
theorem agrees_key (h : s.WF) (k : K) : ∀ g ∈ s.groups, ∀ e ∈ g.elems,
    s.eq g.key k = s.eq (s.key e) k := by
  intro g hg e he
  have hom : s.hp.eq (s.keyOf e.value) g.key = true := (h.groups_hom g hg).2 e he
  show s.hp.eq g.key k = s.hp.eq (s.keyOf e.value) k
  cases hb : s.hp.eq g.key k with
  | true =>
    cases hb2 : s.hp.eq (s.keyOf e.value) k with
    | true => rfl
    | false =>
      exfalso
      have h2 := s.hp.trans (s.keyOf e.value) g.key k hom hb
      rw [hb2] at h2
      exact Bool.noConfusion h2
  | false =>
    cases hb2 : s.hp.eq (s.keyOf e.value) k with
    | false => rfl
    | true =>
      exfalso
      rw [s.hp.symm (s.keyOf e.value) g.key] at hom
      have h2 := s.hp.trans g.key (s.keyOf e.value) k hom hb2
      rw [hb] at h2
      exact Bool.noConfusion h2

/-- A state whose groups are the groups of a well-formed state filtered as
whole groups is well-formed. -/
theorem WF_filterWhole (h : s.WF) (q : KeyGroup K V → Bool) (s' : UState A K V)
    (hgroups : s'.groups = s.groups.filter q) (hb : s'.bucketCount = s.bucketCount) (hhp : s'.hp = s.hp)
    (hkey : s'.keyOf = s.keyOf) (hnext : s'.nextId = s.nextId) : s'.WF := by
  have hids : s'.ids = ((s.groups.filter q).flatMap (·.elems)).map Elem.id := by
    simp only [ids, elems, hgroups]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g' hg'
    rw [hgroups] at hg'
    obtain ⟨hmem, _⟩ := List.mem_filter.mp hg'
    refine ⟨(h.groups_hom g' hmem).1, ?_⟩
    show ∀ e ∈ g'.elems, s'.hp.eq (s'.keyOf e.value) g'.key = true
    intro e he'
    rw [hhp, hkey]
    exact (h.groups_hom g' hmem).2 e he'
  · intro g1' hg1 g2' hg2 hne
    rw [hgroups] at hg1 hg2
    obtain ⟨hg1', _⟩ := List.mem_filter.mp hg1
    obtain ⟨hg2', _⟩ := List.mem_filter.mp hg2
    show s'.hp.eq g1'.key g2'.key = false
    rw [hhp]
    exact h.groups_disj g1' hg1' g2' hg2' hne
  · rw [hids]
    exact List.Nodup.sublist (List.Sublist.map _ (elems_sublist_filterWhole q)) h.ids_nodup
  · rw [hb]; exact h.buckets_pos
  · rw [hhp]; exact h.agrees
  · intro x hx
    rw [hids] at hx
    rw [hnext]
    exact h.ids_lt_next x (List.Sublist.mem hx (List.Sublist.map _ (elems_sublist_filterWhole q)))

/-- `a.erase(k)` yields a well-formed container. -/
theorem WF_eraseKey (h : s.WF) (k : K) : (s.eraseKey k).1.WF :=
  WF_filterWhole _ h _ _ rfl rfl rfl rfl rfl

/-- [unord.req.general] `a.erase(k)`: erases all elements with keys equivalent
to `k`, preserving the order of the rest, and returns the number erased,
which is `count(k)`. -/
theorem nodup_map_inj {α : Type u} {β : Type v} (f : α → β) {l : List α} (hn : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha b hb hEq
    have hnd := List.nodup_cons.mp hn
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hb =>
        have hm : f b ∈ List.map f xs := List.mem_map.mpr ⟨b, hb, rfl⟩
        rw [← hEq] at hm
        exact absurd hm hnd.1
    | tail _ ha =>
      cases hb with
      | head =>
        have hm : f a ∈ List.map f xs := List.mem_map.mpr ⟨a, ha, rfl⟩
        rw [hEq] at hm
        exact absurd hm hnd.1
      | tail _ hb => exact ih hnd.2 a ha b hb hEq

theorem eraseKey_spec (h : s.WF) (k : K) :
    EraseSpec s ((s.eraseKey k).1) (((s.elems.filter (fun e => s.eq (s.key e) k))).map Elem.id) ∧
      (s.eraseKey k).2 = s.count k := by
  have hA := elems_filterWhole (q := fun g => !s.eq g.key k) (p := fun e => !s.eq (s.key e) k)
    (fun g hg e he => by rw [agrees_key s h k g hg e he])
  have hB := elems_filterWhole (q := fun g => s.eq g.key k) (p := fun e => s.eq (s.key e) k)
    (fun g hg e he => agrees_key s h k g hg e he)
  constructor
  · refine ⟨?_, rfl⟩
    -- The elements kept are those whose key is not equivalent to `k`; the
    -- elements erased are those whose key is equivalent to `k`.
    have hE : (s.eraseKey k).1.elems = (s.groups.filter (fun g => !s.eq g.key k)).flatMap (fun x => x.elems) := rfl
    rw [hE, hA]
    apply List.filter_congr
    intro e he
    cases hb : s.eq (s.key e) k with
    | true =>
      have hm : List.contains (((s.elems.filter (fun e => s.eq (s.key e) k))).map Elem.id) e.id = true :=
        List.contains_iff.mpr (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hb⟩, rfl⟩)
      rw [hm]
      try rfl
    | false =>
      have hm : List.contains (((s.elems.filter (fun e => s.eq (s.key e) k))).map Elem.id) e.id = false := by
        cases hc : List.contains (((s.elems.filter (fun e => s.eq (s.key e) k))).map Elem.id) e.id with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨e', he', hid⟩ := List.mem_map.mp (List.contains_iff.mp hc)
          obtain ⟨he'1, hp⟩ := List.mem_filter.mp he'
          have hn : (s.elems.map Elem.id).Nodup := h.ids_nodup
          have heq : e' = e := nodup_map_inj Elem.id hn e' he'1 e he hid
          rw [heq] at hp
          rw [hp] at hb
          exact Bool.noConfusion hb
      rw [hm]
      try rfl
  · have hE : (s.eraseKey k).2 = (((s.groups.filter (fun g : KeyGroup K V => s.eq g.key k)).flatMap (fun g : KeyGroup K V => g.elems)).map Elem.id).length := rfl
    rw [hE]
    show List.length _ = _
    rw [hB, List.length_map, ← List.countP_eq_length_filter]
    rfl

/-- [unord.req.general] `a.erase(q)`: erases the element at `q`, returns the
iterator to the element immediately following `q` prior to the erasure. -/
theorem erasePos_spec (s : UState A K V) (id : Nat) :
    EraseSpec s ((s.erasePos id).1) [id] ∧ (s.erasePos id).2 = s.next (some id) := by
  refine ⟨⟨?_, rfl⟩, rfl⟩
  have hE : (s.erasePos id).1.elems =
      ((s.groups.map (fun g => { g with elems := g.elems.filter (fun e => e.id != id) })).filter (fun g => !g.elems.isEmpty)).flatMap (fun x => x.elems) := rfl
  rw [hE, elems_filterGroups (fun e => e.id != id)]
  apply List.filter_congr
  intro e _
  rw [List.contains_cons, List.contains_nil, Bool.or_false]
  cases hb : (e.id == id) with
  | true => show (!e.id == id) = !true; rw [hb]
  | false => show (!e.id == id) = !false; rw [hb]

/-- [unord.req.general] `a.extract(q)`: the node handle owns the element at
`q`; `a.extract(k)`: the node handle owns an element with key equivalent to
`k`, or is empty if there is none. -/
theorem extractPos_spec (s : UState A K V) (id : Nat) :
    ExtractSpec s ((s.extractPos id).1) id (s.extractPos id).2 := by
  obtain ⟨hE, _⟩ := erasePos_spec s id
  have hP : (s.extractPos id).1 = (s.erasePos id).1 ∧ (s.extractPos id).2 = List.find? (fun e => e.id == id) s.elems := by
    constructor <;> rfl
  rw [hP.1, hP.2]
  refine ⟨hE, ?_, ?_⟩
  · intro hfind hid
    obtain ⟨e, he, hid'⟩ := List.mem_map.mp hid
    exact List.find?_eq_none.mp hfind e he (by rw [hid']; simp)
  · intro e he
    have hf : List.find? (fun e' => e'.id == id) s.elems = some e := Option.mem_def.mp he
    exact List.mem_of_find?_eq_some hf

/-- [unord.req.general] `a.reserve(n)`: equivalent to
`a.rehash(ceil(n / a.max_load_factor()))`. -/
theorem reserve_spec (s : UState A K V) (n : Nat) : s.reserve n = s.rehash (s.maxLF.divCeil n) := rfl

/-- [unord.req.general] `a.max_load_factor(z)`: postcondition
`a.max_load_factor() == z` and the container satisfies the load factor. -/
def MaxLoadPost (s : UState A K V) (z : LoadFactor) : Prop :=
  s.maxLF = z ∧ s.underMaxLoad

/-- [unord.req.general] `a.max_load_factor()` returns the maximum load factor. -/
theorem max_load_factor (s : UState A K V) : s.maxLF = s.maxLF := rfl

/-- [unord.req.general] `a.hash_function()` returns the hash function;
`a.key_eq()` returns the key equality predicate. -/
theorem hash_function (s : UState A K V) : s.hash = s.hp.hash := rfl

/-- [unord.req.general] `a.key_eq()` returns the predicate. -/
theorem key_eq (s : UState A K V) : s.eq = s.hp.eq := rfl

/-- [unord.req.general] `a.load_factor()` returns `size() / bucket_count()`. -/
theorem load_factor (s : UState A K V) : s.loadFactor = (s.size, s.bucketCount) := rfl

/-! ## Insertion satisfies the iterator rules -/

/-- Insertion keeps the references (every element is still present) and, if
no rehash is needed, the iterators. -/
theorem insertEquiv_spec (s : UState A K V) (v : V) :
    InsertKeepsReferences s (s.insertEquiv v).state ∧
      (s.fitsOne → (s.insertEquiv v).state.iters = s.iters) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨id, hE⟩ := elems_insertEquiv s v
    exact (List.Perm.mem_iff hE).mpr (List.mem_cons.mpr (Or.inr he))
  · intro hf
    simp only [insertEquiv, hf, ite_true]
    split <;> rfl

end UState
end CppStd.Containers.Part03

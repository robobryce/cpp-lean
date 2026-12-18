import CppStd.Containers.Part03.Unord.Hint

/-!
# Heterogeneous lookup and overload resolution ([unord.req.general])

Three paragraphs of [unord.req.general] constrain the `a_tran` overloads at
the type level:

1. "a_tran denotes a value of type `X` or `const X` when the qualified-ids
   `X::key_equal::is_transparent` and `X::hasher::is_transparent` are both
   valid and denote types."
2. `ke` is a value such that `eq(r1, ke) == eq(ke, r1)`, `hf(r1) == hf(ke)` if
   `eq(r1, ke)` is `true`, and if any two of `eq(r1, ke)`, `eq(r2, ke)` and
   `eq(r1, r2)` are `true` then all three are, where `r1`, `r2` are keys of
   elements in `a_tran`; `kx` additionally "is not convertible to either
   `iterator` or `const_iterator`".
3. "The member function templates `find`, `count`, `equal_range`, `contains`,
   `extract`, `erase`, and `bucket` shall not participate in overload
   resolution unless the qualified-ids `Pred::is_transparent` and
   `Hash::is_transparent` are both valid and denote types. Additionally, the
   member function templates `extract` and `erase` shall not participate in
   overload resolution if `is_convertible_v<K&&, iterator> ||
   is_convertible_v<K&&, const_iterator>` is `true`, where `K` is the type
   substituted as the first template argument."

`is_transparent` is modelled as an optional type (`none`: invalid), the
constraints as predicates on the hash/predicate *types* and the heterogeneous
key type, and the conditions on `ke` as the structure `TranLookup`. The
`a_tran` lookups are then modelled with the heterogeneous predicate itself and
shown to agree with the homogeneous lookup of any equivalent container key
(and hence with the converted-key model of `Types.lean`).
-/

namespace CppStd.Containers.Part03

namespace UState

/-! ### The keys of the elements and the conditions on `ke` -/

/-- The keys of the elements in `a`: the `r1`, `r2` of [unord.req.general]/10. -/
def keys (s : UState A K V) : List K := s.elems.map s.key

theorem mem_keys {s : UState A K V} {e : Elem V} (he : e ∈ s.elems) : s.key e ∈ s.keys :=
  List.mem_map_of_mem he

/-- The conditions [unord.req.general]/10 places on a heterogeneous key `ke`
with respect to the container's `eq` and `hf`, for the keys `r1`, `r2` of the
elements of `a_tran`: `eq(r1, ke) == eq(ke, r1)`; `hf(r1) == hf(ke)` if
`eq(r1, ke)`; if any two of `eq(r1, ke)`, `eq(r2, ke)`, `eq(r1, r2)` are `true`
then all three are `true`. -/
structure TranLookup (s : UState A K V) (K2 : Type u) where
  /-- `eq(r1, ke)` for a key `r1` of an element. -/
  eqL : K → K2 → Bool
  /-- `eq(ke, r1)`. -/
  eqR : K2 → K → Bool
  /-- `hf(ke)`. -/
  hash : K2 → Nat
  /-- `eq(r1, ke) == eq(ke, r1)`. -/
  symm : ∀ (ke : K2) ⦃r : K⦄, r ∈ s.keys → eqL r ke = eqR ke r
  /-- `hf(r1) == hf(ke)` if `eq(r1, ke)` is `true`. -/
  hashAgree : ∀ (ke : K2) ⦃r : K⦄, r ∈ s.keys → eqL r ke = true → s.hash r = hash ke
  /-- If any two of `eq(r1, ke)`, `eq(r2, ke)` and `eq(r1, r2)` are `true`,
  then all three are `true`. -/
  twoOfThree : ∀ (ke : K2) ⦃r1 : K⦄, r1 ∈ s.keys → ∀ ⦃r2 : K⦄, r2 ∈ s.keys →
    (eqL r1 ke = true → eqL r2 ke = true → s.eq r1 r2 = true) ∧
    (eqL r1 ke = true → s.eq r1 r2 = true → eqL r2 ke = true) ∧
    (eqL r2 ke = true → s.eq r1 r2 = true → eqL r1 ke = true)

/-- The elements matching a heterogeneous key: those whose key satisfies
`eq(r, ke)`. -/
def tranMatches (s : UState A K V) (tl : TranLookup s K2) (ke : K2) (e : Elem V) : Bool :=
  tl.eqL (s.key e) ke

/-- The elements matching `ke` are exactly the elements whose key is
equivalent to `r`, for any key `r` of an element with `eq(r, ke)` `true`. -/
theorem tranMatches_iff (s : UState A K V) (tl : TranLookup s K2) (ke : K2) {r : K}
    (hr : r ∈ s.keys) (hm : tl.eqL r ke = true) {e : Elem V} (he : e ∈ s.elems) :
    s.tranMatches tl ke e = true ↔ s.eq (s.key e) r = true := by
  have hk := mem_keys he
  -- r1 is the key of the element, r2 the key `r`
  obtain ⟨h1, _, h3⟩ := tl.twoOfThree ke hk hr
  constructor
  · intro h
    exact h1 h hm
  · intro h
    exact h3 hm h

/-- The heterogeneous `count`: the number of elements whose key satisfies
`eq(r, ke)`. -/
def tranCount (s : UState A K V) (tl : TranLookup s K2) (ke : K2) : Nat :=
  s.elems.countP (s.tranMatches tl ke)

/-- The heterogeneous `find`: an iterator to the first element whose key
satisfies `eq(r, ke)`, or `end()`. -/
def tranFind (s : UState A K V) (tl : TranLookup s K2) (ke : K2) : Iter :=
  (s.elems.find? (s.tranMatches tl ke)).map (·.id)

/-- `a_tran.count(ke)` is `a_tran.count(r)` for every container key `r` with
`eq(r, ke)` `true`. -/
theorem tranCount_eq (s : UState A K V) (tl : TranLookup s K2) (ke : K2) {r : K}
    (hr : r ∈ s.keys) (hm : tl.eqL r ke = true) : s.tranCount tl ke = s.count r := by
  unfold tranCount count
  exact List.countP_congr (fun e he => tranMatches_iff s tl ke hr hm he)

/-- The heterogeneous `bucket`: `hf(ke) % bucket_count`, which is the bucket
of every container key `r` with `eq(r, ke)` `true`. -/
def tranBucket (s : UState A K V) (tl : TranLookup s K2) (ke : K2) : Nat :=
  tl.hash ke % s.bucketCount

theorem tranBucket_eq (s : UState A K V) (tl : TranLookup s K2) (ke : K2) {r : K}
    (hr : r ∈ s.keys) (hm : tl.eqL r ke = true) : s.tranBucket tl ke = s.bucketOf r := by
  unfold tranBucket bucketOf
  rw [← tl.hashAgree ke hr hm]

/-- The first element of a list satisfying a predicate is the head of the
filtered list. -/
theorem find?_eq_filter_head? {α : Type u} (p : α → Bool) : ∀ l : List α,
    l.find? p = (l.filter p).head?
  | [] => rfl
  | a :: l => by
    cases h : p a with
    | true => simp [h, List.filter_cons]
    | false => simp [List.filter_cons, h, List.find?_cons]

/-- Filters by predicates that agree on the list agree. -/
theorem filter_congr {α : Type u} {p q : α → Bool} (l : List α)
    (h : ∀ a ∈ l, p a = true ↔ q a = true) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hiff := h a (List.mem_cons_self (a := a))
    have ha : p a = q a := by
      cases h1 : p a <;> cases h2 : q a <;> simp_all
    have htail : l.filter p = l.filter q :=
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.filter_cons, List.filter_cons, ha, htail]

/-- `a_tran.find(ke)` is `a_tran.find(r)`, for every container key `r` with
`eq(r, ke)` `true`: the heterogeneous lookup returns the first element of the
equivalent-key group of `r`. -/
theorem tranFind_eq (s : UState A K V) (h : s.WF) (tl : TranLookup s K2) (ke : K2) {r : K}
    (hr : r ∈ s.keys) (hm : tl.eqL r ke = true) : s.tranFind tl ke = s.find r := by
  unfold tranFind
  rw [find?_eq_filter_head?, find_eq_withKey_head h]
  show (s.elems.filter (s.tranMatches tl ke)).head?.map (·.id) = (s.elems.filter (fun e => s.eq (s.key e) r)).head?.map (·.id)
  rw [filter_congr s.elems (fun e he => tranMatches_iff s tl ke hr hm he)]

/-- If no key of an element satisfies `eq(r, ke)`, the heterogeneous lookup
finds nothing and counts zero. -/
theorem tranFind_of_noMatch (s : UState A K V) (tl : TranLookup s K2) (ke : K2)
    (hn : ∀ e ∈ s.elems, s.tranMatches tl ke e = false) : s.tranFind tl ke = none := by
  unfold tranFind
  show (s.elems.find? (s.tranMatches tl ke)).map (·.id) = none
  cases hf : s.elems.find? (s.tranMatches tl ke) with
  | none => rfl
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    exact absurd (List.find?_some hf) (by rw [hn e he]; simp)

theorem tranCount_of_noMatch (s : UState A K V) (tl : TranLookup s K2) (ke : K2)
    (hn : ∀ e ∈ s.elems, s.tranMatches tl ke e = false) : s.tranCount tl ke = 0 := by
  unfold tranCount
  refine (List.countP_eq_zero).mpr (fun e he => ?_)
  rw [hn e he]
  exact fun h => absurd h (by simp)

/-! ### Relation to the converted-key model of `Types.lean` -/

/-- If the key `toKey ke` that the converted-key model uses is a key of an
element and `eq(toKey ke, ke)` holds, the heterogeneous lookup and the
converted-key lookup agree. -/
theorem findTran_eq_tranFind (s : UState A K V) (h : s.WF) (tl : TranLookup s K2) (toKey : K2 → K)
    (ke : K2) (hm : tl.eqL (toKey ke) ke = true) (hr : toKey ke ∈ s.keys) :
    s.findTran K2 toKey ke = s.tranFind tl ke := (tranFind_eq s h tl ke hr hm).symm

theorem countTran_eq_tranCount (s : UState A K V) (tl : TranLookup s K2) (toKey : K2 → K)
    (ke : K2) (hm : tl.eqL (toKey ke) ke = true) (hr : toKey ke ∈ s.keys) :
    s.countTran K2 toKey ke = s.tranCount tl ke := (tranCount_eq s tl ke hr hm).symm

theorem bucketTran_eq_tranBucket (s : UState A K V) (tl : TranLookup s K2) (toKey : K2 → K)
    (ke : K2) (hm : tl.eqL (toKey ke) ke = true) (hr : toKey ke ∈ s.keys) :
    s.bucketTran K2 toKey ke = s.tranBucket tl ke := (tranBucket_eq s tl ke hr hm).symm

/-- `a_tran.find(ke)` returns `end()` or an iterator to an element whose key
satisfies `eq(r, ke)` — the draft's Returns clause. -/
theorem tranFind_spec (s : UState A K V) (tl : TranLookup s K2) (ke : K2) :
    s.tranFind tl ke = none ∨
      ∃ e ∈ s.elems, s.tranMatches tl ke e = true ∧ s.tranFind tl ke = some e.id := by
  unfold tranFind
  cases hf : s.elems.find? (s.tranMatches tl ke) with
  | none => exact Or.inl rfl
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    exact Or.inr ⟨e, he, List.find?_some hf, rfl⟩

/-! ### `is_transparent` and participation in overload resolution -/

/-- The hash function and key equality predicate *types* of an unordered
associative container as [unord.req.general] constrains them: whether the
qualified-ids `Pred::is_transparent` and `Hash::is_transparent` are valid and
denote types (`none` if the qualified-id is invalid). -/
structure TransparentHashPred (K : Type u) extends HashPred K where
  /-- `Pred::is_transparent`. -/
  predIsTransparent : Option (Type u)
  /-- `Hash::is_transparent`. -/
  hashIsTransparent : Option (Type u)

/-- `X::key_equal::is_transparent` and `X::hasher::is_transparent` are both
valid and denote types. -/
def bothTransparent (p : TransparentHashPred K) : Prop :=
  p.predIsTransparent.isSome ∧ p.hashIsTransparent.isSome

/-- The member function templates with a heterogeneous key
([unord.req.general]): `find`, `count`, `equal_range`, `contains`, `extract`,
`erase` and `bucket`. -/
inductive TranMember where
  /-- `a_tran.find(ke)`. -/
  | find
  /-- `a_tran.count(ke)`. -/
  | count
  /-- `a_tran.equal_range(ke)`. -/
  | equalRange
  /-- `a_tran.contains(ke)`. -/
  | contains
  /-- `a_tran.extract(kx)`. -/
  | extract
  /-- `a_tran.erase(kx)`. -/
  | erase
  /-- `a_tran.bucket(ke)`. -/
  | bucket
  deriving Repr, DecidableEq, Inhabited

/-- The type-level facts about the type `K` substituted as the first template
argument of a heterogeneous member. -/
structure TranKeyType (K2 : Type u) where
  /-- `is_convertible_v<K2&&, iterator> || is_convertible_v<K2&&, const_iterator>`. -/
  convertibleToIterator : Bool

/-- [unord.req.general]: `find`, `count`, `equal_range`, `contains`, `extract`,
`erase` and `bucket` shall not participate in overload resolution unless
`Pred::is_transparent` and `Hash::is_transparent` are both valid and denote
types; additionally `extract` and `erase` shall not participate if `K2` is
convertible to `iterator` or `const_iterator`. -/
def tranParticipates (p : TransparentHashPred K) (kt : TranKeyType K2) : TranMember → Prop
  | .find | .count | .equalRange | .contains | .bucket => bothTransparent p
  | .extract | .erase => bothTransparent p ∧ kt.convertibleToIterator = false

/-- Every heterogeneous member requires both transparent types. -/
theorem tranParticipates_transparent {p : TransparentHashPred K} {kt : TranKeyType K2}
    {m : TranMember} (h : tranParticipates p kt m) : bothTransparent p := by
  cases m with
  | find | count | equalRange | contains | bucket => exact h
  | extract | erase => exact h.1

/-- `extract` and `erase` additionally require a non-convertible key type. -/
theorem tranParticipates_notConvertible {p : TransparentHashPred K} {kt : TranKeyType K2}
    {m : TranMember} (h : m = .extract ∨ m = .erase) (hp : tranParticipates p kt m) :
    kt.convertibleToIterator = false := by
  rcases h with rfl | rfl <;> exact hp.2

/-- `find`, `count`, `equal_range`, `contains` and `bucket` do not depend on
the convertibility of the key type. -/
theorem tranParticipates_of_transparent {p : TransparentHashPred K} {kt kt' : TranKeyType K2}
    (hp : bothTransparent p) :
    tranParticipates p kt .find ∧ tranParticipates p kt .count ∧ tranParticipates p kt .equalRange ∧
      tranParticipates p kt .contains ∧ tranParticipates p kt .bucket ∧
      (tranParticipates p kt .find ↔ tranParticipates p kt' .find) :=
  ⟨hp, hp, hp, hp, hp, ⟨fun _ => hp, fun _ => hp⟩⟩

/-- `extract` and `erase` participate for two key types iff they have the
same convertibility to an iterator type. -/
theorem tranParticipates_erase_iff {p : TransparentHashPred K} {kt kt' : TranKeyType K2}
    (hc : kt.convertibleToIterator = kt'.convertibleToIterator) :
    (tranParticipates p kt .erase ↔ tranParticipates p kt' .erase) ∧
      (tranParticipates p kt .extract ↔ tranParticipates p kt' .extract) := by
  simp only [tranParticipates, hc, iff_self, true_and]

/-- If the predicate is not transparent, no heterogeneous member participates
in overload resolution. -/
theorem not_tranParticipates_of_notTransparent {p : TransparentHashPred K} {kt : TranKeyType K2}
    (hp : ¬ bothTransparent p) (m : TranMember) : ¬ tranParticipates p kt m := by
  intro h
  exact hp (tranParticipates_transparent h)

/-- If the key type is convertible to an iterator, `extract` and `erase` do
not participate (the homogeneous `extract(q)` / `erase(q)` overloads are used
instead). -/
theorem not_tranParticipates_erase_of_convertible {p : TransparentHashPred K}
    {kt : TranKeyType K2} (hc : kt.convertibleToIterator = true) :
    ¬ tranParticipates p kt .erase ∧ ¬ tranParticipates p kt .extract := by
  refine ⟨fun h => by simp [tranParticipates, hc] at h, fun h => by simp [tranParticipates, hc] at h⟩

/-! ### Deduction guides -/

/-- The template parameters a deduction guide for an unordered associative
container may have. -/
inductive GuideParam where
  /-- An `InputIterator` template parameter. -/
  | inputIterator
  /-- An `Allocator` template parameter. -/
  | allocator
  /-- A `Hash` template parameter. -/
  | hash
  /-- A `Pred` template parameter. -/
  | pred
  deriving Repr, DecidableEq, Inhabited

/-- What was deduced for a template parameter of a deduction guide. -/
inductive Deduced where
  /-- A type qualifying as an input iterator. -/
  | inputIterator
  /-- An integral type. -/
  | integral
  /-- A type qualifying as an allocator. -/
  | allocator
  /-- Any other type. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [unord.req.general]: a deduction guide shall not participate in overload
resolution if any of the following are true: it has an `InputIterator`
template parameter and a type that does not qualify as an input iterator is
deduced; an `Allocator` parameter and a non-allocator is deduced; a `Hash`
parameter and an integral type or an allocator is deduced; a `Pred` parameter
and an allocator is deduced. -/
def guideExcludes : GuideParam → Deduced → Bool
  | .inputIterator, d => !(d == .inputIterator)
  | .allocator, d => !(d == .allocator)
  | .hash, d => d == .integral || d == .allocator
  | .pred, d => d == .allocator

/-- A deduction guide participates in overload resolution only if none of its
parameters excludes it. -/
def guideParticipates (guide : List (GuideParam × Deduced)) : Prop :=
  ∀ p ∈ guide, guideExcludes p.1 p.2 = false

/-- A guide whose parameters deduce as expected participates. -/
theorem guideParticipates_of_good :
    guideParticipates
      [(GuideParam.inputIterator, Deduced.inputIterator), (GuideParam.allocator, Deduced.allocator),
        (GuideParam.hash, Deduced.other), (GuideParam.pred, Deduced.other)] := by
  intro p hp
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> simp_all [guideExcludes]

/-- A guide deducing an integral type for the `Hash` parameter does not
participate. -/
theorem not_guideParticipates_integralHash :
    ¬ guideParticipates [(GuideParam.hash, Deduced.integral)] := by
  intro h
  have := h (GuideParam.hash, Deduced.integral) (List.mem_cons_self (a := (GuideParam.hash, Deduced.integral)))
  simp only [guideExcludes, beq_iff_eq] at this
  exact absurd this (by simp)

/-- A guide deducing an allocator for the `Pred` parameter does not
participate. -/
theorem not_guideParticipates_allocatorPred :
    ¬ guideParticipates [(GuideParam.pred, Deduced.allocator)] := by
  intro h
  have := h (GuideParam.pred, Deduced.allocator) (List.mem_cons_self (a := (GuideParam.pred, Deduced.allocator)))
  simp only [guideExcludes, beq_iff_eq] at this
  exact absurd this (by simp)

/-- A guide deducing a non-iterator for the `InputIterator` parameter does not
participate. -/
theorem not_guideParticipates_badIterator :
    ¬ guideParticipates [(GuideParam.inputIterator, Deduced.other)] := by
  intro h
  have := h (GuideParam.inputIterator, Deduced.other) (List.mem_cons_self (a := (GuideParam.inputIterator, Deduced.other)))
  simp only [guideExcludes, beq_iff_eq] at this
  exact absurd this (by simp)

end UState

end CppStd.Containers.Part03

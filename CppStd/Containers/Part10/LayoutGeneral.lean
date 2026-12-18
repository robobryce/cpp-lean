/-
Layout mapping: the general vocabulary ([mdspan.layout.general]), the layout
mapping requirements ([mdspan.layout.reqmts]), the layout mapping policy
requirements ([mdspan.layout.policy.reqmts]) and the layout mapping policies
([mdspan.layout.policy.overview]).

A layout mapping `M` is modelled as a type together with a `LayoutMapping M`
record whose fields are the operations and whose Provable fields state the
semantics the draft requires of them. Layout mapping policies are the tags
`layout_left`, `layout_right`, `layout_stride`, `layout_left_padded<S>` and
`layout_right_padded<S>`; each policy `MP` has a `Mapping E` type, and
`is-mapping-of<MP, M>` says that `M` is `MP::mapping<E>` for some `E`.
-/
import CppStd.Containers.Part10.Extents

namespace CppStd.Containers.Part10

/-! ## General ([mdspan.layout.general]) -/

/-- [mdspan.layout.general]/1: the pack `d_r` of integers of length
`M::extents_type::rank()` whose `r`th element is 1 and whose other elements
are 0. -/
def drPack (rank r : Nat) : List Nat := (List.range rank).map fun k => if k = r then 1 else 0

theorem drPack_length (rank r : Nat) : (drPack rank r).length = rank := by
  simp only [drPack, List.length_map, List.length_range]

theorem drPack_getD (rank r k : Nat) : (drPack rank r).getD k 0 = if k < rank ∧ k = r then 1 else 0 := by
  simp only [drPack, getD_map_range _ _ _ 0]
  by_cases h : k < rank
  · rw [ite_eq_left h]
    by_cases h' : k = r
    · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩]
    · rw [ite_eq_right h', ite_eq_right (fun hc => h' hc.2)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.1)]

/-- [mdspan.layout.general]/2: `LEAST-MULTIPLE-AT-LEAST(x, y)` is `y` if `x` is
zero, otherwise the least multiple of `x` that is greater than or equal to `y`. -/
def leastMultipleAtLeast (x y : Nat) : Nat :=
  if x = 0 then y else x * ((y + x - 1) / x)

theorem leastMultipleAtLeast_zero (y : Nat) : leastMultipleAtLeast 0 y = y := by
  simp only [leastMultipleAtLeast]
  rfl

/-- For `x ≠ 0` the result is a multiple of `x`. -/
theorem leastMultipleAtLeast_multiple {x y : Nat} (hx : x ≠ 0) :
    ∃ k, leastMultipleAtLeast x y = x * k := by
  simp only [leastMultipleAtLeast, ite_eq_right hx]
  exact ⟨_, rfl⟩

/-- For `x ≠ 0` the result is at least `y`. -/
theorem leastMultipleAtLeast_ge {x y : Nat} (hx : x ≠ 0) : y ≤ leastMultipleAtLeast x y := by
  have hpos : 0 < x := Nat.pos_of_ne_zero hx
  simp only [leastMultipleAtLeast, ite_eq_right hx]
  have := Nat.div_add_mod (y + x - 1) x
  rw [Nat.add_comm] at this
  have h1 : y + x - 1 < y + x := Nat.sub_lt (by omega) (by decide)
  have h2 : (y + x - 1) % x < x := Nat.mod_lt _ hpos
  have h3 : x * ((y + x - 1) / x) = y + x - 1 - (y + x - 1) % x := by omega
  omega

/-- For `x ≠ 0` the result is the least multiple of `x` that is at least `y`. -/
theorem leastMultipleAtLeast_least {x y k : Nat} (hx : x ≠ 0) (hk : y ≤ x * k) :
    leastMultipleAtLeast x y ≤ x * k := by
  have hpos : 0 < x := Nat.pos_of_ne_zero hx
  simp only [leastMultipleAtLeast, ite_eq_right hx]
  have h1 : (y + x - 1) / x ≤ k := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hpos,
      show k.succ * x = x * k + x from by rw [Nat.succ_mul, Nat.mul_comm]]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) (by decide)) (Nat.add_le_add_right hk x)
  exact Nat.mul_le_mul_left _ h1

/-! ## Layout mapping policies ([mdspan.layout.policy.overview]) -/

/-- [mdspan.layout.policy.overview]/1: the layout mapping policies of the
header `<mdspan>`: `layout_left`, `layout_right`, `layout_stride`,
`layout_left_padded<PaddingValue>` and `layout_right_padded<PaddingValue>`. -/
inductive LayoutPolicy where
  /-- `layout_left`. -/
  | left
  /-- `layout_right`. -/
  | right
  /-- `layout_stride`. -/
  | stride
  /-- `layout_left_padded<PaddingValue>`. -/
  | leftPadded (paddingValue : Nat)
  /-- `layout_right_padded<PaddingValue>`. -/
  | rightPadded (paddingValue : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The abstract state of `layout_left::mapping<E>` ([mdspan.layout.left]):
the exposition-only member `extents_`. -/
structure LayoutLeftMapping (E : Extents) where
  /-- `extents_`. -/
  extents : Extents := E
  /-- `extents_type` is `E`: the stored `extents_` is the constructor argument `E`
  of the specialization `layout_left::mapping<E>`. -/
  extents_is : extents = E

/-- `operator==` on `layout_left::mapping<E>` is decidable: two mappings agree
when their `extents_` agree, and the `extents_type` is fixed by `E`. -/
instance (E : Extents) : DecidableEq (LayoutLeftMapping E) := fun ⟨e1, h1⟩ ⟨e2, h2⟩ =>
  isTrue (by
    have h : e1 = e2 := h1.trans h2.symm
    cases h
    rfl)

/-- The abstract state of `layout_right::mapping<E>` ([mdspan.layout.right]):
the exposition-only member `extents_`. -/
structure LayoutRightMapping (E : Extents) where
  /-- `extents_`. -/
  extents : Extents := E
  /-- `extents_type` is `E`: the stored `extents_` is the constructor argument `E`
  of the specialization `layout_right::mapping<E>`. -/
  extents_is : extents = E

/-- `operator==` on `layout_right::mapping<E>` is decidable. -/
instance (E : Extents) : DecidableEq (LayoutRightMapping E) := fun ⟨e1, h1⟩ ⟨e2, h2⟩ =>
  isTrue (by
    have h : e1 = e2 := h1.trans h2.symm
    cases h
    rfl)

/-- The abstract state of `layout_stride::mapping<E>` ([mdspan.layout.stride],
outside this unit): the exposition-only members `extents_` and `strides_`. -/
structure LayoutStrideMapping (E : Extents) where
  /-- `extents_`. -/
  extents : Extents := E
  /-- `strides_`: one stride per rank index. -/
  strides : List Nat := []
  deriving Repr

/-- A minimal local model of `layout_left_padded<S>::mapping<E>`
([mdspan.layout.leftpad], outside this unit): the members this unit's
constructors consult (`extents()`, `stride(r)`, `required_span_size()` and
the exposition-only `static-padding-stride`) are parameters. -/
structure LayoutLeftPaddedMapping (E : Extents) (S : Nat) where
  /-- `extents()`; `extents_type` is `E`. -/
  extents : Extents := E
  /-- `stride(r)`. -/
  stride : Nat → Nat
  /-- `required_span_size()`. -/
  requiredSpanSize : Nat
  /-- Exposition-only `static-padding-stride`: `PaddingValue`. -/
  staticPaddingStride : Nat := S

/-- A minimal local model of `layout_right_padded<S>::mapping<E>`
([mdspan.layout.rightpad], outside this unit). -/
structure LayoutRightPaddedMapping (E : Extents) (S : Nat) where
  /-- `extents()`; `extents_type` is `E`. -/
  extents : Extents := E
  /-- `stride(r)`. -/
  stride : Nat → Nat
  /-- `required_span_size()`. -/
  requiredSpanSize : Nat
  /-- Exposition-only `static-padding-stride`: `PaddingValue`. -/
  staticPaddingStride : Nat := S

/-- `MP::mapping<E>` for a layout mapping policy `MP`. -/
@[reducible] def LayoutPolicy.Mapping : LayoutPolicy → Extents → Type
  | .left, E => LayoutLeftMapping E
  | .right, E => LayoutRightMapping E
  | .stride, E => LayoutStrideMapping E
  | .leftPadded S, E => LayoutLeftPaddedMapping E S
  | .rightPadded S, E => LayoutRightPaddedMapping E S

/-- [mdspan.layout.general]/2, exposition-only `is-mapping-of<Layout, Mapping>`:
`is_same_v<typename Layout::template mapping<typename Mapping::extents_type>, Mapping>`. -/
def IsMappingOf (MP : LayoutPolicy) (M : Type) : Prop := ∃ E, M = MP.Mapping E

/-- [mdspan.layout.general]/2, exposition-only `is-layout-left-padded-mapping-of<Mapping>`:
`Mapping` denotes a specialization of `layout_left_padded<S>::mapping` for
some `S`. -/
def IsLayoutLeftPaddedMappingOf (M : Type) : Prop :=
  ∃ E S, M = LayoutLeftPaddedMapping E S

/-- [mdspan.layout.general]/2, exposition-only `is-layout-right-padded-mapping-of<Mapping>`. -/
def IsLayoutRightPaddedMappingOf (M : Type) : Prop :=
  ∃ E S, M = LayoutRightPaddedMapping E S

/-! ## Layout mapping requirements ([mdspan.layout.reqmts]) -/

/-- The value of `m(i...)` is a maximum over the index space of `m.extents()`
when some index attains it and no index exceeds it. -/
def IsMaxCall (call : List Nat → Nat) (sp : IndexSpace) (v : Nat) : Prop :=
  (∃ i, sp.IsIndex i ∧ call i = v) ∧ ∀ i, sp.IsIndex i → call i ≤ v

/-- [mdspan.layout.reqmts]/1: the layout mapping requirements. A type `M`
meets them if it is copyable, equality-comparable, nothrow-movable and
swappable and the following expressions are well-formed with the specified
semantics; the record's fields are those expressions and their semantics. -/
class LayoutMapping (M : Type) where
  /-- `typename M::extents_type`: a specialization of `extents`. -/
  extents : M → Extents
  /-- `m.extents()`. -/
  call : M → List Nat → Nat
  /-- `m.required_span_size()`. -/
  requiredSpanSize : M → Nat
  /-- `m.is_unique()`. -/
  isUnique : M → Bool
  /-- `m.is_exhaustive()`. -/
  isExhaustive : M → Bool
  /-- `m.is_strided()`. -/
  isStrided : M → Bool
  /-- `m.stride(r)`. -/
  stride : M → Nat → Nat
  /-- `M::is_always_unique()`. -/
  isAlwaysUnique : Bool
  /-- `M::is_always_exhaustive()`. -/
  isAlwaysExhaustive : Bool
  /-- `M::is_always_strided()`. -/
  isAlwaysStrided : Bool
  /-- `typename M::layout_type`: a policy `MP` meeting the policy requirements
  with `is-mapping-of<MP, M>`. -/
  policy : LayoutPolicy
  /-- `m(i...)` is a nonnegative integer below the size of the index space of
  `m.extents()` (hence below `required_span_size()`); for a mapping whose
  index space size is representable as `index_type` this gives the required
  bound `m(i...) < numeric_limits<index_type>::max()`. -/
  call_bound : ∀ m i, (extents m).space.IsIndex i → call m i < (extents m).space.size
  /-- `m(i...) == m(static_cast<index_type>(i)...)` is `true`: the result
  depends only on the index values cast to `index_type`; for index values
  representable in `index_type` the cast is the identity. -/
  call_cast : ∀ m i, (extents m).space.IsIndex i →
    (∀ k, i.getD k 0 ≤ (extents m).indexType.max) →
    call m i = call m (i.map (extents m).indexType.staticCast)
  /-- `m.required_span_size()` is `0` if the size of the index space of
  `m.extents()` is 0, otherwise one plus the maximum value of `m(i...)`. -/
  requiredSpanSize_spec : ∀ m,
    ((extents m).space.size = 0 ∧ requiredSpanSize m = 0) ∨
      (∃ v, IsMaxCall (call m) (extents m).space v ∧ requiredSpanSize m = 1 + v)
  /-- `m.is_unique()` returns `true` only if `m(i...) != m(j...)` whenever
  `(i != j || ...)` is true for multidimensional indices `i`, `j`. -/
  isUnique_spec : ∀ m, isUnique m = true → ∀ i j, (extents m).space.IsIndex i →
    (extents m).space.IsIndex j → i ≠ j → call m i ≠ call m j
  /-- `m.is_exhaustive()` returns `true` only if for all `k` in
  `[0, m.required_span_size())` there is a multidimensional index `i` with
  `m(i...) == k`. -/
  isExhaustive_spec : ∀ m, isExhaustive m = true → ∀ k, k < requiredSpanSize m →
    ∃ i, (extents m).space.IsIndex i ∧ call m i = k
  /-- `m.is_strided()` returns `true` only if for every rank index `r` there
  is an integer `s_r` such that `m((i + d_r)...) - m(i...)` equals `s_r`
  whenever `(i + d_r)` is a multidimensional index. -/
  isStrided_spec : ∀ m, isStrided m = true → ∀ r, r < (extents m).rank → ∀ i,
    (extents m).space.IsIndex i → (extents m).space.IsIndex (i.zipWith (· + ·) (drPack (extents m).rank r)) →
      call m (i.zipWith (· + ·) (drPack (extents m).rank r)) - call m i = stride m r
  /-- `M::is_always_unique()` is `true` only if `m.is_unique()` is `true` for
  all possible objects `m` of type `M`. -/
  isAlwaysUnique_spec : isAlwaysUnique = true → ∀ m, isUnique m = true
  /-- `M::is_always_exhaustive()`. -/
  isAlwaysExhaustive_spec : isAlwaysExhaustive = true → ∀ m, isExhaustive m = true
  /-- `M::is_always_strided()`. -/
  isAlwaysStrided_spec : isAlwaysStrided = true → ∀ m, isStrided m = true

/-- `typename M::index_type` is `typename M::extents_type::index_type`. -/
def LayoutMapping.indexTypeOf (inst : LayoutMapping M) (m : M) : IndexType := (inst.extents m).indexType

/-- `typename M::rank_type` is `typename M::extents_type::rank_type`, i.e. `size_t`. -/
def LayoutMapping.rankTypeOf (_inst : LayoutMapping M) : IndexType := sizeTIndex

/-- [mdspan.layout.reqmts]/1: a type `M` with well-formed expressions of the
required semantics meets the layout mapping requirements; the remaining
`copyable`/`equality_comparable`/nothrow-movable requirements are expressed
as the existence of a decidable equality and of `Nonempty M`. -/
def MeetsLayoutMappingReqmts (M : Type) : Prop :=
  Nonempty (LayoutMapping M) ∧ Nonempty M ∧ Nonempty (DecidableEq M)

/-- [mdspan.layout.policy.reqmts]/1: a type `MP` meets the layout mapping
policy requirements if, for every specialization `E` of `extents`,
`MP::mapping<E>` denotes a type `X` that meets the layout mapping requirements
with `X::layout_type` denoting `MP` and `X::extents_type` denoting `E`. -/
def MeetsLayoutPolicyReqmts (MP : LayoutPolicy) : Prop :=
  ∀ E : Extents, ∃ inst : LayoutMapping (MP.Mapping E), inst.policy = MP ∧
    ∀ m : MP.Mapping E, inst.extents m = E ∧ inst.policy = MP

/-! ## Mixed-radix arithmetic for product strides -/

/-- The prefix products `Π_{j<k} d_j` of a list of extents: the stride of
dimension `k` in a left layout. -/
def stridesOf (d : List Nat) : Nat → Nat := fun k => (d.take k).prod

/-- `Σ_{k<n} f k * stridesOf d k`: the offset of an index `f` in a layout
whose strides are the prefix products of `d`. -/
def callOf (d : List Nat) (f : Nat → Nat) : Nat :=
  ((List.range d.length).map fun k => f k * stridesOf d k).sum

/-- A function is an index for the extent list `d`: its `k`th value is less
than `d_k` for every `k < d.length`. -/
def IsIdx (d : List Nat) (f : Nat → Nat) : Prop := ∀ k, k < d.length → f k < d.getD k 0

theorem stridesOf_zero (d : List Nat) : stridesOf d 0 = 1 := by
  simp only [stridesOf, List.take_zero, List.prod_nil]

theorem stridesOf_cons_succ (a : Nat) (d : List Nat) (k : Nat) :
    stridesOf (a :: d) (k + 1) = a * stridesOf d k := by
  simp only [stridesOf, List.take_succ_cons, List.prod_cons]

theorem callOf_nil (f : Nat → Nat) : callOf [] f = 0 := rfl

theorem list_range_succ_start (n : Nat) : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      ← List.range_succ, ih, List.append_cons, List.append_nil]
    exact congrArg (List.cons 0) rfl

theorem sum_map_const_mul (a : Nat) (g : Nat → Nat) (l : List Nat) :
    ((l.map fun x => a * g x).sum) = a * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]


theorem sum_map_map (l : List Nat) (g h : Nat → Nat) :
    ((l.map h).map g).sum = (l.map fun x => g (h x)).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun _ _ => rfl)

/-- `callOf` on a nonempty extent list recurses on the tail with the index
shifted by one. -/
theorem callOf_cons (a : Nat) (d : List Nat) (f : Nat → Nat) :
    callOf (a :: d) f = f 0 + a * callOf d (fun j => f (j + 1)) := by
  unfold callOf
  rw [List.length_cons, list_range_succ_start]
  simp only [List.map_cons, List.sum_cons, List.map_map]
  rw [show ((fun k => f k * stridesOf (a :: d) k) ∘ fun x => x + 1) =
      (fun j => f (j + 1) * stridesOf (a :: d) (j + 1)) from rfl]
  rw [stridesOf_zero, Nat.mul_one]
  congr 1
  rw [← sum_map_const_mul]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [stridesOf_cons_succ, Nat.mul_left_comm]

theorem add_mul_cancel {a x y u v : Nat} (hx : x < a) (hy : y < a) (h : x + a * u = y + a * v) :
    x = y ∧ u = v := by
  have ha : 0 < a := by omega
  have hmod : x % a = y % a := by
    have h1 : (x + a * u) % a = x % a := Nat.add_mul_mod_self_left x a u
    have h2 : (y + a * v) % a = y % a := Nat.add_mul_mod_self_left y a v
    rw [← h1, h, h2]
  have hxy : x = y := by
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    exact hmod
  refine ⟨hxy, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [hxy] at h
  omega

theorem IsIdx.cons {a : Nat} {d : List Nat} {f : Nat → Nat} (h : IsIdx (a :: d) f) :
    f 0 < a ∧ IsIdx d (fun j => f (j + 1)) := by
  refine ⟨h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simp [hj])
  simpa using this

theorem IsIdx.cons' {a : Nat} {d : List Nat} {f : Nat → Nat} (h0 : f 0 < a)
    (h : IsIdx d (fun j => f (j + 1))) : IsIdx (a :: d) f := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ j =>
    have hj : j < d.length := by
      simp only [List.length_cons, Nat.lt_succ_iff] at hk
      exact hk
    exact h j hj

/-- Every index of `d` has all extents positive. -/
theorem IsIdx_pos_prod (d : List Nat) : ∀ {f : Nat → Nat}, IsIdx d f → 0 < d.prod := by
  induction d with
  | nil => intro f _; exact Nat.zero_lt_one
  | cons a ds ih =>
    intro f h
    have hc := h.cons
    simp only [List.prod_cons]
    exact Nat.mul_pos (by omega) (ih hc.2)

/-- A left layout with prefix-product strides is injective on the index space. -/
theorem callOf_inj (d : List Nat) : ∀ f g, IsIdx d f → IsIdx d g → callOf d f = callOf d g →
    ∀ k, k < d.length → f k = g k := by
  induction d with
  | nil => intro f g _ _ _ k hk; simp at hk
  | cons a ds ih =>
    intro f g hf hg h k hk
    rw [callOf_cons, callOf_cons] at h
    obtain ⟨h0, hrest⟩ := add_mul_cancel hf.cons.1 hg.cons.1 h
    have hih := ih (fun j => f (j + 1)) (fun j => g (j + 1)) hf.cons.2 hg.cons.2 hrest
    cases k with
    | zero => exact h0
    | succ j =>
      have hj : j < ds.length := by
        simp only [List.length_cons, Nat.lt_succ_iff] at hk
        exact hk
      exact hih j hj

/-- The offsets of a left layout are below the product of the extents. -/
theorem callOf_lt_prod (d : List Nat) : ∀ {f : Nat → Nat}, IsIdx d f → callOf d f < d.prod := by
  induction d with
  | nil => intro f _; simp [callOf]
  | cons a ds ih =>
    intro f hf
    rw [callOf_cons, List.prod_cons]
    have h1 := ih hf.cons.2
    have h3 : a * callOf ds (fun j => f (j + 1)) + a ≤ a * ds.prod := by
      have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at this
      exact this
    have h4 : f 0 + 1 ≤ a := hf.cons.1
    omega

/-- A left layout with prefix-product strides attains every offset below the
product of the extents. -/
theorem callOf_surj (d : List Nat) : ∀ k, k < d.prod → ∃ f, IsIdx d f ∧ callOf d f = k := by
  induction d with
  | nil =>
    intro k hk
    rw [List.prod_nil] at hk
    have h0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    exact ⟨fun _ => 0, fun j hj => absurd hj (by simp), by rw [h0]; rfl⟩
  | cons a ds ih =>
    intro k hk
    rw [List.prod_cons] at hk
    have ha : 0 < a := by
      cases a with
      | zero => omega
      | succ n => exact Nat.succ_pos n
    have hk' : k / a < ds.prod := by
      rw [Nat.div_lt_iff_lt_mul ha, Nat.mul_comm]
      exact hk
    obtain ⟨f', hf', hcall⟩ := ih (k / a) hk'
    refine ⟨fun j => if j = 0 then k % a else f' (j - 1), ?_, ?_⟩
    · show IsIdx (a :: ds) (fun j => if j = 0 then k % a else f' (j - 1))
      exact IsIdx.cons' (Nat.mod_lt k ha) (fun j hj => by simpa using hf' j hj)
    · rw [callOf_cons]
      have hfun : callOf ds (fun j => (if j + 1 = 0 then k % a else f' (j + 1 - 1))) = callOf ds f' :=
        congrArg (callOf ds) (funext fun j => rfl)
      rw [hfun, hcall]
      rw [show (if (0 : Nat) = 0 then k % a else f' (0 - 1)) = k % a from rfl]
      rw [Nat.add_comm, Nat.div_add_mod]

theorem getD_zipWith {α β γ : Type} (f : α → β → γ) (as : List α) (bs : List β) (i : Nat) (d : γ) :
    (as.zipWith f bs).getD i d =
      match as[i]?, bs[i]? with
      | some a, some b => f a b
      | _, _ => d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  cases h1 : as[i]? <;> cases h2 : bs[i]? <;> simp

/-! ### Adding a unit step in one dimension -/

/-- The index `f` stepped by `d_r` (one in dimension `r`, zero elsewhere). -/
def stepAt (r : Nat) : Nat → Nat := fun k => if k = r then 1 else 0

/-- Stepping an index in dimension `r` adds the stride of `r`. -/
theorem callOf_add_step (d : List Nat) (f : Nat → Nat) (r : Nat) (hr : r < d.length) :
    callOf d (fun k => f k + stepAt r k) = callOf d f + stridesOf d r := by
  induction d generalizing f r with
  | nil => simp at hr
  | cons a ds ih =>
    rw [callOf_cons, callOf_cons]
    cases r with
    | zero =>
      have htail : callOf ds (fun j => (f (j + 1) + stepAt 0 (j + 1))) = callOf ds (fun j => f (j + 1)) :=
        congrArg (callOf ds) (funext fun j => by simp [stepAt])
      rw [htail, stridesOf_zero]
      simp only [stepAt, reduceIte]
      omega
    | succ r' =>
      have htail : callOf ds (fun j => (f (j + 1) + stepAt (r' + 1) (j + 1))) =
          callOf ds (fun j => f (j + 1) + stepAt r' j) :=
        congrArg (callOf ds) (funext fun j => by simp [stepAt])
      have hrl : r' < ds.length := by
        simp only [List.length_cons, Nat.lt_succ_iff] at hr
        exact hr
      rw [htail, ih (fun j => f (j + 1)) r' hrl, stridesOf_cons_succ, Nat.mul_add]
      have h0 : (0 : Nat) ≠ r' + 1 := by omega
      simp only [stepAt, h0, reduceIte]
      omega

theorem getD_zipWith_add : ∀ (l₁ l₂ : List Nat), l₁.length = l₂.length → ∀ i,
    (l₁.zipWith (· + ·) l₂).getD i 0 = l₁.getD i 0 + l₂.getD i 0
  | [], [], _ => fun i => by cases i <;> rfl
  | a :: l₁, b :: l₂, h => fun i => by
    cases i with
    | zero => rfl
    | succ j => exact getD_zipWith_add l₁ l₂ (by simp only [List.length_cons] at h; omega) j
  | a :: l₁, [], h => by simp at h
  | [], b :: l₂, h => by simp at h

/-- The index `i + d_r` as a list, for `i` of length `n` and `r < n`. -/
theorem getD_add_step (i : List Nat) (n r : Nat) (hi : i.length = n) (hr : r < n) (k : Nat) :
    (i.zipWith (· + ·) (drPack n r)).getD k 0 = i.getD k 0 + stepAt r k := by
  rw [getD_zipWith_add i (drPack n r) (by rw [hi, drPack_length]) k, drPack_getD n r k]
  by_cases hk : k < n
  · simp only [stepAt, hk, true_and]
  · have hi0 : i.getD k 0 = 0 := getD_of_le_length 0 i k (by rw [hi]; omega)
    have hkr : k ≠ r := fun hc => hk (hc ▸ hr)
    simp only [stepAt, hk, false_and, ite_false, hi0, hkr, ite_false, Nat.add_zero]

end CppStd.Containers.Part10

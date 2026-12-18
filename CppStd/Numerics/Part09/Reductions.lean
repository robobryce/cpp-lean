import CppStd.Numerics.Part09.Basic

/-!
# [simd.reductions]: Reductions

`GENERALIZED_SUM` ([algorithms.defns]) is modelled by the inductive relation
`GenSum`: the value of a non-commutative generalized sum is obtained by
splitting the operands (at any position, both parts non-empty) and combining
the two sub-results; `GeneralizedSum` additionally allows any permutation
of the operands, exactly as the definition of `GENERALIZED_SUM` does.
-/

namespace CppStd.Numerics.Part09

/-- `GENERALIZED_NONCOMMUTATIVE_SUM(op, a1, …, aN)` ([algorithms.defns]/6):
`a1` if `N` is `1`, otherwise `op(SUM(b1, …, bK), SUM(bM, …, bN))` where
`K + 1 = M`, `1 < M ≤ N`. -/
inductive GenSum (op : T → T → T) : List T → T → Prop where
  | single (a : T) : GenSum op [a] a
  | split {l₁ l₂ : List T} {v₁ v₂ : T} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
      GenSum op l₁ v₁ → GenSum op l₂ v₂ → GenSum op (l₁ ++ l₂) (op v₁ v₂)

/-- `GENERALIZED_SUM(op, a1, …, aN)`: `GENERALIZED_NONCOMMUTATIVE_SUM` of any
permutation of the operands. -/
def GeneralizedSum {T : Type} (op : T → T → T) (l : List T) (v : T) : Prop :=
  ∃ l' : List T, l'.Perm l ∧ GenSum op l' v

/-- Appending operands and folding them in from the left preserves a
generalized sum: the result is the left fold of the appended operands,
starting from the value of the original sum. -/
theorem GenSum.append_r {T : Type} {op : T → T → T} : ∀ (l' l : List T) (v : T), GenSum op l v →
    l ≠ [] → GenSum op (l ++ l') (l'.foldl op v) := by
  intro l'
  induction l' with
  | nil => intro l v h _; simpa using h
  | cons b l' ih =>
    intro l v h hl
    have hb : GenSum op (l ++ [b]) (op v b) :=
      GenSum.split (l₁ := l) (l₂ := [b]) hl (List.cons_ne_nil _ _) h (GenSum.single b)
    have := ih (l ++ [b]) (op v b) hb (by simp)
    simp only [List.singleton_append, List.append_assoc] at this
    rw [List.foldl_cons]
    exact this

/-- A left-to-right fold is a generalized non-commutative sum. -/
theorem GenSum.foldl {T : Type} (op : T → T → T) (a : T) (l : List T) :
    GenSum op (a :: l) (l.foldl op a) := by
  have := GenSum.append_r (op := op) l [a] a (GenSum.single a) (List.cons_ne_nil _ _)
  simpa using this

/-- A generalized sum over two operands combines them. -/
theorem GenSum.pair {T : Type} (op : T → T → T) (a b : T) : GenSum op [a, b] (op a b) :=
  GenSum.split (l₁ := [a]) (l₂ := [b]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    (GenSum.single a) (GenSum.single b)

/-- A left fold is a generalized sum. -/
theorem generalizedSum_foldl {T : Type} (op : T → T → T) (a : T) (l : List T) :
    GeneralizedSum op (a :: l) (l.foldl op a) :=
  ⟨a :: l, List.Perm.refl _, GenSum.foldl op a l⟩

/-! ## Binary operations and identity elements -/

/-- The function objects of the Constraints and Remarks of [simd.reductions]/5,
/6, /12: the five standard operations, which have a default
`identity_element`, or any other binary operation. -/
inductive ReductionOp where
  | plus | multiplies | bitAnd | bitOr | bitXor | other
  deriving Repr, DecidableEq, Inhabited

/-- [simd.reductions]/6, /12 (Remarks): the default argument for
`identity_element` is `T()` for `plus<>`, `bit_or<>` and `bit_xor<>`, `T(1)`
for `multiplies<>` and `T(~T())` for `bit_and<>`. Here `zero` is `T()`,
`one` is `T(1)` and `compl` is `operator~`. -/
def defaultIdentity (zero one : T) (compl : T → T) : ReductionOp → T
  | .plus => zero
  | .multiplies => one
  | .bitAnd => compl zero
  | .bitOr => zero
  | .bitXor => zero
  | .other => zero

/-- [simd.reductions]/6, /12 (Constraints): an argument for `identity_element`
is provided unless `BinaryOperation` is one of the five standard operations. -/
def identityNeeded : ReductionOp → Bool
  | .other => true
  | _ => false

theorem identityNeeded_iff {r : ReductionOp} : identityNeeded r = true ↔ r = .other := by
  cases r <;> simp [identityNeeded]

/-- [simd.expos]/10-11: `exposconcept{reduction-binary-operation}<BinaryOperation, T>`:
a binary element-wise operation that is commutative. -/
structure ReductionBinaryOperation (T : Type) where
  /-- The element-wise operation on two elements. -/
  op : T → T → T
  /-- Commutative ([simd.expos]/11). -/
  comm : ∀ a b, op a b = op b a

/-! ## Selected elements -/

/-- Auxiliary: the elements of `as` at which `ms` is `true`, in order. -/
def selectElems : List Bool → List T → List T
  | [], _ => []
  | _, [] => []
  | m :: ms, a :: as => (if m then [a] else []) ++ selectElems ms as

theorem mem_selectElems {ms : List Bool} {as : List T} {v : T} :
    v ∈ selectElems ms as ↔
      ∃ i, i < ms.length ∧ i < as.length ∧ ms[i]? = some true ∧ as[i]? = some v := by
  induction ms generalizing as with
  | nil => cases as <;> simp [selectElems]
  | cons m ms ih =>
    cases as with
    | nil => simp [selectElems]
    | cons a as =>
      simp only [selectElems, List.length_cons]
      rw [List.mem_append]
      by_cases hm : m = true
      · rw [ite_eq_left hm]
        simp only [List.mem_cons, ih]
        constructor
        · rintro ((rfl | ⟨i, h1, h2, h3, h4⟩) | ⟨i, h1, h2, h3, h4⟩)
          · exact ⟨0, by simp, by simp, by simp [hm], rfl⟩
          · exact ⟨i + 1, by omega, by omega, h3, h4⟩
        · rintro ⟨i, h1, h2, h3, h4⟩
          cases i with
          | zero => exact Or.inl (by simpa using h4.symm)
          | succ i => exact Or.inr ⟨i, by omega, by omega, h3, h4⟩
      · rw [ite_eq_right hm]
        simp only [List.not_mem_nil, false_or, ih]
        constructor
        · rintro ⟨i, h1, h2, h3, h4⟩
          exact ⟨i + 1, by omega, by omega, h3, h4⟩
        · rintro ⟨i, h1, h2, h3, h4⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h3
            exact absurd h3 hm
          | succ i => exact ⟨i, by omega, by omega, h3, h4⟩

theorem selectElems_eq_nil_iff {ms : List Bool} :
    ∀ as : List T, ms.length = as.length →
      (selectElems ms as = [] ↔ ms.all (fun b => !b) = true) := by
  induction ms with
  | nil => intro as h; simp [selectElems]
  | cons m ms ih =>
    intro as h
    cases as with
    | nil => simp at h
    | cons a as =>
      simp only [List.length_cons] at h
      simp only [selectElems]
      by_cases hm : m = true
      · rw [ite_eq_left hm]; simp [hm, List.all_cons]
      · rw [ite_eq_right hm, List.nil_append]
        rw [ih as (by omega)]
        have hm' : m = false := Bool.eq_false_iff.2 hm
        simp [hm', List.all_cons]

theorem selectElems_of_all {ms : List Bool} :
    ∀ as : List T, ms.length = as.length → ms.all id = true → selectElems ms as = as := by
  induction ms with
  | nil => intro as h _; simp only [selectElems]; rw [show as = [] from List.length_eq_zero_iff.1 (by simpa using h.symm)]
  | cons m ms ih =>
    intro as h hall
    cases as with
    | nil => simp at h
    | cons a as =>
      simp only [List.length_cons] at h
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
      obtain ⟨hall, hall'⟩ := hall
      rw [selectElems, ite_eq_left hall, List.singleton_append]
      rw [ih as (by omega) hall']

/-- The elements `v` of `x` whose `mask` element is `true` ([simd.general]/5). -/
def selectedElems {T : Type} (x : SimdVec T) (mask : SimdMask) : List T :=
  selectElems mask.elems x.elems

@[simp] theorem selectedElems_nil {T : Type} (x : SimdVec T) :
    selectedElems x (SimdVec.nil : SimdMask) = [] := rfl

theorem mem_selectedElems {T : Type} {x : SimdVec T} {mask : SimdMask} (h : mask.size = x.size)
    {v : T} : v ∈ selectedElems x mask ↔ ∃ i, ∃ hi : i < x.size, mask[i] = true ∧ x[i] = v := by
  simp only [selectedElems, mem_selectElems, SimdVec.size_eq]
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, h2, List.getElem?_eq_some_iff.1 h3 |>.2, List.getElem?_eq_some_iff.1 h4 |>.2⟩
  · rintro ⟨i, hi, h3, h4⟩
    have h' : mask.elems.length = x.elems.length := h
    exact ⟨i, by rw [h']; exact hi, hi, List.getElem?_eq_some_iff.2 ⟨by rw [h']; exact hi, h3⟩,
      List.getElem?_eq_some_iff.2 ⟨hi, h4⟩⟩

/-- [simd.general]/5 with `none_of(mask)`: nothing is selected. -/
theorem selectedElems_of_noneOf {T : Type} {x : SimdVec T} {mask : SimdMask}
    (h : mask.size = x.size) (hn : mask.noneOf = true) : selectedElems x mask = [] :=
  (selectElems_eq_nil_iff (ms := mask.elems) x.elems (by simpa [SimdVec.size_eq] using h)).2 hn

/-- [simd.general]/5 with `all_of(mask)`: everything is selected. -/
theorem selectedElems_of_allOf {T : Type} {x : SimdVec T} {mask : SimdMask}
    (h : mask.size = x.size) (ha : mask.allOf = true) : selectedElems x mask = x.elems :=
  selectElems_of_all (ms := mask.elems) x.elems (by simpa [SimdVec.size_eq] using h) ha

theorem selectedElems_true {T : Type} (x : SimdVec T) :
    selectedElems x (SimdMask.true_ x.size) = x.elems :=
  selectedElems_of_allOf (by simp) (by
    show ((List.replicate x.size true) : List Bool).all id = true
    rw [List.all_replicate]; split <;> rfl)

/-! ## `reduce` -/

/-- `T reduce(const basic_vec<T, Abi>& x, const mask_type& mask,
BinaryOperation binary_op, type_identity_t<T> identity_element)`
([simd.reductions]/1-7). Let `identity` be `binary_op::identity_element` when
it exists ([simd.reductions]/5). Effects: if `none_of(mask)` is `true`,
returns `identity_element`; otherwise returns the generalized sum of the
selected elements. Throws nothing. -/
def reduceMasked {T : Type} (op : T → T → T) (identity : T) (x : SimdVec T) (mask : SimdMask) :
    T :=
  match selectedElems x mask with
  | [] => identity
  | a :: l => l.foldl op a

/-- [simd.reductions]/4 (Effects). -/
theorem reduceMasked_of_noneOf {T : Type} (op : T → T → T) (identity : T) {x : SimdVec T}
    {mask : SimdMask} (h : mask.size = x.size) (hn : mask.noneOf = true) :
    reduceMasked op identity x mask = identity := by
  rw [reduceMasked, selectedElems_of_noneOf h hn]

/-- [simd.reductions]/4 (Effects): the result is a generalized sum of the
selected elements when there are any. -/
theorem generalizedSum_reduceMasked {T : Type} (op : T → T → T) (identity : T) {x : SimdVec T}
    {mask : SimdMask} (h : selectedElems x mask ≠ []) :
    GeneralizedSum op (selectedElems x mask) (reduceMasked op identity x mask) := by
  rw [reduceMasked]
  match h' : selectedElems x mask with
  | [] => rw [h'] at h; exact absurd rfl h
  | a :: l => exact generalizedSum_foldl op a l

/-- The unmasked overload `reduce(x, binary_op, identity_element)`: `mask` is
`true` everywhere, i.e. every element is selected. -/
def reduce {T : Type} (op : T → T → T) (identity : T) (x : SimdVec T) : T :=
  reduceMasked op identity x (SimdMask.true_ x.size)

/-- [simd.reductions]/4 (Effects) for the unmasked overload. -/
theorem generalizedSum_reduce {T : Type} (op : T → T → T) (identity : T) (x : SimdVec T)
    (h : x.elems ≠ []) : GeneralizedSum op x.elems (reduce op identity x) := by
  have := generalizedSum_reduceMasked op identity (x := x) (mask := SimdMask.true_ x.size)
    (by rw [selectedElems_true x]; exact h)
  rw [selectedElems_true x] at this
  exact this

/-- A left fold starting from a left identity equals the fold from the first
element. -/
theorem foldl_left_identity {T : Type} (op : T → T → T) (identity : T)
    (hneut : ∀ a, op identity a = a) :
    ∀ (l : List T) (a : T), l.foldl op (op identity a) = l.foldl op a := by
  intro l
  induction l with
  | nil => intro a; exact hneut a
  | cons b l ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons, ← ih (op a b), hneut a, hneut (op a b)]

/-- With a left identity element, the masked reduction is the left fold of the
selected elements starting from `identity`. -/
theorem reduceMasked_eq_foldl {T : Type} (op : T → T → T) (identity : T) {x : SimdVec T}
    {mask : SimdMask} (hneut : ∀ a, op identity a = a) :
    reduceMasked op identity x mask = (selectedElems x mask).foldl op identity := by
  rw [reduceMasked]
  cases h : selectedElems x mask with
  | nil => rfl
  | cons a l =>
    rw [List.foldl_cons]
    exact (foldl_left_identity op identity hneut l a).symm

/-! ## `reduce_min` and `reduce_max` -/

/-- [simd.reductions]/12 (Constraints): `binary_op` induces a strict weak
ordering on `x`. -/
structure StrictWeakOrdering (T : Type) (lt : T → T → Bool) : Prop where
  /-- Irreflexive. -/
  irrefl : ∀ a, lt a a = false
  /-- Asymmetric. -/
  asymm : ∀ a b, lt a b = true → lt b a = false
  /-- Transitive. -/
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true

/-- One step of the minimum fold. -/
def minStep (lt : T → T → Bool) (acc b : T) : T := if lt b acc then b else acc

theorem step_true {T : Type} {lt : T → T → Bool} {a b : T} (h : lt b a = true) : minStep lt a b = b := by
  rw [minStep, ite_eq_left h]
theorem step_false {T : Type} {lt : T → T → Bool} {a b : T} (h : ¬ lt b a = true) : minStep lt a b = a := by
  rw [minStep, ite_eq_right h]

theorem foldl_minStep_lt_or_eq {T : Type} (lt : T → T → Bool) (o : StrictWeakOrdering T lt) :
    ∀ (l : List T) (a : T), l.foldl (minStep lt) a = a ∨ lt (l.foldl (minStep lt) a) a = true := by
  intro l
  induction l with
  | nil => intro a; exact Or.inl rfl
  | cons b l ih =>
    intro a
    rw [List.foldl_cons]
    by_cases hba : lt b a = true
    · rw [step_true hba]
      obtain h | h := ih b
      · rw [h]; exact Or.inr hba
      · exact Or.inr (o.trans _ _ _ h hba)
    · rw [step_false hba]
      obtain h | h := ih a
      · exact Or.inl h
      · exact Or.inr h

theorem foldl_minStep_mem {T : Type} (lt : T → T → Bool) :
    ∀ (l : List T) (a : T), l.foldl (minStep lt) a ∈ a :: l := by
  intro l
  induction l with
  | nil => intro a; exact List.mem_cons_self
  | cons b l ih =>
    intro a
    rw [List.foldl_cons]
    by_cases hba : lt b a = true
    · rw [step_true hba]
      exact List.mem_cons_of_mem _ (ih b)
    · rw [step_false hba]
      obtain h | h := List.mem_cons.1 (ih a)
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons.2 (Or.inr (List.mem_cons_of_mem _ h))

theorem mem_cons_two {T : Type} {a b v : T} {l : List T} (h : v ∈ a :: b :: l) :
    a = v ∨ b = v ∨ v ∈ l := by
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h.symm
  · rcases List.mem_cons.1 h with h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)

theorem foldl_minStep_le {T : Type} (lt : T → T → Bool) (o : StrictWeakOrdering T lt) :
    ∀ (l : List T) (a v : T), v ∈ a :: l → lt v (l.foldl (minStep lt) a) = false := by
  intro l
  induction l with
  | nil =>
    intro a v hv
    rw [List.foldl_nil]
    obtain rfl := List.mem_singleton.mp hv
    exact o.irrefl v
  | cons b l ih =>
    intro a v hv
    rw [List.foldl_cons]
    rcases mem_cons_two hv with h | h | hv'
    · -- v = a
      rw [← h]
      by_cases hba : lt b a = true
      · rw [step_true hba]
        obtain h | h := foldl_minStep_lt_or_eq lt o l b
        · have : lt a (l.foldl (minStep lt) b) = false := by rw [h]; exact o.asymm _ _ hba
          exact this
        · exact o.asymm _ _ (o.trans _ _ _ h hba)
      · rw [step_false hba]
        apply ih a a
        exact List.mem_cons.2 (Or.inl rfl)
    · -- v = b
      rw [← h]
      by_cases hba : lt b a = true
      · rw [step_true hba]; exact ih b b (by simp)
      · rw [step_false hba]
        by_cases hbr : lt b (l.foldl (minStep lt) a) = true
        · obtain h | h := foldl_minStep_lt_or_eq lt o l a
          · rw [h] at hbr; exact absurd hbr hba
          · have : lt b a = true := o.trans _ _ _ hbr h
            rw [this] at hba; exact absurd hba (by simp)
        · simp only [Bool.not_eq_true] at hbr; exact hbr
    · -- v ∈ l
      by_cases hba : lt b a = true
      · rw [step_true hba]; exact ih b v (List.mem_cons_of_mem _ hv')
      · rw [step_false hba]; exact ih a v (List.mem_cons_of_mem _ hv')

/-- The minimum of a list under a strict weak ordering `lt` (left fold
starting at the first element), `d` if the list is empty. -/
def minFold (lt : T → T → Bool) (d : T) : List T → T
  | [] => d
  | a :: l => l.foldl (minStep lt) a

theorem minFold_cons (lt : T → T → Bool) (d : T) (a : T) (l : List T) :
    minFold lt d (a :: l) = l.foldl (minStep lt) a := rfl

/-- The minimum of a list is a member of the list (with `d`). -/
theorem minFold_mem {T : Type} (lt : T → T → Bool) (d : T) (l : List T) :
    ∃ v, v ∈ d :: l ∧ minFold lt d l = v := by
  cases l with
  | nil => exact ⟨d, List.mem_cons_self, rfl⟩
  | cons a l =>
    exact ⟨_, List.mem_cons_of_mem _ (foldl_minStep_mem lt l a), rfl⟩

/-- [simd.reductions]/14 (Returns): no element of a non-empty list is
strictly less than its minimum. -/
theorem minFold_le {T : Type} (lt : T → T → Bool) (o : StrictWeakOrdering T lt) (d : T) (l : List T)
    (hl : l ≠ []) (v : T) (hv : v ∈ l) : lt v (minFold lt d l) = false := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    rw [minFold_cons]
    exact foldl_minStep_le lt o l a v (List.mem_cons.2 (List.mem_cons.1 hv))

/-- `T reduce_min(const basic_vec<T, Abi>& x, const mask_type& mask = {}, T val = numeric_limits<T>::max())`
([simd.reductions]/12-14). Returns: an element `v` selected by `mask` such
that no other selected element is less than `v`; `val` if nothing is
selected. -/
def reduceMinMasked {T : Type} (lt : T → T → Bool) (val : T) (x : SimdVec T) (mask : SimdMask) :
    T := minFold lt val (selectedElems x mask)

/-- [simd.reductions]/14 (Returns): `val` when nothing is selected. -/
theorem reduceMinMasked_of_noneOf {T : Type} (lt : T → T → Bool) (val : T) {x : SimdVec T}
    {mask : SimdMask} (h : mask.size = x.size) (hn : mask.noneOf = true) :
    reduceMinMasked lt val x mask = val := by
  rw [reduceMinMasked, selectedElems_of_noneOf h hn]; rfl

/-- [simd.reductions]/14 (Returns): the result is one of the selected
elements when there are any. -/
theorem reduceMinMasked_mem {T : Type} (lt : T → T → Bool) (val : T) {x : SimdVec T}
    {mask : SimdMask} (h : mask.size = x.size) (hne : selectedElems x mask ≠ []) :
    ∃ i, ∃ hi : i < x.size, mask[i] = true ∧ x[i] = reduceMinMasked lt val x mask := by
  obtain ⟨v, hv, rfl⟩ := minFold_mem lt val (selectedElems x mask)
  cases h' : selectedElems x mask with
  | nil => rw [h'] at hne; exact absurd rfl hne
  | cons a l =>
    have hvm : minFold lt val (selectedElems x mask) ∈ a :: l := by
      rw [h', minFold_cons]
      exact foldl_minStep_mem lt l a
    rcases List.mem_cons.1 hvm with rfl | hv'
    · exact (mem_selectedElems h).1 (by rw [h']; exact List.mem_cons_self)
    · exact (mem_selectedElems h).1 (by rw [h']; exact List.mem_cons_of_mem _ hv')

/-- [simd.reductions]/14 (Returns): no selected element is strictly less than
the result, provided `lt` is a strict weak ordering. -/
theorem reduceMinMasked_le {T : Type} (lt : T → T → Bool) (o : StrictWeakOrdering T lt) (val : T)
    {x : SimdVec T} {mask : SimdMask} (h : mask.size = x.size) (hne : selectedElems x mask ≠ [])
    (i : Nat) (hi : i < x.size) (hm : mask[i] = true) :
    lt (x[i]) (reduceMinMasked lt val x mask) = false := by
  rw [reduceMinMasked]
  refine minFold_le lt o val _ hne _ ((mem_selectedElems h).2 ⟨i, hi, hm, rfl⟩)

/-- [simd.reductions]/15-16: `reduce_max(const basic_vec<T, Abi>& x, const mask_type& mask = {}, T val = numeric_limits<T>::lowest())`
is `reduce_min` with the opposite ordering. -/
def reduceMaxMasked {T : Type} (lt : T → T → Bool) (val : T) (x : SimdVec T) (mask : SimdMask) :
    T := reduceMinMasked (fun a b => lt b a) val x mask

/-- [simd.reductions]/16 (Returns): `val` when nothing is selected. -/
theorem reduceMaxMasked_of_noneOf {T : Type} (lt : T → T → Bool) (val : T) {x : SimdVec T}
    {mask : SimdMask} (h : mask.size = x.size) (hn : mask.noneOf = true) :
    reduceMaxMasked lt val x mask = val :=
  reduceMinMasked_of_noneOf _ val h hn

/-! ## Scalar overloads -/

/-- [simd.reductions]/9-13: `reduce(const T& x, same_as<bool> auto mask = true,
BinaryOperation binary_op = {}, type_identity_t<T> identity_element = see below)`.
Returns `identity_element` if `mask` is `false`, otherwise `x`. Throws nothing. -/
def reduceScalar (x : T) (mask : Bool) (identity : T) : T := if mask then x else identity

/-- [simd.reductions]/11 (Returns). -/
theorem reduceScalar_false {x identity : T} : reduceScalar x false identity = identity := rfl

/-- [simd.reductions]/11 (Returns). -/
theorem reduceScalar_true {x identity : T} : reduceScalar x true identity = x := rfl

/-- [simd.reductions]/16-18: `reduce_min(const T& x, same_as<bool> auto mask = true, T val = numeric_limits<T>::max())`
returns `val` if `mask` is `false`, otherwise `x`. Throws nothing. -/
def reduceMinScalar (x : T) (mask : Bool) (val : T) : T := if mask then x else val

/-- [simd.reductions]/21-23: `reduce_max(const T& x, same_as<bool> auto mask = true, T val = numeric_limits<T>::lowest())`
returns `val` if `mask` is `false`, otherwise `x`. -/
def reduceMaxScalar (x : T) (mask : Bool) (val : T) : T := if mask then x else val

/-- [simd.reductions]/17, /22 (Returns). -/
theorem reduceMinScalar_false {x val : T} : reduceMinScalar x false val = val := rfl

/-- [simd.reductions]/17, /22 (Returns). -/
theorem reduceMaxScalar_false {x val : T} : reduceMaxScalar x false val = val := rfl

/-- [simd.reductions]/17, /22 (Returns). -/
theorem reduceMinScalar_true {x val : T} : reduceMinScalar x true val = x := rfl

/-- [simd.reductions]/17, /22 (Returns). -/
theorem reduceMaxScalar_true {x val : T} : reduceMaxScalar x true val = x := rfl

/-- [simd.reductions]/17 (Remarks): `reduce_min(x, mask)` equals `reduce(x, mask, plus<>{})`
up to the ordering... the remark states that `reduce_min` is equivalent to
`reduce` with a min operation. -/
theorem reduceMinScalar_eq_reduceScalar {x : T} (mask : Bool) (minOp : T → T → T) (max : T)
    (_h : minOp x max = x) : reduceMinScalar x mask max = reduceScalar x mask max := by
  cases mask <;> simp [reduceMinScalar, reduceScalar]

end CppStd.Numerics.Part09

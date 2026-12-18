import CppStd.Numerics.Part09.Basic

/-!
# [simd.binary], [simd.cassign], [simd.comparison], [simd.cond]: `basic_vec` non-member operations

The C++ operators on the value type are parameters: `ElementOps` gives the
semantics of `a op b` for elements, owned by [expr.arith], [expr.bit.and] and
[expr.shift]. Their well-formedness (the Constraints of [simd.binary]/2 etc.)
is modelled by the parameter being a total function.
-/

namespace CppStd.Numerics.Part09

/-! ## Binary operators ([simd.binary]) -/

/-- The ten binary operators of the synopsis of [simd.binary]/1. -/
inductive BinaryOperator where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | shl | shr
  deriving Repr, DecidableEq, Inhabited

/-- Spelling of the operator. -/
def BinaryOperator.spelling : BinaryOperator → String
  | add => "+" | sub => "-" | mul => "*" | div => "/" | mod => "%"
  | bitAnd => "&" | bitOr => "|" | bitXor => "^" | shl => "<<" | shr => ">>"

/-- The semantics of the C++ operators on values of the value type: `a op b`
for `value_type`, owned by [expr.arith], [expr.bit.and] and [expr.shift].
Being total models the Constraints of [simd.binary]/2:
`requires (value_type a, value_type b) { a op b; }` is `true`. -/
abbrev ElementOps (T : Type) := BinaryOperator → T → T → T

/-- `friend constexpr basic_vec operator@(const basic_vec& lhs, const basic_vec& rhs) noexcept`
([simd.binary]/1-3). Returns a `basic_vec` object initialized with the results
of applying `op` to `lhs` and `rhs` as a binary element-wise operation. -/
def binaryOp {T : Type} (ops : ElementOps T) (op : BinaryOperator) (lhs rhs : SimdVec T) :
    SimdVec T := lhs.map2 (ops op) rhs

/-- The operands have the same type, hence the same width. -/
theorem binaryOp_size {T : Type} (ops : ElementOps T) (op : BinaryOperator) {lhs rhs : SimdVec T}
    (h : lhs.size = rhs.size) : (binaryOp ops op lhs rhs).size = lhs.size := by
  simp [binaryOp, h]

/-- [simd.binary]/3 (Returns): the `i`-th element is `lhs[i] op rhs[i]` for all
`i` in the range of `[0, size())`. -/
theorem binaryOp_nth {T : Type} (ops : ElementOps T) (op : BinaryOperator)
    {lhs rhs : SimdVec T} (h : lhs.size = rhs.size) (i : Nat) (hi : i < lhs.size) :
    (binaryOp ops op lhs rhs).nth i (by rw [binaryOp_size ops op h]; exact hi) =
      ops op (lhs.nth i hi) (rhs.nth i (h ▸ hi)) :=
  SimdVec.map2_nth _ hi (h ▸ hi)

/-- Semantics of `a op b` where `b` is an `exposid{simd-size-type}` value (a
signed integer type), owned by [expr.shift] via the usual arithmetic
conversions. Being total models the Constraints of [simd.binary]/5. -/
abbrev ScalarOps (T : Type) := BinaryOperator → T → Int → T

/-- `operator<<(const basic_vec& v, simd-size-type n) noexcept` and `operator>>`
([simd.binary]/4-6): a `basic_vec` object where the `i`-th element is
initialized to the result of applying `op` to `v[i]` and `n` for all `i` in
the range of `[0, size())`. -/
def binaryOpScalar {T : Type} (sops : ScalarOps T) (op : BinaryOperator) (v : SimdVec T)
    (n : Int) : SimdVec T := v.map (fun a => sops op a n)

@[simp] theorem binaryOpScalar_size {T : Type} (sops : ScalarOps T) (op : BinaryOperator)
    (v : SimdVec T) (n : Int) : (binaryOpScalar sops op v n).size = v.size := by
  simp [binaryOpScalar]

/-- [simd.binary]/6 (Returns). -/
theorem binaryOpScalar_nth {T : Type} (sops : ScalarOps T) (op : BinaryOperator)
    {v : SimdVec T} (n : Int) (i : Nat) (hi : i < v.size) :
    (binaryOpScalar sops op v n).nth i (by rw [binaryOpScalar_size]; exact hi) =
      sops op (v.nth i hi) n :=
  SimdVec.map_nth _ hi

/-! ## Compound assignment ([simd.cassign]) -/

/-- `friend constexpr basic_vec& operator@=(basic_vec& lhs, const basic_vec& rhs) noexcept`
([simd.cassign]/1-4). Effects: applies the indicated operator to `lhs` and
`rhs` as an element-wise operation; the value of `lhs` afterwards is the
result. Returns: `lhs`. -/
def compoundAssign {T : Type} (ops : ElementOps T) (op : BinaryOperator) (lhs rhs : SimdVec T) :
    SimdVec T := binaryOp ops op lhs rhs

/-- [simd.cassign]/3-4: afterwards `lhs` holds the element-wise results, and
the operator returns `lhs` (the same object). -/
theorem compoundAssign_nth {T : Type} (ops : ElementOps T) (op : BinaryOperator)
    {lhs rhs : SimdVec T} (h : lhs.size = rhs.size) (i : Nat) (hi : i < lhs.size) :
    (compoundAssign ops op lhs rhs).nth i (by rw [compoundAssign, binaryOp_size ops op h]; exact hi) =
      ops op (lhs.nth i hi) (rhs.nth i (h ▸ hi)) :=
  binaryOp_nth ops op h i hi

/-- `operator<<=(basic_vec& lhs, simd-size-type n) noexcept` and `operator>>=`
([simd.cassign]/5-7). Effects: equivalent to
`return operator op (lhs, basic_vec(n));`, i.e. element-wise `lhs[i] op n`. -/
def compoundAssignScalar {T : Type} (sops : ScalarOps T) (op : BinaryOperator) (lhs : SimdVec T)
    (n : Int) : SimdVec T := binaryOpScalar sops op lhs n

@[simp] theorem compoundAssignScalar_size {T : Type} (sops : ScalarOps T) (op : BinaryOperator)
    (lhs : SimdVec T) (n : Int) : (compoundAssignScalar sops op lhs n).size = lhs.size := by
  simp [compoundAssignScalar]

/-- [simd.cassign]/7 (Effects). -/
theorem compoundAssignScalar_nth {T : Type} (sops : ScalarOps T) (op : BinaryOperator)
    (lhs : SimdVec T) (n : Int) (i : Nat) (hi : i < lhs.size) :
    (compoundAssignScalar sops op lhs n).nth i (by rw [compoundAssignScalar_size]; exact hi) =
      sops op (lhs.nth i hi) n :=
  binaryOpScalar_nth sops op n i hi

/-! ## Comparison operators ([simd.comparison]) -/

/-- The six comparison operators of the synopsis of [simd.comparison]/1. -/
inductive ComparisonOperator where
  | eq | ne | gt | ge | lt | le
  deriving Repr, DecidableEq, Inhabited

/-- Spelling of the operator. -/
def ComparisonOperator.spelling : ComparisonOperator → String
  | eq => "==" | ne => "!=" | gt => ">" | ge => ">=" | lt => "<" | le => "<="

/-- The negation of a comparison. -/
def ComparisonOperator.neg : ComparisonOperator → ComparisonOperator
  | eq => ne | ne => eq | gt => le | le => gt | ge => lt | lt => ge

/-- Semantics of `a op b` for `value_type`, owned by [expr.rel] and
[expr.eq]; being total models the Constraints of [simd.comparison]/2. -/
abbrev CompareOps (T : Type) := ComparisonOperator → T → T → Bool

/-- `friend constexpr mask_type operator@(const basic_vec& lhs, const basic_vec& rhs) noexcept`
([simd.comparison]/1-3): returns a `basic_mask` object initialized with the
results of applying `op` to `lhs` and `rhs` as a binary element-wise
operation. -/
def compareOp {T : Type} (cops : CompareOps T) (op : ComparisonOperator) (lhs rhs : SimdVec T) :
    SimdMask := lhs.map2 (cops op) rhs

theorem compareOp_size {T : Type} (cops : CompareOps T) (op : ComparisonOperator)
    {lhs rhs : SimdVec T} (h : lhs.size = rhs.size) : (compareOp cops op lhs rhs).size = lhs.size := by
  simp [compareOp, h]

/-- [simd.comparison]/3 (Returns). -/
theorem compareOp_nth {T : Type} (cops : CompareOps T) (op : ComparisonOperator)
    {lhs rhs : SimdVec T} (h : lhs.size = rhs.size) (i : Nat) (hi : i < lhs.size) :
    (compareOp cops op lhs rhs).nth i (by rw [compareOp_size cops op h]; exact hi) =
      cops op (lhs.nth i hi) (rhs.nth i (h ▸ hi)) :=
  SimdVec.map2_nth _ hi (h ▸ hi)

/-- The comparison of equal objects selects every element, provided the
operators are consistent with equality. -/
theorem compareOp_self {T : Type} [DecidableEq T] (cops : CompareOps T)
    (h : cops ComparisonOperator.eq = fun a b => decide (a = b)) (x : SimdVec T) :
    compareOp cops .eq x x = SimdMask.true_ x.size := by
  refine SimdVec.ext (List.ext_getElem ?_ ?_)
  · simp [compareOp, h, SimdVec.size_eq, SimdMask.true_, SimdVec.ofList, List.length_replicate]
  · intro i h₁ h₂
    simp only [compareOp, h, SimdVec.map2, SimdMask.true_, SimdVec.ofList]
    rw [List.getElem_zipWith, List.getElem_replicate]
    simp

/-- The negation operator yields the element-wise negation if the operators
are complementary. -/
theorem compareOp_neg {T : Type} (cops : CompareOps T) (op : ComparisonOperator)
    (h : ∀ a b, cops (ComparisonOperator.neg op) a b = !(cops op a b)) (lhs rhs : SimdVec T)
    (_hs : lhs.size = rhs.size) :
    compareOp cops (ComparisonOperator.neg op) lhs rhs =
      (compareOp cops op lhs rhs).map (fun b => !b) := by
  refine SimdVec.ext (List.ext_getElem ?_ ?_)
  · simp [compareOp]
  · intro i h₁ h₂
    simp only [compareOp, SimdVec.map2, SimdVec.map] at h₁ h₂ ⊢
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_zipWith]
    exact h _ _

/-! ## Exposition-only conditional operators ([simd.cond]) -/

/-- Element-wise conditional selection over three lists. -/
def zipSelect : List Bool → List T → List T → List T
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | m :: ms, a :: as, b :: bs => (if m then a else b) :: zipSelect ms as bs

theorem length_zipSelect (ms : List Bool) (as bs : List T) :
    (zipSelect ms as bs).length = min ms.length (min as.length bs.length) := by
  induction ms generalizing as bs with
  | nil => simp [zipSelect]
  | cons m ms ih =>
    cases as with
    | nil => simp [zipSelect]
    | cons a as =>
      cases bs with
      | nil => simp [zipSelect]
      | cons b bs => simp only [zipSelect, List.length_cons, ih]; omega

theorem getElem_zipSelect {ms : List Bool} {as bs : List T} {i : Nat}
    (hm : i < ms.length) (ha : i < as.length) (hb : i < bs.length) :
    (zipSelect ms as bs)[i]'(by rw [length_zipSelect]; exact Nat.lt_min.2 ⟨hm, Nat.lt_min.2 ⟨ha, hb⟩⟩) =
      if ms[i] then as[i] else bs[i] := by
  induction ms generalizing as bs i with
  | nil => cases hm
  | cons m ms ih =>
    cases as with
    | nil => cases ha
    | cons a as =>
      cases bs with
      | nil => cases hb
      | cons b bs =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [zipSelect, List.getElem_cons_succ, List.length_cons] at hm ha hb ⊢
          have hm' : i < ms.length := by omega
          have ha' : i < as.length := by omega
          have hb' : i < bs.length := by omega
          exact ih hm' ha' hb'

/-- `friend constexpr basic_vec @exposid{simd-select-impl}@(const mask_type& mask,
const basic_vec& a, const basic_vec& b) noexcept` ([simd.cond]/1): returns a
`basic_vec` object where the `i`-th element equals `mask[i] ? a[i] : b[i]`
for all `i` in the range of `[0, size())`. -/
def simdSelectImpl {T : Type} (mask : SimdMask) (a b : SimdVec T) : SimdVec T :=
  ⟨zipSelect mask.elems a.elems b.elems⟩

theorem simdSelectImpl_size {T : Type} {mask : SimdMask} {a b : SimdVec T}
    (ha : mask.size = a.size) (hb : mask.size = b.size) :
    (simdSelectImpl mask a b).size = mask.size := by
  show (zipSelect mask.elems a.elems b.elems).length = mask.elems.length
  rw [length_zipSelect]
  have ha' : a.elems.length = mask.elems.length := ha.symm
  have hb' : b.elems.length = mask.elems.length := hb.symm
  simp only [ha', hb', Nat.min_self]

/-- [simd.cond]/1 (Returns). -/
theorem simdSelectImpl_nth {T : Type} {mask : SimdMask} {a b : SimdVec T}
    (ha : mask.size = a.size) (hb : mask.size = b.size) (i : Nat) (hi : i < mask.size) :
    (simdSelectImpl mask a b).nth i (by rw [simdSelectImpl_size ha hb]; exact hi) =
      if mask.nth i hi then a.nth i (ha ▸ hi) else b.nth i (hb ▸ hi) :=
  getElem_zipSelect (by exact hi) (by show i < a.size; rw [← ha]; exact hi)
    (by show i < b.size; rw [← hb]; exact hi)

/-- Selecting from `a` with an all-`true` mask returns `a`. -/
theorem simdSelectImpl_true {T : Type} {mask : SimdMask} {a b : SimdVec T} (hm : mask.allOf = true)
    (ha : mask.size = a.size) (hb : mask.size = b.size) : simdSelectImpl mask a b = a := by
  apply SimdVec.ext_nth (by rw [simdSelectImpl_size ha hb, ha])
  intro i hi _
  rw [simdSelectImpl_size ha hb] at hi
  rw [simdSelectImpl_nth ha hb i hi]
  simp only [SimdMask.allOf, List.all_eq_true] at hm
  rw [ite_eq_left (by rw [SimdVec.nth_eq]; exact hm _ (List.getElem_mem hi))]

/-- Selecting from `b` with an all-`false` mask returns `b`. -/
theorem simdSelectImpl_false {T : Type} {mask : SimdMask} {a b : SimdVec T} (hm : mask.noneOf = true)
    (ha : mask.size = a.size) (hb : mask.size = b.size) : simdSelectImpl mask a b = b := by
  apply SimdVec.ext_nth (by rw [simdSelectImpl_size ha hb, hb])
  intro i hi _
  rw [simdSelectImpl_size ha hb] at hi
  rw [simdSelectImpl_nth ha hb i hi]
  simp only [SimdMask.noneOf, List.all_eq_true, Bool.not_eq_true'] at hm
  rw [ite_eq_right (by rw [SimdVec.nth_eq]; exact fun e => Bool.noConfusion (hm _ (List.getElem_mem hi) ▸ e))]

-- Check ([simd.cond]/1): `mask ? a : b` per element.
#guard simdSelectImpl (.ofList [true, false, true]) (.ofList [1, 2, 3]) (.ofList [10, 20, 30])
  = SimdVec.ofList [1, 20, 3]

-- Check ([simd.binary]/3): element-wise `+`.
#guard binaryOp (fun _ a b => a + b) .add (.ofList [1, 2, 3]) (.ofList [10, 20, 30])
  = SimdVec.ofList [11, 22, 33]

-- Check ([simd.comparison]/3): element-wise `<`.
#guard compareOp (fun _ a b => decide (a < b)) .lt (.ofList [1, 5, 3]) (.ofList [10, 2, 3])
  = SimdVec.ofList [true, false, false]

end CppStd.Numerics.Part09

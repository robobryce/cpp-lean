import CppStd.Numerics.Part07.Simd

/-!
# Additional content for [simd.general]

Paragraph 1 (scope of [simd] and the Flynn note), paragraph 4 (the
enabled/disabled dichotomy of `basic_vec` and `basic_mask` specializations
and the consequences [simd.overview] and [simd.mask.overview] attach to
them) and paragraph 8 (value-preserving conversions between the ISO/IEC
60559 floating-point formats of [basic.extended.fp]).
-/

namespace CppStd.Numerics.Part07

/-! ## [simd.general]/1: the scope of subclause [simd] -/

/-- [simd.general]/1, note: Flynn's taxonomy (Flynn 1966) classifies a
computer organization by the number of its instruction streams and of its
data streams. -/
inductive StreamCount where
  | single
  | multiple
  deriving Repr, DecidableEq, Inhabited

/-- A computer organization in Flynn's taxonomy. -/
structure Flynn where
  /-- Number of instruction streams. -/
  instructionStreams : StreamCount
  /-- Number of data streams. -/
  dataStreams : StreamCount
  deriving Repr, DecidableEq

namespace Flynn

/-- Single instruction stream, single data stream (SISD): sequential
execution. -/
def sisd : Flynn := ⟨.single, .single⟩

/-- "SIMD stands for Single Instruction Stream -- Multiple Data Stream". -/
def simd : Flynn := ⟨.single, .multiple⟩

/-- Multiple instruction streams, single data stream (MISD). -/
def misd : Flynn := ⟨.multiple, .single⟩

/-- Multiple instruction streams, multiple data streams (MIMD). -/
def mimd : Flynn := ⟨.multiple, .multiple⟩

/-- The SIMD category: one instruction stream (a common instruction decoder)
acting on several data streams. -/
def isSimd (f : Flynn) : Bool :=
  f.instructionStreams == .single && f.dataStreams == .multiple

/-- [simd.general]/1, note: an organization is SIMD iff it has a single
instruction stream and multiple data streams. -/
theorem isSimd_iff (f : Flynn) : f.isSimd = true ↔ f = .simd := by
  cases f <;> simp [isSimd, simd]

/-- Flynn's taxonomy is exhaustive: the four categories exhaust the
organizations. -/
theorem exhaustive (f : Flynn) : f = .sisd ∨ f = .simd ∨ f = .misd ∨ f = .mimd := by
  cases f with
  | mk i d => cases i <;> cases d <;> simp [sisd, simd, misd, mimd]

/-- All four categories are pairwise distinct. -/
theorem pairwise_distinct :
    sisd ≠ simd ∧ sisd ≠ misd ∧ sisd ≠ mimd ∧ simd ≠ misd ∧ simd ≠ mimd ∧ misd ≠ mimd := by
  decide

end Flynn

/-- [simd.general]/1: "Subclause [simd] defines data-parallel types and
operations on these types." A declaration of subclause [simd] is either one
of the data-parallel types (a specialization of `basic_vec` or `basic_mask`,
[simd.general]/3) or an operation whose operands and result are types. -/
inductive SimdDecl (Abi : Type) where
  /-- A class template specialization of [simd.class] or [simd.mask.class]. -/
  | typeDecl (T : Ty Abi)
  /-- A function or operator template: the types of its operands and of its
  result (a scalar for the reductions of [simd.reductions]). -/
  | operationDecl (operands : List (Ty Abi)) (result : Ty Abi)
  deriving Repr

namespace SimdImpl

variable (I : SimdImpl)

/-- [simd.general]/1: the data-parallel types the subclause defines are
exactly the enabled specializations of `basic_vec` and `basic_mask`
([simd.general]/3); an operation is an operation *on these types* if an
operand is an object of data-parallel type. -/
def declInScope : SimdDecl I.Abi → Bool
  | .typeDecl T => I.isDataParallel T
  | .operationDecl operands _ => operands.any I.isDataParallel

/-- [simd.general]/1: a type declaration is in scope exactly for the
data-parallel types. -/
theorem declInScope_type (T : Ty I.Abi) :
    I.declInScope (.typeDecl T) = true ↔ I.isDataParallel T = true := by simp [declInScope]

/-- [simd.general]/1 with [simd.general]/3,5: the type declarations in scope
are exactly the specializations that have a width. -/
theorem declInScope_type_iff_width (T : Ty I.Abi) :
    I.declInScope (.typeDecl T) = true ↔ ∃ w, I.width T = some w := by
  rw [declInScope_type, isDataParallel_iff_width]

/-- [simd.general]/6: the signature of a unary element-wise operation on
`basic_vec<T, Abi>` and of a binary one. -/
def unaryOpDecl (T : Ty I.Abi) : SimdDecl I.Abi := .operationDecl [T] T
def binaryOpDecl (T : Ty I.Abi) : SimdDecl I.Abi := .operationDecl [T, T] T

/-- [simd.general]/1,6: the element-wise operations of [simd.general]/6 are
operations on data-parallel types exactly when the operand type is a
data-parallel type. -/
theorem declInScope_unary (T : Ty I.Abi) :
    I.declInScope (I.unaryOpDecl T) = true ↔ I.isDataParallel T = true := by
  simp [declInScope, unaryOpDecl]

theorem declInScope_binary (T : Ty I.Abi) :
    I.declInScope (I.binaryOpDecl T) = true ↔ I.isDataParallel T = true := by
  simp [declInScope, binaryOpDecl]

/-- [simd.general]/6: for an enabled `basic_vec<T, Abi>` of width `w`, the
element-wise operations of [simd.general]/6 act on data-parallel objects of
width `w` and return data-parallel objects of the same width, so the result
has the operand type: the declarations are in scope and well-typed. -/
theorem elementWise_operations_inScope (t : ElemTy) (a : I.Abi) (h : I.enabled (.basicVec t a) = true) :
    I.declInScope (I.unaryOpDecl (.basicVec t a)) = true ∧
      I.declInScope (I.binaryOpDecl (.basicVec t a)) = true :=
  ⟨(declInScope_unary I _).2 (by simpa [isDataParallel] using h),
    (declInScope_binary I _).2 (by simpa [isDataParallel] using h)⟩

/-- [simd.general]/1: an operation none of whose operands is of
data-parallel type is not an operation on these types. -/
theorem declInScope_operation_iff (operands : List (Ty I.Abi)) (result : Ty I.Abi) :
    I.declInScope (.operationDecl operands result) = true ↔ ∃ T ∈ operands, I.isDataParallel T = true := by
  simp [declInScope, List.any_eq_true]

end SimdImpl

/-- [simd.general]/1, note: a data-parallel execution resource, "such as SIMD
registers and instructions or execution units driven by a common instruction
decoder", applies one instruction to `lanes` elements at a time. -/
structure ExecutionResource where
  /-- Elements processed by one instruction. -/
  lanes : Nat
  /-- A resource processes at least one element per instruction. -/
  lanes_pos : 0 < lanes
  deriving Repr

namespace ExecutionResource

/-- [simd.general]/1, note: the number of instructions a resource needs to
apply one operation to all elements of a data-parallel object of width `w`
(each instruction covers `lanes` elements). -/
def instructions (r : ExecutionResource) (w : Nat) : Nat := (w + r.lanes - 1) / r.lanes

/-- The resource covers a data-parallel type of width `w` with one
instruction if it has at least `w` lanes. -/
def covers (r : ExecutionResource) (w : Nat) : Bool := w ≤ r.lanes

/-- The instruction count is the ceiling of `w / lanes`: `w` needs one
instruction exactly when the resource covers `w`. -/
theorem instructions_eq_one_iff (r : ExecutionResource) (w : Nat) (hw : 0 < w) :
    r.instructions w = 1 ↔ r.covers w = true := by
  cases r with
  | mk l hl =>
    simp only [instructions, covers, decide_eq_true_eq]
    constructor
    · intro h
      have h1 : (w + l - 1) / l ≤ 1 := by omega
      rw [Nat.div_le_iff_le_mul (by omega), Nat.one_mul] at h1
      omega
    · intro h
      have h1 : 1 * l ≤ w + l - 1 := by rw [Nat.one_mul]; omega
      have h2 : w + l - 1 < (1 + 1) * l := by rw [Nat.add_mul]; omega
      exact Nat.div_eq_of_lt_le h1 h2

/-- No resource needs more instructions than there are elements (a scalar
resource with one lane needs exactly `w`). -/
theorem instructions_le (r : ExecutionResource) (w : Nat) : r.instructions w ≤ w := by
  cases r with
  | mk l hl =>
    have hmul : w ≤ w * l := Nat.le_mul_of_pos_right w (by omega)
    show (w + l - 1) / l ≤ w
    have h1 : (w + l - 1) / l < w + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul]
      omega
    omega

/-- The scalar resource: one lane, one element per instruction. -/
def scalar : ExecutionResource := ⟨1, Nat.one_pos⟩

/-- A scalar resource needs one instruction per element. -/
theorem scalar_instructions (w : Nat) : scalar.instructions w = w := by
  simp [instructions, scalar]

/-- [simd.general]/1, note: a resource with at least `w` lanes processes a
data-parallel object of width `w` (a data-parallel type has width ≥ 1,
[simd.general]/5) in a single instruction where the scalar resource needs
`w`; this is the acceleration the note names as the intent of
[data-parallel types]. -/
theorem accelerates (r : ExecutionResource) (w : Nat) (hw : 0 < w) (h : w ≤ r.lanes) :
    r.instructions w = 1 ∧ scalar.instructions w = w := by
  refine ⟨(instructions_eq_one_iff r w hw).2 (by simp [covers, h]), scalar_instructions w⟩

/-- No resource is slower than the scalar one. -/
theorem instructions_le_scalar (r : ExecutionResource) (w : Nat) :
    r.instructions w ≤ scalar.instructions w := by
  rw [scalar_instructions]; exact r.instructions_le w

/-- Two resources with the same number of lanes need the same number of
instructions for every width: the instruction count depends on the lane
count only. -/
theorem instructions_congr {r s : ExecutionResource} (h : r.lanes = s.lanes) (w : Nat) :
    r.instructions w = s.instructions w := by simp [instructions, h]

/-- The 128-bit register of the example target as a data-parallel execution
resource for elements of type `T`: `128 / sizeof(T)` lanes. -/
def exampleSimd128Resource (t : ElemTy) (h : t.vectorizable ⟨false, false, false⟩ = true) :
    ExecutionResource :=
  ⟨16 / exampleElemSize t, Nat.div_pos (by have := exampleElemSize_bounds t h; omega) (by
    have := exampleElemSize_bounds t h; omega)⟩

/-- The width of `basic_vec<T, __simd128>` on the example target is the
number of lanes of the 128-bit register for elements of type `T`. -/
theorem example_width_simd128 (t : ElemTy) (h : t.vectorizable ⟨false, false, false⟩ = true) :
    exampleImpl.width (.basicVec t .simd128) = some (16 / exampleElemSize t) := by
  simp only [SimdImpl.width]
  have : exampleImpl.vecWidth t .simd128 = some (16 / exampleElemSize t) := by
    show exampleVecWidth t ExampleAbi.simd128 = _
    simp [exampleVecWidth, h]
  rw [this]

/-- [simd.general]/1, note, applied to the example implementation of
[simd.expos.abi]/6: the width of `basic_vec<T, __simd128>` is the number of
lanes of the 128-bit register for elements of type `T`, so one 128-bit
instruction covers the object. -/
theorem example_simd128_covers (t : ElemTy) (h : t.vectorizable ⟨false, false, false⟩ = true) :
    (exampleSimd128Resource t h).covers (exampleImpl.width (.basicVec t .simd128)).get! = true ∧
      (exampleSimd128Resource t h).instructions (exampleImpl.width (.basicVec t .simd128)).get! = 1 := by
  have hb := exampleElemSize_bounds t h
  have hpos : 0 < 16 / exampleElemSize t := Nat.div_pos hb.2 hb.1
  have hcov : (exampleSimd128Resource t h).covers (16 / exampleElemSize t) = true := by
    simp [covers, exampleSimd128Resource]
  have hi := (instructions_eq_one_iff _ _ hpos).2 hcov
  rw [example_width_simd128 t h]
  exact ⟨(instructions_eq_one_iff _ _ hpos).1 hi, hi⟩

end ExecutionResource

/-! ## [simd.general]/4: enabled or disabled -/

namespace SimdImpl

variable (I : SimdImpl)

/-- [simd.general]/4: whether a type is a specialization of `basic_vec` or
`basic_mask`. -/
def isSpecialization : Ty I.Abi → Bool
  | .basicVec _ _ | .basicMask _ _ => true
  | _ => false

/-- [simd.general]/4 with [simd.overview]/2, [simd.mask.overview]/2: a
specialization is *disabled* when it is not enabled. A type that is not a
specialization of `basic_vec` or `basic_mask` is never enabled, so it
satisfies `disabled` as well; the dichotomy of [simd.general]/4 is stated for
specializations (`enabled_or_disabled`). -/
def disabled : Ty I.Abi → Bool
  | .basicVec t a => (I.vecWidth t a).isNone
  | .basicMask b a => (I.maskWidth b a).isNone
  | _ => true

/-- Enabled and disabled are complementary. -/
theorem disabled_eq_not_enabled (T : Ty I.Abi) : I.disabled T = !I.enabled T := by
  cases T with
  | basicVec t a => simp only [disabled, enabled]; cases I.vecWidth t a <;> simp
  | basicMask b a => simp only [disabled, enabled]; cases I.maskWidth b a <;> simp
  | elem _ => rfl
  | other _ => rfl

/-- [simd.general]/4: each specialization is either enabled or disabled,
and never both. -/
theorem enabled_or_disabled (T : Ty I.Abi) (h : I.isSpecialization T = true) :
    I.enabled T = true ∨ I.disabled T = true := by
  cases T with
  | basicVec t a =>
      simp only [enabled, disabled, Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
      cases I.vecWidth t a <;> simp
  | basicMask b a =>
      simp only [enabled, disabled, Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
      cases I.maskWidth b a <;> simp
  | elem _ => simp [isSpecialization] at h
  | other _ => simp [isSpecialization] at h

theorem not_enabled_and_disabled (T : Ty I.Abi) : ¬ (I.enabled T = true ∧ I.disabled T = true) := by
  cases T with
  | basicVec t a => simp only [enabled, disabled]; cases I.vecWidth t a <;> simp
  | basicMask b a => simp only [enabled, disabled]; cases I.maskWidth b a <;> simp
  | elem _ => simp [enabled]
  | other _ => simp [enabled]

/-- A disabled specialization has width 0 ([simd.expos.defn]/3,4) and no
elements. -/
theorem disabled_width (T : Ty I.Abi) (h : I.disabled T = true) : I.width T = none := by
  cases T <;> simp_all [disabled, width]

/-- [simd.overview]/2: `basic_vec<T, Abi>` is disabled if `T` is not a
vectorizable type (the contrapositive of `vec_enabled_vectorizable`). -/
theorem disabled_of_not_vectorizable (t : ElemTy) (a : I.Abi)
    (h : t.vectorizable I.extFp = false) : I.disabled (.basicVec t a) = true := by
  simp only [disabled, Option.isNone_iff_eq_none]
  cases hw : I.vecWidth t a with
  | none => rfl
  | some w => exact absurd (I.vec_enabled_vectorizable t a w hw) (by rw [h]; simp)

/-- [simd.overview]/2: `basic_vec<T, Abi>` is enabled if `T` is vectorizable
and `Abi` is *deduce-abi-t*`<T, N>` for some `N` in the range `[1, 64]`. -/
theorem enabled_deduceAbi_upTo64 (t : ElemTy) (n : Int) (ht : t.vectorizable I.extFp = true)
    (h1 : 1 ≤ n) (h64 : n ≤ 64) : I.enabled (.basicVec t (I.deduceAbi t n)) = true :=
  I.enabled_deduceAbi t n (I.deduceAbi_upTo64 t ht n (by omega) (by omega))

/-- Members of a class template of [simd] as far as [simd.overview]/2 and
[simd.mask.overview]/2 distinguish them. -/
inductive SimdMember where
  /-- `value_type` -/
  | valueType
  /-- `abi_type` -/
  | abiType
  /-- `mask_type` (present only in `basic_vec`) -/
  | maskType
  /-- The default constructor. -/
  | defaultCtor
  /-- The destructor. -/
  | dtor
  /-- The copy constructor. -/
  | copyCtor
  /-- The copy assignment operator. -/
  | copyAssign
  /-- Any other member (iterators, `begin`, `end`, `size()`, subscripts,
  arithmetic, conversions, ...). -/
  | other (id : Nat)
  deriving Repr, DecidableEq

/-- The members a disabled `basic_vec` specialization keeps: `value_type`,
`abi_type` and `mask_type` ([simd.overview]/2). -/
def vecTypeMembers : List SimdMember := [.valueType, .abiType, .maskType]

/-- The members a disabled `basic_mask` specialization keeps: `value_type`
and `abi_type` ([simd.mask.overview]/2). -/
def maskTypeMembers : List SimdMember := [.valueType, .abiType]

/-- [simd.overview]/2, [simd.mask.overview]/2: whether a member is usable
on a specialization. A disabled specialization has a deleted default
constructor, destructor, copy constructor and copy assignment, and only the
`value_type`, `abi_type` and (for `basic_vec`) `mask_type` members are
present; every member is present on an enabled specialization. -/
def hasMember : Ty I.Abi → SimdMember → Bool
  | .basicVec t a, m => I.enabled (.basicVec t a) || m ∈ vecTypeMembers
  | .basicMask b a, m => I.enabled (.basicMask b a) || m ∈ maskTypeMembers
  | _, _ => false

/-- [simd.overview]/2: the members of a disabled `basic_vec` specialization
are exactly `value_type`, `abi_type` and `mask_type`. -/
theorem disabled_hasMember_vec (t : ElemTy) (a : I.Abi) (h : I.disabled (.basicVec t a) = true)
    (m : SimdMember) : I.hasMember (.basicVec t a) m = true ↔ m ∈ vecTypeMembers := by
  cases hv : I.vecWidth t a with
  | none => simp [hasMember, enabled, hv]
  | some w => simp [disabled, hv] at h

/-- [simd.mask.overview]/2: the members of a disabled `basic_mask`
specialization are exactly `value_type` and `abi_type`. -/
theorem disabled_hasMember_mask (b : Nat) (a : I.Abi) (h : I.disabled (.basicMask b a) = true)
    (m : SimdMember) : I.hasMember (.basicMask b a) m = true ↔ m ∈ maskTypeMembers := by
  cases hv : I.maskWidth b a with
  | none => simp [hasMember, enabled, hv]
  | some w => simp [disabled, hv] at h

/-- [simd.overview]/2, [simd.mask.overview]/2: a disabled specialization
has a deleted default constructor, destructor, copy constructor and copy
assignment, and keeps only type members. -/
theorem disabled_hasMember (T : Ty I.Abi) (h : I.disabled T = true) (m : SimdMember)
    (hm : I.hasMember T m = true) :
    m = .valueType ∨ m = .abiType ∨ (∃ t a, T = .basicVec t a ∧ m = .maskType) := by
  cases T with
  | basicVec t a =>
      have hmem := (I.disabled_hasMember_vec t a h m).1 hm
      simp only [vecTypeMembers, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨t, a, rfl, hmem⟩)

  | basicMask b a =>
      have hmem := (I.disabled_hasMember_mask b a h m).1 hm
      simp only [maskTypeMembers, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hmem)
  | elem _ => simp [hasMember] at hm
  | other _ => simp [hasMember] at hm

/-- [simd.overview]/2, [simd.mask.overview]/2: an enabled specialization has
all members (none is deleted). -/
theorem enabled_hasMember (T : Ty I.Abi) (h : I.enabled T = true) (m : SimdMember) :
    I.hasMember T m = true := by
  cases T with
  | basicVec t a =>
      have h1 : (I.vecWidth t a).isSome = true := h
      simp [hasMember, enabled, h1]
  | basicMask b a =>
      have h1 : (I.maskWidth b a).isSome = true := h
      simp [hasMember, enabled, h1]
  | elem _ => simp [enabled] at h
  | other _ => simp [enabled] at h

/-- The default constructor of a specialization is usable (not deleted)
exactly when the specialization is enabled; this is the `is_default_
constructible_v<V>` of the [simd.expos] concepts. -/
theorem hasMember_defaultCtor (T : Ty I.Abi) : I.hasMember T .defaultCtor = I.defaultConstructible T := by
  cases T with
  | basicVec t a =>
      cases hv : I.vecWidth t a <;>
        simp [hasMember, defaultConstructible, enabled, hv] <;> decide
  | basicMask b a =>
      cases hv : I.maskWidth b a <;>
        simp [hasMember, defaultConstructible, enabled, hv] <;> decide
  | elem _ => rfl
  | other _ => rfl

/-- [simd.overview]/2, [simd.mask.overview]/2: "If `basic_vec<T, Abi>` is
enabled, `basic_vec<T, Abi>` is trivially copyable" (likewise for
`basic_mask`); a disabled specialization has deleted copy operations and is
not copyable. -/
def triviallyCopyable (T : Ty I.Abi) : Bool := I.enabled T

/-- Copy operations are usable exactly on trivially copyable
specializations. -/
theorem copyMembers_iff_triviallyCopyable (T : Ty I.Abi) :
    (I.hasMember T .copyCtor = true ∧ I.hasMember T .copyAssign = true) ↔ I.triviallyCopyable T = true := by
  cases T with
  | basicVec t a =>
      cases hv : I.vecWidth t a <;>
        simp [triviallyCopyable, hasMember, enabled, hv] <;> decide
  | basicMask b a =>
      cases hv : I.maskWidth b a <;>
        simp [triviallyCopyable, hasMember, enabled, hv] <;> decide
  | elem _ => simp [triviallyCopyable, hasMember, enabled]
  | other _ => simp [triviallyCopyable, hasMember, enabled]

/-- [simd.general]/4 on the example implementation of [simd.expos.abi]/6:
`basic_vec<int, __simd256>` is disabled, so only the type members are
present; `basic_vec<int, __simd128>` is enabled. -/
example : exampleImpl.disabled (.basicVec (.arith .int) .simd256) = true ∧
    exampleImpl.hasMember (.basicVec (.arith .int) .simd256) .valueType = true ∧
    exampleImpl.hasMember (.basicVec (.arith .int) .simd256) .maskType = true ∧
    exampleImpl.hasMember (.basicVec (.arith .int) .simd256) .defaultCtor = false ∧
    exampleImpl.hasMember (.basicVec (.arith .int) .simd128) .defaultCtor = true ∧
    exampleImpl.triviallyCopyable (.basicVec (.arith .int) .simd128) = true ∧
    exampleImpl.triviallyCopyable (.basicMask 3 .simd128) = false := by
  decide

end SimdImpl

/-! ## [simd.general]/8: value-preserving conversions between floating-point types -/

/-- An ISO/IEC 60559 binary interchange format as [basic.extended.fp]
specifies the optional extended floating-point types: a precision `p` in
bits (including the implicit leading bit of the significand) and a maximum
exponent `emax`. All formats of [basic.extended.fp] have `p ≥ 2` and
`emax ≥ 1`. -/
structure FpFormat where
  /-- Precision in bits, including the implicit bit. -/
  p : Nat
  /-- Maximum exponent. -/
  emax : Nat
  p_pos : 2 ≤ p
  emax_pos : 0 < emax
  deriving Repr

/-- A finite floating-point number as a pair `(m, e)` of integers denoting
the value `m × 2^e`. -/
abbrev FpPair := Int × Int

/-- Whether two pairs denote the same value: `v.1 × 2^v.2 = w.1 × 2^w.2`.
Both sides are multiplied by the power of two that makes the smaller
exponent zero. -/
def FpPair.sameValue (v w : FpPair) : Prop :=
  v.1 * 2 ^ (v.2 - w.2).toNat = w.1 * 2 ^ (w.2 - v.2).toNat

namespace FpPair

/-- Same value is reflexive and symmetric. -/
theorem sameValue_refl (v : FpPair) : v.sameValue v := by simp [sameValue]

theorem sameValue_symm {v w : FpPair} (h : v.sameValue w) : w.sameValue v := h.symm

/-- If `v` has the smaller exponent, `v`'s significand is `w`'s significand
scaled up by the power of two given by the exponent difference. -/
theorem sameValue_le_fst {v w : FpPair} (hle : v.2 ≤ w.2) (h : v.sameValue w) :
    v.1 = w.1 * 2 ^ (w.2 - v.2).toNat := by
  simp only [sameValue, Int.toNat_of_nonpos (Int.sub_nonpos_of_le hle), Int.pow_zero,
    Int.mul_one] at h
  exact h

/-- The exponent difference of `sameValue_le_fst`, as an integer. -/
theorem sameValue_le_fst_exp {v w : FpPair} (hle : v.2 ≤ w.2) :
    ((w.2 - v.2).toNat : Int) = w.2 - v.2 :=
  Int.toNat_of_nonneg (Int.sub_nonneg.2 hle)

/-- If `v` has the strictly larger exponent, `w`'s significand is `v`'s
significand scaled up by a positive power of two. -/
theorem sameValue_gt_fst {v w : FpPair} (hgt : w.2 < v.2) (h : v.sameValue w) :
    ∃ j : Nat, 1 ≤ j ∧ w.1 = v.1 * 2 ^ j := by
  refine ⟨(v.2 - w.2).toNat, ?_, ?_⟩
  · have hx' : ((v.2 - w.2).toNat : Int) = v.2 - w.2 :=
      Int.toNat_of_nonneg (Int.sub_nonneg.2 (Int.le_of_lt hgt))
    have hx : (1 : Int) ≤ ((v.2 - w.2).toNat : Int) := by rw [hx']; omega
    exact Int.ofNat_le.1 hx
  · exact sameValue_le_fst (v := w) (w := v) (Int.le_of_lt hgt) h.symm

/-- Splitting a natural exponent difference: if `n ≤ n₁ ≤ x` then the
difference `x − n` splits into `x − n₁` and `n₁ − n`. -/
theorem toNat_split {x n n1 : Int} (h1 : n ≤ n1) (h2 : n1 ≤ x) :
    (x - n).toNat = (x - n1).toNat + (n1 - n).toNat := by
  have e1 : ((x - n).toNat : Int) = x - n := Int.toNat_of_nonneg (Int.sub_nonneg.2 (Int.le_trans h1 h2))
  have e2 : ((x - n1).toNat : Int) = x - n1 := Int.toNat_of_nonneg (Int.sub_nonneg.2 h2)
  have e3 : ((n1 - n).toNat : Int) = n1 - n := Int.toNat_of_nonneg (Int.sub_nonneg.2 h1)
  apply Int.ofNat_inj.1
  push_cast
  rw [e1, e2, e3]
  omega

/-- Common-exponent characterization: two pairs denote the same value iff,
at any common exponent, their scaled significands agree. -/
theorem sameValue_iff_common (v w : FpPair) :
    v.sameValue w ↔ ∃ n : Int, n ≤ v.2 ∧ n ≤ w.2 ∧
      v.1 * 2 ^ (v.2 - n).toNat = w.1 * 2 ^ (w.2 - n).toNat := by
  constructor
  · intro h
    rcases Int.le_total v.2 w.2 with hle | hle
    · refine ⟨v.2, Int.le_refl _, hle, ?_⟩
      simp only [sameValue, Int.toNat_of_nonpos (Int.sub_nonpos_of_le hle), Int.pow_zero,
        Int.mul_one] at h
      rw [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
      exact h
    · refine ⟨w.2, hle, Int.le_refl _, ?_⟩
      simp only [sameValue, Int.toNat_of_nonpos (Int.sub_nonpos_of_le hle), Int.pow_zero,
        Int.mul_one] at h
      rw [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
      exact h
  · rintro ⟨n, hn1, hn2, h⟩
    simp only [sameValue]
    have hpos (j : Nat) : (2 ^ j : Int) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.2 (Nat.two_pow_pos j))
    rcases Int.le_total v.2 w.2 with hle | hle
    · rw [Int.toNat_of_nonpos (Int.sub_nonpos_of_le hle), Int.pow_zero, Int.mul_one]
      have hs : (w.2 - n).toNat = (w.2 - v.2).toNat + (v.2 - n).toNat := toNat_split hn1 hle
      rw [hs, Int.pow_add, ← Int.mul_assoc] at h
      exact Int.eq_of_mul_eq_mul_right (hpos _) h
    · rw [Int.toNat_of_nonpos (Int.sub_nonpos_of_le hle), Int.pow_zero, Int.mul_one]
      have hs : (v.2 - n).toNat = (v.2 - w.2).toNat + (w.2 - n).toNat := toNat_split hn2 hle
      rw [hs, Int.pow_add, ← Int.mul_assoc] at h
      exact Int.eq_of_mul_eq_mul_right (hpos _) h

/-- Same value is transitive. -/
theorem sameValue_trans {v w u : FpPair} (h1 : v.sameValue w) (h2 : w.sameValue u) : v.sameValue u := by
  have hshift (a b x y n n1 : Int) (h : a * 2 ^ (x - n1).toNat = b * 2 ^ (y - n1).toNat)
      (hnx : n ≤ n1) (hx : n1 ≤ x) (hy : n1 ≤ y) :
      a * 2 ^ (x - n).toNat = b * 2 ^ (y - n).toNat := by
    calc a * 2 ^ (x - n).toNat = a * (2 ^ (x - n1).toNat * 2 ^ (n1 - n).toNat) := by
          rw [toNat_split hnx hx, Int.pow_add]
      _ = (a * 2 ^ (x - n1).toNat) * 2 ^ (n1 - n).toNat := (Int.mul_assoc _ _ _).symm
      _ = (b * 2 ^ (y - n1).toNat) * 2 ^ (n1 - n).toNat := by rw [h]
      _ = b * (2 ^ (y - n1).toNat * 2 ^ (n1 - n).toNat) := Int.mul_assoc _ _ _
      _ = b * 2 ^ (y - n).toNat := by rw [toNat_split hnx hy, Int.pow_add]
  rw [sameValue_iff_common] at h1 h2
  rw [sameValue_iff_common]
  obtain ⟨n1, hn1a, hn1b, hn1⟩ := h1
  obtain ⟨n2, hn2b, hn2c, hn2⟩ := h2
  rcases Int.le_total n1 n2 with hmn | hmn
  · refine ⟨n1, hn1a, Int.le_trans hmn hn2c, ?_⟩
    calc v.1 * 2 ^ (v.2 - n1).toNat = w.1 * 2 ^ (w.2 - n1).toNat := hn1
      _ = u.1 * 2 ^ (u.2 - n1).toNat :=
          hshift _ _ _ _ _ _ hn2 hmn hn2b hn2c
  · have hmn' : n2 ≤ n1 := hmn
    refine ⟨n2, Int.le_trans hmn' hn1a, hn2c, ?_⟩
    calc v.1 * 2 ^ (v.2 - n2).toNat = w.1 * 2 ^ (w.2 - n2).toNat :=
          hshift _ _ _ _ _ _ hn1 hmn' hn1a hn1b
      _ = u.1 * 2 ^ (u.2 - n2).toNat := hn2

/-- Rescaling a pair to a smaller exponent multiplies the significand: the
pairs `(m, e)` and `(m × 2^d, e − d)` with `d = e − e' ≥ 0` denote the same
value. -/
theorem sameValue_rescale (m : Int) (e e' : Int) (hd : e' ≤ e) :
    FpPair.sameValue (m, e) (m * 2 ^ (e - e').toNat, e') := by
  simp only [sameValue, Int.toNat_of_nonpos (Int.sub_nonpos_of_le hd), Int.pow_zero,
    Int.mul_one]

/-- Scaling a pair up to a larger exponent divides the significand. -/
theorem sameValue_scale_up (m : Int) (e e' : Int) (hd : e ≤ e') :
    FpPair.sameValue (m, e') (m * 2 ^ (e' - e).toNat, e) :=
  sameValue_rescale m e' e hd

end FpPair

/-- The smallest exponent of a format: subnormal significands have
exponent `1 - emax - p + 1`. -/
def FpFormat.emin (F : FpFormat) : Int := 2 - F.emax - F.p

/-- A pair is a finite number of format `F`: its significand has at most
`p` bits (`-2^p < m < 2^p`) and its exponent is in the normal/subnormal range.
Zero has every exponent. -/
def FpFormat.valid (F : FpFormat) (v : FpPair) : Prop :=
  -(2 ^ F.p) < v.1 ∧ v.1 < 2 ^ F.p ∧ F.emin ≤ v.2 ∧ v.2 ≤ F.emax - F.p + 1

/-- [simd.general]/8: the values of a floating-point type of format `F`:
the pair `v` denotes a value representable in `F` if some valid pair of `F`
denotes the same value. -/
def FpFormat.represents (F : FpFormat) (v : FpPair) : Prop :=
  ∃ v', F.valid v' ∧ v'.sameValue v

/-- The formats of [basic.extended.fp]: binary16 (`float16_t`), binary32
(`float32_t`), binary64 (`float64_t`), binary128 (`float128_t`), and the
parameters of `bfloat16_t`. -/
def FpFormat.binary16 : FpFormat := ⟨11, 15, by decide, by decide⟩
def FpFormat.binary32 : FpFormat := ⟨24, 127, by decide, by decide⟩
def FpFormat.binary64 : FpFormat := ⟨53, 1023, by decide, by decide⟩
def FpFormat.binary128 : FpFormat := ⟨113, 16383, by decide, by decide⟩
def FpFormat.bfloat16 : FpFormat := ⟨8, 127, by decide, by decide⟩

/-- [simd.general]/8 for floating-point types: a conversion from a type of
format `U` to one of format `T` is value-preserving iff `U` has at most the
precision and at most the maximum exponent of `T`. -/
def valuePreservingFp (U T : FpFormat) : Bool := decide (U.p ≤ T.p ∧ U.emax ≤ T.emax)

/-- Powers of two are monotone in the exponent. -/
theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : (2 ^ a : Int) ≤ 2 ^ b :=
  Int.ofNat_le.2 (Nat.pow_le_pow_right (by decide) h)

theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : (2 ^ a : Int) < 2 ^ b :=
  Int.ofNat_lt.2 (Nat.pow_lt_pow_right (by decide) h)

theorem le_of_two_pow_le_two_pow {a b : Nat} (h : (2 ^ a : Int) ≤ 2 ^ b) : a ≤ b :=
  Nat.not_lt.1 fun hab => absurd (Int.lt_of_le_of_lt h (two_pow_lt_two_pow hab)) (Int.lt_irrefl _)

theorem lt_of_two_pow_lt_two_pow {a b : Nat} (h : (2 ^ a : Int) < 2 ^ b) : a < b :=
  Nat.not_le.1 fun hab => absurd (Int.lt_of_lt_of_le h (two_pow_le_two_pow hab)) (Int.lt_irrefl _)

/-- Powers of two are at least one, over the integers. -/
theorem one_le_two_pow_int (n : Nat) : (1 : Int) ≤ 2 ^ n :=
  Int.ofNat_le.2 Nat.one_le_two_pow

theorem two_pow_pred {p : Nat} (hp : 1 ≤ p) : (2 ^ p : Int) = 2 * 2 ^ (p - 1) := by
  have h : p - 1 + 1 = p := by omega
  have h2 : (2 : Int) ^ (p - 1 + 1) = 2 * 2 ^ (p - 1) := Int.pow_succ' _ _
  rw [h] at h2
  exact h2

/-- A power of two is even, so an odd number is not `m' × 2^j` for `j ≥ 1`. -/
theorem not_odd_eq_mul_two_pow {m' : Int} {j : Nat} (hj : 1 ≤ j) {q : Int} :
    m' * 2 ^ j ≠ 2 * q + 1 := by
  have h2 : (2 ^ j : Int) = 2 * 2 ^ (j - 1) := two_pow_pred hj
  have hmod : (m' * 2 ^ j) % 2 = 0 := by
    rw [h2, Int.mul_comm 2 (2 ^ (j - 1)), ← Int.mul_assoc]
    exact Int.mul_emod_left _ _
  have hodd : (2 * q + 1 : Int) % 2 = 1 := by
    rw [Int.add_emod, Int.mul_emod]
    simp
  intro heq
  rw [heq, hodd] at hmod
  exact absurd hmod (by decide)

/-- Soundness: a pair valid in `U` denotes a value of `T`. If its exponent
is within `T`'s range the pair itself is valid in `T`; otherwise the pair is
rescaled to `T`'s largest exponent, and the rescaled significand still has
at most `T.p` bits because `U` has at most the maximum exponent of `T`. -/
theorem valuePreservingFp_sound (U T : FpFormat) (h : valuePreservingFp U T = true) :
    ValuePreserving FpFormat.represents U T := by
  simp only [valuePreservingFp, decide_eq_true_eq] at h
  obtain ⟨hp, he⟩ := h
  have hsum : (U.emax : Int) + U.p ≤ (T.emax : Int) + T.p := by omega
  have hemaxT := T.emax_pos
  intro v hv
  refine hv.elim (fun v' hv' => ?_)
  obtain ⟨hv1, hv2⟩ := hv'
  obtain ⟨m, e⟩ := v'
  obtain ⟨h0, h1, h2, h3⟩ := hv1
  -- the exponent bound of a normal pair of `T`
  by_cases hle : e ≤ (T.emax : Int) - T.p + 1
  · refine ⟨(m, e), ⟨?_, ?_, ?_, hle⟩, hv2⟩
    · exact Int.lt_of_le_of_lt (Int.neg_le_neg (two_pow_le_two_pow hp)) h0
    · exact Int.lt_of_lt_of_le h1 (two_pow_le_two_pow hp)
    · refine Int.le_trans ?_ h2
      show (2 : Int) - T.emax - T.p ≤ (2 : Int) - U.emax - U.p
      rw [Int.sub_sub, Int.sub_sub]
      exact Int.sub_le_sub_left hsum 2
  · have hE : (1 : Int) ≤ e - ((T.emax : Int) - T.p + 1) := by omega
    have hE' : ((e - ((T.emax : Int) - T.p + 1)).toNat : Int) = e - ((T.emax : Int) - T.p + 1) :=
      Int.toNat_of_nonneg (by omega)
    have hEd : (1 : Int) ≤ ((e - ((T.emax : Int) - T.p + 1)).toNat : Int) := by rw [hE']; omega
    have hpos : (0 : Int) < 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat :=
      Int.ofNat_lt.2 (Nat.two_pow_pos _)
    -- the rescaled significand has at most `T.p` bits
    have hpow : (2 ^ U.p : Int) * 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat ≤ 2 ^ T.p := by
      rw [← Int.pow_add]
      refine two_pow_le_two_pow ?_
      have hd : ((e - ((T.emax : Int) - T.p + 1)).toNat : Int) ≤
          (U.emax : Int) - (T.emax : Int) + T.p - U.p := by rw [hE']; omega
      exact Int.ofNat_le.1 (by omega)
    have hneg : -(2 ^ T.p : Int) < m * 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat := by
      calc -(2 ^ T.p : Int) ≤ -((2 ^ U.p : Int) * 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat) :=
            Int.neg_le_neg hpow
        _ = -(2 ^ U.p : Int) * 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat := (Int.neg_mul _ _).symm
        _ < m * 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat :=
            Int.mul_lt_mul_of_pos_right h0 hpos
    have hlt : m * 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat < 2 ^ T.p :=
      Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right h1 hpos) hpow
    refine ⟨(m * 2 ^ (e - ((T.emax : Int) - T.p + 1)).toNat, (T.emax : Int) - T.p + 1),
      ⟨hneg, hlt, ?_, Int.le_refl _⟩,
      FpPair.sameValue_trans (FpPair.sameValue_symm (FpPair.sameValue_rescale m e _
        (Int.le_of_lt (Int.lt_of_not_ge hle)))) hv2⟩
    show (2 : Int) - T.emax - T.p ≤ (T.emax : Int) - T.p + 1
    omega

/-- [simd.general]/8: the decision procedure is complete. If every value of
`U` is a value of `T` then `U` has at most the precision of `T` (the value
`(2^(p-1)+1) × 2^(1-p)` needs `p` significand bits: a representation with
exponent at least `1-p` has a significand of at least `2^(p-1)+1` bits or
an odd significand times a positive power of two, and a representation
with a smaller exponent has an even larger significand) and at most its
maximum exponent (the value `(2^(p-1)+1) × 2^(emax-p+1)`, just above
`2^emax`, needs the exponent range: a representation with exponent at most
`T.emax - T.p + 1` has a significand of at least `2^T.p` bits). -/
theorem valuePreservingFp_complete (U T : FpFormat) (h : ValuePreserving FpFormat.represents U T) :
    valuePreservingFp U T = true := by
  have hppos := U.p_pos
  have hemax := U.emax_pos
  have h1 : (1 : Int) ≤ 2 ^ (U.p - 1) := Int.ofNat_le.2 Nat.one_le_two_pow
  have h2 : (2 ^ U.p : Int) = 2 * 2 ^ (U.p - 1) := two_pow_pred (by omega)
  have hq : (2 ^ (U.p - 1) + 1 : Int) = 2 * 2 ^ (U.p - 2) + 1 := by
    have hp2 : (2 : Int) ^ (U.p - 2 + 1) = 2 * 2 ^ (U.p - 2) := Int.pow_succ' _ _
    have hz : U.p - 2 + 1 = U.p - 1 := by omega
    rw [hz] at hp2
    rw [hp2]
  have hvalid : U.valid ((2 ^ (U.p - 1) + 1 : Int), 1 - U.p) ∧
      U.valid ((2 ^ (U.p - 1) + 1 : Int), (U.emax : Int) - U.p + 1) := by
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show -(2 ^ U.p : Int) < 2 ^ (U.p - 1) + 1
        rw [h2]; omega
      · show (2 ^ (U.p - 1) + 1 : Int) < 2 ^ U.p
        rw [h2]; omega
      · show U.emin ≤ ((1 - U.p : Int))
        simp only [FpFormat.emin]; omega
      · show (1 - U.p : Int) ≤ U.emax - U.p + 1
        push_cast; omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show -(2 ^ U.p : Int) < 2 ^ (U.p - 1) + 1
        rw [h2]; omega
      · show (2 ^ (U.p - 1) + 1 : Int) < 2 ^ U.p
        rw [h2]; omega
      · show U.emin ≤ ((U.emax - U.p + 1 : Int))
        simp only [FpFormat.emin]; push_cast; omega
      · show (U.emax - U.p + 1 : Int) ≤ U.emax - U.p + 1
        exact Int.le_refl _
  -- precision: the value `(2^(p-1)+1) × 2^(1-p)` cannot be represented in `T` if `U.p > T.p`
  have hp : U.p ≤ T.p := Nat.not_lt.1 fun hpt => by
    have hpt' : T.p ≤ U.p - 1 := by omega
    have h3 : (2 ^ T.p : Int) ≤ 2 ^ (U.p - 1) := two_pow_le_two_pow hpt'
    obtain ⟨v', hv', hs⟩ := h _ ⟨_, hvalid.1, FpPair.sameValue_refl _⟩
    obtain ⟨hm0, hm1, hm2, hm3⟩ := hv'
    have hs' : FpPair.sameValue ((2 ^ (U.p - 1) + 1 : Int), (1 : Int) - U.p) v' :=
      FpPair.sameValue_symm hs
    rcases Int.le_total ((1 : Int) - U.p) v'.2 with hle | hlt
    · have hj := FpPair.sameValue_le_fst hle hs'
      by_cases hj0 : (v'.2 - ((1 : Int) - U.p)).toNat = 0
      · rw [hj0, Int.pow_zero, Int.mul_one] at hj
        have hge : (2 ^ T.p : Int) < v'.1 := by rw [← hj]; omega
        exact absurd hm1 (Int.not_lt.2 (Int.le_of_lt hge))
      · have hj1 : 1 ≤ (v'.2 - ((1 : Int) - U.p)).toNat := by omega
        exact not_odd_eq_mul_two_pow hj1 (q := 2 ^ (U.p - 2)) (by rw [← hj, hq] <;> omega)
    · have hj := FpPair.sameValue_le_fst (v := v') hlt hs
      have hge : (2 ^ T.p : Int) < v'.1 := by
        rw [hj]
        calc (2 ^ T.p : Int) ≤ 2 ^ (U.p - 1) := h3
          _ < 2 ^ (U.p - 1) + 1 := by omega
          _ = (2 ^ (U.p - 1) + 1 : Int) * 1 := (Int.mul_one _).symm
          _ ≤ (2 ^ (U.p - 1) + 1) * 2 ^ (((1 : Int) - U.p) - v'.2).toNat :=
              Int.mul_le_mul_of_nonneg_left (one_le_two_pow_int _) (Int.natCast_nonneg _)
      exact absurd hm1 (Int.not_lt.2 (Int.le_of_lt hge))
  simp only [valuePreservingFp, decide_eq_true_eq]
  refine ⟨hp, Nat.not_lt.1 ?_⟩
  intro hpt
  have hpt' : T.emax < U.emax := hpt
  -- the value `(2^(p-1)+1) × 2^(emax-p+1)` cannot be represented in `T` if `U.emax > T.emax`
  obtain ⟨v', hv', hs⟩ := h _ ⟨_, hvalid.2, FpPair.sameValue_refl _⟩
  obtain ⟨hm0, hm1, hm2, hm3⟩ := hv'
  have hs' : FpPair.sameValue ((2 ^ (U.p - 1) + 1 : Int), (U.emax : Int) - U.p + 1) v' :=
    FpPair.sameValue_symm hs
  -- if the significand is exactly `2^(p-1)+1`, the exponent bound gives `U.emax ≤ T.emax`
  have hexp : (2 ^ (U.p - 1) : Int) < v'.1 → v'.2 = (U.emax : Int) - U.p + 1 → False := by
    intro hge hle
    have hplt : U.p - 1 < T.p :=
      Nat.not_le.1 fun hc =>
        absurd (Int.lt_of_le_of_lt (two_pow_le_two_pow hc) hge)
          (Int.not_lt.2 (Int.le_of_lt hm1))
    have hm3' : v'.2 ≤ (T.emax : Int) - T.p + 1 := hm3
    omega
  rcases Int.le_total ((U.emax : Int) - U.p + 1) v'.2 with hle | hlt
  · have hj := FpPair.sameValue_le_fst hle hs'
    by_cases hj0 : (v'.2 - ((U.emax : Int) - U.p + 1)).toNat = 0
    · rw [hj0, Int.pow_zero, Int.mul_one] at hj
      have hge : (2 ^ (U.p - 1) : Int) < v'.1 := by rw [← hj]; omega
      exact hexp hge (by omega)
    · have hj1 : 1 ≤ (v'.2 - ((U.emax : Int) - U.p + 1)).toNat := by omega
      exact not_odd_eq_mul_two_pow hj1 (q := 2 ^ (U.p - 2)) (by rw [← hj, hq] <;> omega)
  · have hj := FpPair.sameValue_le_fst (v := v') hlt hs
    have hj' := FpPair.sameValue_le_fst_exp (v := v')
      (w := ((2 ^ (U.p - 1) + 1 : Int), (U.emax : Int) - U.p + 1)) hlt
    by_cases hj0 : (((U.emax : Int) - U.p + 1) - v'.2).toNat = 0
    · rw [hj0, Int.pow_zero, Int.mul_one] at hj
      have hge : (2 ^ (U.p - 1) : Int) < v'.1 := by rw [hj]; omega
      exact hexp hge (by omega)
    · -- `v'.1 ≥ 2^(p-1) × 2^(emax-p+1-v'.2) ≥ 2^(p-1) × 2^(emax-T.emax+T.p-1) ≥ 2^T.p`
      have hle' : ((U.emax : Int) - U.p + 1) - ((T.emax : Int) - T.p + 1) ≤
          ((((U.emax : Int) - U.p + 1) - v'.2).toNat : Int) := by
        rw [hj']
        have hm3' : v'.2 ≤ (T.emax : Int) - T.p + 1 := hm3
        omega
      have hlow : (2 ^ (U.p - 1) : Int) * 2 ^ (((U.emax : Int) - U.p + 1) - v'.2).toNat ≤ v'.1 := by
        rw [hj]
        exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      have hpow : (2 ^ T.p : Int) ≤
          (2 ^ (U.p - 1) : Int) * 2 ^ (((U.emax : Int) - U.p + 1) - v'.2).toNat := by
        rw [← Int.pow_add]
        refine two_pow_le_two_pow ?_
        apply Int.ofNat_le.1
        push_cast
        rw [hj']
        have hm3' : v'.2 ≤ (T.emax : Int) - T.p + 1 := hm3
        omega
      exact absurd (Int.le_trans hpow hlow) (Int.not_le.2 hm1)

/-- [simd.general]/8: the decision procedure decides value-preserving for
floating-point types. -/
theorem valuePreservingFp_iff (U T : FpFormat) :
    valuePreservingFp U T = true ↔ ValuePreserving FpFormat.represents U T :=
  ⟨valuePreservingFp_sound U T, valuePreservingFp_complete U T⟩

/-- [basic.fundamental]/12: the formats of the standard floating-point types
`float`, `double` and `long double` on an implementation, constrained by
"the set of values of the type float is a subset of the set of values of the
type double; the set of values of the type double is a subset of the set of
values of the type long double". -/
structure StandardFpFormats where
  /-- Format of `float`. -/
  floatF : FpFormat
  /-- Format of `double`. -/
  doubleF : FpFormat
  /-- Format of `long double`. -/
  longDoubleF : FpFormat
  /-- [basic.fundamental]/12: values of `float` are values of `double`. -/
  float_double : ValuePreserving FpFormat.represents floatF doubleF
  /-- [basic.fundamental]/12: values of `double` are values of `long double`. -/
  double_longDouble : ValuePreserving FpFormat.represents doubleF longDoubleF

namespace StandardFpFormats

/-- [basic.fundamental]/12: `double` has at least the precision and
maximum exponent of `float`; `long double` at least those of `double`. -/
theorem float_double_params (S : StandardFpFormats) :
    S.floatF.p ≤ S.doubleF.p ∧ S.floatF.emax ≤ S.doubleF.emax := by
  have h := (valuePreservingFp_iff _ _).2 S.float_double
  exact of_decide_eq_true h

theorem double_longDouble_params (S : StandardFpFormats) :
    S.doubleF.p ≤ S.longDoubleF.p ∧ S.doubleF.emax ≤ S.longDoubleF.emax := by
  have h := (valuePreservingFp_iff _ _).2 S.double_longDouble
  exact of_decide_eq_true h

/-- [basic.fundamental]/12 by transitivity ([simd.general]/8): values of
`float` are values of `long double`. -/
theorem float_longDouble (S : StandardFpFormats) :
    ValuePreserving FpFormat.represents S.floatF S.longDoubleF :=
  S.float_double.trans S.double_longDouble

/-- The ISO/IEC 60559 formats the draft recommends ([basic.fundamental]/13)
for the standard floating-point types: `float` is binary32, `double` is
binary64, and `long double` binary128 here. -/
def ieee : StandardFpFormats where
  floatF := .binary32
  doubleF := .binary64
  longDoubleF := .binary128
  float_double := valuePreservingFp_sound _ _ (by decide)
  double_longDouble := valuePreservingFp_sound _ _ (by decide)

/-- [basic.extended.fp]: the format of each floating-point type of `Arith`
whose value set is modelled: the standard types use the implementation's
formats, the optional extended types have the formats their names denote. -/
def arithFormat (S : StandardFpFormats) (fp : ExtendedFp) : Arith → Option FpFormat
  | .float => some S.floatF
  | .double => some S.doubleF
  | .longDouble => some S.longDoubleF
  | .float16 => if fp.float16 then some .binary16 else none
  | .float32 => if fp.float32 then some .binary32 else none
  | .float64 => if fp.float64 then some .binary64 else none
  | .float128 => some .binary128
  | .bfloat16 => some .bfloat16
  | _ => none

/-- [simd.general]/8 for the floating-point types among the vectorizable
types: whether the conversion `U → T` is value-preserving (`none` when `U`
or `T` has no modelled floating-point format). -/
def valuePreservingArith (S : StandardFpFormats) (fp : ExtendedFp) (U T : Arith) : Option Bool :=
  (S.arithFormat fp U).bind fun u => (S.arithFormat fp T).map (valuePreservingFp u)

/-- Soundness: a conversion decided to be value-preserving is
value-preserving between the two formats. -/
theorem valuePreservingArith_sound (S : StandardFpFormats) (fp : ExtendedFp) (U T : Arith)
    {u t : FpFormat} (hu : S.arithFormat fp U = some u) (ht : S.arithFormat fp T = some t)
    (h : S.valuePreservingArith fp U T = some true) : ValuePreserving FpFormat.represents u t := by
  unfold valuePreservingArith at h
  rw [hu, ht, Option.bind_some, Option.map_some] at h
  exact valuePreservingFp_sound _ _ (Option.some.inj h)

/-- Completeness: a conversion decided not to be value-preserving is not
value-preserving between the two formats. -/
theorem valuePreservingArith_complete (S : StandardFpFormats) (fp : ExtendedFp) (U T : Arith)
    {u t : FpFormat} (hu : S.arithFormat fp U = some u) (ht : S.arithFormat fp T = some t)
    (h : S.valuePreservingArith fp U T = some false) : ¬ ValuePreserving FpFormat.represents u t := by
  intro hp
  unfold valuePreservingArith at h
  rw [hu, ht, Option.bind_some, Option.map_some, valuePreservingFp_complete _ _ hp] at h
  simp at h

end StandardFpFormats

-- [simd.general]/8: the draft's floating-point conversions, decided.
#guard StandardFpFormats.ieee.valuePreservingArith ⟨false, false, false⟩ .float .double = some true
#guard StandardFpFormats.ieee.valuePreservingArith ⟨false, false, false⟩ .double .float = some false
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .float16 .float32 = some true
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .float32 .float64 = some true
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .float64 .double = some true
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .float16 .float = some true
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .float64 .float32 = some false
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .float128 .float64 = some false
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .bfloat16 .float16 = some false
#guard StandardFpFormats.ieee.valuePreservingArith ⟨true, true, true⟩ .int .double = none
#guard StandardFpFormats.ieee.valuePreservingArith ⟨false, false, false⟩ .float16 .double = none
#guard valuePreservingFp FpFormat.binary16 FpFormat.binary32
#guard !valuePreservingFp FpFormat.binary32 FpFormat.binary16
#guard valuePreservingFp FpFormat.bfloat16 FpFormat.binary32

end CppStd.Numerics.Part07

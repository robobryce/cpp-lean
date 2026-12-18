import CppStd.Core

/-!
# [simd.mask.class] Class template `basic_mask`

Abstract model: a `basic_mask<Bytes, Abi>` of width `n` is a vector of `n`
Boolean elements. Quantities owned by other subclauses of [simd] (the set of
vectorizable types, ABI tags, `deduce-abi-t`, `mask-size-v`, `integer-from`)
are parameters collected in `SimdImpl`.
-/

namespace CppStd.Numerics.Part10

/-! ## Context owned by other subclauses -/

/-- [simd.expos.abi]: identity of an ABI tag type. -/
structure AbiTag where
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Implementation choices and facts from [simd.general], [simd.expos],
[simd.expos.defn] and [simd.expos.abi] that [simd.mask.class] depends on,
together with the implementation-defined choices of [simd.mask.overview]. -/
structure SimdImpl where
  /-- [basic.fundamental] implementation quantities (widths, signedness). -/
  impl : Implementation
  /-- `sizeof(T)` ([expr.sizeof]). -/
  sizeof : Fundamental → Nat
  /-- [simd.general]: the set of vectorizable types. -/
  vectorizable : Fundamental → Bool
  /-- [simd.expos.abi]/4: implementation-defined maximum `N` for
  `deduce-abi-t`, at least 64. -/
  maxDeduceN : Nat
  maxDeduceN_ge : 64 ≤ maxDeduceN
  /-- [simd.expos.abi]: `deduce-abi-t<T, N>`; `none` when it does not name an
  ABI tag type. -/
  deduceAbi : Fundamental → Nat → Option AbiTag
  /-- [simd.expos.abi]/4: `deduce-abi-t<T, N>` names an ABI tag type iff `T`
  is vectorizable, `N > 0` and `N` is at most the implementation maximum. -/
  deduceAbi_isSome : ∀ T N, (deduceAbi T N).isSome = true ↔
    (vectorizable T = true ∧ 0 < N ∧ N ≤ maxDeduceN)
  /-- [simd.expos.defn]: `mask-size-v<Bytes, Abi>`, the width of
  `basic_mask<Bytes, Abi>`. -/
  maskSize : Nat → AbiTag → Nat
  /-- [simd.expos.abi]/5: the mask over `deduce-abi-t<T, N>` has width `N`. -/
  maskSize_deduce : ∀ T N a, deduceAbi T N = some a → maskSize (sizeof T) a = N
  /-- [simd.mask.overview]/1, third bullet: the implementation-defined set of
  further enabled specializations. -/
  implEnabled : Nat → AbiTag → Bool
  /-- [simd.expos.defn]: `integer-from<Bytes>`. -/
  integerFrom : Nat → Fundamental
  /-- [simd.expos.defn]: `integer-from<Bytes>` is a signed integer type `T`
  with `sizeof(T) == Bytes` (whenever one exists). -/
  integerFrom_spec : ∀ bytes, (∃ T, T.isSignedInteger = true ∧ sizeof T = bytes) →
    (integerFrom bytes).isSignedInteger = true ∧ sizeof (integerFrom bytes) = bytes
  /-- [simd.mask.overview]/2: the implementation-defined set of
  implementation-specific (non-standard) vector types that a given
  specialization converts from/to implicitly. -/
  nativeVectorTypes : Nat → AbiTag → List EntityId

/-! ## [simd.mask.overview] -/

/-- [simd.mask.overview]/1, first bullet: there is a vectorizable type `T`
with `Bytes == sizeof(T)`. -/
def HasVectorizableOfSize (S : SimdImpl) (bytes : Nat) : Prop :=
  ∃ T, S.vectorizable T = true ∧ S.sizeof T = bytes

/-- [simd.mask.overview]/1, second bullet: there are a vectorizable `T` and
`N` in `[1, 64]` with `Bytes == sizeof(T)` and `Abi` being
`deduce-abi-t<T, N>`. -/
def MandatedEnabled (S : SimdImpl) (bytes : Nat) (abi : AbiTag) : Prop :=
  ∃ T N, S.vectorizable T = true ∧ 1 ≤ N ∧ N ≤ 64 ∧ S.sizeof T = bytes ∧
    S.deduceAbi T N = some abi

/-- [simd.mask.overview]/1: `basic_mask<Bytes, Abi>` is enabled. The three
bullets are tried in order: disabled if no vectorizable type has that size;
otherwise enabled if mandated; otherwise implementation-defined. -/
def Enabled (S : SimdImpl) (bytes : Nat) (abi : AbiTag) : Prop :=
  HasVectorizableOfSize S bytes ∧
    (MandatedEnabled S bytes abi ∨ S.implEnabled bytes abi = true)

/-- [simd.mask.overview]/1: a specialization that is not enabled is disabled. -/
def Disabled (S : SimdImpl) (bytes : Nat) (abi : AbiTag) : Prop := ¬ Enabled S bytes abi

/-- [simd.mask.overview]/1, bullet 1. -/
theorem disabled_of_no_vectorizable {S : SimdImpl} {bytes : Nat} (abi : AbiTag)
    (h : ¬ HasVectorizableOfSize S bytes) : Disabled S bytes abi :=
  fun e => h e.1

/-- [simd.mask.overview]/1, bullet 2. -/
theorem enabled_of_mandated {S : SimdImpl} {bytes : Nat} {abi : AbiTag}
    (h : MandatedEnabled S bytes abi) : Enabled S bytes abi := by
  refine ⟨?_, Or.inl h⟩
  obtain ⟨T, _, hv, _, _, hs, _⟩ := h
  exact ⟨T, hv, hs⟩

/-- [simd.mask.overview]/1, bullet 3: in the remaining case the
implementation's choice decides. -/
theorem enabled_iff_impl {S : SimdImpl} {bytes : Nat} {abi : AbiTag}
    (hv : HasVectorizableOfSize S bytes) (hm : ¬ MandatedEnabled S bytes abi) :
    Enabled S bytes abi ↔ S.implEnabled bytes abi = true :=
  ⟨fun e => e.2.resolve_left hm, fun h => ⟨hv, Or.inr h⟩⟩

/-- [simd.mask.overview]/1 with [simd.expos.abi]: for every vectorizable `T`
and `1 ≤ N ≤ 64`, the mask over `deduce-abi-t<T, N>` exists, is enabled and
has width `N`. -/
theorem deduced_enabled (S : SimdImpl) (T : Fundamental) (N : Nat)
    (hv : S.vectorizable T = true) (h1 : 1 ≤ N) (h64 : N ≤ 64) :
    ∃ abi, S.deduceAbi T N = some abi ∧ Enabled S (S.sizeof T) abi ∧
      S.maskSize (S.sizeof T) abi = N := by
  have hs : (S.deduceAbi T N).isSome = true :=
    (S.deduceAbi_isSome T N).2 ⟨hv, h1, Nat.le_trans h64 S.maxDeduceN_ge⟩
  obtain ⟨abi, ha⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨abi, ha, enabled_of_mandated ⟨T, N, hv, h1, h64, rfl, ha⟩, S.maskSize_deduce T N abi ha⟩

/-- Binary operators of [simd.mask.binary]. -/
inductive BinaryOp where
  | logicalAnd | logicalOr | bitAnd | bitOr | bitXor
  deriving Repr, DecidableEq

/-- Compound assignment operators of [simd.mask.cassign]. -/
inductive CassignOp where
  | andAssign | orAssign | xorAssign
  deriving Repr, DecidableEq

/-- Comparison operators of [simd.mask.comparison]. -/
inductive CmpOp where
  | eq | ne | ge | le | gt | lt
  deriving Repr, DecidableEq

/-- [simd.mask.overview] synopsis: the members of `basic_mask`. -/
inductive MemberName where
  | valueType | abiType | iterator | constIterator
  | begin | beginConst | cbegin | end_ | cend
  | size
  | defaultCtor
  | ctorBroadcast | ctorConvert | ctorGenerator | ctorBitset | ctorUnsigned
  | subscript | subscriptPermute
  | opNot | opPlus | opMinus | opCompl
  | convVec | toBitset | toUllong
  | binary (op : BinaryOp)
  | cassign (op : CassignOp)
  | cmp (op : CmpOp)
  | selectMask | selectBool | selectVec
  deriving Repr, DecidableEq

/-- Kind of a synopsis entry. -/
inductive MemberKind where
  | typeAlias | staticDataMember | constructor | memberFunction
  | conversionFunction | friendFunction
  deriving Repr, DecidableEq

/-- *explicit-specifier* of a synopsis entry ([dcl.fct.spec]). -/
inductive ExplicitSpec where
  | implicit
  | explicit
  /-- `explicit(sizeof(U) != Bytes)`; see `convVecExplicit`. -/
  | conditional
  deriving Repr, DecidableEq

/-- One declaration of the [simd.mask.overview] synopsis. -/
structure MemberDecl where
  name : MemberName
  kind : MemberKind
  constexpr : Bool := true
  explicit : ExplicitSpec := .implicit
  /-- Declared `noexcept`. -/
  noexcept : Bool := true
  /-- `const`-qualified member function. -/
  const : Bool := false
  /-- Marked `// exposition only`. -/
  expositionOnly : Bool := false
  deriving Repr, DecidableEq

/-- [simd.mask.overview]: the class synopsis, one row per declaration, in
order. -/
def synopsis : List MemberDecl :=
  [ { name := .valueType, kind := .typeAlias, constexpr := false, noexcept := false },
    { name := .abiType, kind := .typeAlias, constexpr := false, noexcept := false },
    { name := .iterator, kind := .typeAlias, constexpr := false, noexcept := false },
    { name := .constIterator, kind := .typeAlias, constexpr := false, noexcept := false },
    { name := .begin, kind := .memberFunction },
    { name := .beginConst, kind := .memberFunction, const := true },
    { name := .cbegin, kind := .memberFunction, const := true },
    { name := .end_, kind := .memberFunction, const := true },
    { name := .cend, kind := .memberFunction, const := true },
    { name := .size, kind := .staticDataMember, noexcept := false },
    { name := .defaultCtor, kind := .constructor },
    { name := .ctorBroadcast, kind := .constructor, explicit := .explicit },
    { name := .ctorConvert, kind := .constructor, explicit := .explicit },
    { name := .ctorGenerator, kind := .constructor, explicit := .explicit, noexcept := false },
    { name := .ctorBitset, kind := .constructor },
    { name := .ctorUnsigned, kind := .constructor, explicit := .explicit },
    { name := .subscript, kind := .memberFunction, noexcept := false, const := true },
    { name := .subscriptPermute, kind := .memberFunction, noexcept := false, const := true },
    { name := .opNot, kind := .memberFunction, const := true },
    { name := .opPlus, kind := .memberFunction, const := true },
    { name := .opMinus, kind := .memberFunction, const := true },
    { name := .opCompl, kind := .memberFunction, const := true },
    { name := .convVec, kind := .conversionFunction, explicit := .conditional, const := true },
    { name := .toBitset, kind := .memberFunction, const := true },
    { name := .toUllong, kind := .memberFunction, noexcept := false, const := true },
    { name := .binary .logicalAnd, kind := .friendFunction },
    { name := .binary .logicalOr, kind := .friendFunction },
    { name := .binary .bitAnd, kind := .friendFunction },
    { name := .binary .bitOr, kind := .friendFunction },
    { name := .binary .bitXor, kind := .friendFunction },
    { name := .cassign .andAssign, kind := .friendFunction },
    { name := .cassign .orAssign, kind := .friendFunction },
    { name := .cassign .xorAssign, kind := .friendFunction },
    { name := .cmp .eq, kind := .friendFunction },
    { name := .cmp .ne, kind := .friendFunction },
    { name := .cmp .ge, kind := .friendFunction },
    { name := .cmp .le, kind := .friendFunction },
    { name := .cmp .gt, kind := .friendFunction },
    { name := .cmp .lt, kind := .friendFunction },
    { name := .selectMask, kind := .friendFunction, expositionOnly := true },
    { name := .selectBool, kind := .friendFunction, expositionOnly := true },
    { name := .selectVec, kind := .friendFunction, expositionOnly := true } ]

/-- [simd.mask.overview]: the synopsis has 42 declarations; exactly the
generator constructor, the two subscript operators and `to_ullong` are
functions not declared `noexcept`; exactly the three `simd-select-impl`
overloads are exposition-only. -/
example : synopsis.length = 42 ∧
    ((synopsis.filter fun d =>
        !d.noexcept && d.kind != .typeAlias && d.kind != .staticDataMember).map (·.name))
      = [.ctorGenerator, .subscript, .subscriptPermute, .toUllong] ∧
    ((synopsis.filter (·.expositionOnly)).map (·.name))
      = [.selectMask, .selectBool, .selectVec] := by decide

/-- [simd.mask.overview]/1: the properties of a specialization that the
paragraph fixes. -/
structure ClassProperties where
  defaultCtorDeleted : Bool
  destructorDeleted : Bool
  copyCtorDeleted : Bool
  copyAssignDeleted : Bool
  triviallyCopyable : Bool
  /-- Which synopsis members are present. -/
  members : List MemberName
  deriving Repr, DecidableEq

/-- [simd.mask.overview]/1: requirements on a specialization. A disabled one
has deleted default constructor, destructor, copy constructor and copy
assignment and only `value_type` and `abi_type`; an enabled one is trivially
copyable (and has the members of the synopsis, with the defaulted default
constructor not deleted). -/
def ClassProperties.Conforms (enabled : Bool) (p : ClassProperties) : Prop :=
  if enabled then
    p.triviallyCopyable = true ∧ p.defaultCtorDeleted = false ∧
      p.members = synopsis.map (·.name)
  else
    p.defaultCtorDeleted = true ∧ p.destructorDeleted = true ∧
      p.copyCtorDeleted = true ∧ p.copyAssignDeleted = true ∧
      p.members = [.valueType, .abiType]

instance (e : Bool) (p : ClassProperties) : Decidable (p.Conforms e) := by
  unfold ClassProperties.Conforms; split <;> infer_instance

/-- [simd.mask.overview]/1: the properties of a disabled specialization. A
type whose copy operations are all deleted is not trivially copyable
([class.prop]). -/
def disabledProperties : ClassProperties :=
  { defaultCtorDeleted := true, destructorDeleted := true, copyCtorDeleted := true,
    copyAssignDeleted := true, triviallyCopyable := false,
    members := [.valueType, .abiType] }

example : disabledProperties.Conforms false := by decide

/-- [simd.mask.overview]/1: "Every specialization of `basic_mask` is a
complete type": every specialization, enabled or not, has conforming
properties (so the class is defined in both cases). -/
theorem exists_conforming (enabled : Bool) : ∃ p : ClassProperties, p.Conforms enabled := by
  cases enabled
  · exact ⟨disabledProperties, by decide⟩
  · exact ⟨{ defaultCtorDeleted := false, destructorDeleted := false, copyCtorDeleted := false,
             copyAssignDeleted := false, triviallyCopyable := true,
             members := synopsis.map (·.name) }, by decide⟩

/-- [simd.mask.overview]/2 (recommended practice): the implicit conversions
an implementation provides between a specialization and
implementation-specific vector types. -/
structure NativeConversion where
  bytes : Nat
  abi : AbiTag
  nativeType : EntityId
  /-- `true`: `basic_mask` → native type; `false`: native type → `basic_mask`. -/
  fromMask : Bool
  explicit : ExplicitSpec
  deriving Repr, DecidableEq

/-- [simd.mask.overview]/2: an implementation follows the recommended
practice when, for every appropriate implementation-specific vector type of a
specialization, implicit conversions in both directions are provided. -/
def FollowsRecommendedConversions (S : SimdImpl) (provided : List NativeConversion) : Prop :=
  ∀ bytes abi t, t ∈ S.nativeVectorTypes bytes abi → ∀ dir : Bool,
    ⟨bytes, abi, t, dir, .implicit⟩ ∈ provided

/-- Abstract value of an enabled `basic_mask<Bytes, Abi>` of width `n`
([simd.general]: a data-parallel object with `n` elements of type `bool`).
`value_type` is `bool` ([simd.mask.overview] synopsis). -/
abbrev Mask (n : Nat) := Vector Bool n

/-- A `basic_vec` value of width `n` with elements drawn from `α`
([simd.class]); only its element sequence matters here. -/
abbrev Vec (α : Type) (n : Nat) := Vector α n

/-- A `bitset<N>` value ([template.bitset]): bit `i` at index `i`. -/
abbrev Bitset (n : Nat) := Vector Bool n

/-- [simd.mask.overview] synopsis: `size` is
`integral_constant<simd-size-type, mask-size-v<Bytes, Abi>>`. -/
def Mask.size (_ : Mask n) : Nat := n

/-- Element access that is total: `false` outside `[0, n)`. Used to state
specifications over plain indices. -/
def Mask.get (k : Mask n) (i : Nat) : Bool := if h : i < n then k[i] else false

theorem Mask.get_of_lt (k : Mask n) {i : Nat} (h : i < n) : k.get i = k[i] := by
  simp [Mask.get, h]

/-- [simd.mask.overview] synopsis: `simd-iterator` over a mask; `begin()`,
`cbegin()` return `{*this, 0}`. -/
structure SimdIterator (n : Nat) where
  mask : Mask n
  index : Nat
  deriving Repr, DecidableEq

/-- [simd.mask.overview] synopsis: `begin()`/`cbegin()` return `{*this, 0}`. -/
def Mask.begin (k : Mask n) : SimdIterator n := ⟨k, 0⟩

/-- [simd.mask.overview] synopsis: `end()`/`cend()` return
`default_sentinel_t`; an iterator equals it when its index reaches `size()`
([simd.iterator]). -/
def SimdIterator.atEnd (it : SimdIterator n) : Bool := it.index == n

/-- The elements visited from an iterator up to the sentinel. -/
def SimdIterator.remaining (it : SimdIterator n) : List Bool :=
  it.mask.toList.drop it.index

/-- [simd.mask.overview] synopsis: iterating `[begin(), end())` visits
exactly the `size()` elements in order. -/
theorem Mask.begin_remaining (k : Mask n) : k.begin.remaining = k.toList := by
  simp [Mask.begin, SimdIterator.remaining]

/-! ## [simd.mask.ctor] -/

/-- [simd.mask.ctor]/1: `basic_mask(same_as<bool> auto x)`: initializes each
element with `x`. -/
def Mask.broadcast (n : Nat) (x : Bool) : Mask n := Vector.replicate n x

/-- [simd.mask.ctor]/1. -/
theorem Mask.broadcast_getElem (n : Nat) (x : Bool) (i : Nat) (h : i < n) :
    (Mask.broadcast n x)[i] = x := by simp [Mask.broadcast]

/-- [simd.mask.ctor]/2 *Constraints*:
`basic_mask<UBytes, UAbi>::size() == size()`. -/
def convertCtorConstraint (srcSize dstSize : Nat) : Prop := srcSize = dstSize

instance (a b : Nat) : Decidable (convertCtorConstraint a b) := inferInstanceAs (Decidable (a = b))

/-- [simd.mask.ctor]/3: converting constructor: element `i` is initialized
with `x[i]`. -/
def Mask.convert (x : Mask m) (h : convertCtorConstraint m n) : Mask n :=
  Vector.ofFn fun i : Fin n => x[i.val]'(by have := i.isLt; unfold convertCtorConstraint at h; omega)

/-- [simd.mask.ctor]/3. -/
theorem Mask.convert_getElem (x : Mask m) (h : convertCtorConstraint m n) (i : Nat) (hi : i < n) :
    (x.convert h)[i] = x[i]'(by unfold convertCtorConstraint at h; omega) := by
  simp [Mask.convert]

/-- Result of asking whether `gen(integral_constant<simd-size-type, i>())`
is well-formed, and if so its type. -/
abbrev GenCallType := Nat → Option CppType

/-- [simd.mask.ctor]/4 *Constraints*: the call expression is well-formed and
has type `bool` for all `i` in `[0, size())`. -/
def generatorCtorConstraint (n : Nat) (callType : GenCallType) : Prop :=
  ∀ i, i < n → callType i = some (.fundamental .bool)

/-- [simd.mask.ctor]/5–6: the generator constructor. `gen` may have side
effects or throw (the constructor is not `noexcept`), so it is a computation
in a monad `m`. It is invoked exactly once for each `i`, in increasing order
of `i`, and element `i` is initialized with the result of invocation `i`. -/
def Mask.fromGenM {m : Type → Type} [Monad m] (gen : Nat → m Bool) : (n : Nat) → m (Mask n)
  | 0 => pure #v[]
  | n + 1 => do
    let v ← Mask.fromGenM gen n
    let b ← gen n
    pure (v.push b)

/-- [simd.mask.ctor]/5 for a side-effect-free generator. -/
def Mask.fromGen (n : Nat) (gen : Nat → Bool) : Mask n :=
  Vector.ofFn fun i : Fin n => gen i.val

/-- [simd.mask.ctor]/5: for a pure generator the general constructor yields
element `i` = `gen(i)`. -/
theorem Mask.fromGenM_pure (gen : Nat → Bool) (n : Nat) :
    Mask.fromGenM (m := Id) (fun i => pure (gen i)) n = pure (Mask.fromGen n gen) := by
  induction n with
  | zero => simp [Mask.fromGenM, Mask.fromGen]; rfl
  | succ n ih =>
    simp only [Mask.fromGenM, ih]
    show (Mask.fromGen n gen).push (gen n) = Mask.fromGen (n + 1) gen
    apply Vector.ext
    intro i hi
    simp only [Mask.fromGen, Vector.getElem_push, Vector.getElem_ofFn]
    split
    · rfl
    · have : i = n := by omega
      subst this; rfl

/-- [simd.mask.ctor]/5. -/
theorem Mask.fromGen_getElem (n : Nat) (gen : Nat → Bool) (i : Nat) (h : i < n) :
    (Mask.fromGen n gen)[i] = gen i := by simp [Mask.fromGen]

/-- A generator that records each invocation's argument in a log (state) and
returns `g i`. -/
def loggingGen (g : Nat → Bool) (i : Nat) : StateM (List Nat) Bool :=
  fun log => (g i, log ++ [i])

/-- [simd.mask.ctor]/6: `gen` is invoked exactly once for each `i`, in
increasing order of `i`: the invocation log is `0, 1, …, size()-1`, and the
elements are the corresponding results. -/
theorem Mask.fromGenM_invocations (g : Nat → Bool) (n : Nat) (log : List Nat) :
    Mask.fromGenM (loggingGen g) n log = (Mask.fromGen n g, log ++ List.range n) := by
  induction n with
  | zero => simp [Mask.fromGenM, Mask.fromGen, pure, StateT.pure]; rfl
  | succ n ih =>
    simp only [Mask.fromGenM, bind, StateT.bind, ih, loggingGen, pure, StateT.pure]
    have hv : (Mask.fromGen n g).push (g n) = Mask.fromGen (n + 1) g := by
      apply Vector.ext
      intro i hi
      simp only [Mask.fromGen, Vector.getElem_push, Vector.getElem_ofFn]
      split
      · rfl
      · have : i = n := by omega
        subst this; rfl
    simp [hv, List.range_succ]

/-- [simd.mask.ctor]/5–6: if an invocation of `gen` exits via an exception,
no later invocation happens and the exception propagates. -/
example : Mask.fromGenM (m := Except Nat)
    (fun i => if i = 2 then throw i else pure (i % 2 == 0)) 4 = .error 2 := rfl

example : Mask.fromGenM (m := Except Nat) (fun i => pure (i % 2 == 0)) 4
    = .ok #v[true, false, true, false] := rfl

/-- [simd.mask.ctor]/7: `basic_mask(const bitset<size()>& b)`: element `i`
is initialized with `b[i]`. This constructor is not explicit. -/
def Mask.ofBitset (b : Bitset n) : Mask n := Vector.ofFn fun i : Fin n => b[i.val]

/-- [simd.mask.ctor]/7. -/
theorem Mask.ofBitset_getElem (b : Bitset n) (i : Nat) (h : i < n) :
    (Mask.ofBitset b)[i] = b[i] := by simp [Mask.ofBitset]

/-- [simd.mask.ctor]/8 constraints from the declaration:
`unsigned_integral<T>` and `!same_as<T, bool>`. -/
def unsignedCtorConstraint (I : Implementation) (T : Fundamental) : Bool :=
  T.isIntegral && !I.isSigned T && T != .bool

/-- [simd.mask.ctor]/8: `basic_mask(T val)` for unsigned `T`: with `M` the
smaller of `size()` and the number of bits in the value representation of
`T`, the first `M` elements are the corresponding bits of `val`, and the
remaining elements are zero. `valueBits` is the number of bits in the value
representation ([basic.types.general]). -/
def Mask.ofUnsigned (n valueBits val : Nat) : Mask n :=
  Vector.ofFn fun i : Fin n => decide (i.val < valueBits) && val.testBit i.val

/-- [simd.mask.ctor]/8: the first `M` elements are the bits of `val`. -/
theorem Mask.ofUnsigned_getElem_lt (n valueBits val i : Nat) (h : i < min n valueBits) :
    (Mask.ofUnsigned n valueBits val)[i]'(by omega) = val.testBit i := by
  have : i < valueBits := by omega
  simp [Mask.ofUnsigned, this]

/-- [simd.mask.ctor]/8: if `M < size()`, the remaining elements are zero. -/
theorem Mask.ofUnsigned_getElem_ge (n valueBits val i : Nat) (hi : i < n)
    (h : min n valueBits ≤ i) : (Mask.ofUnsigned n valueBits val)[i] = false := by
  have : ¬ i < valueBits := by omega
  simp [Mask.ofUnsigned, this]

/-- [simd.mask.ctor]/8: `basic_mask<_, 4>(0b0110u)`, and a 4-bit value
representation filling an 8-element mask. -/
example : Mask.ofUnsigned 4 32 0b0110 = #v[false, true, true, false] := by decide
example : Mask.ofUnsigned 8 4 0b1111 =
    #v[true, true, true, true, false, false, false, false] := by decide

/-! ## [simd.mask.subscr] -/

/-- [simd.mask.subscr]/1 *Preconditions*: `i >= 0 && i < size()`. The index
has the signed type `simd-size-type`. -/
def subscriptPre (n : Nat) (i : Int) : Prop := 0 ≤ i ∧ i < n

instance (n : Nat) (i : Int) : Decidable (subscriptPre n i) := inferInstanceAs (Decidable (_ ∧ _))

/-- [simd.mask.subscr]/1: violating the precondition is undefined behavior
([structure.specifications]). -/
def subscriptBehavior (n : Nat) (i : Int) : BehaviorClass :=
  if subscriptPre n i then .defined else .undefined

/-- [simd.mask.subscr]/2: `operator[](i)` returns the value of the `i`-th
element. -/
def Mask.subscript (k : Mask n) (i : Int) (h : subscriptPre n i) : Bool :=
  k[i.toNat]'(by unfold subscriptPre at h; omega)

/-- [simd.mask.subscr]/3 *Throws*: nothing. Outcome of a call: either a
value or an exception; the subscript never produces the latter when its
precondition holds. -/
def Mask.subscriptOutcome (k : Mask n) (i : Int) (h : subscriptPre n i) : Except Unit Bool :=
  .ok (k.subscript i h)

/-- [simd.mask.subscr]/3. -/
theorem Mask.subscript_throws_nothing (k : Mask n) (i : Int) (h : subscriptPre n i) :
    (k.subscriptOutcome i h).isOk = true := rfl

/-- [simd.mask.subscr]/2. -/
theorem Mask.subscript_natCast (k : Mask n) (i : Nat) (h : i < n) :
    k.subscript (i : Int) ⟨by omega, by omega⟩ = k[i] := by
  simp [Mask.subscript]

/-- [simd.permute.dynamic]/1 *Preconditions* of `permute(v, indices)`: all
values in `indices` are in `[0, V::size())`. -/
def permutePre (n : Nat) (indices : Vec Int m) : Prop :=
  ∀ j (h : j < m), subscriptPre n indices[j]

instance (n : Nat) (indices : Vec Int m) : Decidable (permutePre n indices) :=
  inferInstanceAs (Decidable (∀ j (_ : j < m), _))

/-- [simd.permute.dynamic]/2: `permute(v, indices)`: element `i` is
`v[indices[i]]`. -/
def Mask.permute (k : Mask n) (indices : Vec Int m) (h : permutePre n indices) : Mask m :=
  Vector.ofFn fun j : Fin m => k.subscript indices[j.val] (h j.val j.isLt)

/-- [simd.mask.subscr]/4: `operator[](const I& indices)` is equivalent to
`return permute(*this, indices);` its result type
`resize_t<I::size(), basic_mask>` is a mask of the width of `indices`. -/
def Mask.subscriptIndices (k : Mask n) (indices : Vec Int m) (h : permutePre n indices) :
    Mask m := k.permute indices h

/-- [simd.mask.subscr]/4. -/
theorem Mask.subscriptIndices_getElem (k : Mask n) (indices : Vec Int m)
    (h : permutePre n indices) (j : Nat) (hj : j < m) :
    (k.subscriptIndices indices h)[j] = k.subscript indices[j] (h j hj) := by
  simp [Mask.subscriptIndices, Mask.permute]

example : Mask.subscriptIndices (#v[true, false, false] : Mask 3) (#v[2, 0, 0, 1] : Vec Int 4)
    (by decide) = #v[false, true, true, false] := by decide

/-! ## [simd.mask.unary] -/

/-- [simd.mask.unary]/1: the operators `+`, `-`, `~` (those whose result is
a `basic_vec`). `!` is `Mask.not`. -/
inductive ArithUnaryOp where
  | plus | minus | compl
  deriving Repr, DecidableEq

/-- [simd.mask.unary]/2: applying *op* to the `bool` value `operator[](i)`
([expr.unary.op]: the operand is promoted to `int`). -/
def ArithUnaryOp.apply : ArithUnaryOp → Bool → Int
  | .plus, b => b.toNat
  | .minus, b => -(b.toNat : Int)
  | .compl, b => -(b.toNat : Int) - 1

example : ArithUnaryOp.compl.apply true = -2 ∧ ArithUnaryOp.compl.apply false = -1 ∧
    ArithUnaryOp.minus.apply true = -1 ∧ ArithUnaryOp.plus.apply true = 1 := by decide

/-- [simd.mask.unary]/2–3: every element result is representable in any
signed integer type of at least 8 bits, hence in `integer-from<Bytes>`. -/
theorem ArithUnaryOp.apply_range (op : ArithUnaryOp) (b : Bool) :
    -2 ≤ op.apply b ∧ op.apply b ≤ 1 := by
  cases op <;> cases b <;> decide

/-- [simd.mask.unary]/2: `operator!`: element `i` is `!operator[](i)`; the
result is a `basic_mask`. -/
def Mask.not (k : Mask n) : Mask n := k.map (!·)

/-- [simd.mask.unary]/2. -/
theorem Mask.not_getElem (k : Mask n) (i : Nat) (h : i < n) : k.not[i] = !k[i] := by
  simp [Mask.not]

/-- `!` is an involution on masks. -/
theorem Mask.not_not (k : Mask n) : k.not.not = k := by
  apply Vector.ext; intro i h; simp [Mask.not]

/-- [simd.mask.unary]/2: `operator+`, `operator-`, `operator~`: element `i`
is *op* applied to `operator[](i)`. -/
def Mask.arithUnary (op : ArithUnaryOp) (k : Mask n) : Vec Int n := k.map op.apply

/-- [simd.mask.unary]/2. -/
theorem Mask.arithUnary_getElem (op : ArithUnaryOp) (k : Mask n) (i : Nat) (h : i < n) :
    (k.arithUnary op)[i] = op.apply k[i] := by simp [Mask.arithUnary]

#guard Mask.arithUnary .minus (#v[true, false] : Mask 2) = #v[-1, 0]
#guard Mask.arithUnary .compl (#v[true, false] : Mask 2) = #v[-2, -1]

/-- [simd.mask.unary]/3: there is a vectorizable signed integer type `I`
with `sizeof(I) == Bytes`. -/
def HasVectorizableSignedOfSize (S : SimdImpl) (bytes : Nat) : Prop :=
  ∃ T, S.vectorizable T = true ∧ T.isSignedInteger = true ∧ S.sizeof T = bytes

/-- [simd.mask.unary]/3: how `operator+`, `operator-`, `operator~` are
declared. -/
inductive ArithUnaryDecl where
  /-- Returns an enabled `basic_vec` specialization `R` with the given
  `R::value_type` and `R::size()`. -/
  | returnsVec (valueType : Fundamental) (size : Nat)
  /-- Defined as deleted; the return type is unspecified. -/
  | deleted
  deriving Repr, DecidableEq

/-- [simd.mask.unary]/3 *Remarks*: if a vectorizable signed integer type of
size `Bytes` exists, the operators return an enabled `basic_vec` whose
`value_type` is `integer-from<Bytes>` and whose size is `size()`; otherwise
they are defined as deleted. -/
def ArithUnaryDeclSpec (S : SimdImpl) (bytes n : Nat) (d : ArithUnaryDecl) : Prop :=
  (HasVectorizableSignedOfSize S bytes → d = .returnsVec (S.integerFrom bytes) n) ∧
  (¬ HasVectorizableSignedOfSize S bytes → d = .deleted)

/-- [simd.mask.unary]/3: the declaration is determined uniquely. -/
theorem ArithUnaryDeclSpec.unique {S : SimdImpl} {bytes n : Nat} {d₁ d₂ : ArithUnaryDecl}
    (h₁ : ArithUnaryDeclSpec S bytes n d₁) (h₂ : ArithUnaryDeclSpec S bytes n d₂) : d₁ = d₂ := by
  by_cases h : HasVectorizableSignedOfSize S bytes
  · rw [h₁.1 h, h₂.1 h]
  · rw [h₁.2 h, h₂.2 h]

/-- [simd.mask.unary]/3 with [simd.expos.defn]: when the operators are not
deleted, the returned vector's element type is a signed integer type of size
`Bytes`. -/
theorem ArithUnaryDeclSpec.valueType_signed {S : SimdImpl} {bytes n : Nat} {T : Fundamental}
    {m : Nat} (h : ArithUnaryDeclSpec S bytes n (.returnsVec T m)) :
    T.isSignedInteger = true ∧ S.sizeof T = bytes ∧ m = n := by
  by_cases hv : HasVectorizableSignedOfSize S bytes
  · have e := h.1 hv
    injection e with e₁ e₂
    obtain ⟨U, _, hs, hb⟩ := hv
    have := S.integerFrom_spec bytes ⟨U, hs, hb⟩
    subst e₁ e₂
    exact ⟨this.1, this.2, rfl⟩
  · exact absurd (h.2 hv) (by simp)

/-! ## [simd.mask.conv] -/

/-- [simd.mask.conv]/1 *Constraints* of `operator basic_vec<U, A>()`:
`simd-size-v<U, A> == simd-size-v<T, Abi>`, i.e. the target vector has as
many elements as the mask. (The draft's right-hand side mentions a `T` that
`basic_mask` does not declare; it denotes `size()`.) -/
def convVecConstraint (targetSize maskSize : Nat) : Prop := targetSize = maskSize

instance (a b : Nat) : Decidable (convVecConstraint a b) := inferInstanceAs (Decidable (a = b))

/-- [simd.mask.conv] declaration: the conversion function is
`explicit(sizeof(U) != Bytes)`. -/
def convVecExplicit (sizeofU bytes : Nat) : Bool := sizeofU != bytes

/-- [simd.mask.conv]/2: `static_cast<U>(b)` for `bool b` and a vectorizable
(arithmetic) `U`: the value one or zero ([conv.integral], [conv.fpint]),
which every such `U` represents exactly. -/
def boolToArith (b : Bool) : Int := b.toNat

/-- [simd.mask.conv]/2: `operator basic_vec<U, A>()`: element `i` is
`static_cast<U>(operator[](i))`. -/
def Mask.toVec (k : Mask n) (h : convVecConstraint m n) : Vec Int m :=
  Vector.ofFn fun i : Fin m =>
    boolToArith (k[i.val]'(by have := i.isLt; unfold convVecConstraint at h; omega))

/-- [simd.mask.conv]/2. -/
theorem Mask.toVec_getElem (k : Mask n) (h : convVecConstraint m n) (i : Nat) (hi : i < m) :
    (k.toVec h)[i] = boolToArith (k[i]'(by unfold convVecConstraint at h; omega)) := by
  simp [Mask.toVec]

/-- [simd.mask.conv]/2 and [simd.mask.unary]/2: conversion agrees with
unary `+`. -/
theorem Mask.toVec_eq_plus (k : Mask n) : k.toVec (m := n) rfl = k.arithUnary .plus := by
  apply Vector.ext; intro i h
  simp [Mask.toVec, Mask.arithUnary, boolToArith, ArithUnaryOp.apply]

/-- [simd.mask.conv]/3: `to_bitset()`: bit `i` is `operator[](i)`. -/
def Mask.toBitset (k : Mask n) : Bitset n := Vector.ofFn fun i : Fin n => k[i.val]

/-- [simd.mask.conv]/3. -/
theorem Mask.toBitset_getElem (k : Mask n) (i : Nat) (h : i < n) : k.toBitset[i] = k[i] := by
  simp [Mask.toBitset]

/-- [simd.mask.ctor]/7 and [simd.mask.conv]/3: round trip through `bitset`. -/
theorem Mask.ofBitset_toBitset (k : Mask n) : Mask.ofBitset k.toBitset = k := by
  apply Vector.ext; intro i h; simp [Mask.ofBitset, Mask.toBitset]

/-- [simd.mask.ctor]/7 and [simd.mask.conv]/3: the other round trip. -/
theorem Mask.toBitset_ofBitset (b : Bitset n) : (Mask.ofBitset b).toBitset = b := by
  apply Vector.ext; intro i h; simp [Mask.ofBitset, Mask.toBitset]

/-- The integer whose bit `i` is the `i`-th element of the list. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

/-- Bit `i` of `bitsToNat l` is element `i` of `l` (0 beyond its length). -/
theorem testBit_bitsToNat (l : List Bool) (i : Nat) :
    (bitsToNat l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [bitsToNat, Nat.testBit_zero] <;> omega
    | succ i =>
      have h : (b.toNat + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
        cases b <;> simp <;> omega
      rw [bitsToNat, Nat.testBit_succ, h, ih]
      simp

/-- [simd.mask.conv]/4: `N` is the width of `unsigned long long`. -/
def ullongWidth (I : Implementation) : Nat := I.width .unsignedLongLong

/-- [simd.mask.conv]/5 *Preconditions* of `to_ullong()`: `size() <= N`, or
`operator[](i)` is `false` for all `i` in `[N, size())`. -/
def toUllongPre (N : Nat) (k : Mask n) : Prop :=
  n ≤ N ∨ ∀ i (h : i < n), N ≤ i → k[i] = false

instance (N : Nat) (k : Mask n) : Decidable (toUllongPre N k) :=
  inferInstanceAs (Decidable (_ ∨ ∀ i (_ : i < n), _))

/-- [simd.mask.conv]/5: violating the precondition is undefined behavior. -/
def toUllongBehavior (N : Nat) (k : Mask n) : BehaviorClass :=
  if toUllongPre N k then .defined else .undefined

/-- [simd.mask.conv]/6: `to_ullong()` returns the integral value
corresponding to the bits in `*this` (element `i` is bit `i`). -/
def Mask.toUllong (k : Mask n) : Nat := bitsToNat k.toList

/-- [simd.mask.conv]/6: bit `i` of the result is element `i`. -/
theorem Mask.testBit_toUllong (k : Mask n) (i : Nat) : k.toUllong.testBit i = k.get i := by
  rw [Mask.toUllong, testBit_bitsToNat, Mask.get]
  split <;> simp [*, List.getD_eq_getElem?_getD]

/-- [simd.mask.conv]/5–6: under the precondition the value is representable
in `unsigned long long`. -/
theorem Mask.toUllong_lt (N : Nat) (k : Mask n) (h : toUllongPre N k) : k.toUllong < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Mask.testBit_toUllong, Mask.get]
  split
  · next hlt =>
    cases h with
    | inl h => omega
    | inr h => exact h i hlt hi
  · rfl

/-- [simd.mask.conv]/7 *Throws*: nothing; the outcome of a call satisfying
the precondition is always a value. -/
def Mask.toUllongOutcome (N : Nat) (k : Mask n) (_ : toUllongPre N k) : Except Unit Nat :=
  .ok k.toUllong

/-- [simd.mask.conv]/7. -/
theorem Mask.toUllong_throws_nothing (N : Nat) (k : Mask n) (h : toUllongPre N k) :
    (k.toUllongOutcome N h).isOk = true := rfl

/-- [simd.mask.ctor]/8 and [simd.mask.conv]/6: constructing from the
`to_ullong()` value restores the mask. -/
theorem Mask.ofUnsigned_toUllong (N : Nat) (k : Mask n) (h : toUllongPre N k) :
    Mask.ofUnsigned n N k.toUllong = k := by
  apply Vector.ext
  intro i hi
  simp only [Mask.ofUnsigned, Vector.getElem_ofFn, Mask.testBit_toUllong, Mask.get_of_lt k hi]
  by_cases hN : i < N
  · simp [hN]
  · cases h with
    | inl h => omega
    | inr h => simp [hN, h i hi (by omega)]

/-- [simd.mask.ctor]/8 and [simd.mask.conv]/6: `to_ullong` of a mask built
from an unsigned value keeps the low `M` bits of the value. -/
theorem Mask.toUllong_ofUnsigned (n valueBits val : Nat) :
    (Mask.ofUnsigned n valueBits val).toUllong = val % 2 ^ min n valueBits := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Mask.testBit_toUllong, Nat.testBit_mod_two_pow, Mask.get]
  split
  · next h =>
    by_cases hv : i < valueBits
    · have : i < min n valueBits := by omega
      simp [Mask.ofUnsigned, hv, this]
    · have : ¬ i < min n valueBits := by omega
      simp [Mask.ofUnsigned, hv, this]
  · next h =>
    have : ¬ i < min n valueBits := by omega
    simp [this]

example : Mask.toUllong (#v[true, false, true, true] : Mask 4) = 0b1101 := by decide
example : toUllongPre 2 (#v[true, false, false, false] : Mask 4) := by decide
example : ¬ toUllongPre 2 (#v[true, false, true, false] : Mask 4) := by decide

end CppStd.Numerics.Part10

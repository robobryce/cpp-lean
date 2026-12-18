import CppStd.Containers.Part11.Accessor

/-!
# [mdspan.accessor.reqmts] Equality preservation of `access` and `offset`

[mdspan.accessor.reqmts]/7 and /11 say that `a.access(p, i)` and `a.offset(p, i)`
are *equality-preserving* expressions.  Modelling the two operations as mathematical
functions makes that hold only up to definitional equality of the operands, which is not
what [concepts.equality] says: the operands are compared by their own equality, and for
`data_handle_type` values that is pointer equality, i.e. equality of the represented
address, not equality of the model's records.  This file states the property in that form
and proves it for the accessor policies of this unit.
-/

namespace CppStd.Containers.Part11

/-! ## Equality of operands -/

/-- [concepts.equality]/1 (owned by [concepts.equality]; minimal local definition): the
equality under which the operands and the outputs of an expression are compared. -/
structure OpEq (α : Type) where
  r : α → α → Prop
  refl : ∀ x, r x x
  symm : ∀ {x y}, r x y → r y x
  trans : ∀ {x y z}, r x y → r y z → r x z

/-- Propositional equality as the operand equality. -/
def OpEq.eq (α : Type) : OpEq α :=
  ⟨(· = ·), fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The universal relation: every two values compare equal, as for the values of an empty
class without `operator==` such as `default_accessor` and `aligned_accessor`
([mdspan.accessor.default.overview]/3, [mdspan.accessor.aligned.overview]/4). -/
def OpEq.all (α : Type) : OpEq α :=
  ⟨fun _ _ => True, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

/-- Componentwise equality of pairs. -/
def OpEq.prod (e₁ : OpEq α) (e₂ : OpEq β) : OpEq (α × β) :=
  ⟨fun x y => e₁.r x.1 y.1 ∧ e₂.r x.2 y.2,
    fun x => ⟨e₁.refl x.1, e₂.refl x.2⟩,
    fun h => ⟨e₁.symm h.1, e₂.symm h.2⟩,
    fun h₁ h₂ => ⟨e₁.trans h₁.1 h₂.1, e₂.trans h₁.2 h₂.2⟩⟩

/-- [basic.compound]/4, [expr.eq]/2: pointer equality for `ElementType*` data handles of
one accessor policy: two handles compare equal if they represent the same address and
have the same element size (they are values of the same pointer type, so
`sizeof(ElementType)` agrees). -/
def ptrEq : OpEq Ptr :=
  ⟨fun p q => p.address = q.address ∧ p.elemSize = q.elemSize,
    fun _ => ⟨rfl, rfl⟩,
    fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩

/-! ## Expressions, their domain and outputs -/

/-- [concepts.equality]/1: an expression as an operation defined on part of the operand values (a value of
`In`).  `run x = some y` when `x` is in the domain of the expression and the output is
`y`; `none` when `x` is not in the domain ([concepts.equality]/2: not all input values
need be valid). -/
structure ExprOp (In Out : Type) where
  run : In → Option Out

/-- [concepts.equality]/1: an expression is *equality preserving* if, given equal inputs,
the expression results in equal outputs, where the outputs are those of evaluations that
are in the domain. -/
def ExprOp.EqualityPreserving (op : ExprOp In Out) (eqIn : OpEq In) (eqOut : OpEq Out) : Prop :=
  ∀ x y u v, eqIn.r x y → op.run x = some u → op.run y = some v → eqOut.r u v

/-- [concepts.equality]/3: an expression is *stable* if two evaluations with the same
input objects have equal outputs absent any explicit intervening modification of those
input objects (the second evaluation sees the same operand values). -/
def ExprOp.Stable (op : ExprOp In Out) (eqOut : OpEq Out) : Prop :=
  ∀ x u v, op.run x = some u → op.run x = some v → eqOut.r u v

/-- [concepts.equality]/3: an equality-preserving expression is stable. -/
theorem ExprOp.EqualityPreserving.stable {op : ExprOp In Out} {eqIn : OpEq In}
    {eqOut : OpEq Out} (h : op.EqualityPreserving eqIn eqOut) : op.Stable eqOut :=
  fun x u v h₁ h₂ => h x x u v (eqIn.refl x) h₁ h₂

/-- Every expression modelled by a mathematical operation is stable: its two evaluations
with the same operands are the same evaluation. -/
theorem ExprOp.stable_of_run (op : ExprOp In Out) (eqOut : OpEq Out) : op.Stable eqOut :=
  fun _ u v h₁ h₂ => by
    rw [Option.some.inj (h₂.symm.trans h₁)]
    exact eqOut.refl u

/-- [concepts.equality]/2: restricting the domain of an expression to the inputs on which
`inDom` holds; inputs outside are not evaluated. -/
def ExprOp.restrict (op : ExprOp In Out) (inDom : In → Bool) : ExprOp In Out :=
  ⟨fun x => if inDom x then op.run x else none⟩

/-- Restricting the domain preserves equality preservation: fewer evaluations have to
agree. -/
theorem ExprOp.restrict_equalityPreserving {op : ExprOp In Out} {inDom : In → Bool}
    {eqIn : OpEq In} {eqOut : OpEq Out}
    (h : op.EqualityPreserving eqIn eqOut) : (op.restrict inDom).EqualityPreserving eqIn eqOut := by
  intro x y u v hr h₁ h₂
  simp only [restrict] at h₁ h₂
  split at h₁
  · split at h₂
    · exact h x y u v hr h₁ h₂
    · exact absurd h₂ (by simp)
  · exact absurd h₁ (by simp)

/-! ## The expressions `a.access(p, i)` and `a.offset(p, i)` -/

/-! [concepts.equality]/1: the operands of `a.access(p, i)` and `a.offset(p, i)` are the
id-expressions `a`, `p` and `i`: a value of `A` (an accessor object, modelled by the
operations it denotes, i.e. an `AccessorPolicy`), a data handle and an index; the
operand tuple is `A × (H × Nat)`. -/

/-- [mdspan.accessor.reqmts]/6, /7: one evaluation of `a.access(p, i)`.  The output is the
expression's result, the reference, together with the operand `a` as it is after the
evaluation ([concepts.equality]/1); `p` and `i` are taken by value and are not modified.
The accessor policies modelled by `AccessorPolicy` hold no mutable state, so `a` is
returned unchanged.  `none`: the input is not in the domain of the expression. -/
def accessExpr (H H' Obj : Type) :
    ExprOp (AccessorPolicy H H' Obj × H × Nat) (AccessorPolicy H H' Obj × Obj) :=
  ⟨fun (a, p, i) => (a.access p i).map fun r => (a, r)⟩

/-- [mdspan.accessor.reqmts]/9, /11: one evaluation of `a.offset(p, i)`, with the result
of type `A::offset_policy::data_handle_type` and the operand `a` after the evaluation. -/
def offsetExpr (H H' Obj : Type) :
    ExprOp (AccessorPolicy H H' Obj × H × Nat) (AccessorPolicy H H' Obj × H') :=
  ⟨fun (a, p, i) => some (a, a.offset p i)⟩

/-- The operand equality under which [mdspan.accessor.reqmts]/7 and /11 require
`access` and `offset` to be equality preserving for data handles that are
`ElementType*`: equal accessor objects (equal operations) and equal handles
([basic.compound]/4), with equal indices. -/
def operandEq (H H' Obj : Type) (eqH : OpEq H) : OpEq (AccessorPolicy H H' Obj × H × Nat) :=
  (OpEq.eq (AccessorPolicy H H' Obj)).prod (eqH.prod (OpEq.eq Nat))

/-- [mdspan.accessor.reqmts]/11: the output of `a.offset(p, i)` compared by equality of
`A::offset_policy::data_handle_type` values, and the accessor object. -/
def handleOutputEq (A H' : Type) (eqH' : OpEq H') : OpEq (A × H') := (OpEq.eq A).prod eqH'

/-- `offset` is always in the domain in the `AccessorPolicy` model, and its output
accessor is the unmodified operand. -/
theorem offsetExpr_run {H H' Obj : Type} (a : AccessorPolicy H H' Obj) (p : H) (i : Nat) :
    (offsetExpr H H' Obj).run (a, p, i) = some (a, a.offset p i) := rfl

/-- [mdspan.accessor.reqmts]/7, /11 with [concepts.equality]/3: the two expressions are
stable for every accessor policy. -/
theorem accessExpr_stable (H H' Obj : Type) (eqO : OpEq Obj) :
    (accessExpr H H' Obj).Stable (handleOutputEq _ _ eqO) :=
  ExprOp.stable_of_run _ _

theorem offsetExpr_stable (H H' Obj : Type) (eqH' : OpEq H') :
    (offsetExpr H H' Obj).Stable (handleOutputEq _ _ eqH') :=
  ExprOp.stable_of_run _ _

/-! ## The arrays behind `ElementType*` handles -/

/-- The arrays that the `Ptr` handles of a program point into: for each array identity
`k`, its first-byte address `base k`, its number of elements `length k` and its element
size `elemSize k` (`sizeof(ElementType)`, at least 1 for a complete object type,
[expr.sizeof]/3).  `disjoint` says that distinct arrays occupy disjoint address ranges
([basic.stc]/1). -/
structure Store where
  base : Nat → Nat
  length : Nat → Nat
  elemSize : Nat → Nat
  disjoint : ∀ k l, k ≠ l →
    base k + length k * elemSize k ≤ base l ∨ base l + length l * elemSize l ≤ base k
  nonempty : ∀ k, 0 < elemSize k

/-- A handle `p` *belongs to* a store `S` when its array, base address, length and element
size are those the store assigns to its array. -/
def Ptr.InStore (S : Store) (p : Ptr) : Prop :=
  p.base = S.base p.array ∧ p.length = S.length p.array ∧ p.elemSize = S.elemSize p.array

instance (S : Store) (p : Ptr) : Decidable (p.InStore S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A store of arrays of `len` elements of size `e` each (with `e > 0`, as for the size
of a complete object type), laid out consecutively starting at address `b`: array `k`
occupies `[b + k * len * e, b + (k + 1) * len * e)`. -/
def Store.at (b len e : Nat) (he : 0 < e) : Store where
  base := fun k => b + k * (len * e)
  length := fun _ => len
  elemSize := fun _ => e
  disjoint := by
    intro k l hkl
    rcases Nat.lt_or_ge k l with h | h
    · left
      have h1 : (k + 1) * (len * e) ≤ l * (len * e) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · right
      have h2 : (l + 1) * (len * e) ≤ k * (len * e) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  nonempty := fun _ => he

/-- The store of the examples in `Accessor.lean`: consecutive arrays of eight elements
of four bytes each, the first starting at address 1000. -/
def Store.floatStore : Store := Store.at 1000 8 4 (by decide)

/-! ## Equality preservation for `ElementType*` handles -/

/-- [basic.stc]/1: for any store, an address that lies in array `k` and in array `l`
makes `k` and `l` the same array, since distinct arrays do not overlap. -/
theorem Store.same_array_of_mem (S : Store) {b k l : Nat}
    (hk : S.base k ≤ b ∧ b < S.base k + S.length k * S.elemSize k)
    (hl : S.base l ≤ b ∧ b < S.base l + S.length l * S.elemSize l) : k = l := by
  by_cases h : k = l
  · exact h
  · rcases S.disjoint k l h with h | h
    · omega
    · omega

/-- [basic.stc]/1, [basic.compound]/4: two handles of the same store that represent the
same address and have the same element size, and both have an element `i` positions
ahead of them, point to the same array at the same position: the address of an object
is unique, so it is the same element. -/
theorem Store.sameElement (S : Store) {p q : Ptr} {i : Nat}
    (hp : p.InStore S) (hq : q.InStore S)
    (hpi : p.pos + i < p.length) (hqi : q.pos + i < q.length)
    (ha : p.address = q.address) (he : p.elemSize = q.elemSize) :
    p.array = q.array ∧ p.pos = q.pos := by
  simp only [Ptr.InStore] at hp hq
  have he0 : 0 < p.elemSize := by rw [hp.2.2]; exact S.nonempty _
  have he0' : 0 < q.elemSize := by rw [← he]; exact he0
  have hr_p : (p.pos + i) * p.elemSize < p.length * p.elemSize := (Nat.mul_lt_mul_right he0).2 hpi
  have hr_q : (q.pos + i) * q.elemSize < q.length * q.elemSize := (Nat.mul_lt_mul_right he0').2 hqi
  rw [Ptr.address, Ptr.address] at ha
  have hmem_p : S.base p.array ≤ q.address ∧
      q.address < S.base p.array + S.length p.array * S.elemSize p.array := by
    rw [← hp.1, ← hp.2.1, ← hp.2.2]
    simp only [Ptr.address]
    have : p.pos * p.elemSize ≤ (p.pos + i) * p.elemSize :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega
  have hmem_q : S.base q.array ≤ q.address ∧
      q.address < S.base q.array + S.length q.array * S.elemSize q.array := by
    rw [← hq.1, ← hq.2.1, ← hq.2.2]
    simp only [Ptr.address]
    have : q.pos * q.elemSize ≤ (q.pos + i) * q.elemSize :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega
  have hkl : p.array = q.array := Store.same_array_of_mem S hmem_p hmem_q
  rw [hkl] at hp
  have hbase : p.base = q.base := hp.1.trans hq.1.symm
  rw [hbase, he] at ha
  have hpq : p.pos * q.elemSize = q.pos * q.elemSize := by omega
  have hpos : p.pos = q.pos := Nat.eq_of_mul_eq_mul_right he0' hpq
  exact ⟨hkl, hpos⟩

/-- [expr.sub]: `p[i]` and `q[i]` give the same element when `p` and `q` are equal
pointers of the same store and both evaluations are well-defined. -/
theorem Ptr.index_congr (S : Store) {p q : Ptr} {i : Nat} {r r' : ElemRef}
    (hp : p.InStore S) (hq : q.InStore S) (ha : p.address = q.address)
    (he : p.elemSize = q.elemSize) (h₁ : p.index i = some r) (h₂ : q.index i = some r') :
    r = r' := by
  simp only [Ptr.index] at h₁ h₂
  by_cases hpi : p.pos + i < p.length
  · simp only [hpi, ite_true] at h₁
    by_cases hqi : q.pos + i < q.length
    · simp only [hqi, ite_true] at h₂
      have hk := Store.sameElement S hp hq hpi hqi ha he
      rw [← Option.some.inj h₁, ← Option.some.inj h₂, hk.1, hk.2]
    · simp only [hqi, ite_false] at h₂
      exact absurd h₂ (by simp)
  · simp only [hpi, ite_false] at h₁
    exact absurd h₁ (by simp)

/-- [expr.add]/4: the address of `p + i` is `i` elements past the address of `p`. -/
theorem Ptr.add_address (p : Ptr) (i : Nat) :
    (p.add i).address = p.address + i * p.elemSize := by
  simp only [Ptr.add, Ptr.address, Nat.add_mul, ← Nat.add_assoc]

/-- [ptr.align]: `is_sufficiently_aligned<N>` depends only on the address a handle
represents. -/
theorem Ptr.isSufficientlyAligned_congr {p q : Ptr} (h : p.address = q.address) (n : Nat) :
    q.isSufficientlyAligned n = p.isSufficientlyAligned n := by
  simp only [Ptr.isSufficientlyAligned, h]

/-- [expr.add]/4: `p + i` and `q + i` represent the same address when `p` and `q` do and
have the same element size. -/
theorem Ptr.add_congr {p q : Ptr} {i : Nat} (ha : p.address = q.address)
    (he : p.elemSize = q.elemSize) : ptrEq.r (p.add i) (q.add i) := by
  refine ⟨?_, he⟩
  rw [Ptr.add_address, Ptr.add_address, ha, he]

/-! ## [mdspan.accessor.reqmts]/7, /11 for `default_accessor` -/

namespace DefaultAccessor

/-- [mdspan.accessor.reqmts]/9, /11 for `default_accessor<ElementType>`: the expression
`a.offset(p, i)` for an object `a` of this class.  The class has no data members, so
every object denotes the same operation, `policy`; `offset(p, i)` is `p + i`
([mdspan.accessor.default.members]/3). -/
def offsetExpr :
    ExprOp (AccessorPolicy Ptr Ptr ElemRef × Ptr × Nat) (AccessorPolicy Ptr Ptr ElemRef × Ptr) :=
  ⟨fun (a, p, i) => some (a, policy.offset p i)⟩

/-- [mdspan.accessor.reqmts]/6, /7 for `default_accessor<ElementType>`: the expression
`a.access(p, i)` for an object `a` of this class; `access(p, i)` is `p[i]`
([mdspan.accessor.default.members]/2). -/
def accessExpr :
    ExprOp (AccessorPolicy Ptr Ptr ElemRef × Ptr × Nat) (AccessorPolicy Ptr Ptr ElemRef × ElemRef) :=
  ⟨fun (a, p, i) => (policy.access p i).map fun r => (a, r)⟩

/-- [mdspan.accessor.reqmts]/11 for `default_accessor`: `a.offset(p, i)` is equality
preserving with respect to pointer equality ([basic.compound]/4) — equal pointers yield
equal pointers — and with respect to equality of the accessor objects, which the
expression does not modify. -/
theorem offset_equalityPreserving :
    offsetExpr.EqualityPreserving (operandEq Ptr Ptr ElemRef ptrEq) (handleOutputEq _ _ ptrEq) := by
  intro (a, p, i) (a', p', i') (a₁, q) (a₂, q') hr h₁ h₂
  simp only [operandEq, OpEq.prod, OpEq.eq, ptrEq] at hr
  obtain ⟨rfl, haddr, rfl⟩ := hr
  simp only [offsetExpr, policy] at h₁ h₂
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  exact ⟨rfl, Ptr.add_congr haddr.1 haddr.2⟩

/-- [mdspan.accessor.reqmts]/7 for `default_accessor`: `a.access(p, i)` is equality
preserving on the domain of handles that belong to a store `S`
([concepts.equality]/2): equal pointers and equal indices give access to the same
element ([basic.stc]/1: an address identifies at most one object). -/
theorem access_equalityPreserving (S : Store) :
    (accessExpr.restrict fun x => decide (x.2.1.InStore S)).EqualityPreserving
      (operandEq Ptr Ptr ElemRef ptrEq) (handleOutputEq _ _ (OpEq.eq ElemRef)) := by
  intro (a, p, i) (a', p', i') (a₁, r) (a₂, r') hr h₁ h₂
  simp only [operandEq, OpEq.prod, OpEq.eq, ptrEq] at hr
  obtain ⟨rfl, haddr, rfl⟩ := hr
  simp only [ExprOp.restrict, accessExpr, policy, access] at h₁ h₂
  by_cases hm : decide (p.InStore S) = true
  · simp only [hm, ite_true] at h₁
    rw [decide_eq_true_eq] at hm
    by_cases hm' : decide (p'.InStore S) = true
    · simp only [hm', ite_true] at h₂
      rw [decide_eq_true_eq] at hm'
      rw [Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨e, hp, hpr⟩ := h₁
      obtain ⟨e', hq, hqr⟩ := h₂
      simp only [Prod.mk.injEq] at hpr hqr
      obtain ⟨rfl, rfl⟩ := hpr
      obtain ⟨rfl, rfl⟩ := hqr
      exact ⟨rfl, Ptr.index_congr S hm hm' haddr.1 haddr.2 hp hq⟩
    · simp only [hm'] at h₂
      exact absurd h₂ (by simp)
  · simp only [hm] at h₁
    exact absurd h₁ (by simp)

end DefaultAccessor

/-! ## [mdspan.accessor.reqmts]/7, /11 for `aligned_accessor` -/

namespace AlignedAccessor

/-- [mdspan.accessor.reqmts]/9, /11 for `aligned_accessor<ElementType, ByteAlignment>`:
the expression `a.offset(p, i)`; `offset(p, i)` is
`assume_aligned<byte_alignment>(p) + i` ([mdspan.accessor.aligned.members]/10), which is
`p + i` whenever it is defined. -/
def offsetExpr (S : Spec) :
    ExprOp (AccessorPolicy Ptr Ptr ElemRef × Ptr × Nat) (AccessorPolicy Ptr Ptr ElemRef × Ptr) :=
  ⟨fun (a, p, i) => some (a, (policy S).offset p i)⟩

/-- [mdspan.accessor.reqmts]/6, /7 for `aligned_accessor<ElementType, ByteAlignment>`:
the expression `a.access(p, i)`; `access(p, i)` is
`assume_aligned<byte_alignment>(p)[i]` ([mdspan.accessor.aligned.members]/6), undefined
when `assume_aligned` is. -/
def accessExpr (S : Spec) :
    ExprOp (AccessorPolicy Ptr Ptr ElemRef × Ptr × Nat) (AccessorPolicy Ptr Ptr ElemRef × ElemRef) :=
  ⟨fun (a, p, i) => ((policy S).access p i).map fun r => (a, r)⟩

/-- [mdspan.accessor.reqmts]/11 for `aligned_accessor`: `a.offset(p, i)` is equality
preserving with respect to pointer equality. -/
theorem offset_equalityPreserving (S : Spec) :
    (offsetExpr S).EqualityPreserving (operandEq Ptr Ptr ElemRef ptrEq) (handleOutputEq _ _ ptrEq) := by
  intro (a, p, i) (a', p', i') (a₁, q) (a₂, q') hr h₁ h₂
  simp only [operandEq, OpEq.prod, OpEq.eq, ptrEq] at hr
  obtain ⟨rfl, haddr, rfl⟩ := hr
  simp only [offsetExpr, policy, offset] at h₁ h₂
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  exact ⟨rfl, Ptr.add_congr haddr.1 haddr.2⟩

/-- [mdspan.accessor.reqmts]/7 for `aligned_accessor`: `a.access(p, i)` is equality
preserving on the domain of handles that belong to a store `st`.  Whether
`assume_aligned<byte_alignment>(p)` is defined depends only on the address of `p`
([ptr.align]), so equal pointers are both aligned or both not. -/
theorem access_equalityPreserving (S : Spec) (st : Store) :
    ((accessExpr S).restrict fun x => decide (x.2.1.InStore st)).EqualityPreserving
      (operandEq Ptr Ptr ElemRef ptrEq) (handleOutputEq _ _ (OpEq.eq ElemRef)) := by
  intro (a, p, i) (a', p', i') (a₁, r) (a₂, r') hr h₁ h₂
  simp only [operandEq, OpEq.prod, OpEq.eq, ptrEq] at hr
  obtain ⟨rfl, haddr, rfl⟩ := hr
  simp only [ExprOp.restrict, accessExpr, policy, access] at h₁ h₂
  by_cases hm : decide (p.InStore st) = true
  · simp only [hm, ite_true] at h₁
    rw [decide_eq_true_eq] at hm
    by_cases hm' : decide (p'.InStore st) = true
    · simp only [hm', ite_true] at h₂
      rw [decide_eq_true_eq] at hm'
      rw [Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨e, hp, hpr⟩ := h₁
      obtain ⟨e', hq, hqr⟩ := h₂
      simp only [Prod.mk.injEq] at hpr hqr
      obtain ⟨rfl, rfl⟩ := hpr
      obtain ⟨rfl, rfl⟩ := hqr
      -- the alignment test is a test of the address, so both `assume_aligned` calls agree
      simp only [assumeAligned] at hp hq
      by_cases hal : p.isSufficientlyAligned S.byteAlignment = true
      · have hal' : p'.isSufficientlyAligned S.byteAlignment = true := by
          rw [Ptr.isSufficientlyAligned_congr haddr.1]; exact hal
        simp only [hal, ite_true, Option.bind_some] at hp
        simp only [hal', ite_true, Option.bind_some] at hq
        exact ⟨rfl, Ptr.index_congr st hm hm' haddr.1 haddr.2 hp hq⟩
      · have hal' : ¬ (p'.isSufficientlyAligned S.byteAlignment = true) := by
          rw [Ptr.isSufficientlyAligned_congr haddr.1]; exact hal
        simp only [hal] at hp
        simp only [hal'] at hq
        simp at hp hq
    · simp only [hm'] at h₂
      exact absurd h₂ (by simp)
  · simp only [hm] at h₁
    exact absurd h₁ (by simp)

end AlignedAccessor

/- Checks for the store model: the array of the examples in `Accessor.lean` (eight
elements of four bytes at address 1000) is array `0` of `Store.floatStore`, and its
one-past-the-end handle belongs to it as well. -/
#guard decide ((⟨0, 8, 1000, 4, 3⟩ : Ptr).InStore Store.floatStore)
#guard decide ((⟨0, 8, 1000, 4, 8⟩ : Ptr).InStore Store.floatStore)
#guard !decide ((⟨1, 8, 1000, 4, 3⟩ : Ptr).InStore Store.floatStore)
/- Array `1` of `Store.floatStore` starts right after array `0`, so a handle to its
first element represents the same address as the one-past-the-end handle of array `0`:
the two pointers are equal ([basic.compound]/4) although they are different values
of the model. -/
#guard (⟨1, 8, 1032, 4, 0⟩ : Ptr).address = (⟨0, 8, 1000, 4, 8⟩ : Ptr).address
example : ptrEq.r (⟨1, 8, 1032, 4, 0⟩ : Ptr) ⟨0, 8, 1000, 4, 8⟩ := ⟨rfl, rfl⟩
/- Two handles with the same address but different element sizes are not equal
pointers: they are not values of the same pointer type. -/
#guard ((⟨0, 8, 1000, 4, 0⟩ : Ptr).address = (⟨0, 8, 998, 2, 1⟩ : Ptr).address)
example : ¬ ptrEq.r (⟨0, 8, 1000, 4, 0⟩ : Ptr) ⟨0, 8, 998, 2, 1⟩ := by
  rintro ⟨_, h⟩
  simp at h


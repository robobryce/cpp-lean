/-
Copyright (c) 2026 The C++ Standards Committee Formalization Contributors.
SPDX-License-Identifier: MIT

Formalization of [over.ics.rank] — ranking of implicit conversion sequences
(overloading.tex, subclause label `over.ics.rank`).
-/
import CppStd.Overloading.Part02.Conv

/-! # Overload resolution: ranking implicit conversion sequences

[over.ics.rank]/1 defines "better conversion sequence". The definition is a
chain of "or, if not that" rules; here each rule is a Boolean predicate and
`ICS.better` is their disjunction in the order of the draft. -/

namespace CppStd.Overloading.Part02

/-! ## Facts from other subclauses used by the ranking rules -/

/-- Facts about the program that the ranking rules of [over.ics.rank] rely on:
the class hierarchy (including the underlying types of fixed enumerations),
the floating-point conversion ranks of [conv.rank], and well-formedness
conditions of the hierarchy. -/
structure Facts extends ClassHierarchy where
  /-- Floating-point conversion rank ([conv.rank]/1). -/
  fpRank : Fundamental → Nat
  /-- Floating-point conversion subrank ([conv.rank]/1). -/
  fpSubrank : Fundamental → Nat
  /-- The hierarchy is irreflexive. -/
  derivedFrom_irrefl (d : EntityId) : derivedFrom d d = false
  /-- The hierarchy is transitive. -/
  derivedFrom_trans : ∀ a b c, derivedFrom a b = true → derivedFrom b c = true → derivedFrom a c = true

/-- [over.ics.rank]/1, bullet 2: the list-initialization sequence comparison
of [over.ics.list]. `L1` converts to `std::initializer_list<X>` and `L2` does
not, or neither does and `L1` converts to an array of fewer elements (an
unknown bound is treated as infinitely many). -/
def ListTarget.better : ListTarget → ListTarget → Bool
  | .initList, t => t != .initList
  | .array _ n1, .array _ n2 =>
      match n1, n2 with
      | some n1, some n2 => n1 < n2
      | some _, none => true
      | _, _ => false
  | _, _ => false

/-- Add `const` to the top-level cv-qualification: `const T`. -/
def QualType.addConst (t : QualType) : QualType :=
  ⟨⟨true, t.cv.volatile⟩, t.ty⟩

/-- Boolean form of cv-qualification containment. -/
def cvLe (a b : CV) : Bool := (!a.const || b.const) && (!a.volatile || b.volatile)

theorem cvLe_iff (a b : CV) : cvLe a b = true ↔ a ≤ b := by
  rcases a with ⟨ca, va⟩
  rcases b with ⟨cb, vb⟩
  cases ca <;> cases va <;> cases cb <;> cases vb <;> decide

/-- A computational decidability instance for cv-containment (the one in
`CppStd.Core` cannot be evaluated under free variables). -/
@[instance 100] instance cvLe_dec (a b : CV) : Decidable (a ≤ b) :=
  if h : cvLe a b = true then isTrue ((cvLe_iff a b).1 h)
  else isFalse (fun hb => h ((cvLe_iff a b).2 hb))

theorem cvLe_refl (a : CV) : cvLe a a = true := by
  rcases a with ⟨c, v⟩
  cases c <;> cases v <;> rfl

theorem cvLe_addConst (t : QualType) : cvLe t.cv (QualType.addConst t).cv = true := by
  obtain ⟨⟨c, v⟩, ty⟩ := t
  cases c <;> cases v <;> rfl

/-- [dcl.init.ref]: `x` is reference-compatible with `y` if a prvalue of type
"pointer to `y`" is convertible to "pointer to `x`" by a standard conversion
sequence; this holds if `x` and `y` are the same type modulo
cv-qualification, or `y` is of a class derived from `x`'s class, and in either
case `y` is at least as cv-qualified as `x`. Pointer, pointer-to-member and
function types are compared by their unqualified forms (the top-level
cv-qualification is carried in `QualType.cv`). -/
def refCompatible (F : Facts) (x y : QualType) : Bool :=
  (x.ty == y.ty || match y.ty, x.ty with
    | .class_ d, .class_ b => F.derivedFrom d b
    | _, _ => false) && cvLe y.cv x.cv

/-- `T` is reference-compatible with `const T`. -/
theorem refCompatible_addConst (F : Facts) (t : QualType) :
    refCompatible F (QualType.addConst t) t = true := by
  show ((t.ty == t.ty || _) && cvLe t.cv (QualType.addConst t).cv) = true
  rw [cvLe_addConst]
  simp

/-! ## Standard conversion sequences -/

/-- [over.ics.rank]/3.2 rule 1: `S1` is a proper subsequence of `S2`: the
Promotion/Conversion and the Qualification Adjustment of `S1` are a proper
subsequence of those of `S2`. -/
def optProperSubseq {α : Type} [DecidableEq α] (o1 o2 : Option α) : Bool :=
  match o1, o2 with
  | none, _ => true
  | some a, some b => a == b
  | some _, none => false

/-- [over.ics.rank]/3.2 rule 1. -/
def StdConvSeq.subseqRule (s1 s2 : StdConvSeq) : Bool :=
  optProperSubseq s1.pc s2.pc && optProperSubseq s1.qa s2.qa && (s1.pc != s2.pc || s1.qa != s2.qa)

/-- Rule 2 of [over.ics.rank]/3.2: lower rank is better. -/
def StdConvSeq.rankRule (s1 s2 : StdConvSeq) : Bool := decide (s1.rank < s2.rank)

/-- Rule 3 of [over.ics.rank]/3.2: a conversion that does not convert a
pointer or pointer-to-member to `bool` is better than one that does. -/
def PromoConv.boolRule (c1 c2 : PromoConv) : Bool := c1 != .boolean && c2 == .boolean

/-- Rule 4 of [over.ics.rank]/3.2: a conversion that promotes an enumeration
whose underlying type is fixed to its underlying type is better than one that
promotes to the promoted underlying type. -/
def PromoConv.enumRule (c1 c2 : PromoConv) : Bool :=
  match c1, c2 with
  | .enumPromotion false, .enumPromotion true => true
  | _, _ => false

/-- Rule 5 of [over.ics.rank]/3.2: a conversion between floating-point types
`FP1` and `FP2` is better than a conversion in the same direction between
`FP1` and arithmetic type `T3` if `FP1` and `FP2` have the same
floating-point conversion rank and `T3` is not floating-point, or has a
different rank, or has the same rank but a smaller subrank. `fp1` is the
source type of both conversions. -/
def PromoConv.fpRule (F : Facts) (fp1 : Fundamental) (c1 c2 : PromoConv) : Bool :=
  match c1, c2 with
  | .floatingPoint fp2, .floatingIntegral t3 =>
      F.fpRank fp1 == F.fpRank fp2 &&
      (!t3.isFloatingPoint || F.fpRank t3 != F.fpRank fp1 || F.fpSubrank t3 < F.fpSubrank fp2)
  | _, _ => false

/-- The class (or `void`, as `none`) a Promotion/Conversion converts to, for
the conversions of the hierarchy rules, if it is one of those conversions. -/
def PromoConv.targetClass : PromoConv → Option (Option EntityId)
  | .pointer tp => match tp.ty with
    | .class_ c => some (some c)
    | .fundamental .void => some none
    | _ => none
  | .memberPointer tp => match tp.ty with
    | .memberPointer c _ => some (some c)
    | _ => none
  | .derivedToBase b => some (some b)
  | _ => none

/-- The class a Promotion/Conversion converts from, given the source operand
(a pointer to `v`, a pointer to member of class `v`, or a class `v`). -/
def PromoConv.sourceClass (c : PromoConv) (src : Operand) : Option EntityId :=
  match c with
  | .pointer _ => match src.ty.ty with
    | .pointer q => match q.ty with
      | .class_ v => some v
      | _ => none
    | _ => none
  | .memberPointer _ => match src.ty.ty with
    | .memberPointer v _ => some v
    | _ => none
  | .derivedToBase _ => match src.ty.ty with
    | .class_ v => some v
    | _ => none
  | _ => none

/-- The hierarchy rules of [over.ics.rank]/3.2 for conversions from `v1`, `v2`
to `t1`, `t2` (`none` denotes `void`):
* `C*` to `B*` is better than `C*` to `A*` if `B` is derived from `A`;
* `C*` to `A*` is better than `C*` to `void*`;
* `B*` to `A*` is better than `C*` to `A*` if `C` is derived from `B`;
* `A*` to `void*` is better than `B*` to `void*` if `B` is derived from `A`;
and the same for pointer-to-member conversions and class conversions. -/
def Facts.hierBetter (F : Facts) (v1 v2 : EntityId) (t1 t2 : Option EntityId) : Bool :=
  (v1 == v2 && match t1, t2 with
    | some b, some a => F.derivedFrom b a
    | some _, none => true
    | _, _ => false)
  || (t1 == t2 && F.derivedFrom v2 v1)

/-- Rule 6 of [over.ics.rank]/3.2: the hierarchy rules applied to two
Promotion/Conversions with sources `src1`, `src2`. -/
def PromoConv.hierRule (F : Facts) (c1 : PromoConv) (src1 : Operand)
    (c2 : PromoConv) (src2 : Operand) : Bool :=
  match c1.sourceClass src1, c2.sourceClass src2 with
  | some v1, some v2 =>
      match c1.targetClass, c2.targetClass with
      | some t1, some t2 => F.hierBetter v1 v2 t1 t2
      | _, _ => false
  | _, _ => false

/-- The rules of [over.ics.rank]/3.2 that distinguish sequences of the same
rank. -/
def StdConvSeq.sameRankRule (F : Facts) (src1 src2 : Operand) (s1 s2 : StdConvSeq) : Bool :=
  match s1.pc, s2.pc with
  | some c1, some c2 =>
      c1.boolRule c2 || c1.enumRule c2
      || (match src1.ty.ty, src2.ty.ty with
          | .fundamental fp1, .fundamental fp2 => fp1 == fp2 && c1.fpRule F fp1 c2
          | _, _ => false)
      || c1.hierRule F src1 c2 src2
  | _, _ => false

/-- The type a sequence yields ([over.ics.rank]/3.2, reference-binding
rules): the result of the conversions, except that a reference binding yields
the cv-unqualified referenced type. For the qualification rule the yield of a
pointer result is its (similar) pointee type. Returns `none` if the
conversions are not applicable. -/
def StdConvSeq.yield (I : Implementation) (F : Facts) (s : StdConvSeq)
    (src : Operand) (target : QualType) : Option QualType :=
  match s.ref with
  | some r => some ⟨CV.none, r.referent⟩
  | none => (s.apply I F.toClassHierarchy src target).map (·.ty)

/-- The similar types compared by the qualification rule: the pointee for a
pointer result, otherwise the type itself. -/
def similarType (t : QualType) : QualType :=
  match t.ty with
  | .pointer q => q
  | _ => t

/-- Reference-binding rule 1 of [over.ics.rank]/3.2: `S1` and `S2` differ only
in their qualification conversion and yield similar types `T1` and `T2`
that are not the same type, and `const T2` is reference-compatible with
`T1`. -/
def StdConvSeq.qualRule (I : Implementation) (F : Facts) (src1 src2 : Operand)
    (tgt1 tgt2 : QualType) (s1 s2 : StdConvSeq) : Bool :=
  s1.lt == s2.lt && s1.pc == s2.pc
    && (match s1.yield I F src1 tgt1, s2.yield I F src2 tgt2 with
      | some t1, some t2 =>
          let t1 := similarType t1
          let t2 := similarType t2
          t1 != t2 && refCompatible F (QualType.addConst t2) t1
      | _, _ => false)

/-- Reference-binding rule 2 of [over.ics.rank]/3.2: `S1` and `S2` bind
"reference to `T1`" and "reference to `T2`", `T1` ≠ `T2` and `T2` is
reference-compatible with `T1`. -/
def RefBinding.compatRule (F : Facts) (r1 r2 : RefBinding) : Bool :=
  let t1 := ⟨r1.cv, r1.referent⟩
  let t2 := ⟨r2.cv, r2.referent⟩
  t1 != t2 && refCompatible F t2 t1

/-- Reference-binding rule 3 of [over.ics.rank]/3.2: `S1` and `S2` bind the
same reference type "reference to `T`" and have source types `V1`, `V2`,
where the standard conversion sequence from `V1*` to `T*` is better than the
one from `V2*` to `T*`. -/
def RefBinding.sourceRule (F : Facts) (r1 r2 : RefBinding) : Bool :=
  r1.referent == r2.referent && r1.cv == r2.cv
    && (match r1.source.ty.ty with
      | .class_ v1 => match r2.source.ty.ty with
        | .class_ v2 => match r1.referent with
          | .class_ t => F.hierBetter v1 v2 (some t) (some t)
          | _ => false
        | _ => false
      | _ => false)

/-- Reference-binding rule 4 of [over.ics.rank]/3.2: `S1` binds an lvalue
reference to an lvalue of function type `T` and `S2` binds an rvalue
reference to an lvalue of function type `T`. -/
def RefBinding.functionRule (F : Facts) (r1 r2 : RefBinding) : Bool :=
  r1.kind == RefKind.lvalue && r2.kind == RefKind.rvalue
    && r1.referent.isFunction && r1.referent == r2.referent
    && r1.source.vc == ValueCategory.lvalue && r2.source.vc == ValueCategory.lvalue

/-- Reference-binding rule 5 of [over.ics.rank]/3.2: `S1` binds an rvalue
reference to an rvalue and `S2` binds an lvalue reference, neither being the
implicit object parameter of a non-static member function declared without a
ref-qualifier. -/
def RefBinding.rvalueRule (r1 r2 : RefBinding) : Bool :=
  r1.kind == RefKind.rvalue && r1.source.vc != ValueCategory.lvalue
    && r2.kind == RefKind.lvalue
    && !r1.implicitObjNoRefQual && !r2.implicitObjNoRefQual

/-- [over.ics.rank]/3.2: `s1` is a better standard conversion sequence than
`s2` for source operands `src1`, `src2` and parameter types `tgt1`, `tgt2`.
A sequence that binds a reference to a static member function's implicit
object parameter ([over.best.ics]/7) is compared only by rank; such
sequences are never distinguished by the same-rank rules. -/
def StdConvSeq.better (I : Implementation) (F : Facts) (src1 src2 : Operand)
    (tgt1 tgt2 : QualType) (s1 s2 : StdConvSeq) : Bool :=
  !s1.staticObj && !s2.staticObj &&
    (s1.subseqRule s2
      || (s1.rank == s2.rank && s1.sameRankRule F src1 src2 s2)
      || s1.rankRule s2
      || s1.qualRule I F src1 src2 tgt1 tgt2 s2
      || (match s1.ref, s2.ref with
        | some r1, some r2 => r1.compatRule F r2 || r1.sourceRule F r2
          || r1.functionRule F r2 || r1.rvalueRule r2
        | _, _ => false))

/-! ## User-defined conversion sequences -/

/-- [over.ics.rank]/2: `U1` is a better user-defined conversion sequence than
`U2` if they contain the same user-defined conversion function or constructor,
or initialize the same class in an aggregate initialization, and in either
case the second standard conversion sequence of `U1` is better than that of
`U2`. The sources of the second sequences are the results of the user-defined
conversions. -/
def UserConv.same (u1 u2 : UserConv) : Bool :=
  (u1.isCtor == u2.isCtor && u1.fn == u2.fn) || (u1.isCtor && u2.isCtor && u1.cls == u2.cls)

/-- The operand produced by a user-defined conversion, the source of the
second standard conversion sequence. -/
def UserConv.produces (u : UserConv) : Operand :=
  Operand.prvalue (u.result.getD (⟨CV.none, .class_ u.cls⟩))

/-- [over.ics.rank]/2 for user-defined sequences. -/
def betterUserDefined (I : Implementation) (F : Facts) (tgt1 tgt2 : QualType)
    (s1 : StdConvSeq) (u1 : UserConv) (s2' : StdConvSeq)
    (t1 : StdConvSeq) (u2 : UserConv) (t2' : StdConvSeq) : Bool :=
  u1.same u2 && s2'.better I F (u1.produces) (u2.produces) tgt1 tgt2 t2'

/-! ## Better conversion sequences -/

/-- [over.ics.rank]/1: `i1` is a better conversion sequence than `i2` for an
argument operand `src` and parameter types `tgt1`, `tgt2`.
* Standard conversion sequences are better than user-defined conversion
  sequences and than ellipsis conversion sequences ([over.ics.rank]/2).
* User-defined conversion sequences are better than ellipsis conversion
  sequences.
* Two standard sequences: [over.ics.rank]/3.2.
* Two user-defined sequences: [over.ics.rank]/2 (second bullet).
* Two list-initialization sequences: [over.ics.list].
* The ambiguous conversion sequence ([over.best.ics]/10) is treated as a
  user-defined conversion sequence; it is indistinguishable from any
  user-defined sequence and worse than any standard sequence.
* Any other pair is indistinguishable. -/
def ICS.better (I : Implementation) (F : Facts) (src : Operand) (tgt1 tgt2 : QualType) :
    ICS → ICS → Bool
  | .standard s1, .standard s2 => s1.better I F src src tgt1 tgt2 s2
  | .standard _, .userDefined _ _ _ => true
  | .standard _, .ellipsis => true
  | .standard _, .ambiguous => true
  | .userDefined a1 u1 b1, .userDefined a2 u2 b2 =>
      betterUserDefined I F tgt1 tgt2 a1 u1 b1 a2 u2 b2
  | .userDefined _ _ _, .ellipsis => true
  | .userDefined _ _ _, .ambiguous => false
  | .ambiguous, .ellipsis => true
  | .ambiguous, .userDefined _ _ _ => false
  | .list t1 i1, .list t2 i2 => t1.better t2 || (t1 == t2 && i1.better I F src tgt1 tgt2 i2)
  | _, _ => false

/-! ## Basic properties -/

theorem ICS.better_standard_userDefined (I : Implementation) (F : Facts) (src : Operand)
    (tgt1 tgt2 : QualType) (s : StdConvSeq) (a : StdConvSeq) (u : UserConv) (b : StdConvSeq) :
    (ICS.standard s).better I F src tgt1 tgt2 (.userDefined a u b) = true := by
  simp only [ICS.better]

theorem ICS.better_standard_ellipsis (I : Implementation) (F : Facts) (src : Operand)
    (tgt1 tgt2 : QualType) (s : StdConvSeq) :
    (ICS.standard s).better I F src tgt1 tgt2 .ellipsis = true := by
  simp only [ICS.better]

theorem ICS.better_userDefined_ellipsis (I : Implementation) (F : Facts) (src : Operand)
    (tgt1 tgt2 : QualType) (a : StdConvSeq) (u : UserConv) (b : StdConvSeq) :
    (ICS.userDefined a u b).better I F src tgt1 tgt2 .ellipsis = true := by
  simp only [ICS.better]

theorem ICS.better_ambiguous_ellipsis (I : Implementation) (F : Facts) (src : Operand)
    (tgt1 tgt2 : QualType) : ICS.ambiguous.better I F src tgt1 tgt2 .ellipsis = true := by
  simp only [ICS.better]

theorem ICS.better_not_ellipsis_standard (I : Implementation) (F : Facts) (src : Operand)
    (tgt1 tgt2 : QualType) (s : StdConvSeq) :
    ICS.ellipsis.better I F src tgt1 tgt2 (ICS.standard s) = false := by
  simp only [ICS.better]

theorem Facts.hierBetter_irrefl (F : Facts) (v : EntityId) (t : Option EntityId) :
    F.hierBetter v v t t = false := by
  cases t <;> simp [Facts.hierBetter, F.derivedFrom_irrefl]

theorem StdConvSeq.subseqRule_irrefl (s : StdConvSeq) : s.subseqRule s = false := by
  simp [StdConvSeq.subseqRule]

theorem StdConvSeq.rankRule_irrefl (s : StdConvSeq) : s.rankRule s = false := by
  rw [StdConvSeq.rankRule]
  suffices ¬ (decide (s.rank < s.rank) = true) by simpa using this
  rw [decide_eq_true_eq]
  exact Rank.lt_irrefl _

/-- The hierarchy rule never distinguishes a conversion from itself. -/
theorem PromoConv.hierRule_irrefl (F : Facts) (c : PromoConv) (src : Operand) :
    c.hierRule F src c src = false := by
  cases hA : c.sourceClass src with
  | none => simp [PromoConv.hierRule, hA]
  | some v =>
      cases hB : c.targetClass with
      | none => simp [PromoConv.hierRule, hA, hB]
      | some t =>
          simp only [PromoConv.hierRule, hA, hB]
          exact F.hierBetter_irrefl v t

theorem StdConvSeq.sameRankRule_irrefl (F : Facts) (src : Operand) (s : StdConvSeq) :
    s.sameRankRule F src src s = false := by
  rcases s with ⟨lt, pc, qa, ref, staticObj⟩
  cases pc with
  | none => rfl
  | some c =>
      cases c <;> cases h : src.ty.ty <;>
        simp only [StdConvSeq.sameRankRule] <;> rw [h] <;>
        simp [PromoConv.boolRule, PromoConv.enumRule, PromoConv.fpRule,
          PromoConv.hierRule_irrefl F _ src]

theorem StdConvSeq.qualRule_irrefl (I : Implementation) (F : Facts) (src : Operand)
    (tgt : QualType) (s : StdConvSeq) : s.qualRule I F src src tgt tgt s = false := by
  simp only [StdConvSeq.qualRule]
  cases h : s.yield I F src tgt with
  | none => simp
  | some t => simp

/-- The reference-binding rules never distinguish a binding from itself. -/
theorem RefBinding.rules_irrefl (F : Facts) (r : RefBinding) :
    (r.compatRule F r || r.sourceRule F r || r.functionRule F r || r.rvalueRule r) = false := by
  simp only [RefBinding.compatRule, RefBinding.sourceRule, RefBinding.functionRule,
    RefBinding.rvalueRule]
  cases r.kind <;> cases h : r.source.ty.ty <;>
    cases h2 : r.referent <;> simp [F.hierBetter_irrefl] <;> assumption

/-- [over.ics.rank]/3.2: no standard conversion sequence is better than itself. -/
theorem StdConvSeq.better_irrefl (I : Implementation) (F : Facts) (src : Operand)
    (tgt : QualType) (s : StdConvSeq) : s.better I F src src tgt tgt s = false := by
  simp only [StdConvSeq.better]
  cases s.ref with
  | none =>
      simp [s.subseqRule_irrefl, s.rankRule_irrefl, s.sameRankRule_irrefl,
        s.qualRule_irrefl I F src tgt]
  | some r =>
      simp [s.subseqRule_irrefl, s.rankRule_irrefl, s.sameRankRule_irrefl,
        s.qualRule_irrefl I F src tgt, r.rules_irrefl]

theorem ListTarget.better_irrefl (t : ListTarget) : t.better t = false := by
  cases t with
  | array _ n => cases n <;> simp [ListTarget.better]
  | _ => simp [ListTarget.better]

/-- The better relation of [over.ics.rank]/1 is never reflexive. -/
theorem ICS.better_irrefl (I : Implementation) (F : Facts) (src : Operand) :
    ∀ (tgt : QualType) (i : ICS), i.better I F src tgt tgt i = false := by
  intro tgt i
  induction i with
  | standard s => exact s.better_irrefl I F src tgt
  | userDefined a u b =>
      simp only [ICS.better, betterUserDefined]
      rw [b.better_irrefl I F (UserConv.produces u) tgt, Bool.and_false]
  | ellipsis => rfl
  | ambiguous => rfl
  | list t i ih =>
      simp only [ICS.better, Bool.or_eq_false_iff, t.better_irrefl, Bool.and_eq_false_iff]
      exact ⟨by simp, Or.inr ih⟩

/-- A standard conversion sequence of lower rank is better, provided neither
sequence is a static-object-parameter binding. -/
theorem StdConvSeq.better_of_rank_lt (I : Implementation) (F : Facts) (src1 src2 : Operand)
    (tgt1 tgt2 : QualType) (s1 s2 : StdConvSeq) (h : s1.rank < s2.rank)
    (h1 : s1.staticObj = false) (h2 : s2.staticObj = false) :
    s1.better I F src1 src2 tgt1 tgt2 s2 = true := by
  simp only [StdConvSeq.better, h1, h2, Bool.not_false, Bool.true_and, StdConvSeq.rankRule,
    decide_eq_true h]
  simp

/-! ## Examples of [over.ics.rank] -/

-- The examples use a hierarchy `A ← B ← C` and the floating-point ranks of a
-- typical implementation.
def exFacts : Facts :=
  { derivedFrom := fun d b => b.id < d.id
    , underlying := fun _ => none
    , fpRank := fun f => match f with
      | .float | .extFloat 32 => 1
      | .double | .extFloat 64 => 2
      | .longDouble => 3
      | _ => 0
    , fpSubrank := fun f => match f with
      | .float => 0
      | .extFloat 32 => 1
      | _ => 0
    , derivedFrom_irrefl := fun d => by simp [Nat.lt_irrefl]
    , derivedFrom_trans := by
        intro a b c h1 h2
        simp only [decide_eq_true_eq] at h1 h2 ⊢
        omega }

/-- An implementation with the usual widths. -/
def exImpl : Implementation :=
  { charBit := 8, charBit_ge := by omega, width := fun _ => 64, charIsSigned := true, wcharIsSigned := true
  , width_schar := by omega, width_short := by omega, width_int := by omega, width_long := by omega
  , width_llong := by omega, width_mono := ⟨by omega, by omega, by omega, by omega⟩
  , width_unsigned := fun t => by cases t <;> rfl }

-- `int f(A*); int f(B*); C* pc; f(pc);` calls `f(B*)` ([over.ics.rank]/3.2,
-- class hierarchy rules): `C*` to `B*` is better than `C*` to `A*`.
#guard ({ pc := some (.pointer (.unqual (.class_ ⟨2⟩))) } : StdConvSeq).better exImpl exFacts
  (Operand.lvalue (.unqual (.pointer (.unqual (.class_ ⟨3⟩))))) (Operand.lvalue (.unqual (.pointer (.unqual (.class_ ⟨3⟩)))))
  (.unqual (.pointer (.unqual (.class_ ⟨2⟩)))) (.unqual (.pointer (.unqual (.class_ ⟨1⟩))))
  { pc := some (.pointer (.unqual (.class_ ⟨1⟩))) }
#guard !({ pc := some (.pointer (.unqual (.class_ ⟨1⟩))) } : StdConvSeq).better exImpl exFacts
  (Operand.lvalue (.unqual (.pointer (.unqual (.class_ ⟨3⟩))))) (Operand.lvalue (.unqual (.pointer (.unqual (.class_ ⟨3⟩)))))
  (.unqual (.pointer (.unqual (.class_ ⟨1⟩)))) (.unqual (.pointer (.unqual (.class_ ⟨2⟩))))
  { pc := some (.pointer (.unqual (.class_ ⟨2⟩))) }
-- `B*` to `A*` is better than `B*` to `void*`.
#guard exFacts.hierBetter ⟨2⟩ ⟨2⟩ (some ⟨1⟩) none
#guard !exFacts.hierBetter ⟨2⟩ ⟨2⟩ none (some ⟨1⟩)
-- `A*` to `void*` is better than `B*` to `void*`.
#guard exFacts.hierBetter ⟨1⟩ ⟨2⟩ none none
-- `int f(int&); int f(const int&); int i; f(i);` calls `f(int&)`:
-- `int` is reference-compatible with `const int`.
-- `const int` is reference-compatible with `int`.
#guard refCompatible exFacts (.mk CV.c (.fundamental .int)) (.unqual (.fundamental .int))
#guard !refCompatible exFacts (.unqual (.fundamental .int)) (.mk CV.c (.fundamental .int))
#guard RefBinding.compatRule exFacts
  { kind := .lvalue, referent := .fundamental .int, cv := CV.none, direct := true,
    rank := .exactMatch, source := Operand.lvalue (.unqual (.fundamental .int)) }
  { kind := .lvalue, referent := .fundamental .int, cv := CV.c, direct := true,
    rank := .exactMatch, source := Operand.lvalue (.unqual (.fundamental .int)) }
-- `int g(const int&); int g(int); g(i)` is ambiguous: a reference binding to
-- `const int` and the identity conversion are indistinguishable.
def exConstIntRef : StdConvSeq :=
  ⟨none, none, none, some ⟨.lvalue, .fundamental .int, CV.c, true, .exactMatch,
    Operand.lvalue (QualType.unqual (CppType.fundamental Fundamental.int)), false⟩, false⟩
#guard !exConstIntRef.better
  exImpl exFacts (Operand.lvalue (.unqual (.fundamental .int))) (Operand.lvalue (.unqual (.fundamental .int)))
  (.unqual (.reference .lvalue (.mk CV.c (.fundamental .int)))) (.unqual (.fundamental .int)) StdConvSeq.identity
-- Promoting a fixed enumeration to its underlying type is better than
-- promoting it to the promoted underlying type.
#guard PromoConv.enumRule (.enumPromotion false) (.enumPromotion true)
#guard !PromoConv.enumRule (.enumPromotion true) (.enumPromotion false)
-- `int f(std::float32_t); int f(long long); float x; f(x);` calls
-- `f(std::float32_t)` where `float` and `std::float32_t` have equal ranks.
#guard PromoConv.fpRule exFacts .float (.floatingPoint (.extFloat 32)) (.floatingIntegral .longLong)
-- With `std::float16_t y`, `f(y)` is ambiguous: no equal conversion rank.
#guard !PromoConv.fpRule exFacts (.extFloat 16) (.floatingPoint (.extFloat 32)) (.floatingIntegral .longLong)
-- A conversion to `bool` is worse than any other conversion of the same rank.
#guard PromoConv.boolRule (.integral .int) .boolean
#guard !PromoConv.boolRule .boolean (.integral .int)
-- `int i = f(a);` with `A::operator short()`: `short` to `int` (a promotion)
-- is better than `short` to `float` (a conversion).
def exShortOp : UserConv :=
  ⟨0, false, false, .unqual (.class_ ⟨7⟩), ⟨7⟩, some (.unqual (.fundamental .short))⟩
#guard betterUserDefined exImpl exFacts (.unqual (.fundamental .int)) (.unqual (.fundamental .float))
  StdConvSeq.identity exShortOp { pc := some .integralPromotion }
  StdConvSeq.identity exShortOp { pc := some (.floatingPoint .float) }
-- Standard sequences beat user-defined and ellipsis sequences.
#guard (ICS.standard .identity).better exImpl exFacts (Operand.prvalue (.unqual (.fundamental .int)))
  (.unqual (.fundamental .int)) (.unqual (.fundamental .int)) ICS.ellipsis
#guard ICS.ambiguous.better exImpl exFacts (Operand.prvalue (.unqual (.fundamental .int)))
  (.unqual (.fundamental .int)) (.unqual (.fundamental .int)) ICS.ellipsis

end CppStd.Overloading.Part02

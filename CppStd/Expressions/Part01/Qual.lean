import CppStd.Expressions.Part01.DecEq

/-!
# [conv.qual] Qualification conversions

Qualification-decompositions of a type, similar types, and the
qualification-combined type of two types ([conv.qual]/1–/5).
-/

namespace CppStd.Expressions.Part01

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## cv-qualifier algebra ([basic.type.qualifier]) -/

theorem CV.union_comm (a b : CV) : a.union b = b.union a := by
  rcases a with ⟨ac, av⟩; rcases b with ⟨bc, bv⟩; cases ac <;> cases av <;> cases bc <;> cases bv <;> simp [CV.union]

theorem CV.union_assoc (a b c : CV) : (a.union b).union c = a.union (b.union c) := by
  rcases a with ⟨ac, av⟩; rcases b with ⟨bc, bv⟩; rcases c with ⟨cc, cv⟩
  cases ac <;> cases av <;> cases bc <;> cases bv <;> cases cc <;> cases cv <;> simp [CV.union]

theorem CV.union_idem (a : CV) : a.union a = a := by
  rcases a with ⟨ac, av⟩; cases ac <;> cases av <;> simp [CV.union]

theorem CV.union_absorb (a b : CV) : (a.union b).union b = a.union b := by
  rcases a with ⟨ac, av⟩; rcases b with ⟨bc, bv⟩
  cases ac <;> cases av <;> cases bc <;> cases bv <;> simp [CV.union]

theorem CV.union_empty (a : CV) : CV.none.union a = a := by
  rcases a with ⟨ac, av⟩; cases ac <;> cases av <;> simp [CV.union, CV.none]

theorem CV.union_empty_right (a : CV) : a.union CV.none = a := by
  rcases a with ⟨ac, av⟩; cases ac <;> cases av <;> simp [CV.union, CV.none]

theorem CV.le_union_left (a b : CV) : a ≤ a.union b := by
  rcases a with ⟨ac, av⟩; rcases b with ⟨bc, bv⟩; cases ac <;> cases av <;> cases bc <;> cases bv <;> simp [CV.union] <;> decide

theorem CV.le_union_right (a b : CV) : b ≤ a.union b := by
  rcases a with ⟨ac, av⟩; rcases b with ⟨bc, bv⟩; cases ac <;> cases av <;> cases bc <;> cases bv <;> simp [CV.union] <;> decide

theorem CV.union_le {a b c : CV} (h₁ : a ≤ c) (h₂ : b ≤ c) : a.union b ≤ c := by
  rcases a with ⟨ac, av⟩; rcases b with ⟨bc, bv⟩; rcases c with ⟨cc, cv⟩
  revert h₁ h₂
  cases ac <;> cases av <;> cases bc <;> cases bv <;> cases cc <;> cases cv <;>
    simp only [CV.union, LE.le] <;> decide

/-- `a ∪ b = b` iff `a ≤ b`. -/
theorem CV.union_eq_right_iff (a b : CV) : a.union b = b ↔ a ≤ b := by
  rcases a with ⟨ac, av⟩; rcases b with ⟨bc, bv⟩; cases ac <;> cases av <;> cases bc <;> cases bv <;> simp [CV.union] <;> decide

/-- `a ∪ b = a` iff `b ≤ a`. -/
theorem CV.union_eq_left_iff (a b : CV) : a.union b = a ↔ b ≤ a := by
  rw [CV.union_comm, CV.union_eq_right_iff]

/-! ## [conv.qual]/1: qualification-decompositions -/

/-- A component `P_i` of a qualification-decomposition: ``pointer to'',
``pointer to member of class `C_i` of type'', ``array of `N_i`'' or ``array of
unknown bound of''. -/
inductive DecompPart where
  /-- ``pointer to'' ([dcl.ptr]). -/
  | ptr
  /-- ``pointer to member of class `C` of type'' ([dcl.mptr]). -/
  | mptr (c : EntityId)
  /-- ``array of `N`'' (`some N`) or ``array of unknown bound of'' (`none`)
  ([dcl.array]). -/
  | arr (bound : Option Nat)
  deriving Repr, DecidableEq

/-- The terminal ``cv_n U'' of a qualification-decomposition. -/
structure DecompEnd where
  cv : CV
  /-- The type denoted by `U`. -/
  u : CppType
  deriving DecidableEq

/-- A qualification-decomposition ([conv.qual]/1): ``cv0 P0 cv1 P1 ... cv_(n-1)
P_(n-1) cv_n U''. `more cv p rest` is ``cv P rest''. -/
inductive Decomp where
  /-- ``cv U''. -/
  | terminal (e : DecompEnd)
  /-- ``cv P rest''. -/
  | more (cv : CV) (p : DecompPart) (rest : Decomp)
  deriving DecidableEq

/-- A `P_i` is ``array of unknown bound of''. -/
def DecompPart.isUnknownArray (p : DecompPart) : Bool :=
  match p with | .arr none => true | _ => false

/-- A `P_i` is an array (of known or unknown bound). -/
def DecompPart.isArray (p : DecompPart) : Bool :=
  match p with | .arr _ => true | _ => false

/-- Corresponding `P_i` components of similar types ([conv.qual]/2): the same,
or one ``array of N'' and the other ``array of unknown bound of''. -/
def DecompPart.similar (p1 p2 : DecompPart) : Bool :=
  p1 == p2 || (p1.isArray && p2.isArray)

/-- Corresponding components `P^3_i` of a qualification-combined type
([conv.qual]/3): ``array of unknown bound of'' if either is, otherwise `P^1_i`. -/
def DecompPart.combined (p1 p2 : DecompPart) : Option DecompPart :=
  if p1.isArray && p2.isArray then
    some (if p1.isUnknownArray || p2.isUnknownArray then .arr none else p1)
  else if p1 == p2 then some p1
  else none

/-- The type denoted by a qualification-decomposition. -/
def recompose : Decomp → QualType
  | .terminal e => .mk e.cv e.u
  | .more cv .ptr r => .mk cv (.pointer (recompose r))
  | .more cv (.mptr c) r => .mk cv (.memberPointer c (recompose r))
  | .more cv (.arr b) r => .mk cv (.array (recompose r) b)

namespace Decomp

/-- The number `n` of `P_i` components. -/
def length : Decomp → Nat
  | .terminal _ => 0
  | .more _ _ r => r.length + 1

/-- Outermost qualifier `cv_0` of a decomposition (the terminal qualifier when
there are no `P_i`). -/
def cv0 : Decomp → CV
  | .terminal e => e.cv
  | .more cv _ _ => cv

/-- The type `U` at the end of the decomposition. -/
def u : Decomp → CppType
  | .terminal e => e.u
  | .more _ _ r => r.u

/-- Canonical form: for an array component, the element's qualifiers are
included in the array's own ([conv.qual]/1, last sentence). -/
def isCanon : Decomp → Bool
  | .terminal _ => true
  | .more cv (.arr _) r => (r.cv0 ≤ cv) && r.isCanon
  | .more _ _ r => r.isCanon

/-- The prefix of a decomposition with `n` components; the terminal type `U`
is then the compound type denoted by the rest. -/
def take : Nat → Decomp → Decomp
  | 0, d => .terminal ⟨d.cv0, (recompose d).ty⟩
  | _ + 1, .terminal e => .terminal e
  | n + 1, .more cv p r => .more cv p (r.take n)

/-- Two decompositions have the same shape: same `n`, corresponding `P_i`
components the same or one of them of unknown bound, and the same `U`
([conv.qual]/2). -/
def sameShape : Decomp → Decomp → Bool
  | .terminal e1, .terminal e2 => e1.u == e2.u
  | .more _ p1 r1, .more _ p2 r2 => p1.similar p2 && r1.sameShape r2
  | _, _ => false

end Decomp

/-- The maximal qualification-decomposition of a (possibly cv-qualified) type
([conv.qual]/1). For an array, the element's qualifiers are also taken as the
array's qualifiers. -/
def decompose : QualType → Decomp
  | .mk cv (.pointer p) => .more cv .ptr (decompose p)
  | .mk cv (.memberPointer c m) => .more cv (.mptr c) (decompose m)
  | .mk cv (.array e b) => .more (cv.union (decompose e).cv0) (.arr b) (decompose e)
  | .mk cv u => .terminal ⟨cv, u⟩

/-- Canonical form of a type: every array type carries its element's
qualifiers, as the maximal decomposition prescribes. -/
def canon : QualType → QualType
  | .mk cv (.pointer p) => .mk cv (.pointer (canon p))
  | .mk cv (.memberPointer c m) => .mk cv (.memberPointer c (canon m))
  | .mk cv (.array e b) => .mk (cv.union (canon e).cv) (.array (canon e) b)
  | t => t

/-- The outermost qualifier of the canonical form of a type is that of its
maximal decomposition. -/
theorem canon_cv (t : QualType) : (canon t).cv = (decompose t).cv0 := by
  fun_induction decompose t with
  | case1 cv p ih => rfl
  | case2 cv c m ih => rfl
  | case3 cv e b ih => simp only [decompose, canon, ih]; rfl
  | case4 cv u => cases u <;> simp_all <;> rfl

/-- Recomposing the maximal decomposition of a type gives its canonical form
([conv.qual]/1: the type is ``cv0 P0 cv1 P1 ... cv_n U''). -/
theorem recompose_decompose (t : QualType) : recompose (decompose t) = canon t := by
  fun_induction decompose t with
  | case1 cv p ih => simp only [decompose, recompose, canon, ih]
  | case2 cv c m ih => simp only [decompose, recompose, canon, ih]
  | case3 cv e b ih => simp only [decompose, recompose, canon, canon_cv, ih]
  | case4 cv u => cases u <;> simp_all <;> rfl

/-- The canonical form of a type is canonical. -/
theorem canon_idem (t : QualType) : canon (canon t) = canon t := by
  fun_induction decompose t with
  | case1 cv p ih => simp only [canon, ih]
  | case2 cv c m ih => simp only [canon, ih]
  | case3 cv e b ih => simp only [canon, ih, canon_cv, CV.union_absorb]
  | case4 cv u => cases u <;> simp_all <;> rfl

/-- The maximal decomposition of a type is canonical. -/
theorem decompose_isCanon (t : QualType) : (decompose t).isCanon = true := by
  fun_induction decompose t with
  | case1 cv p ih => simp only [decompose, Decomp.isCanon, ih]
  | case2 cv c m ih => simp only [decompose, Decomp.isCanon, ih]
  | case3 cv e b ih =>
      simp only [decompose, Decomp.isCanon, ih, Bool.and_true, decide_eq_true_iff]
      exact CV.le_union_right _ _
  | case4 cv u => trivial

/-- A decomposition is maximal when its terminal `U` is not itself a
pointer, pointer-to-member or array type, and so are all its rests. -/
def Decomp.isMax : Decomp → Bool
  | .terminal e => !(e.u.isPointer || e.u.isMemberPointer || e.u.isArray)
  | .more _ _ r => r.isMax

/-- Decomposing the canonical form of a type gives its maximal decomposition. -/
theorem decompose_canon (t : QualType) : decompose (canon t) = decompose t := by
  fun_induction decompose t with
  | case1 cv p ih => simp only [decompose, canon, ih]
  | case2 cv c m ih => simp only [decompose, canon, ih]
  | case3 cv e b ih => simp only [decompose, canon, ih, canon_cv, CV.union_absorb]
  | case4 cv u => cases u <;> simp_all <;> rfl

/-- Decomposing the type denoted by a maximal canonical decomposition gives
back the decomposition. -/
theorem decompose_recompose (d : Decomp) (h : d.isCanon = true) (hm : d.isMax = true) :
    decompose (recompose d) = d := by
  induction d with
  | terminal e =>
      rcases e with ⟨ec, u⟩
      cases u <;>
        simp_all [recompose, decompose, Decomp.isMax, CppType.isPointer, CppType.isMemberPointer,
          CppType.isArray]
  | more cv p r ih =>
      cases p with
      | ptr =>
          simp only [recompose, decompose, Decomp.isCanon, Decomp.isMax] at *
          rw [ih h hm]
      | mptr c =>
          simp only [recompose, decompose, Decomp.isCanon, Decomp.isMax] at *
          rw [ih h hm]
      | arr b =>
          have h1 : r.cv0 ≤ cv := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
          have h2 : r.isCanon = true := (Bool.and_eq_true _ _).mp h |>.2
          have hm' := hm
          simp only [Decomp.isMax] at hm'
          have hm2 : r.isMax = true := hm'
          simp only [recompose, decompose, Decomp.isMax]
          rw [ih h2 hm2, (CV.union_eq_left_iff _ _).mpr h1]

/-- The maximal decomposition of a type is maximal. -/
theorem decompose_isMax (t : QualType) : (decompose t).isMax = true := by
  fun_induction decompose t with
  | case1 cv p ih => simp only [decompose, Decomp.isMax, ih]
  | case2 cv c m ih => simp only [decompose, Decomp.isMax, ih]
  | case3 cv e b ih => simp only [decompose, Decomp.isMax, ih]
  | case4 cv u =>
      cases u <;>
        simp_all [decompose, Decomp.isMax, CppType.isPointer, CppType.isMemberPointer, CppType.isArray]

/-- The outermost qualifier of a prefix is that of the decomposition. -/
theorem Decomp.cv0_take (d : Decomp) (n : Nat) : (d.take n).cv0 = d.cv0 := by
  cases d with
  | terminal e => cases n <;> rfl
  | more cv p r => cases n <;> rfl

/-- A prefix of a canonical decomposition is canonical. -/
theorem Decomp.isCanon_take {d : Decomp} (h : d.isCanon = true) (n : Nat) :
    (d.take n).isCanon = true := by
  induction n generalizing d with
  | zero => cases d <;> trivial
  | succ n ih =>
      cases d with
      | terminal e => trivial
      | more cv p r =>
          cases p with
          | ptr => simpa [Decomp.take, Decomp.isCanon] using ih (d := r) h
          | mptr c => simpa [Decomp.take, Decomp.isCanon] using ih (d := r) h
          | arr b =>
              have h' := h
              simp only [Decomp.isCanon] at h'
              simp only [Decomp.take, Decomp.isCanon, ih (d := r) ((Bool.and_eq_true _ _).mp h').2,
                Bool.and_true, Decomp.cv0_take]
              exact decide_eq_true (of_decide_eq_true ((Bool.and_eq_true _ _).mp h').1)

/-! ### All decompositions of a type (the example of [conv.qual]/1) -/

/-- `d` is a qualification-decomposition of `t` ([conv.qual]/1): `t` is
``cv0 P0 cv1 P1 ... cv_(n-1) P_(n-1) cv_n U'' for the components of `d`. The
terminal `U` may itself be a compound type, so a type has one decomposition
per prefix of its maximal decomposition. For an array component, the
element's qualifiers are included in the array's ([conv.qual]/1). -/
inductive IsDecompOf : QualType → Decomp → Prop where
  /-- ``cv U''. -/
  | terminal (cv : CV) (u : CppType) : IsDecompOf (.mk cv u) (.terminal ⟨cv, u⟩)
  /-- ``cv pointer to rest''. -/
  | ptr (cv : CV) {p r} : IsDecompOf p r → IsDecompOf (.mk cv (.pointer p)) (.more cv .ptr r)
  /-- ``cv pointer to member of C of type rest''. -/
  | mptr (cv : CV) (c : EntityId) {m r} : IsDecompOf m r →
      IsDecompOf (.mk cv (.memberPointer c m)) (.more cv (.mptr c) r)
  /-- ``cv array of N of rest'', where the element's qualifiers `cv_1` are also
  taken as the array's `cv_0`. -/
  | arr (cv : CV) (b : Option Nat) {e r} (hcv : r.cv0 ≤ cv) : IsDecompOf e r →
      IsDecompOf (.mk cv (.array e b)) (.more cv (.arr b) r)

/-- A decomposition is canonical, being a prefix of a canonical one. -/
theorem IsDecompOf.isCanon {t : QualType} {d : Decomp} (h : IsDecompOf t d) : d.isCanon = true := by
  induction h with
  | terminal cv u => trivial
  | ptr cv h ih => simpa [Decomp.isCanon] using ih
  | mptr cv c h ih => simpa [Decomp.isCanon] using ih
  | arr cv b hcv h ih => simp [Decomp.isCanon, ih, decide_eq_true_iff.mpr hcv]

/-- A decomposition denotes its type. -/
theorem IsDecompOf.recompose_eq {t : QualType} {d : Decomp} (h : IsDecompOf t d) : recompose d = t := by
  induction h with
  | terminal cv u => rfl
  | ptr cv h ih => simp only [recompose, ih]
  | mptr cv c h ih => simp only [recompose, ih]
  | arr cv b hcv h ih => simp only [recompose, ih]

/-- Any prefix of a canonical decomposition `d` is a decomposition of the type
that `d` denotes. -/
theorem isDecompOf_recompose_take (d : Decomp) (h : d.isCanon = true) (n : Nat) :
    IsDecompOf (recompose d) (d.take n) := by
  induction n generalizing d with
  | zero =>
      rcases d with _ | ⟨cv, p, r⟩
      · simp only [recompose, Decomp.take, Decomp.cv0]
        exact IsDecompOf.terminal _ _
      · cases p <;>
          simp only [recompose, Decomp.take, Decomp.cv0] <;>
          exact IsDecompOf.terminal _ _
  | succ n ih =>
      rcases d with _ | ⟨cv, p, r⟩
      · simp only [recompose, Decomp.take, Decomp.cv0]
        exact IsDecompOf.terminal _ _
      · rcases p with _ | ⟨c⟩ | ⟨b⟩
        · exact IsDecompOf.ptr cv (ih r (by simpa [Decomp.isCanon] using h))
        · exact IsDecompOf.mptr cv c (ih r (by simpa [Decomp.isCanon] using h))
        · simp only [Decomp.isCanon] at h
          have h1 : r.cv0 ≤ cv := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
          have h2 : r.isCanon = true := (Bool.and_eq_true _ _).mp h |>.2
          refine IsDecompOf.arr cv _ ?_ (ih r h2)
          rw [Decomp.cv0_take]
          exact h1

/-- Taking at least the full length changes nothing. -/
theorem Decomp.take_all (d : Decomp) : d.take d.length = d := by
  induction d with
  | terminal e => rfl
  | more cv p r ih => simp only [Decomp.take, Decomp.length, ih]

/-- The length of a prefix. -/
theorem Decomp.length_take (d : Decomp) (n : Nat) (h : n ≤ d.length) : (d.take n).length = n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
      cases d with
      | terminal e => cases h
      | more cv p r =>
          simp only [Decomp.take, Decomp.length]
          rw [ih (d := r) (Nat.le_of_succ_le_succ h)]

/-- Every type has at least its maximal decomposition, of its canonical form;
of the type itself when the type is canonical. -/
theorem decompose_isDecompOf (t : QualType) : IsDecompOf (canon t) (decompose t) := by
  have h := isDecompOf_recompose_take (decompose t) (decompose_isCanon t) (decompose t).length
  rw [Decomp.take_all] at h
  rw [← recompose_decompose]
  exact h

/-- Any prefix of the maximal decomposition of a type is a decomposition of the
type's canonical form. -/
theorem take_isDecompOf (t : QualType) (n : Nat) : IsDecompOf (canon t) ((decompose t).take n) := by
  rw [← recompose_decompose]
  exact isDecompOf_recompose_take _ (decompose_isCanon _) _

/-- Every decomposition of a type has at most the length of the maximal one. -/
theorem IsDecompOf.length_le {t : QualType} {d : Decomp} (h : IsDecompOf t d) :
    d.length ≤ (decompose t).length := by
  induction h with
  | terminal cv u => cases u <;> simp [decompose, Decomp.length]
  | ptr cv h ih => exact Nat.succ_le_succ ih
  | mptr cv c h ih => exact Nat.succ_le_succ ih
  | arr cv b hcv h ih => exact Nat.succ_le_succ ih

/-- The number of components common to the maximal decompositions of two
types. -/
def commonLength (t1 t2 : QualType) : Nat := min (decompose t1).length (decompose t2).length

theorem DecompPart.similar_symm {p1 p2 : DecompPart} (h : p1.similar p2 = true) : p2.similar p1 = true := by
  cases p1 <;> cases p2 <;> simp_all [DecompPart.similar, DecompPart.isArray, beq_iff_eq]

theorem Decomp.sameShape_symm : ∀ {d1 d2 : Decomp}, d1.sameShape d2 = true → d2.sameShape d1 = true
  | .terminal e1, .terminal e2, h => by
      simp only [Decomp.sameShape, beq_iff_eq] at *
      exact h.symm
  | .more _ p1 r1, .more _ p2 r2, h => by
      simp only [Decomp.sameShape, Bool.and_eq_true] at *
      exact ⟨DecompPart.similar_symm h.1, sameShape_symm h.2⟩
  | .terminal _, .more _ _ _, h => by simp [Decomp.sameShape] at h
  | .more _ _ _, .terminal _, h => by simp [Decomp.sameShape] at h

theorem DecompPart.similar_trans {p1 p2 p3 : DecompPart} (h12 : p1.similar p2 = true)
    (h23 : p2.similar p3 = true) : p1.similar p3 = true := by
  cases p1 <;> cases p2 <;> cases p3 <;>
    simp_all [DecompPart.similar, DecompPart.isArray, beq_iff_eq]

theorem Decomp.sameShape_trans : ∀ {d1 d2 d3 : Decomp}, d1.sameShape d2 = true →
    d2.sameShape d3 = true → d1.sameShape d3 = true
  | .terminal e1, .terminal e2, .terminal e3, h12, h23 => by
      simp only [Decomp.sameShape, beq_iff_eq] at *
      rw [h12, h23]
  | .more _ p1 r1, .more _ p2 r2, .more _ p3 r3, h12, h23 => by
      simp only [Decomp.sameShape, Bool.and_eq_true] at *
      exact ⟨DecompPart.similar_trans h12.1 h23.1, sameShape_trans h12.2 h23.2⟩
  | .terminal _, .terminal _, .more _ _ _, _, h => by simp [Decomp.sameShape] at h
  | .terminal _, .more _ _ _, _, h, _ => by simp [Decomp.sameShape] at h
  | .more _ _ _, .terminal _, _, h, _ => by simp [Decomp.sameShape] at h
  | .more _ _ _, .more _ _ _, .terminal _, _, h => by simp [Decomp.sameShape] at h

/-! ## [conv.qual]/2: similar types -/

/-- Two types have matching qualification-decompositions with `n` components
when the prefixes of their maximal decompositions with `n` components have the
same shape. -/
def QualType.similarN (n : Nat) (t1 t2 : QualType) : Prop :=
    ((decompose t1).take n).sameShape ((decompose t2).take n) = true

/-- [conv.qual]/2: two types are *similar* if they have
qualification-decompositions with the same `n` such that corresponding `P_i`
components are the same or one is ``array of N'' and the other ``array of
unknown bound of'', and the types denoted by `U` are the same. -/
def QualType.similar (t1 t2 : QualType) : Prop := ∃ n, QualType.similarN n t1 t2

/-- Similarity is witnessed by prefixes of the maximal decompositions, which are
decompositions of the canonical forms. -/
theorem similarN_witness {n : Nat} {t1 t2 : QualType} (h : QualType.similarN n t1 t2)
    (hn1 : n ≤ (decompose t1).length) (hn2 : n ≤ (decompose t2).length) :
    ∃ d1 d2 : Decomp, IsDecompOf (canon t1) d1 ∧ IsDecompOf (canon t2) d2 ∧
      d1.length = d2.length ∧ d1.sameShape d2 = true :=
  ⟨_, _, take_isDecompOf _ _, take_isDecompOf _ _,
    by simp only [Decomp.length_take _ _ hn1, Decomp.length_take _ _ hn2], h⟩

/-- [conv.qual]/2, converse for canonical types: matching decompositions of two
canonical types with the same `n` make the types similar. -/
theorem similar_of_isDecompOf {t1 t2 : QualType} (hc1 : canon t1 = t1) (hc2 : canon t2 = t2)
    {d1 d2 : Decomp} (h1 : IsDecompOf t1 d1) (h2 : IsDecompOf t2 d2)
    (hl : d1.length = d2.length) (hs : d1.sameShape d2 = true) : QualType.similar t1 t2 := by
  have canon_ptr : ∀ {cv : CV} {p : QualType},
      canon (QualType.mk cv (CppType.pointer p)) = QualType.mk cv (CppType.pointer p) →
      canon p = p := by intro cv p hc; injection hc with _ hp; injection hp with hp <;> exact hp
  have canon_mptr : ∀ {cv : CV} {c : EntityId} {m : QualType},
      canon (QualType.mk cv (CppType.memberPointer c m)) = QualType.mk cv (CppType.memberPointer c m) →
      canon m = m := by intro cv c m hc; injection hc with _ hp; injection hp with hp <;> exact hp
  have canon_arr : ∀ {cv : CV} {e : QualType} {b : Option Nat},
      canon (QualType.mk cv (CppType.array e b)) = QualType.mk cv (CppType.array e b) →
      canon e = e := by intro cv e b hc; injection hc with _ hp; injection hp with hp <;> exact hp
  have key : ∀ {t : QualType} {d : Decomp} (hc : canon t = t) (h : IsDecompOf t d),
      ((decompose t).take d.length).sameShape d = true := by
    intro t d hc h
    induction h with
    | terminal cv u =>
        simp only [Decomp.sameShape, Decomp.length, Decomp.take, recompose, QualType.ty,
          Decomp.cv0, recompose_decompose, hc]
        exact beq_self_eq_true _
    | ptr cv h ih =>
        simp only [decompose, Decomp.take, Decomp.sameShape, DecompPart.similar,
          DecompPart.isArray, beq_self_eq_true, true_and]
        exact ih (canon_ptr hc)
    | mptr cv c h ih =>
        simp only [decompose, Decomp.take, Decomp.length, Decomp.sameShape, DecompPart.similar,
          DecompPart.isArray, beq_self_eq_true, true_and]
        exact ih (canon_mptr hc)
    | arr cv b hcv h ih =>
        simp only [decompose, Decomp.take, Decomp.length, Decomp.sameShape, DecompPart.similar,
          DecompPart.isArray, beq_self_eq_true, true_and]
        exact ih (canon_arr hc)
  refine ⟨d1.length, ?_⟩
  simp only [QualType.similarN, decompose_canon]
  exact Decomp.sameShape_trans (Decomp.sameShape_trans (key hc1 h1) hs)
    (Decomp.sameShape_symm (by rw [hl]; exact key hc2 h2))

/-- [conv.qual]/2: a type is similar to itself, at every length. -/
theorem Decomp.sameShape_take_refl (d : Decomp) (n : Nat) :
    (d.take n).sameShape (d.take n) = true := by
  induction n generalizing d with
  | zero => simp [Decomp.sameShape, Decomp.take]
  | succ n ih =>
      cases d with
      | terminal e => simp [Decomp.take, Decomp.sameShape]
      | more cv p r =>
          simp only [Decomp.take, Decomp.sameShape, Bool.and_eq_true, ih]
          cases p <;> simp [DecompPart.similar, DecompPart.isArray]

theorem QualType.similarN_refl (t : QualType) (n : Nat) : QualType.similarN n t t :=
  Decomp.sameShape_take_refl _ _

/-- [conv.qual]/2: a type is similar to itself. -/
theorem QualType.similar_refl (t : QualType) : QualType.similar t t := ⟨0, QualType.similarN_refl t 0⟩

/-- The shape check at the common length of the maximal decompositions: the
canonical candidate pair of decompositions with the same `n`. -/
def QualType.similarAtCommonLength (t1 t2 : QualType) : Bool :=
  ((decompose t1).take (commonLength t1 t2)).sameShape ((decompose t2).take (commonLength t1 t2))

/-- Matching at the common length makes the types similar. -/
theorem QualType.similar_of_commonLength {t1 t2 : QualType} (h : QualType.similarAtCommonLength t1 t2 = true) :
    QualType.similar t1 t2 := ⟨commonLength t1 t2, h⟩

/-- Similarity is symmetric. -/
theorem QualType.similar_symm {t1 t2 : QualType} (h : QualType.similar t1 t2) : QualType.similar t2 t1 := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have key : ∀ (n : Nat) (d1 d2 : Decomp), (d1.take n).sameShape (d2.take n) = true →
      (d2.take n).sameShape (d1.take n) = true := by
    intro n
    induction n with
    | zero => intro d1 d2 h; simp only [Decomp.take, Decomp.sameShape, beq_iff_eq] at *; exact h.symm
    | succ n ih =>
        intro d1 d2 h
        cases d1 with
        | terminal e1 =>
            cases d2 with
            | terminal e2 => simp only [Decomp.take, Decomp.sameShape, beq_iff_eq] at *; exact h.symm
            | more cv2 p2 r2 => simp [Decomp.take, Decomp.sameShape] at h
        | more cv1 p1 r1 =>
            cases d2 with
            | terminal e2 => simp [Decomp.take, Decomp.sameShape] at h
            | more cv2 p2 r2 =>
                simp only [Decomp.take, Decomp.sameShape, Bool.and_eq_true] at *
                exact ⟨DecompPart.similar_symm h.1, ih r1 r2 h.2⟩
  exact key n _ _ hn

/-! ## [conv.qual]/3: qualification-combined type -/

/-- Auxiliary result of combining two decompositions of the same shape: the
combined decomposition, and whether some `cv^3_i` or `P^3_i` below the current
level differs from both inputs (which adds `const` at the levels in between).
At the top level (`top = true`) no `const` is added, since only `cv^3_k` with
`0 < k` are augmented. -/
def combineAux (top : Bool) : Decomp → Decomp → Option (Decomp × Bool)
  | .terminal e1, .terminal e2 =>
      if e1.u = e2.u then some (.terminal ⟨e1.cv.union e2.cv, e1.u⟩, decide (e1.cv ≠ e2.cv))
      else none
  | .more cv1 p1 r1, .more cv2 p2 r2 =>
      match p1.combined p2 with
      | none => none
      | some p3 =>
          match combineAux false r1 r2 with
          | none => none
          | some (r3, flag) =>
              let cv3 := cv1.union cv2
              let changed := (cv3 ≠ cv1) || (cv3 ≠ cv2) || (p3 ≠ p1) || (p3 ≠ p2)
              some (.more (if flag && !top then cv3.union CV.c else cv3) p3 r3, changed || flag)
  | _, _ => none

/-- [conv.qual]/3: the qualification-combined type of two types is computed
from their decompositions with `commonLength` components (for similar types,
the common length is the largest `n` for which the decompositions can have the
same shape); `none` if they do not have the same shape. -/
def qualCombined (t1 t2 : QualType) : Option QualType :=
  (combineAux true ((decompose t1).take (commonLength t1 t2))
    ((decompose t2).take (commonLength t1 t2))).map (fun r => recompose r.1)

/-- [conv.qual]/3: a prvalue of type `t1` can be converted to type `t2` if the
qualification-combined type of `t1` and `t2` is `t2`. -/
def qualConvertible (t1 t2 : QualType) : Prop := qualCombined t1 t2 = some t2

/-! ## Examples and notes ([conv.qual]/1, /4, /5) -/

/-- The type `const int **`. -/
def constIntPtrPtr : QualType :=
  .mk CV.none (.pointer (.mk CV.none (.pointer (.mk CV.c (.fundamental .int)))))

/-- The type `int **`. -/
def intPtrPtr : QualType :=
  .mk CV.none (.pointer (.mk CV.none (.pointer (.mk CV.none (.fundamental .int)))))

/-- [conv.qual]/1 example: the type `const int **` has three
qualification-decompositions, with `U` being `int`, ``pointer to const int''
and ``pointer to pointer to const int''. -/
example : IsDecompOf constIntPtrPtr
    (Decomp.terminal ⟨CV.none, .pointer (.mk CV.none (.pointer (.mk CV.c (.fundamental .int))))⟩) :=
  IsDecompOf.terminal CV.none _
example : IsDecompOf constIntPtrPtr
    (Decomp.more CV.none .ptr (Decomp.terminal ⟨CV.none, .pointer (.mk CV.c (.fundamental .int))⟩)) :=
  IsDecompOf.ptr CV.none (IsDecompOf.terminal CV.none _)
example : IsDecompOf constIntPtrPtr
    (Decomp.more CV.none .ptr (Decomp.more CV.none .ptr (Decomp.terminal ⟨CV.c, .fundamental .int⟩))) :=
  IsDecompOf.ptr CV.none (IsDecompOf.ptr CV.none (IsDecompOf.terminal CV.c _))
#guard (decompose constIntPtrPtr ==
  Decomp.more CV.none .ptr (Decomp.more CV.none .ptr (Decomp.terminal ⟨CV.c, .fundamental .int⟩)))
#guard (decompose constIntPtrPtr).length == 2
#guard ((decompose constIntPtrPtr).take 1 ==
  Decomp.more CV.none .ptr (Decomp.terminal ⟨CV.none, .pointer (.mk CV.c (.fundamental .int))⟩))

/- [conv.qual]/3 (see [expr.type]/5): the qualification-combined type of
`int **` and `const int **` is ``pointer to const pointer to const int''. -/
#guard (qualCombined intPtrPtr constIntPtrPtr ==
  some (.mk CV.none (.pointer (.mk CV.c (.pointer (.mk CV.c (.fundamental .int)))))))

/- [conv.qual]/4 note: a `char **` cannot be converted to a `const char **`
(here, `int **` to `const int **`), since their qualification-combined type is
not `const int **`. -/
#guard (qualCombined intPtrPtr constIntPtrPtr != some constIntPtrPtr)

/-- [conv.qual]/4 note: a prvalue of type ``pointer to cv1 T'' can be converted
to ``pointer to cv2 T'' exactly if ``cv1 ≤ cv2'' (for non-compound `T`). -/
theorem qualConvertible_ptr_iff {T : CppType} (hT : ∀ cv, decompose (.mk cv T) = .terminal ⟨cv, T⟩)
    (cv1 cv2 : CV) :
    qualConvertible (.mk CV.none (.pointer (.mk cv1 T))) (.mk CV.none (.pointer (.mk cv2 T))) ↔
      cv1 ≤ cv2 := by
  have h1 : decompose (.mk CV.none (.pointer (.mk cv1 T))) =
      Decomp.more CV.none .ptr (Decomp.terminal ⟨cv1, T⟩) := by
    simp only [decompose, hT]
  have h2 : decompose (.mk CV.none (.pointer (.mk cv2 T))) =
      Decomp.more CV.none .ptr (Decomp.terminal ⟨cv2, T⟩) := by
    simp only [decompose, hT]
  have e1 : combineAux false (Decomp.terminal ⟨cv1, T⟩) (Decomp.terminal ⟨cv2, T⟩) =
      some (Decomp.terminal ⟨cv1.union cv2, T⟩, decide (cv1 ≠ cv2)) := by
    simp [combineAux]
  have hcomb : DecompPart.combined DecompPart.ptr DecompPart.ptr = some DecompPart.ptr := by
    simp [DecompPart.combined, DecompPart.isArray]
  have e2 : combineAux true (Decomp.more CV.none .ptr (Decomp.terminal ⟨cv1, T⟩))
      (Decomp.more CV.none .ptr (Decomp.terminal ⟨cv2, T⟩)) =
      some (Decomp.more CV.none .ptr (Decomp.terminal ⟨cv1.union cv2, T⟩), decide (cv1 ≠ cv2)) := by
    simp only [combineAux, hcomb, e1, Bool.true_and, Bool.or_true, ite_true, Option.bind_some]
    simp only [DecompPart.ptr, beq_self_eq_true, CV.union_idem, CV.union_empty, Bool.not_eq_true',
      decide_eq_true_eq, Bool.false_or, Bool.and_false, Bool.not_true, ite_false, CV.none]
    simp
  simp only [qualConvertible, qualCombined, commonLength, h1, h2, Decomp.length, Nat.min_self,
    Decomp.take, Decomp.cv0, QualType.ty, QualType.cv, e2, Option.map_some, Option.some.injEq,
    recompose, QualType.mk.injEq, CppType.pointer.injEq, DecompEnd.mk.injEq, CV.union_empty]
  constructor
  · intro h
    exact (CV.union_eq_right_iff cv1 cv2).mp h.2.1
  · intro h
    exact ⟨trivial, (CV.union_eq_right_iff cv1 cv2).mpr h, trivial⟩

/-- [conv.qual]/5 note: function types are never cv-qualified, so they only
occur as the terminal `U` of a decomposition. -/
theorem decompose_function_terminal (cv : CV) (ret : QualType) (ps : List QualType) (v : Bool)
    (fcv : CV) (ref : RefQualifier) (nx : Bool) :
    decompose (.mk cv (.function ret ps v fcv ref nx)) = .terminal ⟨cv, .function ret ps v fcv ref nx⟩ :=
  rfl

end CppStd.Expressions.Part01

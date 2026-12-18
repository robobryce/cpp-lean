import CppStd.Core

/-!
# Structural equality of `CppStd` types

`CppStd.Core` defines `CppType`/`QualType` as a mutual inductive without
`DecidableEq`. This file supplies a verified Bool-valued equality, used to
decide "the types denoted by `U` are the same" in the [conv.qual]
similarity relation of `CppStd.Memory.Part01.AlignOpt`.
-/

namespace CppStd.Memory.Part01

mutual
/-- See `cppTypeEq_iff`. -/
def qualTypeEq : QualType → QualType → Bool
  | .mk c1 t1, .mk c2 t2 => decide (c1 = c2) && cppTypeEq t1 t2
/-- See `cppTypeEq_iff`. -/
def cppTypeEq : CppType → CppType → Bool
  | .fundamental a, .fundamental b => decide (a = b)
  | .pointer a, .pointer b => qualTypeEq a b
  | .reference k1 a, .reference k2 b => decide (k1 = k2) && qualTypeEq a b
  | .array a n1, .array b n2 => qualTypeEq a b && decide (n1 = n2)
  | .function r1 p1 v1 c1 q1 n1, .function r2 p2 v2 c2 q2 n2 =>
      qualTypeEq r1 r2 && listEq p1 p2 && (v1 == v2) && decide (c1 = c2) && decide (q1 = q2) && (n1 == n2)
  | .class_ a, .class_ b => decide (a = b)
  | .enum a, .enum b => decide (a = b)
  | .memberPointer c1 m1, .memberPointer c2 m2 => decide (c1 = c2) && qualTypeEq m1 m2
  | _, _ => false
/-- See `cppTypeEq_iff`. -/
def listEq : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => qualTypeEq a b && listEq as bs
  | _, _ => false
end

theorem cppTypeEq_iff (a : CppType) (b : CppType) (h : cppTypeEq a b = true) : a = b :=
  (CppType.rec
    (motive_1 := fun q => ∀ b, qualTypeEq q b = true → q = b)
    (motive_2 := fun t => ∀ b, cppTypeEq t b = true → t = b)
    (motive_3 := fun l => ∀ l', listEq l l' = true → l = l')
    (fun cv ty ih b h => by
      cases b with
      | mk cv' ty' =>
        simp only [qualTypeEq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [ih ty' h.2, h.1])
    (fun t b h => by
      cases b with
      | fundamental t' => simp only [cppTypeEq, decide_eq_true_eq] at h; rw [h]
      | _ => simp [cppTypeEq] at h)
    (fun p ih b h => by
      cases b with
      | pointer p' => simp only [cppTypeEq] at h; rw [ih p' h]
      | _ => simp [cppTypeEq] at h)
    (fun k r ih b h => by
      cases b with
      | reference k' r' =>
        simp only [cppTypeEq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [ih r' h.2, h.1]
      | _ => simp [cppTypeEq] at h)
    (fun e n ih b h => by
      cases b with
      | array e' n' =>
        simp only [cppTypeEq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [ih e' h.1, h.2]
      | _ => simp [cppTypeEq] at h)
    (fun r ps v c q n ihr ihp b h => by
      cases b with
      | function r' ps' v' c' q' n' =>
        simp only [cppTypeEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨h5, h6⟩ := h; obtain ⟨h4, h5⟩ := h5; obtain ⟨h3, h4⟩ := h4
        obtain ⟨h2, h3⟩ := h3; obtain ⟨h1, h2⟩ := h2
        rw [ihr r' h1, ihp ps' h2, h3, h4, h5, h6]
      | _ => simp [cppTypeEq] at h)
    (fun i b h => by
      cases b with
      | class_ i' => simp only [cppTypeEq, decide_eq_true_eq] at h; rw [h]
      | _ => simp [cppTypeEq] at h)
    (fun i b h => by
      cases b with
      | enum i' => simp only [cppTypeEq, decide_eq_true_eq] at h; rw [h]
      | _ => simp [cppTypeEq] at h)
    (fun c m ih b h => by
      cases b with
      | memberPointer c' m' =>
        simp only [cppTypeEq, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [ih m' h.2, h.1]
      | _ => simp [cppTypeEq] at h)
    (fun l' h => by cases l' with | nil => rfl | cons _ _ => simp [listEq] at h)
    (fun x xs ihx ihs l' h => by
      cases l' with
      | nil => simp [listEq] at h
      | cons y ys =>
        simp only [listEq, Bool.and_eq_true] at h
        rw [ihx y h.1, ihs ys h.2])
    a) b h

/-- [basic.types] (supporting definition): `qualTypeEq a b = true` iff `a` and `b` are the same type. -/
theorem qualTypeEq_iff (a b : QualType) (h : qualTypeEq a b = true) : a = b := by
  cases a with | mk c t =>
  cases b with | mk c' t' =>
  simp only [qualTypeEq, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [cppTypeEq_iff t t' h.2, h.1]

/-- [basic.types] (supporting definition): every type is equal to itself. -/
theorem cppTypeEq_refl : ∀ (a : CppType), cppTypeEq a a = true :=
  CppType.rec
    (motive_1 := fun q => qualTypeEq q q = true)
    (motive_2 := fun t => cppTypeEq t t = true)
    (motive_3 := fun l => listEq l l = true)
    (fun cv ty ih => by simp [qualTypeEq, ih])
    (fun t => by simp [cppTypeEq])
    (fun p ih => by simp [cppTypeEq, ih])
    (fun k r ih => by simp [cppTypeEq, ih])
    (fun e n ih => by simp [cppTypeEq, ih])
    (fun r ps v c q n ihr ihp => by simp [cppTypeEq, ihr, ihp])
    (fun i => by simp [cppTypeEq])
    (fun i => by simp [cppTypeEq])
    (fun c m ih => by simp [cppTypeEq, ih])
    rfl
    (fun x xs ihx ihs => by simp [listEq, ihx, ihs])

/-- [basic.types] (supporting definition): every type is equal to itself. -/
theorem qualTypeEq_refl (a : QualType) : qualTypeEq a a = true := by
  cases a with | mk c t => simp [qualTypeEq, cppTypeEq_refl]


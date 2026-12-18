import CppStd.Core

/-!
# Structural equality of `QualType`

`CppStd.QualType` and `CppStd.CppType` are mutually inductive and carry no
`DecidableEq` instance. The type-level rules used by [coro.generator.class]
(`same_as`, `common_reference_t`) need to test whether two types are the same
type ignoring cv-qualification; this file provides a Boolean comparison with
the two directions of its correctness.
-/

namespace CppStd.Ranges.Part09

mutual
  /-- Structural comparison of two `QualType`s. -/
  def beqQualType : QualType → QualType → Bool
    | .mk c₁ t₁, .mk c₂ t₂ => c₁ == c₂ && beqCppType t₁ t₂

  /-- Structural comparison of two `CppType`s. -/
  def beqCppType : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer a, .pointer b => beqQualType a b
    | .reference k₁ a, .reference k₂ b => k₁ == k₂ && beqQualType a b
    | .array a n₁, .array b n₂ => n₁ == n₂ && beqQualType a b
    | .function r₁ ps₁ v₁ c₁ q₁ n₁, .function r₂ ps₂ v₂ c₂ q₂ n₂ =>
      v₁ == v₂ && c₁ == c₂ && q₁ == q₂ && n₁ == n₂ && beqQualType r₁ r₂ && beqList ps₁ ps₂
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c₁ m₁, .memberPointer c₂ m₂ => c₁ == c₂ && beqQualType m₁ m₂
    | _, _ => false

  /-- Pointwise comparison of two parameter-type-lists. -/
  def beqList : List QualType → List QualType → Bool
    | [], [] => true
    | a :: as, b :: bs => beqQualType a b && beqList as bs
    | _, _ => false
end

/-! ## Correctness -/

/-- `beqQualType`, `beqCppType` and `beqList` are reflexive; the three are
proven together with the mutual recursor of `QualType`. -/
theorem beqRefl (q : QualType) : beqQualType q q = true ∧ beqCppType q.ty q.ty = true :=
  QualType.rec
    (motive_1 := fun q => beqQualType q q = true ∧ beqCppType q.ty q.ty = true)
    (motive_2 := fun t => beqCppType t t = true)
    (motive_3 := fun l => beqList l l = true)
    (fun c t ih => by simp [beqQualType, QualType.ty, ih])
    (fun t => by simp [beqCppType])
    (fun p ih => by simp [beqCppType, ih])
    (fun k p ih => by simp [beqCppType, ih])
    (fun p n ih => by simp [beqCppType, ih])
    (fun r ps v c q n ih_r ih_ps => by simp [beqCppType, ih_r, ih_ps])
    (fun a => by simp [beqCppType])
    (fun a => by simp [beqCppType])
    (fun c p ih => by simp [beqCppType, ih])
    (by simp [beqList])
    (fun head tail ih_h ih_t => by simp [beqList, ih_h, ih_t])
    q

/-- `beqQualType` is reflexive. -/
theorem beqQualType_refl (q : QualType) : beqQualType q q = true := (beqRefl q).1

/-- `beqCppType` is reflexive. -/
theorem beqCppType_refl (t : CppType) : beqCppType t t = true := (beqRefl (.mk {} t)).2

/-- `beqList` is reflexive. -/
theorem beqList_refl (l : List QualType) : beqList l l = true := by
  match l with
  | [] => simp [beqList]
  | head :: tail => simp [beqList, beqList_refl, beqQualType_refl head]

/-- `beqQualType`, `beqCppType` and `beqList` imply equality of their
arguments; proven together with the mutual recursor of `QualType`. -/
theorem beqQualType_eq (q : QualType) : ∀ b, beqQualType q b = true → q = b :=
  QualType.rec
    (motive_1 := fun q => ∀ b, beqQualType q b = true → q = b)
    (motive_2 := fun t => ∀ u, beqCppType t u = true → t = u)
    (motive_3 := fun l => ∀ m, beqList l m = true → l = m)
    (fun c t ih => by
      intro b
      cases b with
      | mk c' t' =>
        intro h
        simp only [beqQualType, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hc, ht⟩ := h
        rw [ih t' ht, hc])
    (fun t => by
      intro u
      cases u with
      | fundamental u =>
        intro h
        simp only [beqCppType, beq_iff_eq] at h
        rw [h]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (fun p ih => by
      intro u
      cases u with
      | pointer u =>
        intro h
        rw [beqCppType] at h
        rw [ih u h]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (fun k p ih => by
      intro u
      cases u with
      | reference k' u =>
        intro h
        simp only [beqCppType, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2⟩ := h
        rw [ih u h2, h1]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (fun p n ih => by
      intro u
      cases u with
      | array u n' =>
        intro h
        simp only [beqCppType, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2⟩ := h
        rw [ih u h2, h1]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (fun r ps v c q n ih_r ih_ps => by
      intro u
      cases u with
      | function r' ps' v' c' q' n' =>
        intro h
        simp only [beqCppType, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨hv, hc⟩, hq⟩, hn⟩, hr⟩, hps⟩ := h
        rw [ih_r r' hr, ih_ps ps' hps, hv, hc, hq, hn]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (fun a => by
      intro u
      cases u with
      | class_ u =>
        intro h
        simp only [beqCppType, beq_iff_eq] at h
        rw [h]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (fun a => by
      intro u
      cases u with
      | enum u =>
        intro h
        simp only [beqCppType, beq_iff_eq] at h
        rw [h]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (fun c p ih => by
      intro u
      cases u with
      | memberPointer c' u =>
        intro h
        simp only [beqCppType, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2⟩ := h
        rw [ih u h2, h1]
      | _ =>
        intro h
        simp [beqCppType] at h)
    (by
      intro m
      cases m with
      | nil =>
        intro _
        rfl
      | cons _ _ =>
        intro h
        simp [beqList] at h)
    (fun head tail ih_h ih_t => by
      intro m
      cases m with
      | nil =>
        intro h
        simp [beqList] at h
      | cons head' tail' =>
        intro h
        simp only [beqList, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        rw [ih_h head' h1, ih_t tail' h2])
    q

/-- `beqCppType` implies equality. -/
theorem beqCppType_eq {t u : CppType} (h : beqCppType t u = true) : t = u := by
  have := beqQualType_eq (.mk {} t) (.mk {} u) (by simp [beqQualType, h])
  cases this
  rfl

/-- `beqList` implies equality. -/
theorem beqList_eq {l m : List QualType} (h : beqList l m = true) : l = m := by
  have he' := beqQualType_eq (.mk {} (.function (.mk {} (.fundamental .void)) l false {} none false))
    (.mk {} (.function (.mk {} (.fundamental .void)) m false {} none false))
    (by simp [beqQualType, beqCppType, h])
  rw [QualType.mk.injEq, CppType.function.injEq] at he'
  exact he'.2.2.1


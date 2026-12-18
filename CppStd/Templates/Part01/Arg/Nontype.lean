import CppStd.Templates.Part01.Arg

/-!
# [temp.arg.nontype] Constant template arguments

`Arg.lean` summarizes the checks on a constant template argument by the
booleans of `ConstantArgCheck`. This file replaces them by a model of the
constant expression itself and a checker for the *converted constant
expression* of the parameter's type ([expr.const.const]), the invented
`constexpr` declaration ([temp.arg.nontype]/1), the rules on what a pointer
or reference argument may designate ([temp.arg.nontype]/8) and the rules on
class-type arguments and template parameter objects ([temp.arg.nontype]/5–7).
-/

namespace CppStd.Templates.Part01

/-! ## Types of the same value -/

mutual
  /-- Whether two types are the same type ([temp.type]/1: after alias
  substitution and top-level cv-qualification removal). Written with nested
  constructor patterns so that the recursion is structural. -/
  def sameCppType : CppStd.CppType → CppStd.CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer (.mk _ a), .pointer (.mk _ b) => sameCppType a b
    | .reference k (.mk _ a), .reference k' (.mk _ b) => k == k' && sameCppType a b
    | .array (.mk _ a) n, .array (.mk _ b) m => sameCppType a b && n == m
    | .function (.mk _ r) ps v c q e, .function (.mk _ r') ps' v' c' q' e' =>
        sameCppType r r' && ps.length == ps'.length && sameList ps ps' &&
          v == v' && c == c' && q == q' && e == e'
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c (.mk _ m), .memberPointer c' (.mk _ m') => c == c' && sameCppType m m'
    | _, _ => false

  /-- Two parameter-type lists are the same type when their elements pairwise are. -/
  def sameList : List CppStd.QualType → List CppStd.QualType → Bool
    | [], [] => true
    | [], _ :: _ => false
    | _ :: _, [] => false
    | .mk _ t :: ps, .mk _ t' :: ps' => sameCppType t t' && sameList ps ps'
end

/-- Same type, ignoring cv-qualification ([basic.type.qualifier] "corresponding"). -/
def sameQualType (a b : CppStd.QualType) : Bool := sameCppType a.ty b.ty

-- `const int` and `int` are the same type modulo cv-qualification; `int*` and
-- `const int*` likewise; `int` and `long` are not; function parameter lists
-- are compared elementwise.
#guard sameQualType (.mk .c (.fundamental .int)) (.mk {} (.fundamental .int)) = true
#guard sameQualType (.mk {} (.pointer (.mk .c (.fundamental .int)))) (.mk {} (.pointer (.mk {} (.fundamental .int)))) = true
#guard sameQualType (.mk {} (.fundamental .int)) (.mk {} (.fundamental .long)) = false
#guard sameQualType (.mk {} (.array (.mk {} (.fundamental .int)) (some 5))) (.mk {} (.array (.mk {} (.fundamental .int)) (some 5))) = true
#guard sameQualType (.mk {} (.function (.mk {} (.fundamental .int)) [.mk {} (.fundamental .int), .mk .c (.fundamental .char)] false {} none false))
    (.mk {} (.function (.mk .c (.fundamental .int)) [.mk .c (.fundamental .int), .mk {} (.fundamental .char)] false {} none false)) = true
#guard sameQualType (.mk {} (.function (.mk {} (.fundamental .int)) [.mk {} (.fundamental .int)] false {} none false))
    (.mk {} (.function (.mk {} (.fundamental .int)) [.mk {} (.fundamental .long)] false {} none false)) = false

/-- The size of a parameter type is smaller than the size of the function type
it belongs to. -/
theorem sizeOf_param_lt (r : CppStd.QualType) (ps : List CppStd.QualType)
    (v : Bool) (cv : CppStd.CV) (q : CppStd.RefQualifier) (e : Bool) {a : CppStd.QualType}
    (h : a ∈ ps) : sizeOf a.ty < sizeOf (CppStd.CppType.function r ps v cv q e) := by
  obtain ⟨cv', t⟩ := a
  have hm : sizeOf (CppStd.QualType.mk cv' t) ≤ sizeOf ps := by
    induction ps with
    | nil => cases h
    | cons b l ih =>
        rcases List.mem_cons.mp h with rfl | h
        · simp only [List.cons.sizeOf_spec]; omega
        · have := ih h; simp only [List.cons.sizeOf_spec] at *; omega
  simp only [QualType.ty, QualType.mk.sizeOf_spec, CppType.function.sizeOf_spec] at hm ⊢
  omega

/-- The return type and the parameter types of a function type are smaller than
the function type. -/
theorem sizeOf_function_lt (r : CppStd.QualType) (ps : List CppStd.QualType)
    (v : Bool) (cv : CppStd.CV) (q : CppStd.RefQualifier) (e : Bool) :
    sizeOf r < sizeOf (CppStd.CppType.function r ps v cv q e) ∧
      sizeOf ps < sizeOf (CppStd.CppType.function r ps v cv q e) := by
  simp only [CppType.function.sizeOf_spec]
  constructor <;> omega

/-- Every type has positive size. -/
theorem CppType.sizeOf_pos (a : CppStd.CppType) : 0 < sizeOf a := by
  cases a <;> simp only [CppType.fundamental.sizeOf_spec, CppType.pointer.sizeOf_spec,
    CppType.reference.sizeOf_spec, CppType.array.sizeOf_spec, CppType.function.sizeOf_spec,
    CppType.class_.sizeOf_spec, CppType.enum.sizeOf_spec, CppType.memberPointer.sizeOf_spec] <;> omega

/-- Same type is reflexive (by strong induction on the size of the type). -/
theorem sameCppType_refl_aux : ∀ n (a : CppStd.CppType), sizeOf a ≤ n → sameCppType a a = true
  | 0, a, h => absurd h (Nat.not_le_of_gt (CppType.sizeOf_pos a))
  | n + 1, .fundamental _, _ => by simp only [sameCppType, beq_self_eq_true]
  | n + 1, .class_ _, _ | n + 1, .enum _, _ => by simp only [sameCppType, beq_self_eq_true]
  | n + 1, .pointer (.mk c a), hq => by
      simp only [sameCppType]
      exact sameCppType_refl_aux n a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by show sizeOf a < sizeOf (CppType.pointer (.mk c a)); simp only [CppType.pointer.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq))
  | n + 1, .reference _ (.mk c a), hq => by
      simp only [sameCppType, beq_self_eq_true, Bool.and_true]
      exact sameCppType_refl_aux n a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by show sizeOf a < sizeOf (CppType.reference _ (.mk c a)); simp only [CppType.reference.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq))
  | n + 1, .memberPointer _ (.mk c a), hq => by
      simp only [sameCppType, beq_self_eq_true, Bool.and_true]
      exact sameCppType_refl_aux n a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by show sizeOf a < sizeOf (CppType.memberPointer _ (.mk c a)); simp only [CppType.memberPointer.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq))
  | n + 1, .array (.mk c a) m, hq => by
      simp only [sameCppType, beq_self_eq_true, Bool.and_true]
      exact sameCppType_refl_aux n a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by show sizeOf a < sizeOf (CppType.array (.mk c a) m); simp only [CppType.array.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq))
  | n + 1, .function (.mk c r) ps v cv q e, hq => by
      simp only [sameCppType, beq_self_eq_true, Bool.and_true]
      have hmem : ∀ a ∈ ps, sizeOf a.ty < sizeOf (CppStd.CppType.function (.mk c r) ps v cv q e) :=
        fun a ha => sizeOf_param_lt _ _ _ _ _ _ ha
      have hr : sizeOf r < sizeOf (CppStd.CppType.function (.mk c r) ps v cv q e) := by
        simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec]; omega
      have list_refl : ∀ ps' : List CppStd.QualType,
          (∀ a ∈ ps', sizeOf a.ty < sizeOf (CppStd.CppType.function (.mk c r) ps v cv q e)) →
          sameList ps' ps' = true := by
        intro ps'
        induction ps' with
        | nil => intro _; rfl
        | cons head rest ih =>
            obtain ⟨cv, t⟩ := head
            intro hb
            have ht := hb _ List.mem_cons_self
            simp only [QualType.ty, CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at ht
            simp only [sameList, Bool.and_eq_true]
            refine ⟨sameCppType_refl_aux n t ?_, ih (fun a ha => hb a (List.mem_cons_of_mem _ ha))⟩
            simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at hq ⊢
            omega
      rw [sameCppType_refl_aux n r (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr hq)),
        list_refl ps hmem]
      rfl
  termination_by n a _ => sizeOf a
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [QualType.ty, CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at ht hr)
    all_goals (try simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec])
    all_goals (try simp at ht hr)
    all_goals omega

/-- Same type is reflexive. -/
theorem sameCppType_refl (a : CppStd.CppType) : sameCppType a a = true :=
  sameCppType_refl_aux (sizeOf a) a (Nat.le_refl _)

/-- Same type is transitive (by strong induction on the size of the first type). -/
theorem sameCppType_trans : ∀ n (a b c : CppStd.CppType), sizeOf a ≤ n →
    sameCppType a b = true → sameCppType b c = true → sameCppType a c = true
  | 0, a, _, _, h, _, _ => absurd h (Nat.not_le_of_gt (CppType.sizeOf_pos a))
  | n + 1, .fundamental a, .fundamental b, .fundamental c, _, h₁, h₂ => by
      simp only [sameCppType, beq_iff_eq] at h₁ h₂ ⊢; rw [h₁, h₂]
  | n + 1, .class_ a, .class_ b, .class_ c, _, h₁, h₂ => by
      simp only [sameCppType, beq_iff_eq] at h₁ h₂ ⊢; rw [h₁, h₂]
  | n + 1, .enum a, .enum b, .enum c, _, h₁, h₂ => by
      simp only [sameCppType, beq_iff_eq] at h₁ h₂ ⊢; rw [h₁, h₂]
  | n + 1, .pointer (.mk c₁ a), .pointer (.mk c₂ b), .pointer (.mk c₃ c), hq, h₁, h₂ => by
      simp only [sameCppType] at h₁ h₂ ⊢
      exact sameCppType_trans n a b c (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
        (by show sizeOf a < sizeOf (CppType.pointer (.mk c₁ a)); simp only [CppType.pointer.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq)) h₁ h₂
  | n + 1, .reference k (.mk c₁ a), .reference k' (.mk c₂ b), .reference k'' (.mk c₃ c), hq, h₁, h₂ => by
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢
      rw [← h₂.1, ← h₁.1]
      exact ⟨rfl, sameCppType_trans n a b c (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
        (by show sizeOf a < sizeOf (CppType.reference _ (.mk c₁ a)); simp only [CppType.reference.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq)) h₁.2 h₂.2⟩
  | n + 1, .memberPointer k (.mk c₁ a), .memberPointer k' (.mk c₂ b), .memberPointer k'' (.mk c₃ c), hq, h₁, h₂ => by
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢
      rw [← h₂.1, ← h₁.1]
      exact ⟨rfl, sameCppType_trans n a b c (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
        (by show sizeOf a < sizeOf (CppType.memberPointer _ (.mk c₁ a)); simp only [CppType.memberPointer.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq)) h₁.2 h₂.2⟩
  | n + 1, .array (.mk c₁ a) m, .array (.mk c₂ b) m', .array (.mk c₃ c) m'', hq, h₁, h₂ => by
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢
      exact ⟨sameCppType_trans n a b c (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
        (by show sizeOf a < sizeOf (CppType.array (.mk c₁ a) _); simp only [CppType.array.sizeOf_spec, QualType.mk.sizeOf_spec]; omega) hq)) h₁.1 h₂.1,
        h₁.2.trans h₂.2⟩
  | n + 1, .function (.mk c₁ r) ps v cv q e, .function (.mk c₂ r') ps' v' cv' q' e', .function (.mk c₃ r'') ps'' v'' cv'' q'' e'',
      hq, h₁, h₂ => by
      have h₁' : sameCppType r r' = true ∧ ps.length = ps'.length ∧ sameList ps ps' = true ∧
          v = v' ∧ cv = cv' ∧ q = q' ∧ e = e' := by
        simpa only [sameCppType, Bool.and_eq_true, beq_iff_eq, and_assoc] using h₁
      have h₂' : sameCppType r' r'' = true ∧ ps'.length = ps''.length ∧ sameList ps' ps'' = true ∧
          v' = v'' ∧ cv' = cv'' ∧ q' = q'' ∧ e' = e'' := by
        simpa only [sameCppType, Bool.and_eq_true, beq_iff_eq, and_assoc] using h₂
      obtain ⟨hr₁, hlen₁, hls₁, hv, hcv, hq', he⟩ := h₁'
      obtain ⟨hr₂, hlen₂, hls₂, hv', hcv', hq'', he'⟩ := h₂'
      have hr : sizeOf r < sizeOf (CppStd.CppType.function (.mk c₁ r) ps v cv q e) := by
        simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec]; omega
      have hmem : ∀ a ∈ ps, sizeOf a.ty < sizeOf (CppStd.CppType.function (.mk c₁ r) ps v cv q e) :=
        fun a ha => sizeOf_param_lt _ _ _ _ _ _ ha
      have list_trans : ∀ (l₁ l₂ l₃ : List CppStd.QualType), l₁.length = l₂.length → l₂.length = l₃.length →
          (∀ a ∈ l₁, sizeOf a.ty < sizeOf (CppStd.CppType.function (.mk c₁ r) ps v cv q e)) →
          sameList l₁ l₂ = true → sameList l₂ l₃ = true → sameList l₁ l₃ = true := by
        intro l₁
        induction l₁ with
        | nil =>
            intro l₂ l₃ h₁ h₂ hb h₃ h₄
            cases l₂ with
            | nil => cases l₃ with
              | nil => rfl
              | cons _ _ => simp at h₂
            | cons _ _ => simp at h₁
        | cons head rest ih =>
            obtain ⟨cv, t⟩ := head
            intro l₂ l₃ h₁ h₂ hb h₃ h₄
            cases l₂ with
            | nil => simp only [sameList, Bool.false_eq_true] at h₃
            | cons head₂ l₂ =>
              cases l₃ with
              | nil => simp only [sameList, Bool.false_eq_true] at h₄
              | cons head₃ l₃ =>
                obtain ⟨cv', t'⟩ := head₂
                obtain ⟨cv'', t''⟩ := head₃
                have ht := hb _ List.mem_cons_self
                simp only [QualType.ty, CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at ht
                simp only [sameList, Bool.and_eq_true] at h₃ h₄ ⊢
                simp only [List.length_cons] at h₁ h₂
                refine ⟨sameCppType_trans n t t' t'' ?_ h₃.1 h₄.1,
                  ih l₂ l₃ (by omega) (by omega) (fun a ha => hb a (List.mem_cons_of_mem _ ha)) h₃.2 h₄.2⟩
                simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at hq ⊢
                omega
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq, and_assoc]
      exact ⟨sameCppType_trans n r r' r'' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr hq)) hr₁ hr₂,
        hlen₁.trans hlen₂,
        list_trans ps ps' ps'' hlen₁ hlen₂ hmem hls₁ hls₂,
        hv.trans hv', hcv.trans hcv', hq'.trans hq'', he.trans he'⟩
  | n + 1, (.fundamental a), (.pointer (.mk c₂ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.fundamental a), (.reference k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.fundamental a), (.array (.mk c₂ b) _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.fundamental a), (.function (.mk _ b) _ _ _ _ _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.fundamental a), (.class_ b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.fundamental a), (.enum b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.fundamental a), (.memberPointer k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.pointer (.mk c₁ a)), (.fundamental b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.pointer (.mk c₁ a)), (.reference k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.pointer (.mk c₁ a)), (.array (.mk c₂ b) _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.pointer (.mk c₁ a)), (.function (.mk _ b) _ _ _ _ _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.pointer (.mk c₁ a)), (.class_ b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.pointer (.mk c₁ a)), (.enum b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.pointer (.mk c₁ a)), (.memberPointer k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.reference k (.mk _ a)), (.fundamental b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.reference k (.mk _ a)), (.pointer (.mk c₂ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.reference k (.mk _ a)), (.array (.mk c₂ b) _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.reference k (.mk _ a)), (.function (.mk _ b) _ _ _ _ _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.reference k (.mk _ a)), (.class_ b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.reference k (.mk _ a)), (.enum b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.reference k (.mk _ a)), (.memberPointer k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.array (.mk c₁ a) m), (.fundamental b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.array (.mk c₁ a) m), (.pointer (.mk c₂ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.array (.mk c₁ a) m), (.reference k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.array (.mk c₁ a) m), (.function (.mk _ b) _ _ _ _ _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.array (.mk c₁ a) m), (.class_ b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.array (.mk c₁ a) m), (.enum b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.array (.mk c₁ a) m), (.memberPointer k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.function _ _ _ _ _ _), (.fundamental b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.function _ _ _ _ _ _), (.pointer (.mk c₂ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.function _ _ _ _ _ _), (.reference k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.function _ _ _ _ _ _), (.array (.mk c₂ b) _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.function _ _ _ _ _ _), (.class_ b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.function _ _ _ _ _ _), (.enum b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.function _ _ _ _ _ _), (.memberPointer k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.class_ a), (.fundamental b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.class_ a), (.pointer (.mk c₂ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.class_ a), (.reference k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.class_ a), (.array (.mk c₂ b) _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.class_ a), (.function (.mk _ b) _ _ _ _ _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.class_ a), (.enum b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.class_ a), (.memberPointer k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.enum a), (.fundamental b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.enum a), (.pointer (.mk c₂ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.enum a), (.reference k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.enum a), (.array (.mk c₂ b) _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.enum a), (.function (.mk _ b) _ _ _ _ _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.enum a), (.class_ b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.enum a), (.memberPointer k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.memberPointer k (.mk _ a)), (.fundamental b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.memberPointer k (.mk _ a)), (.pointer (.mk c₂ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.memberPointer k (.mk _ a)), (.reference k' (.mk _ b)), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.memberPointer k (.mk _ a)), (.array (.mk c₂ b) _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.memberPointer k (.mk _ a)), (.function (.mk _ b) _ _ _ _ _), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.memberPointer k (.mk _ a)), (.class_ b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.memberPointer k (.mk _ a)), (.enum b), _, _, h₁, _ => by
      simp only [sameCppType, Bool.false_eq_true] at h₁
  | n + 1, (.fundamental a), (.fundamental b), (.pointer (.mk c₃ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.fundamental a), (.fundamental b), (.reference k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.fundamental a), (.fundamental b), (.array (.mk c₃ c) _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.fundamental a), (.fundamental b), (.function (.mk _ c) _ _ _ _ _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.fundamental a), (.fundamental b), (.class_ c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.fundamental a), (.fundamental b), (.enum c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.fundamental a), (.fundamental b), (.memberPointer k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.pointer (.mk c₁ a)), (.pointer (.mk c₂ b)), (.fundamental c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.pointer (.mk c₁ a)), (.pointer (.mk c₂ b)), (.reference k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.pointer (.mk c₁ a)), (.pointer (.mk c₂ b)), (.array (.mk c₃ c) _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.pointer (.mk c₁ a)), (.pointer (.mk c₂ b)), (.function (.mk _ c) _ _ _ _ _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.pointer (.mk c₁ a)), (.pointer (.mk c₂ b)), (.class_ c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.pointer (.mk c₁ a)), (.pointer (.mk c₂ b)), (.enum c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.pointer (.mk c₁ a)), (.pointer (.mk c₂ b)), (.memberPointer k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.reference k (.mk _ a)), (.reference k' (.mk _ b)), (.fundamental c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.reference k (.mk _ a)), (.reference k' (.mk _ b)), (.pointer (.mk c₃ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.reference k (.mk _ a)), (.reference k' (.mk _ b)), (.array (.mk c₃ c) _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.reference k (.mk _ a)), (.reference k' (.mk _ b)), (.function (.mk _ c) _ _ _ _ _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.reference k (.mk _ a)), (.reference k' (.mk _ b)), (.class_ c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.reference k (.mk _ a)), (.reference k' (.mk _ b)), (.enum c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.reference k (.mk _ a)), (.reference k' (.mk _ b)), (.memberPointer k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.array (.mk c₁ a) m), (.array (.mk c₂ b) _), (.fundamental c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.array (.mk c₁ a) m), (.array (.mk c₂ b) _), (.pointer (.mk c₃ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.array (.mk c₁ a) m), (.array (.mk c₂ b) _), (.reference k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.array (.mk c₁ a) m), (.array (.mk c₂ b) _), (.function (.mk _ c) _ _ _ _ _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.array (.mk c₁ a) m), (.array (.mk c₂ b) _), (.class_ c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.array (.mk c₁ a) m), (.array (.mk c₂ b) _), (.enum c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.array (.mk c₁ a) m), (.array (.mk c₂ b) _), (.memberPointer k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.function _ _ _ _ _ _), (.function (.mk _ b) _ _ _ _ _), (.fundamental c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.function _ _ _ _ _ _), (.function (.mk _ b) _ _ _ _ _), (.pointer (.mk c₃ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.function _ _ _ _ _ _), (.function (.mk _ b) _ _ _ _ _), (.reference k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.function _ _ _ _ _ _), (.function (.mk _ b) _ _ _ _ _), (.array (.mk c₃ c) _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.function _ _ _ _ _ _), (.function (.mk _ b) _ _ _ _ _), (.class_ c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.function _ _ _ _ _ _), (.function (.mk _ b) _ _ _ _ _), (.enum c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.function _ _ _ _ _ _), (.function (.mk _ b) _ _ _ _ _), (.memberPointer k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.class_ a), (.class_ b), (.fundamental c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.class_ a), (.class_ b), (.pointer (.mk c₃ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.class_ a), (.class_ b), (.reference k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.class_ a), (.class_ b), (.array (.mk c₃ c) _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.class_ a), (.class_ b), (.function (.mk _ c) _ _ _ _ _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.class_ a), (.class_ b), (.enum c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.class_ a), (.class_ b), (.memberPointer k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.enum a), (.enum b), (.fundamental c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.enum a), (.enum b), (.pointer (.mk c₃ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.enum a), (.enum b), (.reference k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.enum a), (.enum b), (.array (.mk c₃ c) _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.enum a), (.enum b), (.function (.mk _ c) _ _ _ _ _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.enum a), (.enum b), (.class_ c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.enum a), (.enum b), (.memberPointer k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.memberPointer k (.mk _ a)), (.memberPointer k' (.mk _ b)), (.fundamental c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.memberPointer k (.mk _ a)), (.memberPointer k' (.mk _ b)), (.pointer (.mk c₃ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.memberPointer k (.mk _ a)), (.memberPointer k' (.mk _ b)), (.reference k'' (.mk _ c)), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.memberPointer k (.mk _ a)), (.memberPointer k' (.mk _ b)), (.array (.mk c₃ c) _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.memberPointer k (.mk _ a)), (.memberPointer k' (.mk _ b)), (.function (.mk _ c) _ _ _ _ _), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.memberPointer k (.mk _ a)), (.memberPointer k' (.mk _ b)), (.class_ c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  | n + 1, (.memberPointer k (.mk _ a)), (.memberPointer k' (.mk _ b)), (.enum c), _, _, h₂ => by
      simp only [sameCppType, Bool.false_eq_true] at h₂
  termination_by n a _ _ _ _ _ => sizeOf a
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [QualType.ty, CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at ht hr)
    all_goals (try simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec])
    all_goals (try simp at ht hr)
    all_goals omega

/-- Same type is symmetric (by induction on a bound on the sum of the sizes). -/
theorem sameCppType_symm_aux : ∀ N (a b : CppStd.CppType), sizeOf a + sizeOf b ≤ N →
    sameCppType a b = true → sameCppType b a = true
  | 0, a, b, h, _ => by
      have := CppType.sizeOf_pos a
      have := CppType.sizeOf_pos b
      omega
  | N + 1, .fundamental a, .fundamental b, _, h => by
      simp only [sameCppType, beq_iff_eq] at h ⊢; rw [← h]
  | N + 1, .class_ a, .class_ b, _, h | N + 1, .enum a, .enum b, _, h => by
      simp only [sameCppType, beq_iff_eq] at h ⊢; rw [← h]
  | N + 1, .pointer (.mk c₁ a), .pointer (.mk c₂ b), hq, h => by
      simp only [sameCppType] at h ⊢
      have hab : sizeOf a + sizeOf b < sizeOf (CppType.pointer (.mk c₁ a)) + sizeOf (CppType.pointer (.mk c₂ b)) := by
        simp only [CppType.pointer.sizeOf_spec, QualType.mk.sizeOf_spec]; omega
      exact sameCppType_symm_aux N a b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hab hq)) h
  | N + 1, .reference k (.mk c₁ a), .reference k' (.mk c₂ b), hq, h => by
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq] at h ⊢
      have hab : sizeOf a + sizeOf b < sizeOf (CppType.reference k (.mk c₁ a)) + sizeOf (CppType.reference k' (.mk c₂ b)) := by
        simp only [CppType.reference.sizeOf_spec, QualType.mk.sizeOf_spec]; omega
      exact ⟨h.1.symm, sameCppType_symm_aux N a b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hab hq)) h.2⟩
  | N + 1, .memberPointer k (.mk c₁ a), .memberPointer k' (.mk c₂ b), hq, h => by
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq] at h ⊢
      have hab : sizeOf a + sizeOf b < sizeOf (CppType.memberPointer k (.mk c₁ a)) + sizeOf (CppType.memberPointer k' (.mk c₂ b)) := by
        simp only [CppType.memberPointer.sizeOf_spec, QualType.mk.sizeOf_spec]; omega
      exact ⟨h.1.symm, sameCppType_symm_aux N a b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hab hq)) h.2⟩
  | N + 1, .array (.mk c₁ a) m, .array (.mk c₂ b) m', hq, h => by
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq] at h ⊢
      have hab : sizeOf a + sizeOf b < sizeOf (CppType.array (.mk c₁ a) m) + sizeOf (CppType.array (.mk c₂ b) m') := by
        simp only [CppType.array.sizeOf_spec, QualType.mk.sizeOf_spec]; omega
      exact ⟨sameCppType_symm_aux N a b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hab hq)) h.1, h.2.symm⟩
  | N + 1, .function (.mk c₁ r) ps v cv q e, .function (.mk c₂ r') ps' v' cv' q' e', hq, h => by
      have h' : sameCppType r r' = true ∧ ps.length = ps'.length ∧ sameList ps ps' = true ∧
          v = v' ∧ cv = cv' ∧ q = q' ∧ e = e' := by
        simpa only [sameCppType, Bool.and_eq_true, beq_iff_eq, and_assoc] using h
      obtain ⟨hr₀, hlen, hls, hv, hcv, hq', he⟩ := h'
      have hr' : sizeOf r + sizeOf r' < sizeOf (CppStd.CppType.function (.mk c₁ r) ps v cv q e) +
          sizeOf (CppStd.CppType.function (.mk c₂ r') ps' v' cv' q' e') := by
        simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec]; omega
      have hmem : ∀ a ∈ ps, ∀ b ∈ ps', sizeOf b.ty + sizeOf a.ty <
          sizeOf (CppStd.CppType.function (.mk c₁ r) ps v cv q e) +
          sizeOf (CppStd.CppType.function (.mk c₂ r') ps' v' cv' q' e') := by
        intro a ha b hb
        have h₁ := sizeOf_param_lt (.mk c₁ r) ps v cv q e ha
        have h₂ := sizeOf_param_lt (.mk c₂ r') ps' v' cv' q' e' hb
        simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at h₁ h₂ ⊢
        omega
      have list_symm : ∀ (l₁ l₂ : List CppStd.QualType), l₁.length = l₂.length →
          (∀ a ∈ l₁, ∀ b ∈ l₂, sizeOf b.ty + sizeOf a.ty <
            sizeOf (CppStd.CppType.function (.mk c₁ r) ps v cv q e) +
            sizeOf (CppStd.CppType.function (.mk c₂ r') ps' v' cv' q' e')) →
          sameList l₁ l₂ = true → sameList l₂ l₁ = true := by
        intro l₁
        induction l₁ with
        | nil =>
            intro l₂ hlen hb h₃
            cases l₂ with
            | nil => rfl
            | cons _ _ => simp at hlen
        | cons head rest ih =>
            obtain ⟨cv₁, t⟩ := head
            intro l₂ hlen hb h₃
            cases l₂ with
            | nil => simp only [sameList, Bool.false_eq_true] at h₃
            | cons head₂ l₂ =>
              obtain ⟨cv₂, t'⟩ := head₂
              have ht := hb _ List.mem_cons_self _ List.mem_cons_self
              simp only [QualType.ty, CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at ht
              simp only [sameList, Bool.and_eq_true] at h₃ ⊢
              simp only [List.length_cons] at hlen
              refine ⟨sameCppType_symm_aux N t t' ?_ h₃.1,
                ih l₂ (by omega) (fun a ha b hab => hb a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hab)) h₃.2⟩
              simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at hq ⊢
              omega
      simp only [sameCppType, Bool.and_eq_true, beq_iff_eq, and_assoc]
      exact ⟨sameCppType_symm_aux N r r' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hr' hq)) hr₀,
        hlen.symm, list_symm ps ps' hlen hmem hls,
        hv.symm, hcv.symm, hq'.symm, he.symm⟩
  | N + 1, (.fundamental a), (.pointer (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.fundamental a), (.reference k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.fundamental a), (.array (.mk c₂ b) m), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.fundamental a), (.function _ _ _ _ _ _), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.fundamental a), (.class_ b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.fundamental a), (.enum b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.fundamental a), (.memberPointer k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.pointer (.mk c a)), (.fundamental b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.pointer (.mk c a)), (.reference k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.pointer (.mk c a)), (.array (.mk c₂ b) m), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.pointer (.mk c a)), (.function _ _ _ _ _ _), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.pointer (.mk c a)), (.class_ b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.pointer (.mk c a)), (.enum b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.pointer (.mk c a)), (.memberPointer k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.reference k (.mk c a)), (.fundamental b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.reference k (.mk c a)), (.pointer (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.reference k (.mk c a)), (.array (.mk c₂ b) m), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.reference k (.mk c a)), (.function _ _ _ _ _ _), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.reference k (.mk c a)), (.class_ b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.reference k (.mk c a)), (.enum b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.reference k (.mk c a)), (.memberPointer k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.array (.mk c a) m), (.fundamental b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.array (.mk c a) m), (.pointer (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.array (.mk c a) m), (.reference k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.array (.mk c a) m), (.function _ _ _ _ _ _), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.array (.mk c a) m), (.class_ b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.array (.mk c a) m), (.enum b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.array (.mk c a) m), (.memberPointer k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.function _ _ _ _ _ _), (.fundamental b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.function _ _ _ _ _ _), (.pointer (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.function _ _ _ _ _ _), (.reference k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.function _ _ _ _ _ _), (.array (.mk c₂ b) m), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.function _ _ _ _ _ _), (.class_ b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.function _ _ _ _ _ _), (.enum b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.function _ _ _ _ _ _), (.memberPointer k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.class_ a), (.fundamental b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.class_ a), (.pointer (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.class_ a), (.reference k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.class_ a), (.array (.mk c₂ b) m), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.class_ a), (.function _ _ _ _ _ _), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.class_ a), (.enum b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.class_ a), (.memberPointer k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.enum a), (.fundamental b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.enum a), (.pointer (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.enum a), (.reference k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.enum a), (.array (.mk c₂ b) m), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.enum a), (.function _ _ _ _ _ _), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.enum a), (.class_ b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.enum a), (.memberPointer k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.memberPointer k (.mk c a)), (.fundamental b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.memberPointer k (.mk c a)), (.pointer (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.memberPointer k (.mk c a)), (.reference k' (.mk c₂ b)), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.memberPointer k (.mk c a)), (.array (.mk c₂ b) m), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.memberPointer k (.mk c a)), (.function _ _ _ _ _ _), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.memberPointer k (.mk c a)), (.class_ b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  | N + 1, (.memberPointer k (.mk c a)), (.enum b), _, h => by
      simp only [sameCppType, Bool.false_eq_true] at h
  termination_by N a b _ _ => sizeOf a + sizeOf b
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [QualType.ty, CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec] at ht hr')
    all_goals (try simp only [CppType.function.sizeOf_spec, QualType.mk.sizeOf_spec])
    all_goals (try simp at ht hr')
    all_goals omega

/-- Same type is symmetric. -/
theorem sameCppType_symm (a b : CppStd.CppType) (h : sameCppType a b = true) :
    sameCppType b a = true :=
  sameCppType_symm_aux (sizeOf a + sizeOf b) a b (Nat.le_refl _) h

/-- Same type is reflexive. -/
theorem sameQualType_refl (q : CppStd.QualType) : sameQualType q q = true :=
  sameCppType_refl q.ty

/-- Same type is symmetric. -/
theorem sameQualType_symm (a b : CppStd.QualType) (h : sameQualType a b = true) :
    sameQualType b a = true :=
  sameCppType_symm _ _ h

/-- Same type is transitive. -/
theorem sameQualType_trans (a b c : CppStd.QualType) (h₁ : sameQualType a b = true)
    (h₂ : sameQualType b c = true) : sameQualType a c = true :=
  sameCppType_trans (sizeOf a.ty) _ _ _ (Nat.le_refl _) h₁ h₂

/-! ## Constant expressions -/

/--
What a constant template argument designates, for [temp.arg.nontype]/8.
-/
inductive Designated where
  /-- A complete object with the given storage duration and linkage. -/
  | completeObject (storage : CppStd.StorageDuration) (linkage : CppStd.Linkage)
  /-- A function. -/
  | function
  /-- A subobject of a designated object. -/
  | subobject (of : Designated)
  /-- A temporary object ([class.temporary]). -/
  | temporary
  /-- A string literal object ([lex.string]). -/
  | stringLiteral
  /-- The result of a `typeid` expression ([expr.typeid]). -/
  | typeidResult
  /-- The predefined `__func__` variable ([dcl.fct.def.general]). -/
  | funcVar
  deriving Repr, DecidableEq, Inhabited

/-- [temp.arg.nontype]/8: a constant template argument of pointer or reference
type shall not designate a temporary object, a string literal object, the
result of a `typeid` expression, the predefined `__func__` variable, or a
subobject of one of these. -/def Designated.permitted : Designated → Bool
  | .completeObject _ _ | .function => true
  | .subobject d => d.permitted
  | .temporary | .stringLiteral | .typeidResult | .funcVar => false

theorem Designated.permitted_subobject_iff (d : Designated) :
    (Designated.subobject d).permitted = d.permitted := rfl

#guard Designated.stringLiteral.permitted = false
#guard (Designated.subobject (Designated.completeObject .static .external)).permitted = true
#guard (Designated.subobject (Designated.subobject .temporary)).permitted = false
#guard (Designated.completeObject .automatic .none).permitted = true

/--
A constant expression as far as the rules of [temp.arg.nontype] need to see
it. Literals carry their value and type; `object` is an id-expression naming
an object (what it designates and its type); `function` a function name with
its type; `overload` an overloaded function name with its candidates;
`arrayName` an array object that decays; `classValue` a class-type value
(with whether its initialization is a constant expression and whether a
copy of it is template-argument-equivalent to it); `braced` a
braced-init-list; `voidExpr` an expression of type `void`.
-/
inductive ConstExpr where
  /-- An integer literal (value, type). -/
  | intLit (v : Int) (t : CppStd.Fundamental)
  /-- A character literal. -/
  | charLit (c : Nat)
  /-- A floating literal of the given type; `scaled` is the value times a
  power of ten, used only for equality of arguments. -/
  | floatLit (t : CppStd.Fundamental) (scaled : Int)
  /-- `true` or `false`. -/
  | boolLit (b : Bool)
  /-- An object designated by an id-expression. -/
  | object (d : Designated) (ty : CppStd.QualType)
  /-- A function name with its type. -/
  | function (ty : CppStd.QualType)
  /-- An overloaded function name: candidate functions and their types. -/
  | overload (cands : List (Nat × CppStd.QualType))
  /-- An array object of element type and bound, which decays to a pointer. -/
  | arrayName (elem : CppStd.QualType) (bound : Nat)
  /-- A class-type value: whether its initialization is a constant expression,
  whether a copy of it is template-argument-equivalent to it, and a
  representation (its subobject values) used for equivalence. -/
  | classValue (ty : CppStd.QualType) (constantInit : Bool) (copiesEquivalent : Bool) (rep : Nat)
  /-- A braced-init-list. -/
  | braced (es : List ConstExpr)
  /-- A string literal object. -/
  | stringLit (id : Nat)
  /-- The result of a `typeid` expression. -/
  | typeidResult (id : Nat)
  /-- The `__func__` variable. -/
  | funcVar
  /-- An expression of type `void`, such as `void(0)`. -/
  | voidExpr
  deriving Inhabited

/-- The value of a constant template parameter after conversion. -/
inductive ConstValue where
  /-- An integral or character value of the given type. -/
  | int (v : Int) (t : CppStd.Fundamental)
  /-- A boolean. -/
  | bool (b : Bool)
  /-- A floating-point value. -/
  | float (t : CppStd.Fundamental) (scaled : Int)
  /-- A pointer or reference designating `d`, of type `ty`. -/
  | address (d : Designated) (ty : CppStd.QualType)
  /-- A class-type value, identified by its type and a representation
  (its subobject values). -/
  | classVal (ty : CppStd.QualType) (rep : Nat)
  deriving Inhabited

/-- [temp.type]/1: two values are template-argument-equivalent if they have
the same type and ... ; here: equal representation. -/
def ConstValue.argEquiv : ConstValue → ConstValue → Bool
  | .int v t, .int v' t' => v == v' && t == t'
  | .bool b, .bool b' => b == b'
  | .float t s, .float t' s' => t == t' && s == s'
  | .address d ty, .address d' ty' => d == d' && sameQualType ty ty'
  | .classVal ty r, .classVal ty' r' => r == r' && sameQualType ty ty'
  | _, _ => false

/-- Structural equality of values for evaluation (types compared modulo
cv-qualification). -/
instance : BEq ConstValue := ⟨ConstValue.argEquiv⟩

theorem ConstValue.argEquiv_refl (v : ConstValue) : v.argEquiv v = true := by
  cases v with
  | int v t => simp [ConstValue.argEquiv, beq_self_eq_true, sameQualType_refl]
  | bool b => simp [ConstValue.argEquiv, beq_self_eq_true]
  | float t s => simp [ConstValue.argEquiv, beq_self_eq_true]
  | address d ty => simp [ConstValue.argEquiv, beq_self_eq_true, sameQualType_refl]
  | classVal ty r => simp [ConstValue.argEquiv, beq_self_eq_true, sameQualType_refl]

theorem ConstValue.argEquiv_symm (a b : ConstValue) (h : a.argEquiv b = true) : b.argEquiv a = true := by
  cases a with
  | int v t => cases b with
    | int v' t' => simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h
  | bool bv => cases b with
    | bool b' => simp only [ConstValue.argEquiv, beq_iff_eq] at h ⊢; exact h.symm
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h
  | float t s => cases b with
    | float t' s' => simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h
  | address d ty => cases b with
    | address d' ty' => simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.1.symm, sameQualType_symm _ _ h.2⟩
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h
  | classVal ty r => cases b with
    | classVal ty' r' => simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.1.symm, sameQualType_symm _ _ h.2⟩
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h

theorem ConstValue.argEquiv_trans (a b c : ConstValue) (h₁ : a.argEquiv b = true)
    (h₂ : b.argEquiv c = true) : a.argEquiv c = true := by
  cases a with
  | int v t => cases b with
    | int v' t' => cases c with
      | int v'' t'' => simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢; exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
      | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₂
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₁
  | bool bv => cases b with
    | bool b' => cases c with
      | bool b'' => simp only [ConstValue.argEquiv, beq_iff_eq] at h₁ h₂ ⊢; rw [h₁, h₂]
      | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₂
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₁
  | float t s => cases b with
    | float t' s' => cases c with
      | float t'' s'' => simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢; exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
      | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₂
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₁
  | address d ty => cases b with
    | address d' ty' => cases c with
      | address d'' ty'' =>
          simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢; exact ⟨h₁.1.trans h₂.1, sameQualType_trans ty ty' ty'' h₁.2 h₂.2⟩
      | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₂
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₁
  | classVal ty r => cases b with
    | classVal ty' r' => cases c with
      | classVal ty'' r'' =>
          simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h₁ h₂ ⊢; exact ⟨h₁.1.trans h₂.1, sameQualType_trans ty ty' ty'' h₁.2 h₂.2⟩
      | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₂
    | _ => simp only [ConstValue.argEquiv, Bool.false_eq_true] at h₁

/-! ## Integral conversions and narrowing -/

/--
The result of an integral conversion ([conv.integral]) of `v` to the integer
type `to`: modulo `2^N` for unsigned `to`, in two's-complement range for
signed `to`, and `0`/`1` for `bool`.
-/
def intConvert (I : CppStd.Implementation) (v : Int) (to : CppStd.Fundamental) : Int :=
  if to = .bool then if v = 0 then 0 else 1
  else if I.isSigned to then
    let n := (2 : Int) ^ (I.width to - 1)
    ((v + n) % (2 * n) - n)
  else v % (2 : Int) ^ I.width to

/-- A converted value is representable in the target type. -/
theorem intConvert_representable (I : CppStd.Implementation) (v : Int) (to : CppStd.Fundamental) :
    I.representable to (intConvert I v to) := by
  simp only [intConvert, Implementation.representable]
  split
  · rename_i hb
    subst hb
    by_cases hv : v = 0 <;> simp [hv]
  · rename_i hb
    split
    · rename_i hs
      have hn : (0 : Int) < (2 : Int) ^ (I.width to - 1) := by
        have := Nat.two_pow_pos (I.width to - 1)
        exact_mod_cast this
      have hpos : (0 : Int) < 2 * (2 : Int) ^ (I.width to - 1) := Int.mul_pos (by decide) hn
      have h1 := Int.emod_nonneg (v + (2 : Int) ^ (I.width to - 1)) (Int.ne_of_gt hpos)
      have h2 := Int.emod_lt_of_pos (v + (2 : Int) ^ (I.width to - 1)) hpos
      constructor <;> omega
    · rename_i hs
      have hn : (0 : Int) < (2 : Int) ^ I.width to := by
        have := Nat.two_pow_pos (I.width to)
        exact_mod_cast this
      constructor
      · exact Int.emod_nonneg v (Int.ne_of_gt hn)
      · exact Int.emod_lt_of_pos v hn

/-- Whether the integer-to-integer conversion from `src` to `to` is a
narrowing conversion ([dcl.init.list]/7): `to` cannot represent all values of
`src` and the value `v` (a constant expression) does not fit in `to`; a
source of floating-point type is always narrowing. -/
def intNarrowing (I : CppStd.Implementation) (v : Int) (src to : CppStd.Fundamental) : Bool :=
  src.isFloatingPoint || !(I.representable to v)

/-! ## Converted constant expressions ([expr.const.const], [temp.arg.nontype]/2) -/

/-- Fundamental ranks for floating-point conversions ([conv.fpprom]). Extended
floating-point types have an implementation-defined rank, taken here to be
that of `float`. -/
def Fundamental.rank : CppStd.Fundamental → Nat
  | .float => 1 | .double => 2 | .longDouble => 3 | .extFloat _ => 1 | _ => 0

/--
Whether `T` is a pointer to (cv-qualified) `P`, returning the pointee.
-/
def pointee : CppStd.QualType → Option CppStd.QualType
  | .mk _ (.pointer p) => some p
  | _ => none

/-- Whether a pointer value of type "pointer to `from`" converts to "pointer
to `to`" by a qualification conversion ([conv.qual]): same type, and the
target's cv-qualifiers include the source's. -/
def qualificationConvertible (src dst : CppStd.QualType) : Bool :=
  sameQualType src dst && src.cv ≤ dst.cv

/-- Whether `T` is "reference to `P`". -/
def referent : CppStd.QualType → Option CppStd.QualType
  | .mk _ (.reference _ r) => some r
  | _ => none

/--
The converted constant expression of type `T` for the constant expression
`E` ([expr.const.const]/4–5): the permitted conversions are lvalue-to-rvalue,
array-to-pointer, function-to-pointer, integral and floating-point
conversions, qualification conversions and identity; no narrowing
conversions and no user-defined conversions. A pointer or reference result
designates what `E` designates, and only if that is permitted by
[temp.arg.nontype]/8.
-/
def convert (I : CppStd.Implementation) (E : ConstExpr) (T : CppStd.QualType) : Option ConstValue :=
  match E, T with
  -- integral conversions
  | .intLit v t, .mk _ (.fundamental u) =>
      if u.isIntegral && !intNarrowing I v t u then some (.int (intConvert I v u) u) else none
  | .charLit c, .mk _ (.fundamental u) =>
      if u.isIntegral && !intNarrowing I c .char u then some (.int (intConvert I c u) u) else none
  | .boolLit b, .mk _ (.fundamental u) =>
      if u.isIntegral then some (.int (intConvert I (if b then 1 else 0) u) u) else none
  -- floating-point conversions between floating types (a floating value to an
  -- integer type is a narrowing conversion)
  | .floatLit t s, .mk _ (.fundamental u) =>
      if t.isFloatingPoint && u.isFloatingPoint && Fundamental.rank u ≥ Fundamental.rank t then
        some (.float u s)
      else none
  -- an array object decays to a pointer to its element, or binds to a
  -- reference to an array of the same type and bound
  | .arrayName e n, T =>
      match pointee T with
      | some p =>
          if qualificationConvertible e p then some (.address (.completeObject .static .external) T) else none
      | none =>
          match referent T with
          | some r =>
              match r.ty with
              | .array e' m =>
                  if sameQualType e e' && m == some n then
                    some (.address (.completeObject .static .external) T)
                  else none
              | _ => none
          | none => none
  -- a function name decays to a pointer to function
  | .function f, T =>
      match pointee T with
      | some p =>
          if p.ty.isFunction && sameQualType p.removeCV f then some (.address .function T) else none
      | none => none
  -- an overloaded function name selects the unique function whose type matches
  | .overload cands, T =>
      match pointee T with
      | some p =>
          match cands.filter (fun c => sameQualType p.removeCV c.2) with
          | [_] => some (.address .function T)
          | _ => none
      | none => none
  -- an object: pointer to it (with qualification conversion, or
  -- function-to-pointer), a reference to it, or its value
  | .object d ty, T =>
      if Designated.permitted d then
        match pointee T, referent T with
        | some p, _ =>
            if qualificationConvertible ty p || (ty.ty.isFunction && sameQualType p.removeCV ty) then
              some (.address d T)
            else none
        | none, some r =>
            if sameQualType ty r || qualificationConvertible ty r then some (.address d T) else none
        | none, none =>
            if sameQualType ty T && !ty.ty.isFunction then some (.classVal T 0) else none
      else none
  -- class-type values
  | .classValue ty ok _ rep, T =>
      if sameQualType ty T && ok then some (.classVal T rep) else none
  -- a braced-init-list initializing a scalar
  | .braced [e], T => convert I e T
  -- a string literal is a pointer to a string literal object
  | .stringLit _, T =>
      match pointee T with
      | some p =>
          if sameQualType p (.mk .c (.fundamental .char)) ||
            sameQualType p (.mk .c (.fundamental .wcharT)) then
            some (.address .stringLiteral T)
          else none
      | none => none
  | .typeidResult _, T =>
      match pointee T with
      | some p => if p.ty.isClass then some (.address .typeidResult T) else none
      | none => none
  | .funcVar, T =>
      match pointee T with
      | some p =>
          if sameQualType p (.mk .c (.array (.mk .c (.fundamental .char)) none)) then
            some (.address .funcVar T)
          else none
      | none => none
  -- `void` and everything else: not a constant of the required type
  | _, _ => none

/-- [temp.arg.nontype]/2: if `T` is not a class type and `A` is not a
braced-init-list, `A` shall be a converted constant expression of type `T`;
the value of the parameter is `A` as converted. -/
def convertedConstantExpr (I : CppStd.Implementation) (E : ConstExpr) (T : CppStd.QualType) : Prop :=
  ∃ v, convert I E T = some v

theorem convertedConstantExpr_unique (I : CppStd.Implementation) (E : ConstExpr) (T : CppStd.QualType)
    (v₁ v₂ : ConstValue) (h₁ : convert I E T = some v₁) (h₂ : convert I E T = some v₂) : v₁ = v₂ :=
  Option.some.inj (h₁ ▸ h₂)

/-- A conventional implementation: 8-bit bytes, the minimum widths of Table
[basic.fundamental.width], 32-bit `long`, 128-bit `long double`. -/
def exampleImpl : CppStd.Implementation where
  charBit := 8
  charBit_ge := by decide
  width := fun t =>
    match t with
    | .signedChar | .unsignedChar | .char | .bool | .void | .nullptrT => 8
    | .short | .unsignedShort | .wcharT | .char8T | .char16T => 16
    | .int | .unsignedInt | .char32T | .float | .extFloat _ => 32
    | .long | .unsignedLong | .extSigned _ | .extUnsigned _ | .metaInfo => 32
    | .longLong | .unsignedLongLong | .double => 64
    | .longDouble => 128
  charIsSigned := true
  wcharIsSigned := false
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> simp [Fundamental.toUnsigned]

-- `int` to `signed char` with value 5: not narrowing; `2.5` to `int`: narrowing.
#guard intNarrowing exampleImpl 5 .int .signedChar = false
#guard intNarrowing exampleImpl 5 .double .int = true
#guard intNarrowing exampleImpl 200 .int .signedChar = true

-- Integral conversions: `5` stays `5` in every integer type wide enough;
-- a negative value converts modulo `2^N` to an unsigned type.
#guard intConvert exampleImpl 5 .int = 5
#guard intConvert exampleImpl (-1) .unsignedInt = 4294967295
#guard intConvert exampleImpl 300 .signedChar = 44
#guard intConvert exampleImpl 0 .bool = 0
#guard intConvert exampleImpl 7 .bool = 1

/-- Shorthand: pointer to (cv-qualified) type `t`. -/
def ptrTo (c : CppStd.CV) (t : CppStd.CppType) : CppStd.QualType := .mk {} (.pointer (.mk c t))

/-- Shorthand: lvalue reference to (cv-qualified) type `t`. -/
def refTo (c : CppStd.CV) (t : CppStd.CppType) : CppStd.QualType := .mk {} (.reference .lvalue (.mk c t))

/-- An integer literal of type `int`. -/
def intType : CppStd.QualType := .mk {} (.fundamental .int)

-- `C<{42}>` initializes an `int` from a braced-init-list ([temp.arg.nontype]/10 example).
#guard (convert exampleImpl (.braced [.intLit 42 .int]) intType == some (.int 42 .int))
#guard (convert exampleImpl (.intLit 5 .int) intType == some (.int 5 .int))
#guard (convert exampleImpl (.intLit 5 .longLong) intType == some (.int 5 .int))
-- a floating value is not a converted constant expression of integer type.
#guard (convert exampleImpl (.floatLit .double 25) intType == none)
-- `int` → `float` is not among the permitted conversions here (no
-- floating-integral conversion in a converted constant expression).
#guard (convert exampleImpl (.intLit 5 .int) (.mk {} (.fundamental .float)) == none)
-- `float` → `double` is a floating-point promotion.
#guard (convert exampleImpl (.floatLit .float 25) (.mk {} (.fundamental .double)) == some (.float .double 25))
-- `double` → `float` is not.
#guard (convert exampleImpl (.floatLit .double 25) (.mk {} (.fundamental .float)) == none)

/-- The example of [temp.arg.nontype]/10: `template<const int* pci> struct X` with
`int ai[10]`: `X<ai>` converts by array-to-pointer and qualification conversion. -/
def ai : ConstExpr := .arrayName (.mk {} (.fundamental .int)) 10

#guard (convert exampleImpl ai (ptrTo .c (.fundamental .int)) ==
  some (.address (.completeObject .static .external) (ptrTo .c (.fundamental .int))))
-- a pointer to `char` is not a valid target for `ai`.
#guard (convert exampleImpl ai (ptrTo .c (.fundamental .char)) == none)

/-- `template<const Y& b> struct Z` with `Y y`: `Z<y>` needs no conversion
but adds cv-qualification. -/
def yObj : ConstExpr := .object (.completeObject .static .external) (.mk {} (.class_ ⟨7⟩))

#guard (convert exampleImpl yObj (refTo .c (.class_ ⟨7⟩)) ==
  some (.address (.completeObject .static .external) (refTo .c (.class_ ⟨7⟩))))
-- a reference to an unrelated class is not a valid target.
#guard (convert exampleImpl yObj (refTo .c (.class_ ⟨8⟩)) == none)

/-- `template<int (&pa)[5]> struct W` with `int b[5]`: no conversion. -/
def b5 : ConstExpr := .arrayName (.mk {} (.fundamental .int)) 5

#guard (convert exampleImpl b5 (refTo {} (.array (.mk {} (.fundamental .int)) (some 5))) ==
  some (.address (.completeObject .static .external) (refTo {} (.array (.mk {} (.fundamental .int)) (some 5)))))
-- `b` of bound 5 cannot initialize a reference to `int[3]`.
#guard (convert exampleImpl b5 (refTo {} (.array (.mk {} (.fundamental .int)) (some 3))) == none)

/-- `template<void (*pf)(int)> struct A` with `void f(char)` and `void f(int)`:
`A<&f>` selects `f(int)`. -/
def fType (p : CppStd.Fundamental) : CppStd.QualType :=
  .mk {} (.function (.mk {} (.fundamental .void)) [.mk {} (.fundamental p)] false {} none false)

def fCands : List (Nat × CppStd.QualType) := [(1, fType .char), (2, fType .int)]

/-- The type `void (*)(int)`. -/
def fPtrType : CppStd.QualType := ptrTo {} (fType .int).ty

/-- The type `void (*)(long)`. -/
def fPtrTypeLong : CppStd.QualType := ptrTo {} (fType .long).ty

#guard (convert exampleImpl (.overload fCands) fPtrType == some (.address .function fPtrType))
-- no candidate has type `void(long)`.
#guard (convert exampleImpl (.overload fCands) fPtrTypeLong == none)

/-- A string literal object: the pointer conversion exists, but
[temp.arg.nontype]/8 rejects the designated object. -/
def sl : ConstExpr := .stringLit 0

#guard (convert exampleImpl sl (ptrTo .c (.fundamental .char)) ==
  some (.address .stringLiteral (ptrTo .c (.fundamental .char))))
#guard (match convert exampleImpl sl (ptrTo .c (.fundamental .char)) with
  | some (.address d _) => d.permitted
  | _ => true) = false
-- an object designating a subobject of a temporary likewise.
#guard (convert exampleImpl (.object (Designated.subobject .temporary) intType) (refTo {} (.fundamental .int)) == none)
-- a complete object of static storage duration with external linkage is fine.
#guard (convert exampleImpl (.object (.completeObject .static .external) intType) (refTo .c (.fundamental .int)) ==
  some (.address (.completeObject .static .external) (refTo .c (.fundamental .int))))
-- a function name decays to a pointer to function.
#guard (convert exampleImpl (.function (fType .int)) fPtrType == some (.address .function fPtrType))


/-- A value that converts is the integral conversion of the literal. -/
theorem convert_int_value (I : CppStd.Implementation) (v : Int) (t u : CppStd.Fundamental)
    (h : convert I (.intLit v t) (.mk {} (.fundamental u)) = some (.int w u)) :
    w = intConvert I v u := by
  simp only [convert] at h
  split at h
  · simp only [Option.some.injEq, ConstValue.int.injEq] at h
    exact (And.symm h).2.symm
  · simp at h

/-- An integral conversion of a representable value to a wider signed type
leaves the value unchanged. -/
theorem intConvert_wider_signed (I : CppStd.Implementation) (v : Int) (src to : CppStd.Fundamental)
    (hs : I.isSigned to = true) (hrep : I.representable to v) : intConvert I v to = v := by
  simp only [intConvert]
  have hb : to ≠ .bool := by
    intro h; subst h; simp [Implementation.isSigned] at hs; contradiction
  rw [if_neg hb, if_pos hs]
  simp only [Implementation.representable, hb, hs, if_false, if_true, Bool.false_eq_true] at hrep
  obtain ⟨h₁, h₂⟩ := hrep
  have hlo : (0 : Int) ≤ v + (2 : Int) ^ (I.width to - 1) := by omega
  have hhi : v + (2 : Int) ^ (I.width to - 1) < 2 * (2 : Int) ^ (I.width to - 1) := by omega
  rw [Int.emod_eq_of_lt hlo hhi]
  omega

end CppStd.Templates.Part01

import CppStd.Core

/-!
# Equality of types

`CppStd.QualType` and `CppStd.CppType` come without `DecidableEq`; this
module defines structural comparison, proves it sound, and gives a readable
code for each type, so that the examples of [dcl.name], [dcl.ptr], [dcl.mptr],
[dcl.array], [dcl.fct] can be checked.
-/

namespace CppStd.Declarations.Part02

mutual
  /-- Structural equality of possibly cv-qualified types. -/
  def eqQualType : QualType → QualType → Bool
    | .mk c₁ t₁, .mk c₂ t₂ => c₁ == c₂ && eqCppType t₁ t₂

  /-- Structural equality of types. -/
  def eqCppType : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer a, .pointer b => eqQualType a b
    | .reference k₁ a, .reference k₂ b => k₁ == k₂ && eqQualType a b
    | .array a n, .array b m => eqQualType a b && n == m
    | .function r₁ p₁ v₁ c₁ q₁ e₁, .function r₂ p₂ v₂ c₂ q₂ e₂ =>
        eqQualType r₁ r₂ && eqQualTypeList p₁ p₂ && v₁ == v₂ && c₁ == c₂ && q₁ == q₂ && e₁ == e₂
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c₁ a, .memberPointer c₂ b => c₁ == c₂ && eqQualType a b
    | _, _ => false

  /-- Pointwise equality of lists of types. -/
  def eqQualTypeList : List QualType → List QualType → Bool
    | [], [] => true
    | a :: xs, b :: ys => eqQualType a b && eqQualTypeList xs ys
    | _, _ => false
end

instance : BEq QualType := ⟨eqQualType⟩
instance : BEq CppType := ⟨eqCppType⟩
instance : BEq (List QualType) := ⟨eqQualTypeList⟩

/-! ## Size and soundness -/

mutual
  /-- Size of a type, for strong induction. -/
  def sizeQualType : QualType → Nat
    | .mk _ t => sizeCppType t + 1

  /-- Size of a type. -/
  def sizeCppType : CppType → Nat
    | .fundamental _ => 0
    | .pointer q => sizeQualType q + 1
    | .reference _ q => sizeQualType q + 1
    | .array q _ => sizeQualType q + 1
    | .function r ps _ _ _ _ => sizeQualType r + (ps.map sizeQualType).sum + 1
    | .class_ _ => 0
    | .enum _ => 0
    | .memberPointer _ q => sizeQualType q + 1
end

theorem sizeQualType_function_return (c : CV) (r : QualType) (ps : List QualType) v q e :
    sizeQualType r < sizeQualType (.mk c (.function r ps v c q e)) := by
  simp [sizeQualType, sizeCppType]
  omega

theorem lt_sum_of_mem {α : Type} (f : α → Nat) :
    ∀ {l : List α} {x}, x ∈ l → f x < (l.map f).sum + 1 := by
  intro l
  induction l with
  | nil => intro x h; cases h
  | cons a l ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h'
    · simp; omega
    · simp only [List.map_cons, List.sum_cons]
      have := ih h'
      omega

theorem sizeQualType_function_param (c : CV) (r : QualType) (ps : List QualType) v q e :
    ∀ x ∈ ps, sizeQualType x < sizeQualType (.mk c (.function r ps v c q e)) := by
  intro x hx
  simp only [sizeQualType, sizeCppType]
  have := lt_sum_of_mem sizeQualType hx
  omega

/-- Pointwise comparison of lists whose elements have size at most `n`, given
soundness for all types of size at most `n`. -/
theorem list_eq_of_sound (h : ∀ a b, sizeQualType a ≤ n → eqQualType a b = true → a = b) :
    ∀ xs ys, (∀ a ∈ xs, sizeQualType a ≤ n) → eqQualTypeList xs ys = true → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ hall
    cases ys with
    | nil => rfl
    | cons y ys => simp [eqQualTypeList] at hall
  | cons x xs ih =>
    intro ys hlt hall
    cases ys with
    | nil => simp [eqQualTypeList] at hall
    | cons y ys =>
      simp only [eqQualTypeList, Bool.and_eq_true] at hall
      have hxy : x = y := h x y (hlt x (by simp)) hall.1
      subst hxy
      exact congrArg (List.cons _) (ih ys (fun a ha => hlt a (by simp [ha])) hall.2)

/-- The equality test of a `CV` or `Bool` decides propositional equality. -/
theorem eq_of_beq_true {α : Type} [DecidableEq α] {a b : α} (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

/-- Soundness by strong induction on a size bound. -/
theorem eqQualType_sound_aux : ∀ n a b, sizeQualType a ≤ n → eqQualType a b = true → a = b := by
  intro n
  induction n with
  | zero =>
    intro a b hle _
    cases a with
    | mk c t => cases t <;> simp [sizeQualType, sizeCppType] at hle
  | succ n ih =>
    intro a b hle h
    match a, b, h with
    | .mk c₁ (.fundamental f), .mk c₂ g, h =>
      cases g with
      | fundamental g' =>
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        rw [eq_of_beq_true h.1, eq_of_beq_true h.2]
      | _ => simp [eqQualType, eqCppType] at h
    | .mk c₁ (.class_ e₁), .mk c₂ g, h =>
      cases g with
      | class_ e₂ =>
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        rw [eq_of_beq_true h.1, eq_of_beq_true h.2]
      | _ => simp [eqQualType, eqCppType] at h
    | .mk c₁ (.enum e₁), .mk c₂ g, h =>
      cases g with
      | enum e₂ =>
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        rw [eq_of_beq_true h.1, eq_of_beq_true h.2]
      | _ => simp [eqQualType, eqCppType] at h
    | .mk c₁ (.pointer p), .mk c₂ g, h =>
      cases g with
      | pointer q =>
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        rw [ih p q (by simp [sizeQualType, sizeCppType] at hle ⊢; omega) h.2, eq_of_beq_true h.1]
      | _ => simp [eqQualType, eqCppType] at h
    | .mk c₁ (.reference k₁ p), .mk c₂ g, h =>
      cases g with
      | reference k₂ q =>
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        rw [ih p q (by simp [sizeQualType, sizeCppType] at hle ⊢; omega) h.2.2,
          eq_of_beq_true h.2.1, eq_of_beq_true h.1]
      | _ => simp [eqQualType, eqCppType] at h
    | .mk c₁ (.array p m), .mk c₂ g, h =>
      cases g with
      | array q m' =>
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        have hm : m = m' := by cases m <;> cases m' <;> simp_all
        rw [ih p q (by simp [sizeQualType, sizeCppType] at hle ⊢; omega) h.2.1, hm, eq_of_beq_true h.1]
      | _ => simp [eqQualType, eqCppType] at h
    | .mk c₁ (.memberPointer e₁ p), .mk c₂ g, h =>
      cases g with
      | memberPointer e₂ q =>
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        rw [ih p q (by simp [sizeQualType, sizeCppType] at hle ⊢; omega) h.2.2,
          eq_of_beq_true h.2.1, eq_of_beq_true h.1]
      | _ => simp [eqQualType, eqCppType] at h
    | .mk c₁ (.function r xs v₁ c₁' q₁ e₁), .mk c₂ g, h =>
      revert h
      cases g with
      | function r₂ ys v₂ c₂' q₂ e₂ =>
        intro h
        simp only [eqQualType, eqCppType, Bool.and_eq_true] at h
        have hr : eqQualType r r₂ = true := h.2.1.1.1.1.1
        have hp : eqQualTypeList xs ys = true := h.2.1.1.1.1.2
        have hv : (v₁ == v₂) = true := h.2.1.1.1.2
        have hc : (c₁' == c₂') = true := h.2.1.1.2
        have hq : q₁ = q₂ := by
          have hq' : (q₁ == q₂) = true := h.2.1.2
          cases q₁ <;> cases q₂ <;> simp_all
        have he : (e₁ == e₂) = true := h.2.2
        have hr' : r = r₂ := ih r r₂ (by simp [sizeQualType, sizeCppType] at hle ⊢; omega) hr
        have hlt' : ∀ x ∈ xs, sizeQualType x ≤ n := by
          intro x hx
          have hx' := sizeQualType_function_param c₁ r xs v₁ q₁ e₁ x hx
          simp only [sizeQualType, sizeCppType] at hle hx' ⊢
          omega
        have hps : xs = ys := list_eq_of_sound (n := n)
          (fun a b ha hab => ih a b ha hab) xs ys hlt' hp
        rw [hr', hps, eq_of_beq_true hv, eq_of_beq_true hc, hq, eq_of_beq_true he,
          eq_of_beq_true h.1]
      | _ =>
        intro h
        simp [eqQualType, eqCppType] at h

/-- Soundness: types that compare equal are equal. -/
theorem eqQualType_sound (a b : QualType) (h : eqQualType a b = true) : a = b :=
  eqQualType_sound_aux (sizeQualType a) a b (Nat.le_refl _) h

/-- Soundness for unqualified types. -/
theorem eqCppType_sound (a b : CppType) (h : eqCppType a b = true) : a = b :=
  congrArg QualType.ty (eqQualType_sound (.mk {} a) (.mk {} b) h)

/-! ## Display -/

mutual
  /-- Readable code of a possibly cv-qualified type. -/
  def codeQualType : QualType → String
    | .mk c t =>
        (if c.const then "const " else "") ++ (if c.volatile then "volatile " else "") ++ codeCppType t

  /-- Readable code of a type. -/
  def codeCppType : CppType → String
    | .fundamental .void => "void" | .fundamental .nullptrT => "std::nullptr_t" | .fundamental .bool => "bool"
    | .fundamental .char => "char" | .fundamental .signedChar => "signed char"
    | .fundamental .unsignedChar => "unsigned char" | .fundamental .char8T => "char8_t"
    | .fundamental .char16T => "char16_t" | .fundamental .char32T => "char32_t"
    | .fundamental .wcharT => "wchar_t" | .fundamental .short => "short"
    | .fundamental .unsignedShort => "unsigned short" | .fundamental .int => "int"
    | .fundamental .unsignedInt => "unsigned int" | .fundamental .long => "long"
    | .fundamental .unsignedLong => "unsigned long" | .fundamental .longLong => "long long"
    | .fundamental .unsignedLongLong => "unsigned long long"
    | .fundamental (.extSigned i) => "ext-signed#" ++ toString i
    | .fundamental (.extUnsigned i) => "ext-unsigned#" ++ toString i
    | .fundamental .float => "float" | .fundamental .double => "double"
    | .fundamental .longDouble => "long double" | .fundamental (.extFloat i) => "ext-float#" ++ toString i
    | .fundamental .metaInfo => "std::meta::info"
    | .pointer q => codeQualType q ++ "*"
    | .reference .lvalue q => codeQualType q ++ "&"
    | .reference .rvalue q => codeQualType q ++ "&&"
    | .array q (some n) => codeQualType q ++ "[" ++ toString n ++ "]"
    | .array q none => codeQualType q ++ "[]"
    | .function r ps v c q e =>
        codeQualType r ++ "(" ++ String.intercalate ", " (ps.map codeQualType) ++
          (if v then ", ..." else "") ++ ")" ++
          (if c.const then " const" else "") ++ (if c.volatile then " volatile" else "") ++
          (match q with | some .lvalue => " &" | some .rvalue => " &&" | none => "") ++
          (if e then " noexcept" else "")
    | .class_ e => "class#" ++ toString e.id
    | .enum e => "enum#" ++ toString e.id
    | .memberPointer c q => codeQualType q ++ " class#" ++ toString c.id ++ "::*"
end

instance : Repr QualType where
  reprPrec q _ := codeQualType q

instance : Repr CppType where
  reprPrec t _ := codeCppType t

end CppStd.Declarations.Part02

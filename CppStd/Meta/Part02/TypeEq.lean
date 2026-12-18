import CppStd.Core

set_option linter.unusedSimpArgs false

/-!
# Decidable equality for the types of `CppStd.Core`

`CppStd.Core` provides no `DecidableEq` for `CppType`/`QualType`. The two
definitions are mutually recursive (a pointer's pointee is a `QualType`, a
`QualType` wraps a `CppType`), so they are defined by well-founded recursion on
the size of the types.
-/

namespace CppStd.Meta.Part02

mutual
  /-- Number of nodes of a `CppType`. -/
  def sizeType : CppType → Nat
    | .fundamental _ | .class_ _ | .enum _ => 1
    | .pointer p | .reference _ p | .array p _ | .memberPointer _ p => sizeQual p + 1
    | .function r ps _ _ _ _ => sizeQual r + sizeQualList ps + 1
  /-- Number of nodes of a `QualType` (one more than its `CppType`). -/
  def sizeQual : QualType → Nat
    | .mk _ t => sizeType t + 1
  /-- Total size of a list of types, counting one per cons so that an element is
  strictly smaller than the list it is in. -/
  def sizeQualList : List QualType → Nat
    | [] => 0
    | p :: ps => sizeQual p + 1 + sizeQualList ps
end

theorem sizeQual_pos (p : QualType) : 1 ≤ sizeQual p := by
  cases p with | mk c t => simp only [sizeQual, sizeType]; omega

/-- `Decidable (p ∧ q)` from explicit decisions. -/
def decAnd {p q : Prop} (dp : Decidable p) (dq : Decidable q) : Decidable (p ∧ q) :=
  @instDecidableAnd p q dp dq

/-- Transfer a decision along an iff (`h : goal ↔ decided`). -/
def decIff' {p q : Prop} (h : p ↔ q) (d : Decidable q) : Decidable p :=
  if hq : q then isTrue (h.2 hq) else isFalse (fun hp => hq (h.1 hp))


mutual
  /-- Decidable equality of `CppType`. -/
  def decEqType : (a b : CppType) → Decidable (a = b)
    | .fundamental f, .fundamental g =>
      decIff' (by simp : CppType.fundamental f = CppType.fundamental g ↔ f = g) inferInstance
    | .pointer p, .pointer q =>
      decIff' (by simp : CppType.pointer p = CppType.pointer q ↔ p = q) (decEqQual p q)
    | .reference k₁ r₁, .reference k₂ r₂ =>
      decIff' (by simp : CppType.reference k₁ r₁ = CppType.reference k₂ r₂ ↔ k₁ = k₂ ∧ r₁ = r₂)
        (decAnd inferInstance (decEqQual r₁ r₂))
    | .array e₁ b₁, .array e₂ b₂ =>
      decIff' (by simp : CppType.array e₁ b₁ = CppType.array e₂ b₂ ↔ e₁ = e₂ ∧ b₁ = b₂)
        (decAnd (decEqQual e₁ e₂) inferInstance)
    | .function r₁ ps₁ v₁ c₁ q₁ n₁, .function r₂ ps₂ v₂ c₂ q₂ n₂ => by
      refine decIff' (q := r₁ = r₂ ∧ ps₁ = ps₂ ∧ v₁ = v₂ ∧ c₁ = c₂ ∧ q₁ = q₂ ∧ n₁ = n₂) (by simp) ?_
      refine @instDecidableAnd _ _ (decEqQual r₁ r₂) ?_
      exact @instDecidableAnd _ _ (decEqList ps₁ ps₂) inferInstance
    | .class_ c₁, .class_ c₂ =>
      decIff' (by simp : CppType.class_ c₁ = CppType.class_ c₂ ↔ c₁ = c₂) inferInstance
    | .enum c₁, .enum c₂ =>
      decIff' (by simp : CppType.enum c₁ = CppType.enum c₂ ↔ c₁ = c₂) inferInstance
    | .memberPointer c₁ m₁, .memberPointer c₂ m₂ =>
      decIff' (by simp : CppType.memberPointer c₁ m₁ = CppType.memberPointer c₂ m₂ ↔ c₁ = c₂ ∧ m₁ = m₂)
        (decAnd inferInstance (decEqQual m₁ m₂))
    | .fundamental _, .pointer _ | .fundamental _, .reference _ _ | .fundamental _, .array _ _ | .fundamental _, .function _ _ _ _ _ _ | .fundamental _, .class_ _ | .fundamental _, .enum _ | .fundamental _, .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .pointer _, .fundamental _ | .pointer _, .reference _ _ | .pointer _, .array _ _ | .pointer _, .function _ _ _ _ _ _ | .pointer _, .class_ _ | .pointer _, .enum _ | .pointer _, .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .reference _ _, .fundamental _ | .reference _ _, .pointer _ | .reference _ _, .array _ _ | .reference _ _, .function _ _ _ _ _ _ | .reference _ _, .class_ _ | .reference _ _, .enum _ | .reference _ _, .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .array _ _, .fundamental _ | .array _ _, .pointer _ | .array _ _, .reference _ _ | .array _ _, .function _ _ _ _ _ _ | .array _ _, .class_ _ | .array _ _, .enum _ | .array _ _, .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .function _ _ _ _ _ _, .fundamental _ | .function _ _ _ _ _ _, .pointer _ | .function _ _ _ _ _ _, .reference _ _ | .function _ _ _ _ _ _, .array _ _ | .function _ _ _ _ _ _, .class_ _ | .function _ _ _ _ _ _, .enum _ | .function _ _ _ _ _ _, .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .class_ _, .fundamental _ | .class_ _, .pointer _ | .class_ _, .reference _ _ | .class_ _, .array _ _ | .class_ _, .function _ _ _ _ _ _ | .class_ _, .enum _ | .class_ _, .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .enum _, .fundamental _ | .enum _, .pointer _ | .enum _, .reference _ _ | .enum _, .array _ _ | .enum _, .function _ _ _ _ _ _ | .enum _, .class_ _ | .enum _, .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .memberPointer _ _, .fundamental _ | .memberPointer _ _, .pointer _ | .memberPointer _ _, .reference _ _ | .memberPointer _ _, .array _ _ | .memberPointer _ _, .function _ _ _ _ _ _ | .memberPointer _ _, .class_ _ | .memberPointer _ _, .enum _ => isFalse (fun h => nomatch h)
  /-- Decidable equality of lists of `QualType`. -/
  def decEqList : (xs ys : List QualType) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | _ :: _, [] | [], _ :: _ => isFalse (by simp)
    | x :: xs, y :: ys =>
      decIff' (List.cons.injEq x xs y ys ▸ Iff.rfl) (decAnd (decEqQual x y) (decEqList xs ys))
  /-- Decidable equality of `QualType`. -/
  def decEqQual : (a b : QualType) → Decidable (a = b)
    | .mk c₁ t₁, .mk c₂ t₂ =>
      decIff' (by simp : QualType.mk c₁ t₁ = QualType.mk c₂ t₂ ↔ c₁ = c₂ ∧ t₁ = t₂)
        (decAnd inferInstance (decEqType t₁ t₂))
end

mutual
  /-- A structural text representation of a `CppType`. -/
  def reprType : CppType → String
    | .fundamental f => "fundamental " ++ toString (repr f)
    | .pointer p => "pointer (" ++ reprQual p ++ ")"
    | .reference k r => "reference " ++ (repr k).pretty ++ " (" ++ reprQual r ++ ")"
    | .array e b => "array (" ++ reprQual e ++ ") " ++ (repr b).pretty
    | .function r ps v c q n =>
      "function (" ++ reprQual r ++ ") (" ++ String.intercalate ", " (ps.map reprQual) ++ ") " ++
        (repr v).pretty ++ " " ++ (repr c).pretty ++ " " ++ (repr q).pretty ++ " " ++
        (repr n).pretty
    | .class_ c => "class_ " ++ (repr c).pretty
    | .enum c => "enum " ++ (repr c).pretty
    | .memberPointer c m => "memberPointer " ++ (repr c).pretty ++ " (" ++ reprQual m ++ ")"
  /-- A structural text representation of a `QualType`. -/
  def reprQual : QualType → String
    | .mk c t => "(" ++ (repr c).pretty ++ ") " ++ reprType t
end

instance : Repr CppType := ⟨fun t _ => reprType t⟩
instance : Repr QualType := ⟨fun t _ => reprQual t⟩

instance : DecidableEq CppType := decEqType
instance : DecidableEq QualType := decEqQual

end CppStd.Meta.Part02

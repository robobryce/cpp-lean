import CppStd.Core

/-!
# Decidable equality of types

`CppStd.Core` does not provide `DecidableEq` for the mutually defined
`QualType`/`CppType`; the range-access rules of [range.access] compare types
("of the same type", `same_as`), so it is derived here by hand.
-/

namespace CppStd.Ranges.Part01

mutual
/-- Decidable equality of `QualType` (needed for "the same type" in
[range.access.rbegin]/2 and `same_as` in [range.refinements]/5). -/
def decEqQualType : (a b : QualType) → Decidable (a = b)
  | .mk c₁ t₁, .mk c₂ t₂ =>
    if hc : c₁ = c₂ then
      match decEqCppType t₁ t₂ with
      | isTrue ht => isTrue (by rw [hc, ht])
      | isFalse ht => isFalse (fun h => by cases h; exact ht rfl)
    else isFalse (fun h => by cases h; exact hc rfl)

/-- Decidable equality of lists of `QualType` (parameter-type-lists). -/
def decEqQualTypeList : (a b : List QualType) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | x :: xs, y :: ys =>
    match decEqQualType x y with
    | isTrue hx =>
      match decEqQualTypeList xs ys with
      | isTrue hxs => isTrue (by rw [hx, hxs])
      | isFalse hxs => isFalse (fun h => by cases h; exact hxs rfl)
    | isFalse hx => isFalse (fun h => by cases h; exact hx rfl)

/-- Decidable equality of `CppType`. -/
def decEqCppType : (a b : CppType) → Decidable (a = b)
  | .fundamental a, .fundamental b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (fun e => by cases e; exact h rfl)
  | .pointer a, .pointer b =>
    match decEqQualType a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .reference k₁ a, .reference k₂ b =>
    if hk : k₁ = k₂ then
      match decEqQualType a b with
      | isTrue h => isTrue (by rw [hk, h])
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    else isFalse (fun e => by cases e; exact hk rfl)
  | .array a n₁, .array b n₂ =>
    if hn : n₁ = n₂ then
      match decEqQualType a b with
      | isTrue h => isTrue (by rw [hn, h])
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    else isFalse (fun e => by cases e; exact hn rfl)
  | .function r₁ p₁ v₁ c₁ q₁ n₁, .function r₂ p₂ v₂ c₂ q₂ n₂ =>
    if hr : v₁ = v₂ ∧ c₁ = c₂ ∧ q₁ = q₂ ∧ n₁ = n₂ then
      match decEqQualType r₁ r₂ with
      | isTrue h =>
        match decEqQualTypeList p₁ p₂ with
        | isTrue hp => isTrue (by rw [h, hp, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])
        | isFalse hp => isFalse (fun e => by cases e; exact hp rfl)
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    else isFalse (fun e => by cases e; exact hr ⟨rfl, rfl, rfl, rfl⟩)
  | .class_ a, .class_ b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (fun e => by cases e; exact h rfl)
  | .enum a, .enum b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (fun e => by cases e; exact h rfl)
  | .memberPointer k₁ a, .memberPointer k₂ b =>
    if hk : k₁ = k₂ then
      match decEqQualType a b with
      | isTrue h => isTrue (by rw [hk, h])
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    else isFalse (fun e => by cases e; exact hk rfl)
  | .fundamental .., .pointer .. => isFalse nofun
  | .fundamental .., .reference .. => isFalse nofun
  | .fundamental .., .array .. => isFalse nofun
  | .fundamental .., .function .. => isFalse nofun
  | .fundamental .., .class_ .. => isFalse nofun
  | .fundamental .., .enum .. => isFalse nofun
  | .fundamental .., .memberPointer .. => isFalse nofun
  | .pointer .., .fundamental .. => isFalse nofun
  | .pointer .., .reference .. => isFalse nofun
  | .pointer .., .array .. => isFalse nofun
  | .pointer .., .function .. => isFalse nofun
  | .pointer .., .class_ .. => isFalse nofun
  | .pointer .., .enum .. => isFalse nofun
  | .pointer .., .memberPointer .. => isFalse nofun
  | .reference .., .fundamental .. => isFalse nofun
  | .reference .., .pointer .. => isFalse nofun
  | .reference .., .array .. => isFalse nofun
  | .reference .., .function .. => isFalse nofun
  | .reference .., .class_ .. => isFalse nofun
  | .reference .., .enum .. => isFalse nofun
  | .reference .., .memberPointer .. => isFalse nofun
  | .array .., .fundamental .. => isFalse nofun
  | .array .., .pointer .. => isFalse nofun
  | .array .., .reference .. => isFalse nofun
  | .array .., .function .. => isFalse nofun
  | .array .., .class_ .. => isFalse nofun
  | .array .., .enum .. => isFalse nofun
  | .array .., .memberPointer .. => isFalse nofun
  | .function .., .fundamental .. => isFalse nofun
  | .function .., .pointer .. => isFalse nofun
  | .function .., .reference .. => isFalse nofun
  | .function .., .array .. => isFalse nofun
  | .function .., .class_ .. => isFalse nofun
  | .function .., .enum .. => isFalse nofun
  | .function .., .memberPointer .. => isFalse nofun
  | .class_ .., .fundamental .. => isFalse nofun
  | .class_ .., .pointer .. => isFalse nofun
  | .class_ .., .reference .. => isFalse nofun
  | .class_ .., .array .. => isFalse nofun
  | .class_ .., .function .. => isFalse nofun
  | .class_ .., .enum .. => isFalse nofun
  | .class_ .., .memberPointer .. => isFalse nofun
  | .enum .., .fundamental .. => isFalse nofun
  | .enum .., .pointer .. => isFalse nofun
  | .enum .., .reference .. => isFalse nofun
  | .enum .., .array .. => isFalse nofun
  | .enum .., .function .. => isFalse nofun
  | .enum .., .class_ .. => isFalse nofun
  | .enum .., .memberPointer .. => isFalse nofun
  | .memberPointer .., .fundamental .. => isFalse nofun
  | .memberPointer .., .pointer .. => isFalse nofun
  | .memberPointer .., .reference .. => isFalse nofun
  | .memberPointer .., .array .. => isFalse nofun
  | .memberPointer .., .function .. => isFalse nofun
  | .memberPointer .., .class_ .. => isFalse nofun
  | .memberPointer .., .enum .. => isFalse nofun
end

/-- [basic.types]: equality of types is decidable. -/
instance : DecidableEq QualType := decEqQualType
/-- [basic.types]: equality of types is decidable. -/
instance : DecidableEq CppType := decEqCppType

end CppStd.Ranges.Part01

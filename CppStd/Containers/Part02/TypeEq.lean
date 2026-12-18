import CppStd.Core

/-!
# Decidable equality on `QualType` and `CppType`

The mutually recursive type definitions in `CppStd/Core.lean` carry no derived
`DecidableEq` instance (Lean does not derive instances for mutual blocks).
This module supplies the instance by structural recursion, so that tables over
types (such as the node handle compatibility table) can be evaluated with
`decide`.
-/

namespace CppStd.Containers.Part02

/-- Transport a decision along an equivalence with an equation. -/
def decOfIff {α : Type} {a b : α} {p : Prop} (h : p ↔ a = b) (d : Decidable p) : Decidable (a = b) :=
  match d with
  | isTrue hp => isTrue (h.mp hp)
  | isFalse hp => isFalse (fun e => hp (h.mpr e))

/-- Conjunction of decidable propositions, without instance search. -/
def andDec {p q : Prop} (dp : Decidable p) (dq : Decidable q) : Decidable (p ∧ q) :=
  match dp, dq with
  | isTrue hp, isTrue hq => isTrue ⟨hp, hq⟩
  | isFalse hp, _ => isFalse (fun h => hp h.1)
  | _, isFalse hq => isFalse (fun h => hq h.2)

mutual
  /-- Decidable equality on lists of qualified types. -/
  def decEqQualTypeList : (as bs : List QualType) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        decOfIff (by simp [List.cons.injEq]) (andDec (decEqQualType a b) (decEqQualTypeList as bs))
    | [], _ :: _ | _ :: _, [] => isFalse (fun h => nomatch h)

  /-- Decidable equality on qualified types. -/
  def decEqQualType : (a b : QualType) → Decidable (a = b)
    | .mk c1 t1, .mk c2 t2 =>
        decOfIff (by simp [QualType.mk.injEq])
          (andDec (inferInstance : Decidable (c1 = c2)) (decEqCppType t1 t2))

  /-- Decidable equality on C++ types. -/
  def decEqCppType : (a b : CppType) → Decidable (a = b)
    | .fundamental t1, b =>
        match b with
        | .fundamental t2 => decOfIff (by simp [CppType.fundamental.injEq])
            (inferInstance : Decidable (t1 = t2))
        | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _ | .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .pointer p1, b =>
        match b with
        | .pointer p2 => decOfIff (by simp [CppType.pointer.injEq])
            (decEqQualType p1 p2)
        | .fundamental _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _ | .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .reference k1 r1, b =>
        match b with
        | .reference k2 r2 => decOfIff (by simp [CppType.reference.injEq])
            (andDec (inferInstance : Decidable (k1 = k2)) (decEqQualType r1 r2))
        | .fundamental _ | .pointer _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _ | .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .array e1 b1, b =>
        match b with
        | .array e2 b2 => decOfIff (by simp [CppType.array.injEq])
            (andDec (decEqQualType e1 e2) (inferInstance : Decidable (b1 = b2)))
        | .fundamental _ | .pointer _ | .reference _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _ | .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .function r1 ps1 v1 c1 f1 n1, b =>
        match b with
        | .function r2 ps2 v2 c2 f2 n2 => decOfIff (by simp [CppType.function.injEq])
            (andDec (decEqQualType r1 r2)
              (andDec (decEqQualTypeList ps1 ps2)
                (andDec (inferInstance : Decidable (v1 = v2))
                  (andDec (inferInstance : Decidable (c1 = c2))
                    (andDec (inferInstance : Decidable (f1 = f2)) (inferInstance : Decidable (n1 = n2)))))))
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .class_ _ | .enum _ | .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .class_ i1, b =>
        match b with
        | .class_ i2 => decOfIff (by simp [CppType.class_.injEq])
            (inferInstance : Decidable (i1 = i2))
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .enum _ | .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .enum i1, b =>
        match b with
        | .enum i2 => decOfIff (by simp [CppType.enum.injEq])
            (inferInstance : Decidable (i1 = i2))
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .memberPointer _ _ => isFalse (fun h => nomatch h)
    | .memberPointer c1 m1, b =>
        match b with
        | .memberPointer c2 m2 => decOfIff (by simp [CppType.memberPointer.injEq])
            (andDec (inferInstance : Decidable (c1 = c2)) (decEqQualType m1 m2))
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _ => isFalse (fun h => nomatch h)
end


/-- Decidable equality on qualified types. -/
instance : DecidableEq QualType := decEqQualType

/-- Decidable equality on C++ types. -/
instance : DecidableEq CppType := decEqCppType

end CppStd.Containers.Part02

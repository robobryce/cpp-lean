import CppStd.Core

/-!
# Decidable equality for the type vocabulary

`CppStd.Core` leaves `QualType`/`CppType` without `DecidableEq`; `deriving`
does not apply to mutual inductives, so the decision procedures are written
by hand here.
-/

namespace CppStd.Expressions.Part01

set_option linter.unusedVariables false
set_option linter.defProp false

/-- Decision procedure for conjunctions with explicit arguments (usable inside
a `mutual` block where instances are not yet available). -/
def decAnd {p q : Prop} (dp : Decidable p) (dq : Decidable q) : Decidable (p ∧ q) :=
  match dp, dq with
  | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
  | isFalse h1, _ => isFalse (fun h => h1 h.1)
  | _, isFalse h2 => isFalse (fun h => h2 h.2)

/-- Decision procedure for a type with decidable equality. -/
def decInst {α : Type} [DecidableEq α] : (a b : α) → Decidable (a = b) := fun a b => inferInstanceAs (Decidable (a = b))

/-- Decide the equality of two pairs from decisions on their components (given
as values, so that recursive calls appear as direct applications). -/
def decProdD {α β : Type} {p q : α × β}
    (da : Decidable (p.1 = q.1)) (db : Decidable (p.2 = q.2)) : Decidable (p = q) :=
  @dite _ (p.1 = q.1 ∧ p.2 = q.2) (decAnd da db)
    (fun h => isTrue (Prod.ext h.1 h.2))
    (fun h => isFalse (fun e => h (by
      cases p
      cases q
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)))

/-- Decide `mk a = mk b` for a constructor `mk` applied to packed arguments,
from a decision on the arguments and the constructor's injectivity. -/
def decByFields {α β : Type} (mk : α → β) (a b : α) (dec : Decidable (a = b))
    (inj : ∀ a b : α, mk a = mk b → a = b) : Decidable (mk a = mk b) :=
  @dite _ (a = b) dec
    (fun h => isTrue (congrArg _ h))
    (fun h => isFalse (fun e => h (inj a b e)))

/-- Injectivity of a two-field constructor, arguments packed in a pair; `nc`
is the constructor's `noConfusion`. -/
theorem inj₂ {α β γ : Type} {mk : α → β → γ}
    (nc : ∀ {P : Prop} {a : α} {b : β} {a' : α} {b' : β}, mk a b = mk a' b' → (a = a' → b = b' → P) → P) :
    ∀ (p q : α × β), mk p.1 p.2 = mk q.1 q.2 → p = q := fun (a, b) (a', b') e =>
      nc (P := (a, b) = (a', b')) e (fun h1 h2 => by
        rw [Prod.mk.injEq]
        exact ⟨h1, h2⟩)

/-- Injectivity of a six-field constructor, arguments packed right-nested. -/
theorem inj₆ {α β γ δ ε ζ η : Type} {mk : α → β → γ → δ → ε → ζ → η}
    (nc : ∀ {P : Prop} {a : α} {b : β} {c : γ} {d : δ} {e : ε} {f : ζ} {a' : α} {b' : β} {c' : γ}
      {d' : δ} {e' : ε} {f' : ζ}, mk a b c d e f = mk a' b' c' d' e' f' →
      (a = a' → b = b' → c = c' → d = d' → e = e' → f = f' → P) → P) :
    ∀ (p q : α × (β × (γ × (δ × (ε × ζ))))),
      mk p.1 (p.2.1) (p.2.2.1) (p.2.2.2.1) (p.2.2.2.2.1) (p.2.2.2.2.2) =
        mk q.1 (q.2.1) (q.2.2.1) (q.2.2.2.1) (q.2.2.2.2.1) (q.2.2.2.2.2) → p = q :=
  fun (a, (b, (c, (d, (e, f))))) (a', (b', (c', (d', (e', f'))))) heq =>
      nc (P := (a, (b, (c, (d, (e, f))))) = (a', (b', (c', (d', (e', f')))))) heq
        (fun h1 h2 h3 h4 h5 h6 => by
          simp only [Prod.mk.injEq]
          exact ⟨h1, h2, h3, h4, h5, h6⟩)

/- Decidable equality for the mutually defined types of `CppStd.Core`, which
it leaves underderived (`deriving` does not apply to mutual inductives). -/
mutual

  def QualType.decEqAux : (a b : QualType) → Decidable (a = b)
    | .mk c1 t1, .mk c2 t2 =>
        decByFields (fun p : CV × CppType => QualType.mk p.1 p.2)
          (c1, t1) (c2, t2) (decProdD (decInst c1 c2) (CppType.decEqAux t1 t2))
          (inj₂ (fun {P _ _ _ _} h => QualType.noConfusion h))
  termination_by a b => sizeOf a + sizeOf b

  def CppType.decEqAux : (a b : CppType) → Decidable (a = b) := fun a b => match a with
    | CppType.fundamental x0 =>
        match b with
        | .fundamental y0 => decByFields (CppType.fundamental) x0 y0 (decInst x0 y0)
            (fun _ _ e => CppType.noConfusion e id)
        | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _
          | .memberPointer _ _ => isFalse (fun e => nomatch e)
    | CppType.pointer x0 =>
        match b with
        | .pointer y0 => decByFields (CppType.pointer) x0 y0 (QualType.decEqAux x0 y0)
            (fun _ _ e => CppType.noConfusion e id)
        | .fundamental _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _
          | .memberPointer _ _ => isFalse (fun e => nomatch e)
    | CppType.reference x0 x1 =>
        match b with
        | .reference y0 y1 =>
            decByFields (fun p : RefKind × QualType => CppType.reference p.1 p.2)
              (x0, x1) (y0, y1) (decProdD (decInst x0 y0) (QualType.decEqAux x1 y1))
              (inj₂ (fun {P _ _ _ _} h => CppType.noConfusion h))
        | .fundamental _ | .pointer _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _
          | .memberPointer _ _ => isFalse (fun e => nomatch e)
    | CppType.array x0 x1 =>
        match b with
        | .array y0 y1 =>
            decByFields (fun p : QualType × Option Nat => CppType.array p.1 p.2)
              (x0, x1) (y0, y1) (decProdD (QualType.decEqAux x0 y0) (decInst x1 y1))
              (inj₂ (fun {P _ _ _ _} h => CppType.noConfusion h))
        | .fundamental _ | .pointer _ | .reference _ _ | .function _ _ _ _ _ _ | .class_ _ | .enum _
          | .memberPointer _ _ => isFalse (fun e => nomatch e)
    | CppType.function x0 x1 x2 x3 x4 x5 =>
        match b with
        | .function y0 y1 y2 y3 y4 y5 =>
            decByFields
              (fun p : QualType × (List QualType × (Bool × (CV × (RefQualifier × Bool)))) =>
                CppType.function p.1 (p.2.1) (p.2.2.1) (p.2.2.2.1) (p.2.2.2.2.1) (p.2.2.2.2.2))
              (x0, (x1, (x2, (x3, (x4, x5))))) (y0, (y1, (y2, (y3, (y4, y5)))))
              (decProdD (QualType.decEqAux x0 y0)
                (decProdD (decEqQualList x1 y1)
                  (decProdD (decInst x2 y2)
                    (decProdD (decInst x3 y3) (decProdD (decInst x4 y4) (decInst x5 y5))))))
              (inj₆ (fun {P a b c d e f a' b' c' d' e' f'} h => CppType.noConfusion h))
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .class_ _ | .enum _
          | .memberPointer _ _ => isFalse (fun e => nomatch e)
    | CppType.class_ x0 =>
        match b with
        | .class_ y0 => decByFields (CppType.class_) x0 y0 (decInst x0 y0)
            (fun _ _ e => CppType.noConfusion e id)
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .enum _
          | .memberPointer _ _ => isFalse (fun e => nomatch e)
    | CppType.enum x0 =>
        match b with
        | .enum y0 => decByFields (CppType.enum) x0 y0 (decInst x0 y0)
            (fun _ _ e => CppType.noConfusion e id)
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _
          | .memberPointer _ _ => isFalse (fun e => nomatch e)
    | CppType.memberPointer x0 x1 =>
        match b with
        | .memberPointer y0 y1 =>
            decByFields (fun p : EntityId × QualType => CppType.memberPointer p.1 p.2)
              (x0, x1) (y0, y1) (decProdD (decInst x0 y0) (QualType.decEqAux x1 y1))
              (inj₂ (fun {P _ _ _ _} h => CppType.noConfusion h))
        | .fundamental _ | .pointer _ | .reference _ _ | .array _ _ | .function _ _ _ _ _ _ | .class_ _
          | .enum _ => isFalse (fun e => nomatch e)
  termination_by a b => sizeOf a + sizeOf b

  def decEqQualList : (a b : List QualType) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        @dite _ (x = y ∧ xs = ys) (decAnd (QualType.decEqAux x y) (decEqQualList xs ys))
          (fun h => isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl))
          (fun h => isFalse (fun e => h (by
            injection e with h1 h2
            exact ⟨h1, h2⟩)))
    | _ :: _, [] => isFalse (fun e => nomatch e)
    | [], _ :: _ => isFalse (fun e => nomatch e)
  termination_by a b => sizeOf a + sizeOf b

end

instance : DecidableEq QualType := QualType.decEqAux
instance : DecidableEq CppType := CppType.decEqAux

#guard decide (CppType.fundamental .int = CppType.fundamental .int) = true
#guard decide (CppType.fundamental .int = CppType.fundamental .long) = false
#guard decide (QualType.mk CV.c (.pointer (.mk CV.none (.fundamental .int))) = .mk CV.c (.pointer (.mk CV.none (.fundamental .int)))) = true
#guard decide (QualType.mk CV.c (.pointer (.mk CV.none (.fundamental .int))) = .mk CV.none (.pointer (.mk CV.none (.fundamental .int)))) = false
#guard decide (CppType.pointer (.mk CV.none (.fundamental .int)) = CppType.memberPointer ⟨1⟩ (.mk CV.none (.fundamental .int))) = false
#guard decide (CppType.function (.mk CV.none (.fundamental .void)) [.mk CV.none (.fundamental .int)] false CV.none none true =
        CppType.function (.mk CV.none (.fundamental .void)) [.mk CV.none (.fundamental .int)] false CV.none none true) = true
#guard decide (CppType.function (.mk CV.none (.fundamental .void)) [.mk CV.none (.fundamental .int)] false CV.none none true =
        CppType.function (.mk CV.none (.fundamental .void)) [.mk CV.none (.fundamental .long)] false CV.none none true) = false
#guard decide (CppType.array (.mk CV.none (.fundamental .int)) (some 3) = CppType.array (.mk CV.none (.fundamental .int)) none) = false
#guard decide (QualType.mk CV.none (.reference .lvalue (.mk CV.c (.fundamental .int))) =
        QualType.mk CV.none (.reference .rvalue (.mk CV.c (.fundamental .int)))) = false

end CppStd.Expressions.Part01

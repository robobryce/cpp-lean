import CppStd.Core

/-!
# Decidable equality of the core type vocabulary

`CppStd.QualType` and `CppStd.CppType` come without `DecidableEq`; the
reflections of this unit carry types, so equality is provided here as scoped
instances (active only while this namespace is open).
-/

namespace CppStd.Meta.Part04

/-- Extend a decision of `y = z` by an equality `x = y` to a decision of `x = z`. -/
def decTrans {x y z : α} (hxy : x = y) : Decidable (y = z) → Decidable (x = z)
  | isTrue h => isTrue (hxy.trans h)
  | isFalse h => isFalse (fun he => h (hxy.symm.trans he))

/-- Lift a decision of `a = b` along an injective function `f` (a constructor). -/
def decEqCast {α β : Type} (f : α → β) (inj : ∀ x y : α, f x = f y → x = y) (a b : α) :
    Decidable (a = b) → Decidable (f a = f b)
  | isTrue h => isTrue (congrArg f h)
  | isFalse h => isFalse (fun he => h (inj a b he))

/-- Equality of `f a = f b` from decidable equality of `a` and `b`, for an
injective `f`. -/
def wrapEq (f : α → β) (inj : ∀ a b : α, f a = f b → a = b) [DecidableEq α] (a b : α) :
    Decidable (f a = f b) := decEqCast f inj a b (decEq a b)

mutual
/-- Decidable equality of types ([basic.types.general]). -/
scoped instance decEqCppType : DecidableEq CppType
  | .fundamental a, .fundamental b => wrapEq CppType.fundamental (fun x y => by intro h; injection h with h') a b
  | .pointer a, .pointer b =>
      decEqCast CppType.pointer (fun x y => by intro h'; injection h' with h1) a b (decEqQualType a b)
  | .reference k a, .reference l b =>
      if h : k = l then
        match h with
        | rfl => decEqCast (CppType.reference k ·) (fun x y => by intro h'; injection h' with h1) a b (decEqQualType a b)
      else isFalse (fun he => h (by injection he with h1))
  | .array a n, .array b m =>
      if hn : n = m then
        match hn with
        | rfl => decEqCast (fun x => CppType.array x n) (fun x y => by intro h'; injection h' with h1) a b (decEqQualType a b)
      else isFalse (fun he => hn (by injection he with h2))
  | .function r p v c q n, .function r' p' v' c' q' n' =>
      if h1 : v = v' then
        if h2 : c = c' then
          if h3 : q = q' then
            if h4 : n = n' then
              match h1, h2, h3, h4 with
              | rfl, rfl, rfl, rfl =>
                (match decEqQualList p p' with
                | isTrue hp =>
                  decTrans (congrArg (fun x => CppType.function r x v c q n) hp)
                    (decEqCast (fun x => CppType.function x p' v c q n)
                      (fun x y => by intro h'; injection h' with h') r r' (decEqQualType r r'))
                | isFalse hp => isFalse (fun he => hp (by injection he with h2)))
            else isFalse (fun he => h4 (by injection he with _ _ _ _ _ h5))
          else isFalse (fun he => h3 (by injection he with _ _ _ _ h5 _))
        else isFalse (fun he => h2 (by injection he with _ _ _ h5 _ _))
      else isFalse (fun he => h1 (by injection he with _ _ h5 _ _ _))
  | .class_ a, .class_ b => wrapEq CppType.class_ (fun x y => by intro h; injection h with h') a b
  | .enum a, .enum b => wrapEq CppType.enum (fun x y => by intro h; injection h with h') a b
  | .memberPointer a t, .memberPointer b u =>
      if h : a = b then
        match h with
        | rfl => decEqCast (CppType.memberPointer a ·) (fun x y => by intro h'; injection h' with h1) t u (decEqQualType t u)
      else isFalse (fun he => h (by injection he with h1))
  | .fundamental _, .pointer _ => isFalse (fun he => nomatch he)
  | .fundamental _, .reference _ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .array _ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .class_ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .enum _ => isFalse (fun he => nomatch he)
  | .fundamental _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .fundamental _ => isFalse (fun he => nomatch he)
  | .pointer _, .reference _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .array _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .class_ _ => isFalse (fun he => nomatch he)
  | .pointer _, .enum _ => isFalse (fun he => nomatch he)
  | .pointer _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .reference _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .reference _ _, .array _ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .enum _ => isFalse (fun he => nomatch he)
  | .reference _ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .array _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .array _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .array _ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .array _ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .array _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .array _ _, .enum _ => isFalse (fun he => nomatch he)
  | .array _ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .array _ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .enum _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .class_ _, .pointer _ => isFalse (fun he => nomatch he)
  | .class_ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .array _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .enum _ => isFalse (fun he => nomatch he)
  | .class_ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .enum _, .fundamental _ => isFalse (fun he => nomatch he)
  | .enum _, .pointer _ => isFalse (fun he => nomatch he)
  | .enum _, .reference _ _ => isFalse (fun he => nomatch he)
  | .enum _, .array _ _ => isFalse (fun he => nomatch he)
  | .enum _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .enum _, .class_ _ => isFalse (fun he => nomatch he)
  | .enum _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .array _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .enum _ => isFalse (fun he => nomatch he)

/-- Decidable equality of cv-qualified types ([basic.type.qualifier]). -/
scoped instance decEqQualType : DecidableEq QualType
  | .mk c t, .mk c' t' =>
      if h : c = c' then
        match h with
        | rfl => decEqCast (QualType.mk c ·) (fun x y => by intro h'; injection h' with h1) t t' (decEqCppType t t')
      else isFalse (fun he => h (by injection he with h1))

/-- Pointwise equality of lists of types. -/
def decEqQualList : (as bs : List QualType) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
      match decEqQualType a b with
      | isTrue h =>
        match h with
        | rfl => decEqCast (fun l => a :: l) (fun x y => by intro h'; injection h' with h1) as bs (decEqQualList as bs)
      | isFalse h => isFalse (fun he => h (by injection he with h1))
  | _ :: _, [] => isFalse (fun he => nomatch he)
  | [], _ :: _ => isFalse (fun he => nomatch he)
end
end CppStd.Meta.Part04

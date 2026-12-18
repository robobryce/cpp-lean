import CppStd.Utilities.Part04.Variant

/-!
# [variant.helper] – [variant.hash]: helpers, value access, relational
operators, visitation, `monostate`, `bad_variant_access`, hash support
-/

set_option autoImplicit false

namespace CppStd.Utilities.Part04

/-! ## [variant.helper] -/

/-- An argument `T` of `variant_size<T>` / `variant_alternative<I, T>` for
which the draft provides a definition ([variant.syn], [variant.helper]):
`variant<Types...>` or `const variant<Types...>`. -/
structure HelperArg (Ty : Type) where
  /-- Whether the argument is `const`-qualified. -/
  isConst : Bool
  /-- The `Types...` of the (cv-unqualified) variant specialization. -/
  types : List Ty

section Helper
variable {Ty : Type}

/-- [variant.helper]/1–2 and the synopsis: `variant_size<variant<Types...>>`
has base characteristic `integral_constant<size_t, sizeof...(Types)>`, and
`variant_size<const T>` has base characteristic
`integral_constant<size_t, VS::value>` where `VS` is `variant_size<T>`. This
is `variant_size_v`. -/
def variantSize (a : HelperArg Ty) : Nat := a.types.length

/-- [variant.helper]/2: `variant_size<const T>::value` equals
`variant_size<T>::value`. -/
theorem variantSize_const (types : List Ty) :
    variantSize ⟨true, types⟩ = variantSize ⟨false, types⟩ := rfl

/-- [variant.helper]/4: *Mandates* for
`variant_alternative<I, variant<Types...>>::type`: `I < sizeof...(Types)`. -/
def variantAlternativeConformance (i : Nat) (a : HelperArg Ty) : Conformance :=
  if i < a.types.length then .wellFormed else .illFormed

/-- [variant.helper]/3, /5: `variant_alternative_t<I, T>`: the type `T_I`
for `variant<Types...>`, and `const VA::type` for `const T` (`addConst` is
`add_const_t`, [meta.trans.cv]). `none` when the mandate fails. -/
def variantAlternative (addConst : Ty → Ty) (i : Nat) (a : HelperArg Ty) : Option Ty :=
  (a.types[i]?).map fun t => if a.isConst then addConst t else t

/-- [variant.helper]/3: `variant_alternative<I, const T>::type` names
`const VA::type`. -/
theorem variantAlternative_const (addConst : Ty → Ty) (i : Nat) (types : List Ty) :
    variantAlternative addConst i ⟨true, types⟩
      = (variantAlternative addConst i ⟨false, types⟩).map addConst := by
  simp [variantAlternative]

/-- [variant.helper]/4–5: the alternative is defined exactly when the
mandate holds. -/
theorem variantAlternative_isSome_iff (addConst : Ty → Ty) (i : Nat) (a : HelperArg Ty) :
    (variantAlternative addConst i a).isSome ↔ variantAlternativeConformance i a = .wellFormed := by
  simp [variantAlternative, variantAlternativeConformance]

/-- `variant_alternative_t<1, variant<A, B, C>>` is `B`;
`variant_size_v` of it is 3 ([variant.helper]). -/
example : variantAlternative (fun s => "const " ++ s) 1 ⟨false, ["A", "B", "C"]⟩ = some "B" ∧
    variantAlternative (fun s => "const " ++ s) 1 ⟨true, ["A", "B", "C"]⟩ = some "const B" ∧
    variantAlternative (fun s => "const " ++ s) 3 ⟨false, ["A", "B", "C"]⟩ = none ∧
    variantSize (⟨true, ["A", "B", "C"]⟩ : HelperArg String) = 3 := by decide

end Helper

/-! ## [variant.get] -/

section GetTypeLevel
variable {Ty : Type} [DecidableEq Ty] (S : VariantSig Ty)

/-- [variant.get]/1, /8, /12: *Mandates* of `holds_alternative<T>`,
`get<T>` and `get_if<T>`: the type `T` occurs exactly once in `Types`. -/
def byTypeAccessProps (t : Ty) (isNoexcept : Bool) : DeclProps where
  mandates := S.occursExactlyOnce t
  noexcept := isNoexcept

/-- [variant.get]/3, /6, /10: *Mandates* of `GET<I>`, `get<I>` and
`get_if<I>`: `I < sizeof...(Types)`. -/
def byIndexAccessProps (i : Nat) (isNoexcept : Bool) : DeclProps where
  mandates := decide (i < S.types.length)
  noexcept := isNoexcept

end GetTypeLevel

namespace VariantState
variable {n : Nat} {Val : Fin n → Type}

/-- [variant.general]/2, [variant.get]/4–5: the exposition-only `GET<I>(v)`. *Preconditions*:
`v.index()` is `I` (here: a proof that `v` holds alternative `I`).
*Returns*: a reference to the object stored in the variant. -/
def GET (v : VariantState n Val) (I : Fin n) (h : ∃ a, v = some ⟨I, a⟩) : Val I :=
  match v, h with
  | some ⟨i, a⟩, h =>
    have hi : i = I := by
      obtain ⟨b, hb⟩ := h
      cases hb; rfl
    hi ▸ a

/-- [variant.get]/4: calling `GET<I>(v)` when `v.index()` is not `I`
violates a precondition and is undefined behavior
([structure.specifications]). -/
def GETBehavior (npos : Nat) (v : VariantState n Val) (I : Nat) : BehaviorClass :=
  if v.index npos = I then .defined else .undefined

/-- [variant.get]/7: `get<I>(v)`: if `v.index()` is `I`, returns a reference
to the object stored in the variant; otherwise throws an exception of type
`bad_variant_access`. -/
def get (v : VariantState n Val) (I : Fin n) : Except LibException (Val I) :=
  match v with
  | some ⟨i, a⟩ => if h : i = I then .ok (h ▸ a) else .error .badVariantAccess
  | none => .error .badVariantAccess

/-- [variant.get]/5, /7: when the precondition of `GET<I>` holds, `get<I>`
returns the same object. -/
theorem get_eq_GET (v : VariantState n Val) (I : Fin n) (h : ∃ a, v = some ⟨I, a⟩) :
    v.get I = .ok (v.GET I h) := by
  obtain ⟨a, rfl⟩ := h
  simp [get, GET]

/-- [variant.get]/7: `get<I>` throws (`bad_variant_access`) exactly when
`v.index()` is not `I`. -/
theorem get_throws_iff (npos : Nat) (hn : n ≤ npos) (v : VariantState n Val) (I : Fin n) :
    v.get I = .error .badVariantAccess ↔ v.index npos ≠ I.val := by
  match v with
  | none =>
    have := I.isLt
    simp [get, index]; omega
  | some ⟨i, a⟩ =>
    by_cases h : i = I
    · subst h; simp [get, index]
    · have : i.val ≠ I.val := fun hh => h (Fin.ext hh)
      simp [get, index, h, this]

/-- [variant.get]/11: `get_if<I>(v)`: a pointer to the value stored in the
variant if `v != nullptr` and `v->index() == I`; otherwise `nullptr`. The
pointer argument is `none` for a null pointer; the result is `none` for
`nullptr`. -/
def getIf (v : Option (VariantState n Val)) (I : Fin n) : Option (Val I) :=
  match v with
  | some (some ⟨i, a⟩) => if h : i = I then some (h ▸ a) else none
  | _ => none

/-- [variant.get]/7, /11: `get_if<I>(&v)` is non-null exactly when `get<I>(v)`
returns, and then points to the object `get<I>(v)` refers to. -/
theorem getIf_eq_get (v : VariantState n Val) (I : Fin n) (a : Val I) :
    getIf (some v) I = some a ↔ v.get I = .ok a := by
  match v with
  | none => simp [getIf, get]
  | some ⟨i, b⟩ =>
    by_cases h : i = I
    · subst h; simp [getIf, get]
    · simp [getIf, get, h]

/-- [variant.get]/11: `get_if<I>(nullptr)` is `nullptr`. -/
theorem getIf_null (I : Fin n) : getIf (none : Option (VariantState n Val)) I = none := rfl

end VariantState

section ByType
variable {Ty : Type} [DecidableEq Ty] (S : VariantSig Ty) {Val : Fin S.types.length → Type}

/-- [variant.get]/2: `holds_alternative<T>(v)` returns `true` if `index()`
is equal to the zero-based index of `T` in `Types`. -/
def holdsAlternative (npos : Nat) (t : Ty) (v : VariantState S.types.length Val) : Bool :=
  v.index npos == S.indexOf t

/-- [variant.get]/9: `get<T>(v)`: if `v` holds a value of type `T`, returns
a reference to that value; otherwise throws `bad_variant_access`. (`T`
occurs exactly once by the mandate, so "holds a `T`" is "index is the index
of `T`".) -/
def getByType (t : Ty) (v : VariantState S.types.length Val) :
    Except LibException (if h : S.indexOf t < S.types.length then Val ⟨_, h⟩ else Empty) :=
  if h : S.indexOf t < S.types.length then by
    rw [dite_eq_left_of_eq_true (eq_true h)]; exact v.get ⟨_, h⟩
  else .error .badVariantAccess

/-- [variant.get]/13: `get_if<T>(v)` is equivalent to `return get_if<i>(v);`
with `i` the zero-based index of `T` in `Types`. -/
def getIfByType (t : Ty) (h : S.indexOf t < S.types.length)
    (v : Option (VariantState S.types.length Val)) : Option (Val ⟨S.indexOf t, h⟩) :=
  VariantState.getIf v ⟨_, h⟩

/-- [variant.get]/2: `holds_alternative<T>(v)` is `true` exactly when the
variant holds alternative number `indexOf T` (given the mandate and that
`variant_npos` exceeds every index). -/
theorem holdsAlternative_iff (npos : Nat) (hn : S.types.length ≤ npos) (t : Ty)
    (h : S.indexOf t < S.types.length) (v : VariantState S.types.length Val) :
    holdsAlternative S npos t v = true ↔ ∃ a, v = some ⟨⟨S.indexOf t, h⟩, a⟩ := by
  match v with
  | none => simp [holdsAlternative, VariantState.index]; omega
  | some ⟨i, a⟩ =>
    simp only [holdsAlternative, VariantState.index, beq_iff_eq]
    constructor
    · intro hi
      have : i = ⟨S.indexOf t, h⟩ := Fin.ext hi
      subst this
      exact ⟨a, rfl⟩
    · rintro ⟨b, hb⟩
      cases hb; rfl

end ByType

/-! ## [variant.relops] -/

/-- The comparison operators of the alternative types applied to
`GET<i>(v)` and `GET<i>(w)`, converted to `bool` ([variant.relops]/1, /3,
/5, /7, /9, /11 require each to be a valid expression convertible to `bool`
for all `i`). -/
structure AltCmp {n : Nat} (Val : Fin n → Type) where
  eq : ∀ i, Val i → Val i → Bool
  ne : ∀ i, Val i → Val i → Bool
  lt : ∀ i, Val i → Val i → Bool
  gt : ∀ i, Val i → Val i → Bool
  le : ∀ i, Val i → Val i → Bool
  ge : ∀ i, Val i → Val i → Bool

/-- [variant.relops]/1, /3, /5, /7, /9, /11 (*Constraints*): the operator
participates in overload resolution only if the corresponding expression on
`GET<i>` is valid and convertible to `bool` for all `i`. -/
def relopProps {Ty : Type} (S : VariantSig Ty) (validForAlt : Ty → Bool) : DeclProps where
  participates := S.types.all validForAlt

/-- [variant.relops] (`operator<=>`): requires
`(three_way_comparable<Types> && ...)` ([cmp.concept]). -/
def threeWayProps {Ty : Type} (S : VariantSig Ty) (threeWayComparable : Ty → Bool) : DeclProps where
  participates := S.types.all threeWayComparable

namespace VariantState
variable {n : Nat} {Val : Fin n → Type} (c : AltCmp Val)

/-- [variant.relops]/2: `v == w`: if `v.index() != w.index()`, `false`;
otherwise if `v.valueless_by_exception()`, `true`; otherwise
`GET<i>(v) == GET<i>(w)` with `i` being `v.index()`. -/
def eq : VariantState n Val → VariantState n Val → Bool
  | none, none => true
  | some ⟨i, a⟩, some ⟨j, b⟩ => if h : i = j then c.eq j (h ▸ a) b else false
  | _, _ => false

/-- [variant.relops]/4: `v != w`: if `v.index() != w.index()`, `true`;
otherwise if `v.valueless_by_exception()`, `false`; otherwise
`GET<i>(v) != GET<i>(w)`. -/
def ne : VariantState n Val → VariantState n Val → Bool
  | none, none => false
  | some ⟨i, a⟩, some ⟨j, b⟩ => if h : i = j then c.ne j (h ▸ a) b else true
  | _, _ => true

/-- [variant.relops]/6: `v < w`: if `w.valueless_by_exception()`, `false`;
otherwise if `v.valueless_by_exception()`, `true`; otherwise, if
`v.index() < w.index()`, `true`; otherwise if `v.index() > w.index()`,
`false`; otherwise `GET<i>(v) < GET<i>(w)`. -/
def lt : VariantState n Val → VariantState n Val → Bool
  | _, none => false
  | none, some _ => true
  | some ⟨i, a⟩, some ⟨j, b⟩ => if h : i = j then c.lt j (h ▸ a) b else decide (i < j)

/-- [variant.relops]/8: `v > w`: if `v.valueless_by_exception()`, `false`;
otherwise if `w.valueless_by_exception()`, `true`; otherwise, if
`v.index() > w.index()`, `true`; otherwise if `v.index() < w.index()`,
`false`; otherwise `GET<i>(v) > GET<i>(w)`. -/
def gt : VariantState n Val → VariantState n Val → Bool
  | none, _ => false
  | some _, none => true
  | some ⟨i, a⟩, some ⟨j, b⟩ => if h : i = j then c.gt j (h ▸ a) b else decide (j < i)

/-- [variant.relops]/10: `v <= w`: if `v.valueless_by_exception()`, `true`;
otherwise if `w.valueless_by_exception()`, `false`; otherwise, if
`v.index() < w.index()`, `true`; otherwise if `v.index() > w.index()`,
`false`; otherwise `GET<i>(v) <= GET<i>(w)`. -/
def le : VariantState n Val → VariantState n Val → Bool
  | none, _ => true
  | some _, none => false
  | some ⟨i, a⟩, some ⟨j, b⟩ => if h : i = j then c.le j (h ▸ a) b else decide (i < j)

/-- [variant.relops]/12: `v >= w`: if `w.valueless_by_exception()`, `true`;
otherwise if `v.valueless_by_exception()`, `false`; otherwise, if
`v.index() > w.index()`, `true`; otherwise if `v.index() < w.index()`,
`false`; otherwise `GET<i>(v) >= GET<i>(w)`. -/
def ge : VariantState n Val → VariantState n Val → Bool
  | _, none => true
  | none, some _ => false
  | some ⟨i, a⟩, some ⟨j, b⟩ => if h : i = j then c.ge j (h ▸ a) b else decide (j < i)

/-- [variant.relops]/13: `v <=> w`:
```
if (v.valueless_by_exception() && w.valueless_by_exception()) return strong_ordering::equal;
if (v.valueless_by_exception()) return strong_ordering::less;
if (w.valueless_by_exception()) return strong_ordering::greater;
if (auto c = v.index() <=> w.index(); c != 0) return c;
return GET<i>(v) <=> GET<i>(w);
```
`cmp3 i` is `<=>` on `T_i`. -/
def threeWay (cmp3 : ∀ i, Val i → Val i → Cmp3) : VariantState n Val → VariantState n Val → Cmp3
  | none, none => .equivalent
  | none, some _ => .less
  | some _, none => .greater
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    if h : i = j then cmp3 j (h ▸ a) b else Cmp3.compareNat i.val j.val

/-- [variant.relops]/2, /4: `!=` is the negation of `==` when that holds for
each alternative. -/
theorem ne_eq_not_eq (h : ∀ i a b, c.ne i a b = !c.eq i a b) (v w : VariantState n Val) :
    ne c v w = !eq c v w := by
  match v, w with
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    by_cases hij : i = j
    · subst hij; simp [ne, eq, h]
    · simp [ne, eq, hij]

/-- [variant.relops]/6, /8: `v > w` is `w < v` when that holds for each
alternative. -/
theorem gt_eq_lt_swap (h : ∀ i a b, c.gt i a b = c.lt i b a) (v w : VariantState n Val) :
    gt c v w = lt c w v := by
  match v, w with
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    by_cases hij : i = j
    · subst hij; simp [gt, lt, h]
    · have hji : ¬ j = i := fun hh => hij hh.symm
      simp [gt, lt, hij, hji]

/-- [variant.relops]/10, /12: `v >= w` is `w <= v` when that holds for each
alternative. -/
theorem ge_eq_le_swap (h : ∀ i a b, c.ge i a b = c.le i b a) (v w : VariantState n Val) :
    ge c v w = le c w v := by
  match v, w with
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    by_cases hij : i = j
    · subst hij; simp [ge, le, h]
    · have hji : ¬ j = i := fun hh => hij hh.symm
      simp [ge, le, hij, hji]

/-- [variant.relops]/6, /10: `v <= w` is `!(w < v)` when that holds for each
alternative (a valueless variant is the least element). -/
theorem le_eq_not_lt_swap (h : ∀ i a b, c.le i a b = !c.lt i b a) (v w : VariantState n Val) :
    le c v w = !lt c w v := by
  match v, w with
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    by_cases hij : i = j
    · subst hij; simp [le, lt, h]
    · have hji : ¬ j = i := fun hh => hij hh.symm
      have hne : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
      simp only [le, lt, hij, hji, dite_false, Fin.lt_def]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : ¬ j.val < i.val := by omega
        simp [hlt, this]
      · have : ¬ i.val < j.val := by omega
        simp [hgt, this]

/-- [variant.relops]/2: `==` is reflexive when each alternative's is. -/
theorem eq_refl (h : ∀ i a, c.eq i a a = true) (v : VariantState n Val) : eq c v v = true := by
  match v with
  | none => rfl
  | some ⟨i, a⟩ => simp [eq, h]

/-- [variant.relops]/2: `==` is symmetric when each alternative's is. -/
theorem eq_symm (h : ∀ i a b, c.eq i a b = c.eq i b a) (v w : VariantState n Val) :
    eq c v w = eq c w v := by
  match v, w with
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    by_cases hij : i = j
    · subst hij; simp [eq, h i a b]
    · have hji : ¬ j = i := fun hh => hij hh.symm
      simp [eq, hij, hji]

/-- [variant.relops]/6: `<` is irreflexive when each alternative's is. -/
theorem lt_irrefl (h : ∀ i a, c.lt i a a = false) (v : VariantState n Val) : lt c v v = false := by
  match v with
  | none => rfl
  | some ⟨i, a⟩ => simp [lt, h]

/-- [variant.relops]/6: `<` is transitive when each alternative's is: the
order is "valueless first, then by index, then by contained value". -/
theorem lt_trans (h : ∀ i a b d, c.lt i a b = true → c.lt i b d = true → c.lt i a d = true)
    (u v w : VariantState n Val) (h₁ : lt c u v = true) (h₂ : lt c v w = true) :
    lt c u w = true := by
  match u, v, w with
  | _, _, none => simp [lt] at h₂
  | _, none, some _ => simp [lt] at h₁
  | none, some _, some _ => rfl
  | some ⟨i, a⟩, some ⟨j, b⟩, some ⟨k, d⟩ =>
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        simp [lt] at h₁ h₂ ⊢
        exact h _ _ _ _ h₁ h₂
      · simpa [lt, hik] using h₂
    · by_cases hjk : j = k
      · subst hjk
        simpa [lt, hij] using h₁
      · simp [lt, hij, hjk] at h₁ h₂
        have hik : ¬ i = k := by
          intro hh; subst hh
          exact absurd h₁ (by simp [Fin.lt_def] at h₂ ⊢; omega)
        simp [lt, hik, Fin.lt_def] at h₁ h₂ ⊢
        omega

/-- [variant.relops]/13 vs /2: `(v <=> w) == 0` agrees with `v == w` when
that holds for each alternative. -/
theorem threeWay_equivalent_iff (cmp3 : ∀ i, Val i → Val i → Cmp3)
    (h : ∀ i a b, cmp3 i a b = .equivalent ↔ c.eq i a b = true) (v w : VariantState n Val) :
    threeWay cmp3 v w = .equivalent ↔ eq c v w = true := by
  match v, w with
  | none, none => simp [threeWay, eq]
  | none, some _ => simp [threeWay, eq]
  | some _, none => simp [threeWay, eq]
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    by_cases hij : i = j
    · subst hij; simp [threeWay, eq, h]
    · have : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
      simp only [threeWay, eq, hij, dite_false, Cmp3.compareNat]
      split
      · simp
      · simp [this]

/-- [variant.relops]/13 vs /6: `(v <=> w) < 0` agrees with `v < w` when that
holds for each alternative. -/
theorem threeWay_less_iff (cmp3 : ∀ i, Val i → Val i → Cmp3)
    (h : ∀ i a b, cmp3 i a b = .less ↔ c.lt i a b = true) (v w : VariantState n Val) :
    threeWay cmp3 v w = .less ↔ lt c v w = true := by
  match v, w with
  | none, none => simp [threeWay, lt]
  | none, some _ => simp [threeWay, lt]
  | some _, none => simp [threeWay, lt]
  | some ⟨i, a⟩, some ⟨j, b⟩ =>
    by_cases hij : i = j
    · subst hij; simp [threeWay, lt, h]
    · have : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
      simp only [threeWay, lt, hij, dite_false, Cmp3.compareNat, Fin.lt_def]
      split
      · simp [*]
      · simp [*]

end VariantState

/-- Checks of [variant.relops] on `variant<int, int>`-like states: a
valueless variant is less than any other; lower index is less; equal index
compares contained values. -/
example :
    let Val : Fin 2 → Type := fun _ => Int
    let c : AltCmp Val := ⟨fun _ a b => decide (a = b), fun _ a b => decide (a ≠ b),
      fun _ a b => decide (a < b), fun _ a b => decide (a > b),
      fun _ a b => decide (a ≤ b), fun _ a b => decide (a ≥ b)⟩
    let v0 : VariantState 2 Val := some ⟨0, (7 : Int)⟩
    let v1 : VariantState 2 Val := some ⟨1, (3 : Int)⟩
    let v1' : VariantState 2 Val := some ⟨1, (5 : Int)⟩
    VariantState.lt c none v0 = true ∧ VariantState.lt c v0 v1 = true ∧
    VariantState.lt c v1 v1' = true ∧ VariantState.eq c v1 v1' = false ∧
    VariantState.eq c none none = true ∧ VariantState.ge c v0 none = true ∧
    VariantState.gt c v1 v0 = true ∧ VariantState.le c v1' v1 = false ∧
    VariantState.ne c v0 v1 = true ∧
    VariantState.threeWay (fun _ a b => if a < b then Cmp3.less else if a = b then .equivalent
      else .greater) v1' v1 = .greater := by
  decide

/-! ## [variant.visit] -/

/-- The type of one argument `vars_i` of `visit` as far as *as-variant* is
concerned ([variant.visit]/1): its constness, its value category as an
argument (`std::forward<Variants_i>(vars_i)` is an lvalue or an xvalue), and
the `Types...` of the `variant` specialization it is or is derived from
(`none` if there is none or the base is ambiguous or inaccessible,
[temp.deduct.call]). -/
structure VisitArg (Ty : Type) where
  isConst : Bool
  ref : RefKind
  variantBase : Option (List Ty)

/-- The type `V_i`: a (possibly const) lvalue or rvalue reference to
`variant<Ts...>`. -/
structure VariantRef (Ty : Type) where
  isConst : Bool
  ref : RefKind
  types : List Ty
  deriving DecidableEq

/-- [variant.visit]/1: `V_i` is
`decltype(as-variant(std::forward<Variants_i>(vars_i)))`; the four overloads
of *as-variant* map `variant<Ts...>&`, `const variant<Ts...>&`,
`variant<Ts...>&&`, `const variant<Ts...>&&` to themselves (`return var;` or
`return std::move(var);` with return type `auto&&`). `none` when no overload
is viable. -/
def asVariant {Ty : Type} (a : VisitArg Ty) : Option (VariantRef Ty) :=
  a.variantBase.map fun ts => ⟨a.isConst, a.ref, ts⟩

/-- [variant.visit]/2: *Constraints*: `V_i` is a valid type for all
`0 ≤ i < n`. -/
def visitProps {Ty : Type} (vars : List (VisitArg Ty)) : DeclProps where
  participates := vars.all fun a => (asVariant a).isSome

/-- [variant.visit]/3–4: with `V` the pack of types `V_i`, a pack `m` of `n` values of type `size_t` is *valid*
if `0 ≤ m_i < variant_size_v<remove_reference_t<V_i>>` for all
`0 ≤ i < n`; `sizes` lists those `variant_size_v` values. -/
def validPack : (sizes m : List Nat) → Bool
  | [], [] => true
  | s :: sizes, i :: m => decide (i < s) && validPack sizes m
  | _, _ => false

/-- [variant.visit]/4: all valid packs, enumerated. -/
def allValidPacks : (sizes : List Nat) → List (List Nat)
  | [] => [[]]
  | s :: sizes => (List.range s).flatMap fun i => (allValidPacks sizes).map (i :: ·)

/-- [variant.visit]/4: `allValidPacks` enumerates exactly the valid packs. -/
theorem mem_allValidPacks (sizes m : List Nat) :
    m ∈ allValidPacks sizes ↔ validPack sizes m = true := by
  induction sizes generalizing m with
  | nil => cases m <;> simp [allValidPacks, validPack]
  | cons s sizes ih =>
    cases m with
    | nil => simp [allValidPacks, validPack]
    | cons i m => simp [allValidPacks, validPack, ih]

/-- [variant.visit]/4–5: the number of valid packs — the number of
expressions `e(m)` that must be valid — is the product of the
`variant_size_v` values. -/
theorem length_allValidPacks (sizes : List Nat) :
    (allValidPacks sizes).length = sizes.foldr (· * ·) 1 := by
  induction sizes with
  | nil => rfl
  | cons s sizes ih =>
    simp only [allValidPacks, List.length_flatMap, List.length_map, ih, List.foldr_cons]
    generalize List.foldr (· * ·) 1 sizes = k
    induction s with
    | zero => simp
    | succ s ihs => simp [List.range_succ, ihs, Nat.succ_mul]

#guard allValidPacks [2, 3] = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]]
#guard allValidPacks [] = [[]]
#guard validPack [2, 3] [1, 2] && !validPack [2, 3] [2, 0] && !validPack [2, 3] [1]

/-- [variant.visit]/5: *Mandates*: for each valid pack `m`, `e(m)` (the
`INVOKE` / `INVOKE<R>` expression of /4) is a valid expression, and all such
expressions are of the same type and value category. `e m` gives the type
and value category of `e(m)`, or `none` if it is not a valid expression
([func.require]). -/
def visitMandates {Ty : Type} [DecidableEq Ty] (sizes : List Nat)
    (e : List Nat → Option (Ty × ValueCategory)) : Bool :=
  match (allValidPacks sizes).map e with
  | [] => true
  | r :: rs => r.isSome && rs.all (· == r)

/-- [variant.visit]/5: status of a call to `visit`. -/
def visitConformance {Ty : Type} [DecidableEq Ty] (sizes : List Nat)
    (e : List Nat → Option (Ty × ValueCategory)) : Conformance :=
  if visitMandates sizes e then .wellFormed else .illFormed

/-- [variant.visit]/6: the return type of the first form is
`decltype(e(m))` — by /5 the same for every valid pack, so it can be read
off any of them. -/
def visitReturnType {Ty : Type} (sizes : List Nat)
    (e : List Nat → Option (Ty × ValueCategory)) : Option (Ty × ValueCategory) :=
  (allValidPacks sizes).head?.bind e

/-- A visitor whose calls are all valid but return different types for
different alternatives violates [variant.visit]/5; a uniform one does
not. -/
example :
    visitConformance [2] (fun m => some (if m = [0] then "int" else "long", .prvalue)) = .illFormed ∧
    visitConformance [2, 2] (fun _ => some ("void", ValueCategory.prvalue)) = .wellFormed ∧
    visitConformance [2] (fun m => if m = [1] then none else some ("int", ValueCategory.prvalue))
      = .illFormed := by decide

/-- [variant.visit]/6–7: `visit(vis, vars...)`. `indices` lists, for each
`vars_i`, the alternative `as-variant(vars_i)` holds (`none` if it is
valueless); `e m` evaluates `e(m)`. Throws `bad_variant_access` if any
variant is valueless; otherwise returns `e(m)` for the pack `m` with
`m_i = as-variant(vars_i).index()`. -/
def visit {R : Type} (indices : List (Option Nat)) (e : List Nat → R) : Except LibException R :=
  match indices.mapM id with
  | some m => .ok (e m)
  | none => .error .badVariantAccess

/-- [variant.visit]/7: `visit` throws iff
`(as-variant(vars).valueless_by_exception() || ...)` is `true`. -/
theorem visit_throws_iff {R : Type} (indices : List (Option Nat)) (e : List Nat → R) :
    visit indices e = .error .badVariantAccess ↔ none ∈ indices := by
  have key : ∀ l : List (Option Nat), l.mapM id = none ↔ none ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      cases a with
      | none => simp
      | some x =>
        cases hm : l.mapM id with
        | none => simp [hm, ← ih]
        | some ys =>
          have : none ∉ l := by rw [← ih, hm]; simp
          simp [hm, this]
  unfold visit
  split
  · rename_i m hm
    have : none ∉ indices := by rw [← key, hm]; simp
    simp [this]
  · rename_i hm
    simp [(key indices).mp hm]

#guard (visit [some 1, some 0] fun m => m.sum) matches .ok 1
#guard (visit [some 1, none] fun m => m.sum) matches .error .badVariantAccess
#guard (visit [] fun m => m.length) matches .ok 0

/-- A complexity class for the dispatch performed by `visit`. -/
inductive DispatchComplexity where
  /-- Constant time: independent of the number of alternative types. -/
  | constantTime
  /-- No complexity requirement. -/
  | unconstrained
  deriving Repr, DecidableEq

/-- [variant.visit]/8: for `n ≤ 1` the invocation of the callable object is
implemented in constant time (for `n = 1` it does not depend on the number
of alternative types of `V_0`); for `n > 1` there are no complexity
requirements. -/
def visitComplexity (n : Nat) : DispatchComplexity :=
  if n ≤ 1 then .constantTime else .unconstrained

namespace VariantState
variable {n : Nat} {Val : Fin n → Type}

/-- [variant.visit]/6–7 for one variant (`n = 1`): the visitor applied to
`GET<m>(v)` where `m` is `v.index()`, or `bad_variant_access` if `v` is
valueless. -/
def visit1 {R : Type} (vis : ∀ i, Val i → R) : VariantState n Val → Except LibException R
  | some ⟨i, a⟩ => .ok (vis i a)
  | none => .error .badVariantAccess

/-- [variant.visit]/6–7 for two variants (`n = 2`). -/
def visit2 {R : Type} {k : Nat} {Val' : Fin k → Type} (vis : ∀ i j, Val i → Val' j → R) :
    VariantState n Val → VariantState k Val' → Except LibException R
  | some ⟨i, a⟩, some ⟨j, b⟩ => .ok (vis i j a b)
  | _, _ => .error .badVariantAccess

/-- [variant.visit]/6: `visit` on one variant invokes the visitor on the
contained value, i.e. on `get<i>(v)` for `i = v.index()`. -/
theorem visit1_eq_get {R : Type} (vis : ∀ i, Val i → R) (i : Fin n) (a : Val i) :
    visit1 vis (some ⟨i, a⟩) = (get (some ⟨i, a⟩) i).map (vis i) := by
  simp [visit1, get, Except.map]

/-- [variant.visit]/7: single-variant `visit` throws iff the variant is
valueless. -/
theorem visit1_throws_iff {R : Type} (vis : ∀ i, Val i → R) (v : VariantState n Val) :
    visit1 vis v = .error .badVariantAccess ↔ v.valuelessByException = true := by
  cases v <;> simp [visit1, valuelessByException]

/-- [variant.visit]/11, /13: the member `v.visit(vis)` and
`v.visit<R>(vis)` are equivalent to `std::visit(vis, (V)self)` resp.
`std::visit<R>(vis, (V)self)`; `toR` is the implicit conversion to `R`
performed by `INVOKE<R>` (identity for the first form). -/
def memberVisit {R R' : Type} (toR : R → R') (vis : ∀ i, Val i → R) (self : VariantState n Val) :
    Except LibException R' :=
  (visit1 vis self).map toR

end VariantState

/-- [variant.visit]/9, /12: `V` is
`OVERRIDE_REF(Self&&, COPY_CONST(remove_reference_t<Self>, variant))`
([forward]): `variant` with the constness of `remove_reference_t<Self>`
(*COPY_CONST*), as an rvalue reference if `Self&&` is an rvalue reference
and an lvalue reference otherwise (*OVERRIDE_REF*). The cast `(V)self`
strips any derived class. -/
def memberVisitV {Ty : Type} (S : VariantSig Ty) (selfIsConst : Bool) (selfRef : RefKind) :
    VariantRef Ty :=
  ⟨selfIsConst, selfRef, S.types⟩

/-- Kind of a template argument ([temp.arg]). -/
inductive TemplateArgKind where
  | type | nonType | template
  deriving Repr, DecidableEq

/-- [variant.visit]/10: *Constraints* of the first member `visit`: the call
does not use an explicit *template-argument-list* that begins with a type
*template-argument* (such calls select `visit<R>`). -/
def memberVisitProps (explicitArgs : List TemplateArgKind) : DeclProps where
  participates := explicitArgs.head? != some .type

#guard (memberVisitProps []).participates
#guard !(memberVisitProps [.type]).participates

/-! ## [variant.monostate], [variant.monostate.relops] -/

/-- [variant.monostate]: `struct monostate{};` — a type with a single
value. -/
inductive Monostate where
  | mk
  deriving Repr, DecidableEq, Inhabited

/-- [variant.monostate.relops]:
`constexpr bool operator==(monostate, monostate) noexcept { return true; }`. -/
def Monostate.eq (_ _ : Monostate) : Bool := true

/-- [variant.monostate.relops]:
`operator<=>(monostate, monostate) noexcept { return strong_ordering::equal; }`. -/
def Monostate.cmp (_ _ : Monostate) : Cmp3 := .equivalent

/-- [variant.monostate.relops]/1 (note): `monostate` objects have only a
single state; they thus always compare equal. -/
theorem Monostate.all_eq (a b : Monostate) : a = b ∧ Monostate.eq a b = true ∧
    Monostate.cmp a b = .equivalent := by
  cases a; cases b; exact ⟨rfl, rfl, rfl⟩

/-- [variant.monostate]/1: `monostate` can serve as a first alternative type
to make the variant default constructible: if `monostate` (which is
nothrow default constructible) is `T_0`, the default constructor
participates in overload resolution and is `noexcept`, whatever the other
alternatives are. -/
theorem monostate_first_default_constructible {Ty : Type} (T : Traits Ty) (monostate : Ty)
    (hd : T.isDefaultConstructible monostate = true)
    (hn : T.isNothrowDefaultConstructible monostate = true) (rest : List Ty) (self : Ty) :
    (defaultCtorProps T ⟨monostate :: rest, self⟩).participates = true ∧
    (defaultCtorProps T ⟨monostate :: rest, self⟩).noexcept = true := by
  simp [defaultCtorProps, VariantSig.altSat, VariantSig.alt, hd, hn]

/-- [variant.monostate]/1 at the value level: default construction of a
variant whose first alternative is `monostate` cannot throw and yields
index 0. -/
example (n : Nat) (Val : Fin (n + 1) → Type) (h0 : Val ⟨0, Nat.succ_pos n⟩ = Monostate) :
    ∃ v, VariantState.defaultCtor (ε := Empty) (Val := Val) (Nat.succ_pos n) (.ok (h0 ▸ Monostate.mk))
      = .ok v ∧ v.index 100 = 0 :=
  ⟨_, rfl, rfl⟩

/-! ## [variant.specalg] -/

/-- [variant.specalg]/1, /3: non-member `swap(v, w)`. *Constraints*:
`is_move_constructible_v<T_i> && is_swappable_v<T_i>` for all `i`.
*Remarks*: the exception specification is equivalent to
`noexcept(v.swap(w))`. -/
def nonmemberSwapProps {Ty : Type} (T : Traits Ty) (S : VariantSig Ty) : DeclProps where
  participates := S.allAlts fun t => T.isMoveConstructible t && T.isSwappable t
  noexcept := (swapProps T S).noexcept

/-- [variant.specalg]/2: *Effects*: equivalent to `v.swap(w)`. -/
def NonmemberSwapSpec {n : Nat} {Val : Fin n → Type} {ε : Type} (ops : AltOps ε Val)
    (v w v' w' : VariantState n Val) (exn : Option ε) : Prop :=
  VariantState.SwapSpec ops v w v' w' exn

/-- [variant.specalg]/1 with [variant.swap]/1: whenever the non-member
`swap` participates in overload resolution, the mandate of the member `swap`
it calls is satisfied. -/
theorem nonmemberSwap_mandates {Ty : Type} (T : Traits Ty) (S : VariantSig Ty)
    (h : (nonmemberSwapProps T S).participates = true) : (swapProps T S).mandates = true := by
  simp only [nonmemberSwapProps, swapProps, VariantSig.allAlts, List.all_eq_true,
    Bool.and_eq_true] at h ⊢
  exact fun t ht => (h t ht).1

/-! ## [variant.bad.access] -/

/-- [variant.bad.access]/1: objects of type `bad_variant_access` are thrown
to report invalid accesses to the value of a variant: the operations of
this subclause that throw it, with the condition. -/
def throwsBadVariantAccess {n : Nat} {Val : Fin n → Type} (v : VariantState n Val)
    (access : Option (Fin n)) : Bool :=
  match access with
  | some I => !(v.get I).isOk   -- `get<I>` / `get<T>`
  | none => v.valuelessByException  -- `visit`

/-- [variant.bad.access]/2: `bad_variant_access::what()` returns an
implementation-defined NTBS, which during constant evaluation is encoded
with the ordinary literal encoding; it is `constexpr`, `noexcept` and
overrides `exception::what`. -/
structure BadVariantAccessImpl (ordinaryEncode : String → Option (List Nat)) where
  what : ConstexprWhat ordinaryEncode

/-- [variant.bad.access]: `what` is declared `constexpr … noexcept override`. -/
def badVariantAccessWhatProps : DeclProps where
  noexcept := true

/-! ## [variant.hash] -/

/-- The set of enabled `hash` specializations ([unord.hash]) as far as
[variant.hash] constrains it. -/
structure VariantHashEnv (Ty : Type) (T : Traits Ty) where
  /-- Whether `hash<T>` is enabled ([unord.hash]). -/
  enabled : Ty → Bool
  /-- The type `monostate`. -/
  monostate : Ty
  /-- The type `variant<Types...>` for given `Types`. -/
  variantOf : List Ty → Ty
  /-- [variant.hash]/1: `hash<variant<Types...>>` is enabled if and only if
  every specialization in `hash<remove_const_t<Types>>...` is enabled. -/
  variant_enabled : ∀ types, enabled (variantOf types) = types.all fun t => enabled (T.removeConst t)
  /-- [variant.hash]/2: `hash<monostate>` is enabled. -/
  monostate_enabled : enabled monostate = true

/-- [variant.hash]/1: the member functions of `hash<variant<Types...>>` are
not guaranteed to be `noexcept`: the guarantee of [unord.hash] that an
enabled `hash<Key>`'s call operator does not throw is withdrawn for variant
keys but kept for `monostate`. -/
def hashCallNoexceptGuaranteed {Ty : Type} {T : Traits Ty} (H : VariantHashEnv Ty T) (key : Ty)
    (isVariantSpecialization : Bool) : Bool :=
  H.enabled key && !isVariantSpecialization

/-- [variant.hash]/1–2: a variant all of whose alternatives are `monostate`
(with `remove_const_t<monostate>` = `monostate`) has an enabled hash. -/
theorem VariantHashEnv.monostate_variant_enabled {Ty : Type} {T : Traits Ty}
    (H : VariantHashEnv Ty T) (hrc : T.removeConst H.monostate = H.monostate) (k : Nat) :
    H.enabled (H.variantOf (List.replicate k H.monostate)) = true := by
  rw [H.variant_enabled]
  simp [List.all_eq_true, List.mem_replicate, hrc, H.monostate_enabled]

end CppStd.Utilities.Part04

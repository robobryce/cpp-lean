import CppStd.Classes.Part04.Eq

/-!
# [class.spaceship] Three-way comparison
-/

namespace CppStd.Classes.Part04

/-! ## Comparison results -/

/-- [class.spaceship]/1, /5: the values of the comparison category types
(owned by [cmp.partialord], [cmp.weakord], [cmp.strongord]): `less`,
`equivalent` (also named `equal` for `strong_ordering`), `greater`, and
`unordered` (only `partial_ordering`). -/
inductive CmpValue where
  | less | equivalent | greater | unordered
  deriving Repr, DecidableEq, Inhabited

/-- [cmp.categories]: whether a value is a value of the given comparison
category type: `unordered` exists only in `partial_ordering`. -/
def CmpValue.validFor (c : ComparisonCategory) (v : CmpValue) : Bool :=
  c == .partialOrdering || v != .unordered

/-- [class.spaceship]/5: `v != 0`, contextually converted to `bool`
([cmp.partialord], [cmp.weakord], [cmp.strongord]): true unless `v` is
`equivalent`; in particular true for `unordered`. -/
def CmpValue.neZero (v : CmpValue) : Bool := v != .equivalent

/-- [cmp.partialord] etc.: the result of comparing the operands in the
opposite order (`0 <=> v`): `less` and `greater` are exchanged. -/
def CmpValue.flip : CmpValue → CmpValue
  | .less => .greater
  | .greater => .less
  | v => v

theorem CmpValue.flip_flip (v : CmpValue) : v.flip.flip = v := by cases v <;> rfl

theorem CmpValue.flip_validFor (c : ComparisonCategory) (v : CmpValue) :
    v.flip.validFor c = v.validFor c := by cases v <;> rfl

/-- [class.spaceship]/5: `static_cast<S>(std::strong_ordering::equal)`: the
value `equal` of `strong_ordering` converts to `equivalent` in every
comparison category ([cmp.strongord]). -/
def strongEqualAs (_S : ComparisonCategory) : CmpValue := .equivalent

/-- [class.spaceship]/5: that value is a value of every category and compares
equal to zero. -/
theorem strongEqualAs_spec (S : ComparisonCategory) :
    (strongEqualAs S).validFor S = true ∧ (strongEqualAs S).neZero = false := by
  cases S <;> exact ⟨rfl, rfl⟩

/-! ## Paragraph 1: synthesized three-way comparison -/

/-- [class.spaceship]/1: the expression that the synthesized three-way
comparison of type `R` of glvalues `a` and `b` is defined as, when it is
defined: `static_cast<R>(a <=> b)` (first bullet), or one of the three
conditional expressions built from `a == b`, `a < b` and (for
`partial_ordering`) `b < a` (last three bullets). -/
inductive Synthesized where
  | staticCast
  | viaEqLt (c : ComparisonCategory)
  deriving Repr, DecidableEq

/-- [class.spaceship]/1, first bullet: `a <=> b` "can be explicitly converted
to `R` using `static_cast`". -/
def spaceshipCastable (S : Semantics) (ctx : ResolutionContext) (R : QualType) (a b : Operand) :
    Bool :=
  match S.exprOf ctx .spaceship a b with
  | some e => S.staticCastable e R
  | none => false

/-- [class.spaceship]/1, second bullet: "overload resolution for `a <=> b` is
performed and finds at least one viable candidate"; overload resolution is
performed when an operand is of class or enumeration type
([over.match.oper]). -/
def spaceshipHasViable (S : Semantics) (ctx : ResolutionContext) (a b : Operand) : Bool :=
  (a.isClassOrEnum || b.isClassOrEnum) && (S.resolve ctx .spaceship a b).hasViable

/-- [class.spaceship]/1: the synthesized three-way comparison of type `R` of
glvalues `a` and `b` of the same type; `none` is "not defined".

* If `a <=> b` is usable and can be explicitly converted to `R` using
  `static_cast`: `static_cast<R>(a <=> b)`.
* Otherwise, if `a <=> b` is usable or overload resolution for `a <=> b` is
  performed and finds at least one viable candidate: not defined.
* Otherwise, if `R` is not a comparison category type, or either `a == b`
  or `a < b` is not usable: not defined.
* Otherwise the conditional expression for the category `R`. -/
def synthesize (S : Semantics) (ctx : ResolutionContext) (R : QualType) (a b : Operand) :
    Option Synthesized :=
  if usable S ctx .spaceship a b && spaceshipCastable S ctx R a b then some .staticCast
  else if usable S ctx .spaceship a b || spaceshipHasViable S ctx a b then none
  else
    match S.category R with
    | none => none
    | some c =>
      if usable S ctx .eq a b && usable S ctx .lt a b then some (.viaEqLt c) else none

/-- [class.spaceship]/1, bullets 3–6: the fallback through `==` and `<` is
used only when `a <=> b` is not usable and overload resolution for it found
no viable candidate, `R` is the comparison category `c`, and both `a == b`
and `a < b` are usable. -/
theorem synthesize_viaEqLt (S : Semantics) (ctx : ResolutionContext) (R : QualType)
    (a b : Operand) (c : ComparisonCategory) (h : synthesize S ctx R a b = some (.viaEqLt c)) :
    usable S ctx .spaceship a b = false ∧ spaceshipHasViable S ctx a b = false ∧
      S.category R = some c ∧ usable S ctx .eq a b = true ∧ usable S ctx .lt a b = true := by
  unfold synthesize at h
  cases hu : usable S ctx .spaceship a b <;> cases hcast : spaceshipCastable S ctx R a b <;>
    cases hv : spaceshipHasViable S ctx a b <;> cases hc : S.category R <;>
    cases he : usable S ctx .eq a b <;> cases hl : usable S ctx .lt a b <;> simp_all

/-- [class.spaceship]/1, first bullet: `static_cast<R>(a <=> b)` is chosen
exactly when `a <=> b` is usable and convertible. -/
theorem synthesize_staticCast (S : Semantics) (ctx : ResolutionContext) (R : QualType)
    (a b : Operand) :
    synthesize S ctx R a b = some .staticCast ↔
      usable S ctx .spaceship a b = true ∧ spaceshipCastable S ctx R a b = true := by
  unfold synthesize
  cases hu : usable S ctx .spaceship a b <;> cases hcast : spaceshipCastable S ctx R a b <;>
    cases hv : spaceshipHasViable S ctx a b <;> cases hc : S.category R <;>
    cases he : usable S ctx .eq a b <;> cases hl : usable S ctx .lt a b <;> simp_all

/-- [class.spaceship]/1, second bullet: a `<=>` that is usable but not
convertible to `R`, or merely viable (e.g. deleted or inaccessible), makes
the synthesized comparison not defined — there is no fallback to `==` and
`<`. -/
theorem synthesize_none_of_viable (S : Semantics) (ctx : ResolutionContext) (R : QualType)
    (a b : Operand) (hcast : spaceshipCastable S ctx R a b = false)
    (h : usable S ctx .spaceship a b = true ∨ spaceshipHasViable S ctx a b = true) :
    synthesize S ctx R a b = none := by
  unfold synthesize
  rcases h with h | h <;> simp [hcast, h]

/-- [class.spaceship]/1, bullets 4–6: the value of the conditional
expression for category `c`, given the values of `a == b`, `a < b` and
`b < a`:
`a == b ? equal/equivalent : a < b ? less : greater` for `strong_ordering`
and `weak_ordering`;
`a == b ? equivalent : a < b ? less : b < a ? greater : unordered` for
`partial_ordering`. -/
def viaEqLtValue (c : ComparisonCategory) (eq lt gt : Bool) : CmpValue :=
  if eq then .equivalent
  else if lt then .less
  else match c with
    | .partialOrdering => if gt then .greater else .unordered
    | _ => .greater

/-- [class.spaceship]/1, bullets 4–6: the operator expressions the
conditional expression evaluates, in order, as `(operator, operands
reversed)`: `a == b`, then `a < b` if that was false, then (only for
`partial_ordering`) `b < a` if that was false too. -/
def viaEqLtEvaluated (c : ComparisonCategory) (eq lt : Bool) : List (CompOp × Bool) :=
  (CompOp.eq, false) ::
    (if eq then [] else
      (CompOp.lt, false) ::
        (if lt || c != .partialOrdering then [] else [(CompOp.lt, true)]))

/-- [class.spaceship]/1: the synthesized value is a value of the category
`R`. -/
theorem viaEqLtValue_validFor (c : ComparisonCategory) (eq lt gt : Bool) :
    (viaEqLtValue c eq lt gt).validFor c = true := by
  cases c <;> cases eq <;> cases lt <;> cases gt <;> rfl

/-- [class.spaceship]/1: only the `partial_ordering` form can yield
`unordered`, and only when all three comparisons are false. -/
theorem viaEqLtValue_unordered (c : ComparisonCategory) (eq lt gt : Bool) :
    viaEqLtValue c eq lt gt = .unordered ↔
      c = .partialOrdering ∧ eq = false ∧ lt = false ∧ gt = false := by
  cases c <;> cases eq <;> cases lt <;> cases gt <;> simp [viaEqLtValue]

/-- [class.spaceship]/1: the synthesized value compares equal to zero exactly
when `a == b`. -/
theorem viaEqLtValue_neZero (c : ComparisonCategory) (eq lt gt : Bool) :
    (viaEqLtValue c eq lt gt).neZero = !eq := by
  cases c <;> cases eq <;> cases lt <;> cases gt <;> rfl

#guard viaEqLtValue .strongOrdering false false false = .greater
#guard viaEqLtValue .weakOrdering false true false = .less
#guard viaEqLtValue .partialOrdering false false false = .unordered
#guard viaEqLtValue .partialOrdering false false true = .greater
#guard viaEqLtEvaluated .strongOrdering false false = [(.eq, false), (.lt, false)]
#guard viaEqLtEvaluated .partialOrdering false false = [(.eq, false), (.lt, false), (.lt, true)]
#guard viaEqLtEvaluated .partialOrdering true false = [(.eq, false)]

/-! ## Paragraph 6: common comparison type -/

/-- [class.spaceship]/6: the common comparison type `U` of a possibly-empty
list of comparison category types: `partial_ordering` if at least one `Tᵢ`
is; otherwise `weak_ordering` if at least one `Tᵢ` is; otherwise
`strong_ordering`. -/
def commonComparisonType (ts : List ComparisonCategory) : ComparisonCategory :=
  if ts.contains .partialOrdering then .partialOrdering
  else if ts.contains .weakOrdering then .weakOrdering
  else .strongOrdering

/-- [class.spaceship]/6, note: "In particular, this is the result when `n` is
0." -/
theorem commonComparisonType_nil : commonComparisonType [] = .strongOrdering := rfl

/-- [cmp.categories]: strength of a comparison category:
`partial_ordering < weak_ordering < strong_ordering`. -/
def ComparisonCategory.strength : ComparisonCategory → Nat
  | .partialOrdering => 0
  | .weakOrdering => 1
  | .strongOrdering => 2

/-- [class.spaceship]/6: the common comparison type is no stronger than any
`Tᵢ`. -/
theorem commonComparisonType_le (ts : List ComparisonCategory) (t : ComparisonCategory)
    (ht : t ∈ ts) : (commonComparisonType ts).strength ≤ t.strength := by
  unfold commonComparisonType
  split
  · simp [ComparisonCategory.strength]
  · rename_i h1
    split
    · cases t
      · simp_all
      · simp [ComparisonCategory.strength]
      · simp [ComparisonCategory.strength]
    · rename_i h2
      cases t <;> simp_all [ComparisonCategory.strength]

/-- [class.spaceship]/6: for a non-empty list the common comparison type is
one of the `Tᵢ` — hence the weakest of them. -/
theorem commonComparisonType_mem (ts : List ComparisonCategory) (h : ts ≠ []) :
    commonComparisonType ts ∈ ts := by
  unfold commonComparisonType
  split
  · simp_all
  · split
    · simp_all
    · rename_i h1 h2
      cases ts with
      | nil => exact absurd rfl h
      | cons t ts =>
        cases t
        · simp at h1
        · simp at h2
        · simp

/-- [class.spaceship]/6: the common comparison type depends only on which
categories occur, not on their order or multiplicity. -/
theorem commonComparisonType_congr (ts us : List ComparisonCategory)
    (h : ∀ t, t ∈ ts ↔ t ∈ us) : commonComparisonType ts = commonComparisonType us := by
  simp only [commonComparisonType, List.contains_iff_mem, h]

/-- [class.spaceship]/6: the common comparison type of a concatenation is the
common comparison type of the two common comparison types. -/
theorem commonComparisonType_append (ts us : List ComparisonCategory) :
    commonComparisonType (ts ++ us) =
      commonComparisonType [commonComparisonType ts, commonComparisonType us] := by
  simp only [commonComparisonType, List.contains_iff_mem, List.mem_append]
  by_cases h1 : ComparisonCategory.partialOrdering ∈ ts <;>
  by_cases h2 : ComparisonCategory.partialOrdering ∈ us <;>
  by_cases h3 : ComparisonCategory.weakOrdering ∈ ts <;>
  by_cases h4 : ComparisonCategory.weakOrdering ∈ us <;> simp [h1, h2, h3, h4]

#guard commonComparisonType [.strongOrdering, .weakOrdering, .strongOrdering] = .weakOrdering
#guard commonComparisonType [.strongOrdering, .partialOrdering, .weakOrdering] = .partialOrdering
#guard commonComparisonType [.strongOrdering, .strongOrdering] = .strongOrdering

/-! ## Paragraphs 2–4: return type and deletion -/

/-- [class.spaceship]/2: the types `Rᵢ` (with `cvᵢ` removed) of the expressions
`xᵢ <=> xᵢ`, if each of those expressions is usable and each `Rᵢ` is a
comparison category type; `none` otherwise. -/
def elementCategories (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV) :
    Option (List ComparisonCategory) :=
  C.subobjects.mapM fun s =>
    let x := s.operand objCV
    let ctx := implicitDefinitionContext f
    if usable S ctx .spaceship x x then
      (S.exprOf ctx .spaceship x x).bind fun e => S.category e.type.removeCV
    else none

/-- [class.spaceship]/2: the type `Q`: the common comparison type of
`R₀, …, Rₙ₋₁` if every `xᵢ <=> xᵢ` is usable and every `Rᵢ` is a comparison
category type; "Otherwise, let `Q` be `std::strong_ordering`." -/
def deducedQ (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV) : ComparisonCategory :=
  match elementCategories S f C objCV with
  | some ts => commonComparisonType ts
  | none => .strongOrdering

/-- [class.spaceship]/2: the (possibly deduced) return type `S` of a defaulted
three-way comparison operator function with declared return type `R`: `R`
itself, or, if `R` contains a placeholder type, the type deduced "as if from
`return Q(std::strong_ordering::equal);`", a prvalue of type `Q`. `none` if
deduction fails. -/
def spaceshipReturnType (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV)
    (R : DeclaredReturn) : Option QualType :=
  match R with
  | .type t => some t
  | .placeholder p => deduceReturn p (.unqual (S.categoryType (deducedQ S f C objCV)))

/-- [class.spaceship]/3: "`S` shall be a comparison category type." -/
def spaceshipReturnConformance (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV)
    (R : DeclaredReturn) : Conformance :=
  match spaceshipReturnType S f C objCV R with
  | some t => if (S.category t).isSome then .wellFormed else .illFormed
  | none => .illFormed

/-- [class.spaceship]/2: with declared return type `auto` the return type is
`Q`. -/
theorem spaceshipReturnType_auto (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV) :
    spaceshipReturnType S f C objCV (.placeholder .auto) =
      some (.unqual (S.categoryType (deducedQ S f C objCV))) := rfl

/-- [class.spaceship]/2, /3: a defaulted `<=>` declared `auto` always
satisfies the requirement that `S` be a comparison category type. -/
theorem spaceshipReturnConformance_auto (S : Semantics) (f : EntityId) (C : ClassInfo)
    (objCV : CV) :
    spaceshipReturnConformance S f C objCV (.placeholder .auto) = .wellFormed := by
  simp [spaceshipReturnConformance, spaceshipReturnType_auto, S.category_categoryType]

/-- [class.spaceship]/2, /6: for a class with no bases and no members, `auto`
deduces `std::strong_ordering`. -/
theorem deducedQ_empty (S : Semantics) (f : EntityId) (objCV : CV) :
    deducedQ S f { bases := [], members := [] } objCV = .strongOrdering := rfl

/-- [class.spaceship]/4: "If the synthesized three-way comparison of type `S`
between any objects `xᵢ` and `xᵢ` is not defined, the operator function is
defined as deleted." -/
def spaceshipDeletedBySubobjects (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV)
    (ret : QualType) : Bool :=
  C.subobjects.any fun s =>
    (synthesize S (implicitDefinitionContext f) ret (s.operand objCV) (s.operand objCV)).isNone

/-- [class.compare.default]/2 and [class.spaceship]/4 together: whether a
defaulted three-way comparison operator function for `C` with return type
`ret` is defined as deleted. -/
def defaultedSpaceshipDeleted (S : Semantics) (f : EntityId) (C : ClassInfo) (objCV : CV)
    (ret : QualType) : Bool :=
  deletedByClassShape .spaceship C || spaceshipDeletedBySubobjects S f C objCV ret

/-- [class.spaceship]/4: the function is not deleted by this rule iff every
synthesized comparison of `xᵢ` with `xᵢ` is defined. -/
theorem spaceshipDeletedBySubobjects_eq_false (S : Semantics) (f : EntityId) (C : ClassInfo)
    (objCV : CV) (ret : QualType) :
    spaceshipDeletedBySubobjects S f C objCV ret = false ↔
      ∀ s ∈ C.subobjects,
        (synthesize S (implicitDefinitionContext f) ret (s.operand objCV)
          (s.operand objCV)).isSome = true := by
  simp [spaceshipDeletedBySubobjects, Option.isSome_iff_ne_none]

/-! ## Paragraph 5: return value -/

/-- [class.spaceship]/5: the first index `i` where the synthesized three-way
comparison of `xᵢ` and `yᵢ` yields `vᵢ` with `vᵢ != 0` true; `vs` lists the
`vᵢ` in index order. -/
def spaceshipFirstNonzero (vs : List CmpValue) : Option Nat := firstIndex CmpValue.neZero vs

/-- [class.spaceship]/5: "The return value is `vᵢ` if such an index exists and
`static_cast<S>(std::strong_ordering::equal)` otherwise." -/
def spaceshipValue : List CmpValue → CmpValue
  | [] => .equivalent
  | v :: vs => if v.neZero then v else spaceshipValue vs

/-- [class.spaceship]/5: `spaceshipValue` is the value at the first non-zero
index, or `equal`. -/
theorem spaceshipValue_eq (vs : List CmpValue) :
    spaceshipValue vs =
      match spaceshipFirstNonzero vs with
      | some i => vs.getD i .equivalent
      | none => strongEqualAs .strongOrdering := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v.neZero = true
    · simp [spaceshipValue, spaceshipFirstNonzero, firstIndex, h]
    · simp only [spaceshipValue, spaceshipFirstNonzero, firstIndex, h, Bool.false_eq_true,
        ite_false, ih]
      cases firstIndex CmpValue.neZero vs <;> simp

/-- [class.spaceship]/5: the return value is a value of `S` when every `vᵢ`
is. -/
theorem spaceshipValue_validFor (c : ComparisonCategory) (vs : List CmpValue)
    (h : ∀ v ∈ vs, v.validFor c = true) : (spaceshipValue vs).validFor c = true := by
  induction vs with
  | nil => cases c <;> rfl
  | cons v vs ih =>
    simp only [spaceshipValue]
    split
    · exact h v (by simp)
    · exact ih (fun w hw => h w (by simp [hw]))

/-- [class.spaceship]/5: the result is `equal` iff every element comparison
is. -/
theorem spaceshipValue_equivalent (vs : List CmpValue) :
    spaceshipValue vs = .equivalent ↔ ∀ v ∈ vs, v = .equivalent := by
  induction vs with
  | nil => simp [spaceshipValue]
  | cons v vs ih =>
    cases v <;> simp [spaceshipValue, CmpValue.neZero, ih]

/-- [class.eq]/3 and [class.spaceship]/5: if each `xᵢ == yᵢ` agrees with
`(xᵢ <=> yᵢ) == 0`, the defaulted `==` agrees with `(x <=> y) == 0`. -/
theorem eqValue_spaceship (vs : List CmpValue) :
    eqValue (vs.map (· == .equivalent)) = (spaceshipValue vs == .equivalent) := by
  rw [eqValue_eq_all]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp_all [spaceshipValue, CmpValue.neZero]

/-- [class.spaceship]/5: the defaulted `<=>` on two objects given by their
expanded lists of subobjects, with `cmp xᵢ yᵢ` the value of the synthesized
three-way comparison: a lexicographical comparison. -/
def defaultedSpaceship {α : Type} (cmp : α → α → CmpValue) (xs ys : List α) : CmpValue :=
  spaceshipValue (List.zipWith cmp xs ys)

theorem defaultedSpaceship_cons {α : Type} (cmp : α → α → CmpValue) (x y : α) (xs ys : List α) :
    defaultedSpaceship cmp (x :: xs) (y :: ys) =
      if (cmp x y).neZero then cmp x y else defaultedSpaceship cmp xs ys := rfl

/-- [class.spaceship]/5: if each element comparison yields `equal` on
identical operands, so does the defaulted `<=>`. -/
theorem defaultedSpaceship_refl {α : Type} (cmp : α → α → CmpValue)
    (h : ∀ a, cmp a a = .equivalent) (xs : List α) :
    defaultedSpaceship cmp xs xs = .equivalent := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [defaultedSpaceship_cons, h, ih, CmpValue.neZero]

/-- [class.spaceship]/5: if exchanging the operands of each element
comparison exchanges `less` and `greater`, the same holds for the defaulted
`<=>`. -/
theorem defaultedSpaceship_flip {α : Type} (cmp : α → α → CmpValue)
    (h : ∀ a b, cmp b a = (cmp a b).flip) (xs ys : List α) :
    defaultedSpaceship cmp ys xs = (defaultedSpaceship cmp xs ys).flip := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [defaultedSpaceship_cons, defaultedSpaceship_cons, h x y, ih ys]
      cases cmp x y <;> rfl

/-- [class.spaceship]/5: the defaulted `<=>` is transitive in `less` when the
element comparisons are: `less` is transitive and `equivalent` operands are
interchangeable (objects of the same class, so equal list lengths). -/
theorem defaultedSpaceship_less_trans {α : Type} (cmp : α → α → CmpValue)
    (hlt : ∀ a b c, cmp a b = .less → cmp b c = .less → cmp a c = .less)
    (heql : ∀ a b c, cmp a b = .equivalent → cmp a c = cmp b c)
    (heqr : ∀ a b c, cmp b c = .equivalent → cmp a c = cmp a b)
    (xs ys zs : List α) (hxy : xs.length = ys.length) (hyz : ys.length = zs.length)
    (h₁ : defaultedSpaceship cmp xs ys = .less) (h₂ : defaultedSpaceship cmp ys zs = .less) :
    defaultedSpaceship cmp xs zs = .less := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases h₁
    | cons y ys => simp at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      cases zs with
      | nil => simp at hyz
      | cons z zs =>
        rw [defaultedSpaceship_cons] at h₁ h₂ ⊢
        have ih' := ih ys zs (by simpa using hxy) (by simpa using hyz)
        cases hxy' : cmp x y <;> cases hyz' : cmp y z <;>
          simp only [hxy', hyz', CmpValue.neZero, bne_self_eq_false, Bool.false_eq_true,
            ite_false] at h₁ h₂
        all_goals first
          | (rw [hlt x y z hxy' hyz']; rfl)
          | (rw [heqr x y z hyz', hxy']; rfl)
          | (rw [heql x y z hxy', hyz']; exact (by first | rfl | exact ih' h₁ h₂))
          | (simp at h₁; done)
          | (simp at h₂; done)

/-! ## Examples -/

section Examples

/-- [expr.spaceship]: three-way comparison of integers, as a `CmpValue`. -/
private def cmpInt (a b : Int) : CmpValue :=
  if a == b then .equivalent else if a < b then .less else .greater

#guard defaultedSpaceship cmpInt [1, 2, 3] [1, 2, 3] = .equivalent
#guard defaultedSpaceship cmpInt [1, 2, 3] [1, 5, 0] = .less
#guard defaultedSpaceship cmpInt [1, 7, 3] [1, 5, 9] = .greater
#guard spaceshipValue [.equivalent, .unordered, .less] = .unordered
#guard spaceshipFirstNonzero [.equivalent, .unordered, .less] = some 1
#guard spaceshipFirstNonzero [.equivalent, .equivalent] = none

private def intT : QualType := .unqual (.fundamental .int)
private def dblT : QualType := .unqual (.fundamental .double)
private def autoR : DeclaredReturn := .placeholder .auto

/-- Table: class 60 has a usable `operator<=>` returning
`std::partial_ordering`; class 61 has only usable `operator==` and
`operator<` returning `bool`; class 62 has nothing; class 63 has a deleted
`operator<=>`. -/
private def table : ResolutionContext → CompOp → Operand → Operand → OverloadResult
  | _, .spaceship, ⟨.mk _ (.class_ ⟨60⟩), _⟩, _ =>
    .selected { isFunction := true,
                call := { type := .unqual (exampleCategoryType .partialOrdering), category := .prvalue } }
  | _, .eq, ⟨.mk _ (.class_ ⟨61⟩), _⟩, _ =>
    .selected { isFunction := true, call := { type := boolType, category := .prvalue } }
  | _, .lt, ⟨.mk _ (.class_ ⟨61⟩), _⟩, _ =>
    .selected { isFunction := true, call := { type := boolType, category := .prvalue } }
  | _, .spaceship, ⟨.mk _ (.class_ ⟨63⟩), _⟩, _ =>
    .selected { isFunction := true, deleted := true,
                call := { type := .unqual (exampleCategoryType .strongOrdering), category := .prvalue } }
  | _, .eq, ⟨.mk _ (.class_ ⟨63⟩), _⟩, _ =>
    .selected { isFunction := true, call := { type := boolType, category := .prvalue } }
  | _, .lt, ⟨.mk _ (.class_ ⟨63⟩), _⟩, _ =>
    .selected { isFunction := true, call := { type := boolType, category := .prvalue } }
  | _, _, _, _ => .noViable

private def sem : Semantics := exampleSemantics table
private def ctx : ResolutionContext := implicitDefinitionContext ⟨1⟩
private def cls (n : Nat) : Operand := { type := .mk .c (.class_ ⟨n⟩) }
private def cat (c : ComparisonCategory) : QualType := .unqual (exampleCategoryType c)

-- [class.spaceship]/1, first bullet: `int <=> int` is usable and converts to any category.
#guard synthesize sem ctx (cat .weakOrdering) ⟨intT, .lvalue⟩ ⟨intT, .lvalue⟩ = some .staticCast
-- first bullet fails (partial_ordering does not convert to strong_ordering), second applies.
#guard synthesize sem ctx (cat .strongOrdering) (cls 60) (cls 60) = none
#guard synthesize sem ctx (cat .partialOrdering) (cls 60) (cls 60) = some .staticCast
-- bullets 4–6: no `<=>` at all, but `==` and `<` are usable.
#guard synthesize sem ctx (cat .strongOrdering) (cls 61) (cls 61) = some (.viaEqLt .strongOrdering)
#guard synthesize sem ctx (cat .partialOrdering) (cls 61) (cls 61) = some (.viaEqLt .partialOrdering)
-- third bullet: `R` is not a comparison category type.
#guard synthesize sem ctx intT (cls 61) (cls 61) = none
-- third bullet: `==`/`<` not usable.
#guard synthesize sem ctx (cat .strongOrdering) (cls 62) (cls 62) = none
-- second bullet: a deleted `<=>` is a viable candidate, so no fallback to `==`/`<`.
#guard synthesize sem ctx (cat .strongOrdering) (cls 63) (cls 63) = none

/-- `struct A { int i; C60 c; };` -/
private def clsA : ClassInfo :=
  { bases := [], members := [{ type := intT }, { type := .unqual (.class_ ⟨60⟩) }] }
/-- `struct B { int i; C61 c; };` -/
private def clsB : ClassInfo :=
  { bases := [], members := [{ type := intT }, { type := .unqual (.class_ ⟨61⟩) }] }

-- [class.spaceship]/2: `auto` deduces the common comparison type of strong and partial.
#guard deducedQ sem ⟨1⟩ clsA .c = .partialOrdering
#guard exampleCategory <$> spaceshipReturnType sem ⟨1⟩ clsA .c autoR = some (some .partialOrdering)
#guard defaultedSpaceshipDeleted sem ⟨1⟩ clsA .c (cat .partialOrdering) = false
-- declared `std::strong_ordering`: member `c` cannot be converted, so the function is deleted.
#guard defaultedSpaceshipDeleted sem ⟨1⟩ clsA .c (cat .strongOrdering) = true
-- [class.spaceship]/2: "Otherwise, let `Q` be `std::strong_ordering`" (`c <=> c` is not usable) …
#guard deducedQ sem ⟨1⟩ clsB .c = .strongOrdering
-- … and the synthesized comparison of type `strong_ordering` is defined via `==` and `<`.
#guard defaultedSpaceshipDeleted sem ⟨1⟩ clsB .c (cat .strongOrdering) = false
-- [class.spaceship]/3: `S` shall be a comparison category type.
#guard spaceshipReturnConformance sem ⟨1⟩ clsA .c (.type boolType) = .illFormed
#guard spaceshipReturnConformance sem ⟨1⟩ clsA .c (.type (cat .weakOrdering)) = .wellFormed
#guard spaceshipReturnConformance sem ⟨1⟩ clsA .c (.placeholder (.pointer .auto)) = .illFormed
-- `double` members: built-in `<=>` is modelled here as strong in the example semantics.
#guard deducedQ sem ⟨1⟩ { bases := [], members := [{ type := dblT }] } .c = .strongOrdering

end Examples

end CppStd.Classes.Part04

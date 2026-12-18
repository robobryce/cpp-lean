import CppStd.Utilities.Part01.Pair

/-!
# [pairs.spec], [pair.astuple], [pair.piecewise]
-/

namespace CppStd.Utilities.Part01

/-! ## [pairs.spec] `operator==` -/

/-- [pairs.spec]/1: what the *Constraints* of `operator==` ask of one of
the expressions `x.first == y.first`, `x.second == y.second`: that it is a
valid expression and that its type models *boolean-testable*
([concept.booleantestable]). -/
structure EqExprInfo where
  valid : Bool
  booleanTestable : Bool
  deriving Repr, DecidableEq

/-- [pairs.spec]/1: `template<class T1, class T2, class U1, class U2>
constexpr bool operator==(const pair<T1, T2>& x, const pair<U1, U2>& y);`
*Constraints*: `x.first == y.first` and `x.second == y.second` are valid
expressions and each of their types models *boolean-testable*. -/
def pairEqSpec (e1 e2 : EqExprInfo) : TemplateSpec where
  constraints := e1.valid && e2.valid && e1.booleanTestable && e2.booleanTestable

/-- [pairs.spec]/2 *Returns*: `x.first == y.first && x.second ==
y.second`; `eq1`, `eq2` are the element-wise `==`. -/
def Pair.eq {α β γ δ : Type} (eq1 : α → γ → Bool) (eq2 : β → δ → Bool)
    (x : Pair α β) (y : Pair γ δ) : Bool :=
  eq1 x.first y.first && eq2 x.second y.second

/-- [pairs.spec]/2: with lawful element-wise equality, `==` on pairs is
equality of the abstract states. -/
theorem Pair.eq_iff {α β : Type} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β]
    (x y : Pair α β) : Pair.eq (· == ·) (· == ·) x y = true ↔ x = y := by
  cases x; cases y; simp [Pair.eq]

/-- [pairs.spec]/2: `==` on pairs is reflexive, symmetric and transitive
when the element-wise comparisons are. -/
theorem Pair.eq_refl {α β : Type} {eq1 : α → α → Bool} {eq2 : β → β → Bool}
    (h1 : ∀ a, eq1 a a = true) (h2 : ∀ b, eq2 b b = true) (x : Pair α β) :
    Pair.eq eq1 eq2 x x = true := by
  simp [Pair.eq, h1, h2]

/-- [pairs.spec]/2: `==` on pairs is symmetric when the element-wise comparisons are. -/
theorem Pair.eq_symm {α β : Type} {eq1 : α → α → Bool} {eq2 : β → β → Bool}
    (h1 : ∀ a b, eq1 a b = eq1 b a) (h2 : ∀ a b, eq2 a b = eq2 b a) (x y : Pair α β) :
    Pair.eq eq1 eq2 x y = Pair.eq eq1 eq2 y x := by
  simp [Pair.eq, h1 x.first y.first, h2 x.second y.second]

/-- [pairs.spec]/2: `==` on pairs is transitive when the element-wise comparisons are. -/
theorem Pair.eq_trans {α β : Type} {eq1 : α → α → Bool} {eq2 : β → β → Bool}
    (h1 : ∀ a b c, eq1 a b = true → eq1 b c = true → eq1 a c = true)
    (h2 : ∀ a b c, eq2 a b = true → eq2 b c = true → eq2 a c = true) (x y z : Pair α β)
    (hxy : Pair.eq eq1 eq2 x y = true) (hyz : Pair.eq eq1 eq2 y z = true) :
    Pair.eq eq1 eq2 x z = true := by
  simp only [Pair.eq, Bool.and_eq_true] at *
  exact ⟨h1 _ _ _ hxy.1 hyz.1, h2 _ _ _ hxy.2 hyz.2⟩

/-! ## [pairs.spec] `operator<=>` -/

/-- [cmp.categories]: the comparison category types, ordered by strength:
`partial_ordering`, `weak_ordering`, `strong_ordering`. -/
inductive CmpCategory where
  | partialOrdering | weakOrdering | strongOrdering
  deriving Repr, DecidableEq

/-- [cmp.common] `common_comparison_category_t` of two comparison category
types: the weaker of the two. -/
def CmpCategory.common : CmpCategory → CmpCategory → CmpCategory
  | .partialOrdering, _ | _, .partialOrdering => .partialOrdering
  | .weakOrdering, _ | _, .weakOrdering => .weakOrdering
  | .strongOrdering, .strongOrdering => .strongOrdering

/-- [pairs.spec]/3: the return type of `operator<=>` on pairs is
`common_comparison_category_t<synth-three-way-result<T1, U1>,
synth-three-way-result<T2, U2>>`. -/
def pairThreeWayCategory (c1 c2 : CmpCategory) : CmpCategory := c1.common c2

/-- [cmp.common]: `common_comparison_category_t` is commutative. -/
theorem CmpCategory.common_comm (a b : CmpCategory) : a.common b = b.common a := by
  cases a <;> cases b <;> rfl

/-- [cmp.common], [pairs.spec]/3: the result is `strong_ordering` iff both element categories are. -/
theorem CmpCategory.common_strong_iff (a b : CmpCategory) :
    a.common b = .strongOrdering ↔ a = .strongOrdering ∧ b = .strongOrdering := by
  cases a <;> cases b <;> simp [CmpCategory.common]

/-- [cmp.categories]: the value of a three-way comparison; `unordered`
occurs only for `partial_ordering`. `c != 0` holds iff the value is not
`equivalent`. -/
inductive CmpResult where
  | less | equivalent | greater | unordered
  deriving Repr, DecidableEq

/-- [cmp.partialord]: the result with the operands exchanged. -/
def CmpResult.reverse : CmpResult → CmpResult
  | .less => .greater
  | .greater => .less
  | r => r

/-- [pairs.spec]/3 *Effects*: equivalent to
```
if (auto c = synth-three-way(x.first, y.first); c != 0) return c;
return synth-three-way(x.second, y.second);
```
`s1`, `s2` are *synth-three-way* ([expos.only.entity]) on the element
types. -/
def Pair.threeWay {α β γ δ : Type} (s1 : α → γ → CmpResult) (s2 : β → δ → CmpResult)
    (x : Pair α β) (y : Pair γ δ) : CmpResult :=
  let c := s1 x.first y.first
  if c ≠ .equivalent then c else s2 x.second y.second

/-- [pairs.spec]/3: the comparison is lexicographic: the first elements
decide unless they are equivalent. -/
theorem Pair.threeWay_of_first_ne {α β γ δ : Type} (s1 : α → γ → CmpResult)
    (s2 : β → δ → CmpResult) (x : Pair α β) (y : Pair γ δ)
    (h : s1 x.first y.first ≠ .equivalent) : Pair.threeWay s1 s2 x y = s1 x.first y.first := by
  simp [Pair.threeWay, h]

/-- [pairs.spec]/3: if the first elements are equivalent, the second elements decide. -/
theorem Pair.threeWay_of_first_equiv {α β γ δ : Type} (s1 : α → γ → CmpResult)
    (s2 : β → δ → CmpResult) (x : Pair α β) (y : Pair γ δ)
    (h : s1 x.first y.first = .equivalent) :
    Pair.threeWay s1 s2 x y = s2 x.second y.second := by
  simp [Pair.threeWay, h]

/-- [pairs.spec]/3: two pairs compare equivalent iff both pairs of elements
do. -/
theorem Pair.threeWay_equivalent_iff {α β γ δ : Type} (s1 : α → γ → CmpResult)
    (s2 : β → δ → CmpResult) (x : Pair α β) (y : Pair γ δ) :
    Pair.threeWay s1 s2 x y = .equivalent ↔
      s1 x.first y.first = .equivalent ∧ s2 x.second y.second = .equivalent := by
  unfold Pair.threeWay
  by_cases h : s1 x.first y.first = .equivalent <;> simp [h]

/-- [pairs.spec]/3: if exchanging the operands reverses the element-wise
results, it reverses the result on pairs. -/
theorem Pair.threeWay_reverse {α β : Type} (s1 : α → α → CmpResult) (s2 : β → β → CmpResult)
    (h1 : ∀ a b, s1 b a = (s1 a b).reverse) (h2 : ∀ a b, s2 b a = (s2 a b).reverse)
    (x y : Pair α β) : Pair.threeWay s1 s2 y x = (Pair.threeWay s1 s2 x y).reverse := by
  unfold Pair.threeWay
  rw [h1 x.first y.first, h2 x.second y.second]
  cases s1 x.first y.first <;> simp [CmpResult.reverse]

/-- [pairs.spec]/3: transitivity of "less": if the element-wise comparisons
are those of strict total orders `lt1`, `lt2` (every pair of values is
`less`, `equivalent` (equal) or `greater` accordingly), then `less` on pairs
is transitive. -/
theorem Pair.threeWay_less_trans {α β : Type} (s1 : α → α → CmpResult) (s2 : β → β → CmpResult)
    (e1 : ∀ a b, s1 a b = .equivalent → a = b)
    (t1 : ∀ a b c, s1 a b = .less → s1 b c = .less → s1 a c = .less)
    (t2 : ∀ a b c, s2 a b = .less → s2 b c = .less → s2 a c = .less)
    (x y z : Pair α β) (hxy : Pair.threeWay s1 s2 x y = .less)
    (hyz : Pair.threeWay s1 s2 y z = .less) : Pair.threeWay s1 s2 x z = .less := by
  unfold Pair.threeWay at *
  by_cases hab : s1 x.first y.first = .equivalent
  · have := e1 _ _ hab
    simp only [hab, ne_eq, not_true_eq_false, ↓reduceIte] at hxy
    by_cases hbc : s1 y.first z.first = .equivalent
    · have := e1 _ _ hbc
      simp only [hbc, ne_eq, not_true_eq_false, ↓reduceIte] at hyz
      have hac : s1 x.first z.first = .equivalent := by
        rw [‹x.first = y.first›]; exact hbc
      simp only [hac, ne_eq, not_true_eq_false, ↓reduceIte]
      exact t2 _ _ _ hxy hyz
    · simp only [ne_eq, hbc, not_false_eq_true, ↓reduceIte] at hyz
      rw [‹x.first = y.first›]
      simp [hyz]
  · simp only [ne_eq, hab, not_false_eq_true, ↓reduceIte] at hxy
    by_cases hbc : s1 y.first z.first = .equivalent
    · have := e1 _ _ hbc
      rw [← ‹y.first = z.first›]
      simp [hxy]
    · simp only [ne_eq, hbc, not_false_eq_true, ↓reduceIte] at hyz
      simp [t1 _ _ _ hxy hyz]

/-- *synth-three-way* for a type with a total three-way comparison. -/
def synthOfOrd {α : Type} [Ord α] (a b : α) : CmpResult :=
  match compare a b with
  | .lt => .less
  | .eq => .equivalent
  | .gt => .greater

#guard Pair.threeWay synthOfOrd synthOfOrd (⟨1, "b"⟩ : Pair Nat String) ⟨2, "a"⟩ = .less
#guard Pair.threeWay synthOfOrd synthOfOrd (⟨2, "b"⟩ : Pair Nat String) ⟨2, "a"⟩ = .greater
#guard Pair.threeWay synthOfOrd synthOfOrd (⟨2, "a"⟩ : Pair Nat String) ⟨2, "a"⟩ = .equivalent
#guard Pair.threeWay (fun (_ _ : Nat) => CmpResult.unordered) synthOfOrd
  (⟨1, 1⟩ : Pair Nat Nat) ⟨1, 2⟩ = .unordered
#guard Pair.eq (· == ·) (· == ·) (⟨1, "a"⟩ : Pair Nat String) ⟨1, "a"⟩
#guard !Pair.eq (· == ·) (· == ·) (⟨1, "a"⟩ : Pair Nat String) ⟨1, "b"⟩
#guard pairThreeWayCategory .strongOrdering .partialOrdering = .partialOrdering

/-! ## [pairs.spec] `swap` and `make_pair` -/

/-- [pairs.spec]/4: `template<class T1, class T2> constexpr void
swap(pair<T1, T2>& x, pair<T1, T2>& y) noexcept(noexcept(x.swap(y)));`
(`isConst = false`) and the overload on `const pair<T1, T2>&`
(`isConst = true`). *Constraints*: `is_swappable_v<T1>` and
`is_swappable_v<T2>` (resp. of `const T1`, `const T2`) are `true`. The
exception specification is that of the member `swap` ([pairs.pair]/54). -/
def freeSwapSpec (Tr : Traits) (P : PairType) (isConst : Bool) : TemplateSpec where
  constraints := (memberSwapSpec Tr P isConst).mandates
  noexcept := (memberSwapSpec Tr P isConst).noexcept

/-- [pairs.spec]/5 *Effects*: equivalent to `x.swap(y)`. -/
def Pair.freeSwap {ε α β : Type} (swap1 : α → α → Except ε (α × α))
    (swap2 : β → β → Except ε (β × β)) (x y : Pair α β) : Except ε (Pair α β × Pair α β) :=
  Pair.swapWith swap1 swap2 x y

/-- [pairs.spec]/4–5: whenever the non-member `swap` participates in
overload resolution, the *Mandates* of the member `swap` it calls are met,
so the call is well-formed. -/
theorem freeSwapSpec_select (Tr : Traits) (P : PairType) (isConst : Bool)
    (h : (freeSwapSpec Tr P isConst).constraints = true) :
    (freeSwapSpec Tr P isConst).select = some .wellFormed ∧
    (memberSwapSpec Tr P isConst).mandates = true := by
  have h' : (memberSwapSpec Tr P isConst).mandates = true := h
  exact ⟨by simp [TemplateSpec.select, freeSwapSpec, h'], h'⟩

/-- [pairs.spec]/6: `template<class T1, class T2> constexpr
pair<unwrap_ref_decay_t<T1>, unwrap_ref_decay_t<T2>> make_pair(T1&& x, T2&&
y);`: the return type. `refWrapper?` recognizes specializations of
`reference_wrapper` ([refwrap]). -/
def makePairType (refWrapper? : QualType → Option QualType) (T1 T2 : QualType) : PairType :=
  ⟨unwrapRefDecay refWrapper? T1, unwrapRefDecay refWrapper? T2⟩

/-- [pairs.spec]/6: the parameter types `T1&&`, `T2&&` of `make_pair`
(forwarding references). -/
def makePairParams (T1 T2 : QualType) : List QualType := [addRvalueRef T1, addRvalueRef T2]

/-- [pairs.spec]/6 *Returns*: `pair<unwrap_ref_decay_t<T1>,
unwrap_ref_decay_t<T2>>(std::forward<T1>(x), std::forward<T2>(y))`:
construction through the `pair(U1&&, U2&&)` constructor ([pairs.pair]/12)
with `U1 = T1`, `U2 = T2`. -/
def makePair {ε α β σ₁ σ₂ : Type} (init1 : σ₁ → Except ε α) (init2 : σ₂ → Except ε β)
    (x : σ₁) (y : σ₂) : Except ε (Pair α β) :=
  Pair.ctorFrom init1 init2 x y

/-- [pairs.spec]/6: the constructor call in the *Returns* element is
subject to the description of `pair(U1&&, U2&&)` with `U1 = T1`,
`U2 = T2`. -/
def makePairCtorSpec (Tr : Traits) (refWrapper? : QualType → Option QualType)
    (T1 T2 : QualType) : TemplateSpec :=
  elementForwardCtorSpec Tr (makePairType refWrapper? T1 T2) T1 T2

/-- [pairs.spec]/7 (example): `make_pair(5, 3.1415926)` deduces `T1 = int`,
`T2 = double` from the prvalue arguments and returns a
`pair<int, double>`, as `pair<int, double>(5, 3.1415926)` does. -/
example :
    let intTy : QualType := .mk {} (.fundamental .int)
    let doubleTy : QualType := .mk {} (.fundamental .double)
    let P := makePairType (fun _ => none)
      (deduceForwardingRef intTy .prvalue) (deduceForwardingRef doubleTy .prvalue)
    P.firstType = intTy ∧ P.secondType = doubleTy := ⟨rfl, rfl⟩

/-- [pairs.spec]/6: for an lvalue argument of type `const int`, `T1` is
`const int&` and the element type is `int`; a `reference_wrapper<X>`
argument gives an element of type `X&`. -/
example :
    let intTy : QualType := .mk {} (.fundamental .int)
    let cintTy : QualType := .mk CV.c (.fundamental .int)
    (makePairType (fun _ => none) (deduceForwardingRef cintTy .lvalue) intTy).firstType
      = intTy := rfl
example (X : QualType) (rw : QualType) :
    (makePairType (fun _ => some X) rw rw).firstType = lref X := rfl

#guard (makePair (ε := Unit) (fun (n : Nat) => .ok n) (fun (s : String) => .ok s.length)
  5 "abc").toOption = some ⟨5, 3⟩

/-! ## [pair.astuple] -/

/-- [pair.astuple]: `template<class T1, class T2> struct
tuple_size<pair<T1, T2>> : integral_constant<size_t, 2> { };`. -/
def pairTupleSize (_P : PairType) : Nat := 2

/-- [pair.astuple]/1: `tuple_element<I, pair<T1, T2>>` *Mandates*:
`I < 2`. -/
def tupleElementSpec (I : Nat) : TemplateSpec where
  mandates := decide (I < 2)

/-- [pair.astuple]/2 *Result*: `tuple_element<I, pair<T1, T2>>::type` is
the type `T1` if `I` is 0, otherwise the type `T2`; there is no type when
the *Mandates* are violated. -/
def tupleElement (I : Nat) (P : PairType) : Option QualType :=
  if I = 0 then some P.firstType else if I < 2 then some P.secondType else none

/-- [pair.astuple]/1–2: the member `type` exists exactly for the indices
below `tuple_size`. -/
theorem tupleElement_isSome_iff (I : Nat) (P : PairType) :
    (tupleElement I P).isSome = true ↔ I < pairTupleSize P := by
  unfold tupleElement pairTupleSize
  split
  · simp; omega
  · split <;> simp <;> omega

/-- [pair.astuple]/1–2: `type` exists exactly when the *Mandates* hold. -/
theorem tupleElement_isSome_eq_mandates (I : Nat) (P : PairType) :
    (tupleElement I P).isSome = (tupleElementSpec I).mandates := by
  rw [Bool.eq_iff_iff, tupleElement_isSome_iff]
  simp [tupleElementSpec, pairTupleSize]

/-- [pair.astuple]/3: the four overloads `template<size_t I, class T1,
class T2> constexpr ... get(... pair<T1, T2>... p) noexcept;` *Mandates*:
`I < 2`. -/
def getByIndexSpec (I : Nat) : TemplateSpec where
  mandates := decide (I < 2)
  noexcept := true

/-- [pair.astuple]/3 declarations: return types
`tuple_element_t<I, pair<T1, T2>>&`, `const tuple_element_t<...>&`,
`tuple_element_t<...>&&`, `const tuple_element_t<...>&&` for the argument
taken as `pair&`, `const pair&`, `pair&&`, `const pair&&`. -/
def getByIndexReturnType (k : PairRef) (I : Nat) (P : PairType) : Option QualType :=
  (tupleElement I P).map (getElemType k)

/-- The two members of a `pair`, as designators of the subobject a
reference returned by `get` refers to. -/
inductive PairMember where
  | first | second
  deriving Repr, DecidableEq

/-- [pair.astuple]/4 *Returns*: if `I` is 0, a reference to `p.first`; if
`I` is 1, a reference to `p.second`. -/
def getByIndexMember (I : Nat) : Option PairMember :=
  match I with
  | 0 => some .first
  | 1 => some .second
  | _ => none

/-- [pair.astuple]/3–4: `get<I>` designates a member exactly when the *Mandates* hold. -/
theorem getByIndexMember_isSome_eq_mandates (I : Nat) :
    (getByIndexMember I).isSome = (getByIndexSpec I).mandates := by
  match I with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [getByIndexMember, getByIndexSpec]

/-- The type of the member designated. -/
def PairMember.type (α β : Type) : PairMember → Type
  | .first => α
  | .second => β

/-- [pair.astuple]/4, /6, /8: reading through the reference returned by
`get`. -/
def Pair.get {α β : Type} (p : Pair α β) : (m : PairMember) → m.type α β
  | .first => p.first
  | .second => p.second

/-- [pair.astuple]/4, /6, /8: writing through the (non-const) reference
returned by `get` modifies that member of `p` and nothing else. -/
def Pair.set {α β : Type} (p : Pair α β) : (m : PairMember) → m.type α β → Pair α β
  | .first, v => { p with first := v }
  | .second, v => { p with second := v }

/-- [pair.astuple]/4: the reference refers to the member: a write followed
by a read yields the written value. -/
theorem Pair.get_set {α β : Type} (p : Pair α β) (m : PairMember) (v : m.type α β) :
    (p.set m v).get m = v := by
  cases m <;> rfl

/-- [pair.astuple]/4: writing back the value read changes nothing. -/
theorem Pair.set_get {α β : Type} (p : Pair α β) (m : PairMember) : p.set m (p.get m) = p := by
  cases m <;> rfl

/-- [pair.astuple]/4: writing through the reference to one member leaves
the other member unchanged. -/
theorem Pair.get_set_other {α β : Type} (p : Pair α β) (v : α) (w : β) :
    (p.set .first v).get .second = p.second ∧ (p.set .second w).get .first = p.first :=
  ⟨rfl, rfl⟩

/-- [pair.astuple]/3–4: the type of the reference returned by `get<I>`
is the reference to the member designated, e.g. for `I = 0` on a `pair&`
it is `T1&`. -/
theorem getByIndexReturnType_zero (k : PairRef) (P : PairType) :
    getByIndexReturnType k 0 P = some (getElemType k P.firstType) := rfl

/-- [pair.astuple]/3–4: for `I = 1` the return type refers to `second_type`. -/
theorem getByIndexReturnType_one (k : PairRef) (P : PairType) :
    getByIndexReturnType k 1 P = some (getElemType k P.secondType) := rfl

/-- [pair.astuple]/5, /7: `template<class T1, class T2> constexpr T1&
get(pair<T1, T2>& p) noexcept;` etc. and `template<class T2, class T1>
constexpr T2& get(pair<T1, T2>& p) noexcept;` etc. *Mandates*: `T1` and
`T2` are distinct types. -/
def GetByTypeMandates (P : PairType) : Prop := P.firstType ≠ P.secondType

/-- [pair.astuple]/5, /7: conformance of a call of `get<T>` on a pair. -/
def getByTypeConformance (P : PairType) [Decidable (GetByTypeMandates P)] : Conformance :=
  if GetByTypeMandates P then .wellFormed else .illFormed

/-- [pair.astuple]/5–8 declarations: the return type of `get<T>(p)` for the
overload set selecting member `m`: `T1&`, `const T1&`, `T1&&`, `const T1&&`
for the first set and likewise with `T2` for the second; all are
`noexcept`. -/
def getByTypeReturnType (k : PairRef) (m : PairMember) (P : PairType) : QualType :=
  match m with
  | .first => getElemType k P.firstType
  | .second => getElemType k P.secondType

/-- [pair.astuple]/6 *Returns*: a reference to `p.first` (first overload
set); /8: a reference to `p.second` (second overload set). -/
def getByTypeMember (firstOverloadSet : Bool) : PairMember :=
  if firstOverloadSet then .first else .second

/-- [pair.astuple]/3–8: `get<I>` and `get<T>` agree: the overload set for
`T1` returns what `get<0>` returns, that for `T2` what `get<1>` returns. -/
theorem getByType_eq_getByIndex (k : PairRef) (P : PairType) :
    some (getByTypeReturnType k (getByTypeMember true) P) = getByIndexReturnType k 0 P ∧
    some (getByTypeReturnType k (getByTypeMember false) P) = getByIndexReturnType k 1 P ∧
    some (getByTypeMember true) = getByIndexMember 0 ∧
    some (getByTypeMember false) = getByIndexMember 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

#guard (tupleElementSpec 2).select = some .illFormed
#guard (getByIndexSpec 1).select = some .wellFormed
example : (Pair.mk (1 : Nat) "a").get .first = (1 : Nat) := rfl
example : (Pair.mk (1 : Nat) "a").get .second = "a" := rfl
#guard (Pair.mk 1 "a").set .second "b" = Pair.mk 1 "b"

/-- [pair.astuple]/3: on `pair<int&, double>&&`, `get<0>` returns `int&`
(reference collapsing) and `get<1>` returns `double&&`. -/
example :
    let intTy : QualType := .mk {} (.fundamental .int)
    let doubleTy : QualType := .mk {} (.fundamental .double)
    let P : PairType := ⟨lref intTy, doubleTy⟩
    getByIndexReturnType .rvalue 0 P = some (lref intTy) ∧
    getByIndexReturnType .rvalue 1 P = some (rref doubleTy) ∧
    getByIndexReturnType .constLvalue 1 P = some (lref (.mk CV.c (.fundamental .double))) ∧
    getByIndexReturnType .lvalue 2 P = none := ⟨rfl, rfl, rfl, rfl⟩

/-! ## [pair.piecewise] -/

/-- [pair.piecewise]/1: `struct piecewise_construct_t { explicit
piecewise_construct_t() = default; }; inline constexpr
piecewise_construct_t piecewise_construct{};`: an empty class type used as
a unique type to disambiguate constructor and function overloading. -/
def piecewiseConstructTag : TagTypeDecl :=
  { typeName := "piecewise_construct_t", objectName := "piecewise_construct", param := .none,
    explicitDefaultCtor := true, dataMembers := 0 }

/-- [pair.piecewise]/1: the tag is one of the tag types declared in
`<utility>` and is an empty class. -/
theorem piecewiseConstructTag_mem : piecewiseConstructTag ∈ tagTypes := by decide

/-- Kinds of arguments distinguishing the two- and three-argument
constructors of `pair` ([pairs.pair] synopsis). -/
inductive PairCtorArg where
  /-- An argument of type `piecewise_construct_t`. -/
  | piecewiseTag
  /-- A `tuple<Args...>` argument. -/
  | tuple (args : List QualType)
  /-- Any other argument, of the given type. -/
  | other (ty : QualType)

/-- [pair.piecewise]/1: `pair` has a constructor with
`piecewise_construct_t` as the first argument, immediately followed by two
`tuple` arguments used for piecewise construction of the elements of the
`pair` object. -/
def piecewiseCtorParams (Args1 Args2 : List QualType) : List PairCtorArg :=
  [.piecewiseTag, .tuple Args1, .tuple Args2]

/-- [pair.piecewise]/1, [pairs.pair]/18–19: how a constructor call with the
given arguments is interpreted. -/
inductive PairCtorChoice where
  /-- Piecewise construction: `first` from the elements of the first
  tuple, `second` from those of the second. -/
  | piecewise (Args1 Args2 : List QualType)
  /-- Element-wise construction from two arguments (which may themselves be
  tuples). -/
  | elementwise (a1 a2 : PairCtorArg)

/-- [pair.piecewise]/1: the tag disambiguates: a leading
`piecewise_construct` followed by two tuples selects piecewise
construction; two arguments (even if both are tuples) select element-wise
construction. -/
def choosePairCtor : List PairCtorArg → Option PairCtorChoice
  | [.piecewiseTag, .tuple a1, .tuple a2] => some (.piecewise a1 a2)
  | [a1, a2] => some (.elementwise a1 a2)
  | _ => none

/-- [pair.piecewise]/1: the parameters of the piecewise constructor select
piecewise construction with the same argument packs. -/
theorem choosePairCtor_piecewise (Args1 Args2 : List QualType) :
    (match choosePairCtor (piecewiseCtorParams Args1 Args2) with
      | some (.piecewise a1 a2) => a1 = Args1 ∧ a2 = Args2
      | _ => False) := ⟨rfl, rfl⟩

/-- [pair.piecewise]/1 with [pairs.pair]/19: piecewise construction of a
`pair<Pair Nat Nat, String>`-like value: `first` is built from the two
elements of the first tuple, `second` from the element of the second;
without the tag, the tuples themselves would be the element
initializers. -/
example :
    Pair.piecewiseCtor (ε := Unit) (fun (a : Nat × Nat) => .ok (Pair.mk a.1 a.2))
      (fun (s : String) => .ok s) (1, 2) "x" = .ok ⟨⟨1, 2⟩, "x"⟩ := rfl

end CppStd.Utilities.Part01

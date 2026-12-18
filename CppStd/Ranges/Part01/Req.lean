import CppStd.Ranges.Part01.Prim

/-!
# [range.req]: range requirements

Each concept has two parts, as everywhere in the library ([structure.requirements]):
* the *satisfaction* part, a translation-time predicate on types, computed
  here from the customization point objects of [range.access];
* the *semantic* part ("`T` models … only if"), a predicate on the run-time
  behaviour of an object, stated here over explicit behaviour records.
-/

namespace CppStd.Ranges.Part01

variable (env : Env)

/-- The lvalue `t` with `decltype((t))` equal to `T&`: its type is
`remove_reference_t<T>` ([dcl.ref]/6). Used by every
`requires(T& t) { … }` in [range.req]. -/
def lvalueOf (T : QualType) : Subexpr := { type := removeReference T, cat := .lvalue }

/-! ## [range.range] -/

/-- [range.range]/1: the `range` concept is exactly validity of
`ranges::begin(t)` and `ranges::end(t)` on the lvalue `t`. -/
theorem range_iff (T : QualType) :
    range env T = true ↔
      ((begin env (lvalueOf T)).isValid = true ∧ (end_ env (lvalueOf T)).isValid = true) := by
  have hb := begin_lvalue env (lvalueOf T)
  have he := end_lvalue env (lvalueOf T)
  simp only [Subexpr.t, lvalueOf] at hb he
  simp [range, rangeObj, lvalueOf, hb, he]

/-- [range.range]/5: `concept borrowed_range = range<T> &&
(is_lvalue_reference_v<T> || enable_borrowed_range<remove_cvref_t<T>>);`. -/
def borrowedRange (T : QualType) : Bool :=
  range env T && (isLvalueReference T || env.enableBorrowedRange (removeCVRef T).ty)

/-- [range.range]/6, [range.sized]/3, [range.view]/6: a program-provided
specialization of one of the variable templates `enable_borrowed_range`,
`disable_sized_range`, `enable_view`. -/
structure TraitSpecialization where
  /-- The template argument. -/
  argument : QualType
  /-- The argument is a program-defined type ([defns.prog.def.type]). -/
  programDefined : Bool
  /-- The declared type of the specialization. -/
  declaredType : QualType
  /-- The specialization is usable in constant expressions ([expr.const.init]). -/
  usableInConstantExpressions : Bool
  /-- Its value. -/
  value : Bool

/-- [range.range]/6, [range.sized]/3, [range.view]/6 (Remarks): "users may
specialize … for cv-unqualified program-defined types. Such specializations
shall be usable in constant expressions and have type `const bool`." -/
def TraitSpecialization.permitted (s : TraitSpecialization) : Bool :=
  s.programDefined && decide (s.argument.cv = {}) && !s.argument.ty.isReference &&
  s.usableInConstantExpressions && decide (s.declaredType = .mk .c (.fundamental .bool))

/-- [range.view]/6: an `enable_view` specialization may be `true` only "for
… types that model `view`, and `false` for types that do not". `modelsView`
is whether the argument models `view` (apart from `enable_view` itself). -/
def TraitSpecialization.permittedEnableView (s : TraitSpecialization) (modelsView : Bool) : Bool :=
  s.permitted && (s.value == modelsView)

/-- [namespace.std]/2 (owning subclause): a specialization not meeting the
template's requirements makes the behavior of the program undefined. -/
def TraitSpecialization.behavior (s : TraitSpecialization) : BehaviorClass :=
  if s.permitted then .defined else .undefined

/-- The run-time facts about an lvalue `t` consulted by [range.range]/2.
`Pos` is the type of iterator/sentinel values. -/
structure RangeBehavior (Pos : Type) where
  /-- Value of the `n`-th evaluation of `ranges::begin(t)` (`n = 0` is the
  first), or `none` if that evaluation is not well-defined. -/
  beginAt : Nat → Option Pos
  /-- Value of `ranges::end(t)`. -/
  endValue : Pos
  /-- [iterator.requirements.general]: `[i, s)` denotes a range, with the
  number of increments needed to reach `s` from `i`; `none` if not valid. -/
  distance : Pos → Pos → Option Nat
  /-- `ranges::begin(t)` is amortized constant time. -/
  beginAmortizedConstant : Bool
  /-- `ranges::end(t)` is amortized constant time. -/
  endAmortizedConstant : Bool
  /-- `ranges::begin(t)` does not modify `t` (non-modifying,
  [concepts.equality]). -/
  beginNonModifying : Bool
  /-- `ranges::end(t)` does not modify `t`. -/
  endNonModifying : Bool

/-- [range.range]/2: "`T` models `range` only if
(2.1) `[ranges::begin(t), ranges::end(t))` denotes a range,
(2.2) both `ranges::begin(t)` and `ranges::end(t)` are amortized constant
time and non-modifying, and
(2.3) if the type of `ranges::begin(t)` models `forward_iterator`,
`ranges::begin(t)` is equality-preserving." `forward` is that last
condition's hypothesis. -/
def RangeBehavior.models {Pos : Type} (b : RangeBehavior Pos) (forward : Bool) : Prop :=
  (∃ i, b.beginAt 0 = some i ∧ (b.distance i b.endValue).isSome = true) ∧
  (b.beginAmortizedConstant = true ∧ b.endAmortizedConstant = true ∧
    b.beginNonModifying = true ∧ b.endNonModifying = true) ∧
  (forward = true → ∀ n, b.beginAt n = b.beginAt 0)

/-- [range.range]/3 (note): for a forward range, "making multiple passes
over the range by repeated calls to `ranges::begin`" works: every call
yields the start of the same valid range. -/
theorem RangeBehavior.multipass {Pos : Type} (b : RangeBehavior Pos) (h : b.models true) (n : Nat) :
    ∃ i, b.beginAt n = some i ∧ (b.distance i b.endValue).isSome = true := by
  obtain ⟨⟨i, hi, hd⟩, -, hf⟩ := h
  exact ⟨i, by rw [hf rfl n, hi], hd⟩

/-- [range.range]/3 (note): without `forward_iterator`, "it is possible for
repeated calls to not return equal values or to not be well-defined": a
single-pass behaviour whose second `begin` is not well-defined still models
`range`. -/
example : ∃ b : RangeBehavior Nat, b.models false ∧ b.beginAt 1 = none :=
  ⟨{ beginAt := fun n => if n = 0 then some 0 else none, endValue := 3,
     distance := fun i s => if i ≤ s then some (s - i) else none,
     beginAmortizedConstant := true, endAmortizedConstant := true,
     beginNonModifying := true, endNonModifying := true },
   ⟨⟨0, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by intro h; cases h⟩, rfl⟩

/-- [range.range]/4: "Let `U` be `remove_reference_t<T>` if `T` is an rvalue
reference type, and `T` otherwise." -/
def borrowedVariableType (T : QualType) : QualType :=
  if isRvalueReference T then removeReference T else T

/-- [range.range]/4: "Given a variable `u` of type `U`, `T` models
`borrowed_range` only if the validity of iterators obtained from `u` is not
tied to the lifetime of that variable." `validAfter i` says iterator `i`
obtained from `u` remains valid once the lifetime of `u` has ended. -/
def modelsBorrowed {Pos : Type} (obtainedFrom : Pos → Prop) (validAfterLifetime : Pos → Prop) : Prop :=
  ∀ i, obtainedFrom i → validAfterLifetime i

/-- [range.range]/5 (note): "a function with a parameter of such a type can
return iterators obtained from it without danger of dangling" — the
returned iterator is valid after the parameter's lifetime. -/
theorem borrowed_no_dangling {Pos : Type} (obtainedFrom validAfter : Pos → Prop)
    (h : modelsBorrowed obtainedFrom validAfter) (returned : Pos) (hr : obtainedFrom returned) :
    validAfter returned := h returned hr

/-- [range.range]/5: an lvalue reference to a range type satisfies
`borrowed_range` whatever `enable_borrowed_range` says. -/
theorem borrowedRange_lvalueRef (T : QualType) (hr : range env T = true)
    (hl : isLvalueReference T = true) : borrowedRange env T = true := by
  simp [borrowedRange, hr, hl]

/-! ## [ranges.syn]: associated type aliases -/

/-- [ranges.syn]: `template<range R> using const_iterator_t =
decltype(ranges::cbegin(declval<R&>()));`. -/
def constIteratorT (R : QualType) : Option CppType :=
  if range env R then (cbegin env (lvalueOf R)).type? else none

/-- [ranges.syn]: `template<range R> using const_sentinel_t =
decltype(ranges::cend(declval<R&>()));`. -/
def constSentinelT (R : QualType) : Option CppType :=
  if range env R then (cend env (lvalueOf R)).type? else none

/-- Aliases of the form `template<range R> using X = f<iterator_t<R>>;`. -/
def viaIterator (f : CppType → Option QualType) (R : QualType) : Option QualType :=
  if range env R then (iteratorT env R).bind f else none

/-- [ranges.syn]: `range_difference_t<R> = iter_difference_t<iterator_t<R>>`. -/
def rangeDifferenceT : QualType → Option QualType := viaIterator env env.iterDifference
/-- [ranges.syn]: `range_value_t<R> = iter_value_t<iterator_t<R>>`. -/
def rangeValueT : QualType → Option QualType := viaIterator env env.iterValue
/-- [ranges.syn]: `range_reference_t<R> = iter_reference_t<iterator_t<R>>`. -/
def rangeReferenceT : QualType → Option QualType := viaIterator env env.iterReference
/-- [ranges.syn]: `range_const_reference_t<R> =
iter_const_reference_t<iterator_t<R>>`. -/
def rangeConstReferenceT : QualType → Option QualType := viaIterator env env.iterConstReference
/-- [ranges.syn]: `range_rvalue_reference_t<R> =
iter_rvalue_reference_t<iterator_t<R>>`. -/
def rangeRvalueReferenceT : QualType → Option QualType := viaIterator env env.iterRvalueReference
/-- [ranges.syn]: `range_common_reference_t<R> =
iter_common_reference_t<iterator_t<R>>`. -/
def rangeCommonReferenceT : QualType → Option QualType := viaIterator env env.iterCommonReference

/-- [ranges.syn]: `template<bool Const, class T> using `*maybe-const*` =
conditional_t<Const, const T, T>;`. -/
def maybeConst (isConst : Bool) (T : QualType) : QualType :=
  if isConst then T.addCV .c else T

#guard maybeConst true (.mk {} (.fundamental .int)) = .mk .c (.fundamental .int)
#guard maybeConst false (.mk {} (.fundamental .int)) = .mk {} (.fundamental .int)

/-! ## [range.approximately.sized] -/

/-- [range.approximately.sized]/1: `concept approximately_sized_range =
range<T> && requires(T& t) { ranges::reserve_hint(t); };`. -/
def approximatelySizedRange (T : QualType) : Bool :=
  range env T && (reserveHint env (lvalueOf T)).isValid

/-- Run-time facts about an integer-valued query (`ranges::size(t)` or
`ranges::reserve_hint(t)`) on an lvalue `t`, consulted by
[range.approximately.sized]/2 and [range.sized]/2. -/
structure QueryBehavior where
  /-- Value of the query when evaluated after `n` evaluations of
  `ranges::begin(t)`; `none` if not well-defined then. -/
  valueAfter : Nat → Option Int
  /-- The query is amortized 𝒪(1). -/
  amortizedConstant : Bool
  /-- The query does not modify `t`. -/
  nonModifying : Bool

/-- [range.approximately.sized]/2: "`T` models `approximately_sized_range`
only if
(2.1) `ranges::reserve_hint(t)` is amortized 𝒪(1), does not modify `t`, and
has a value that is not negative and is representable in
`range_difference_t<T>`, and
(2.2) if `iterator_t<T>` models `forward_iterator`,
`ranges::reserve_hint(t)` is well-defined regardless of the evaluation of
`ranges::begin(t)`."
`diffSigned`/`diffWidth` describe `range_difference_t<T>`. -/
def QueryBehavior.modelsApproximatelySized (q : QueryBehavior) (diffSigned : Bool)
    (diffWidth : Nat) (forward : Bool) : Prop :=
  (q.amortizedConstant = true ∧ q.nonModifying = true ∧
    ∀ n v, q.valueAfter n = some v → 0 ≤ v ∧ representableIn diffSigned diffWidth v) ∧
  (q.valueAfter 0).isSome = true ∧
  (forward = true → ∀ n, (q.valueAfter n).isSome = true)

/-! ## [range.sized] -/

/-- [range.sized]/1: `concept sized_range = approximately_sized_range<T> &&
requires(T& t) { ranges::size(t); };`. -/
def sizedRange (T : QualType) : Bool :=
  approximatelySizedRange env T && (size env (lvalueOf T)).isValid

/-- [ranges.syn]: `template<sized_range R> using range_size_t =
decltype(ranges::size(declval<R&>()));`. -/
def rangeSizeT (R : QualType) : Option CppType :=
  if sizedRange env R then (size env (lvalueOf R)).type? else none

/-- [range.sized]/2: "`T` models `sized_range` only if
(2.1) `ranges::size(t)` is amortized 𝒪(1), does not modify `t`, and is equal
to `ranges::distance(ranges::begin(t), ranges::end(t))`, and
(2.2) if `iterator_t<T>` models `forward_iterator`, `ranges::size(t)` is
well-defined regardless of the evaluation of `ranges::begin(t)`."
`dist` is the value of `ranges::distance(ranges::begin(t), ranges::end(t))`. -/
def QueryBehavior.modelsSized (q : QueryBehavior) (dist : Nat) (forward : Bool) : Prop :=
  (q.amortizedConstant = true ∧ q.nonModifying = true ∧
    ∀ n v, q.valueAfter n = some v → v = dist) ∧
  (q.valueAfter 0).isSome = true ∧
  (forward = true → ∀ n, (q.valueAfter n).isSome = true)

/-- [range.sized]/2 with [range.range]/2: the size of a range object, from
its `RangeBehavior`. -/
def RangeBehavior.modelsSized {Pos : Type} (b : RangeBehavior Pos) (q : QueryBehavior)
    (forward : Bool) : Prop :=
  b.models forward ∧
  ∃ i d, b.beginAt 0 = some i ∧ b.distance i b.endValue = some d ∧ q.modelsSized d forward

/-- [range.sized]/2: for a forward sized range, `ranges::size(t)` yields the
distance no matter how many times `ranges::begin(t)` was evaluated. -/
theorem QueryBehavior.size_forward (q : QueryBehavior) (dist : Nat) (h : q.modelsSized dist true)
    (n : Nat) : q.valueAfter n = some (dist : Int) := by
  obtain ⟨⟨-, -, hv⟩, -, hf⟩ := h
  have := hf rfl n
  cases hq : q.valueAfter n with
  | none => simp [hq] at this
  | some v => rw [hv n v hq]

/-- [range.sized]/2 (note): for a non-forward sized range `ranges::size(t)`
may be well-defined "only if evaluated before the first call to
`ranges::begin(t)`". -/
example : ∃ q : QueryBehavior, q.modelsSized 5 false ∧ q.valueAfter 1 = none :=
  ⟨{ valueAfter := fun n => if n = 0 then some 5 else none,
     amortizedConstant := true, nonModifying := true },
   ⟨⟨rfl, rfl, by
      intro n v h
      by_cases hn : n = 0
      · simp [hn] at h; omega
      · simp [hn] at h⟩, rfl, by intro h; cases h⟩, rfl⟩

/-- [range.sized]/1 "refines `approximately_sized_range`", semantically: a
behaviour modelling `sized_range` whose distance is representable in
`range_difference_t<T>` models `approximately_sized_range` when
`ranges::reserve_hint(t)` is `ranges::size(t)` ([range.prim.size.hint]/2.1). -/
theorem QueryBehavior.sized_approximately (q : QueryBehavior) (dist : Nat) (forward : Bool)
    (ds : Bool) (dw : Nat) (hrep : representableIn ds dw dist) (h : q.modelsSized dist forward) :
    q.modelsApproximatelySized ds dw forward := by
  obtain ⟨⟨ha, hn, hv⟩, h0, hf⟩ := h
  refine ⟨⟨ha, hn, ?_⟩, h0, hf⟩
  intro n v hq
  have := hv n v hq
  subst this
  exact ⟨Int.natCast_nonneg _, hrep⟩

/-- [range.prim.size.hint]/2.1: "If `ranges::size(E)` is a valid expression,
`ranges::reserve_hint(E)` is expression-equivalent to `ranges::size(E)`." -/
theorem reserveHint_of_size (E : Subexpr) (h : (size env E).isValid = true) :
    (reserveHint env E).isValid = true ∧ (reserveHint env E).type? = (size env E).type? := by
  unfold reserveHint; unfold size at h ⊢
  cases hs : sizeCore env E.type <;> simp_all [Outcome.isValid, Outcome.type?]

/-- [range.sized]/1, [range.approximately.sized]/1: a range with a valid
`ranges::size(t)` satisfies `sized_range` (validity of `reserve_hint`
follows). -/
theorem sizedRange_iff (T : QualType) :
    sizedRange env T = true ↔ (range env T = true ∧ (size env (lvalueOf T)).isValid = true) := by
  constructor
  · intro h
    simp only [sizedRange, approximatelySizedRange, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.2⟩
  · intro ⟨hr, hs⟩
    simp [sizedRange, approximatelySizedRange, hr, hs, (reserveHint_of_size env _ hs).1]

/-- A candidate bullet whose type requirement is unsatisfiable never
applies. -/
theorem candidates_false (name : Name) (T : QualType) (k : Outcome) :
    memberThenAdl env name T (fun _ => false) k = k := by
  have h : ∀ o : Option CppType, o.filter (fun _ => false) = none := by
    intro o; cases o <;> rfl
  simp [memberThenAdl, memberCandidate, adlCandidate, h]

/-- [range.sized]/3: `disable_sized_range` (`false` unless specialized)
removes the member and ADL `size` candidates ([range.prim.size]/2.3–2.4):
a class type whose iterator/sentinel are not `sized_sentinel_for` does not
have a valid `ranges::size` once disabled, so it does not satisfy
`sized_range`. See [range.sized]/4 (note). -/
theorem size_disabled (id : EntityId) (cv : CV)
    (hd : env.disableSizedRange (removeCV (.mk cv (.class_ id))).ty = true)
    (hns : ∀ S I, env.sizedSentinelFor S I = false) :
    sizeCore env (.mk cv (.class_ id)) = .illFormed := by
  simp only [sizeCore, hd, hns, Bool.not_true, Bool.false_and, candidates_false]
  repeat' split
  all_goals first | rfl | (simp at *)

/-! ## [range.view] -/

/-- [range.view]/5: "*is-derived-from-view-interface*`<T>` is `true` if and
only if `T` has exactly one public base class `view_interface<U>` for some
type `U` and `T` has no base classes of type `view_interface<V>` for any
other type `V`." -/
def isDerivedFromViewInterface (T : CppType) : Bool :=
  match (env.viewInterfaceBases T).filter (·.2) with
  | [(U, _)] => (env.viewInterfaceBases T).all (fun b => decide (b.1 = U))
  | _ => false

/-- [range.view]/4–6: `enable_view<T> = derived_from<T, view_base> ||
`*is-derived-from-view-interface*`<T>`, unless specialized by the program
(for cv-unqualified program-defined types). -/
def enableView (T : QualType) : Bool :=
  if T.ty.isReference then false
  else
    let primary := env.derivedFromViewBase T.ty || isDerivedFromViewInterface env T.ty
    if T.cv = {} then (env.enableViewSpecialization T.ty).getD primary else primary

/-- [range.view]/1: `concept view = range<T> && movable<T> && enable_view<T>;`. -/
def view (T : QualType) : Bool := range env T && env.movable T && enableView env T

/-- Operation costs of a type `T`, as functions of the number `M` of
elements the object contains; consulted by [range.view]/2. -/
structure ViewCosts where
  /-- Cost of move construction from an object with `M` elements. -/
  moveConstruct : Nat → Nat
  /-- Cost of move assignment. -/
  moveAssign : Nat → Nat
  /-- Cost of destruction of an object containing `M` elements. -/
  destroy : Nat → Nat
  /-- Total cost of destroying the `N` objects produced by `N` copies and/or
  moves made from an object that contained `M` elements. -/
  destroyCopies : (N M : Nat) → Nat
  /-- Cost of copy construction. -/
  copyConstruct : Nat → Nat
  /-- Cost of copy assignment. -/
  copyAssign : Nat → Nat

/-- 𝒪(1): bounded by a constant. -/
def isConstantTime (f : Nat → Nat) : Prop := ∃ c, ∀ m, f m ≤ c

/-- "`f` is no more complex than `g`": `f ∈ 𝒪(g)`. -/
def noMoreComplex (f g : Nat → Nat) : Prop := ∃ c, ∀ m, f m ≤ c * g m + c

/-- [range.view]/2: "`T` models `view` only if
(2.1) `T` has 𝒪(1) move construction; and
(2.2) move assignment of an object of type `T` is no more complex than
destruction followed by move construction; and
(2.3) if `N` copies and/or moves are made from an object of type `T` that
contained `M` elements, then those `N` objects have 𝒪(N+M) destruction; and
(2.4) `copy_constructible<T>` is `false`, or `T` has 𝒪(1) copy construction;
and
(2.5) `copyable<T>` is `false`, or copy assignment of an object of type `T`
is no more complex than destruction followed by copy construction." -/
def ViewCosts.models (c : ViewCosts) (T : QualType) : Prop :=
  isConstantTime c.moveConstruct ∧
  noMoreComplex c.moveAssign (fun m => c.destroy m + c.moveConstruct m) ∧
  (∃ k, ∀ N M, c.destroyCopies N M ≤ k * (N + M) + k) ∧
  (env.copyConstructible T = false ∨ isConstantTime c.copyConstruct) ∧
  (env.copyable T = false ∨ noMoreComplex c.copyAssign (fun m => c.destroy m + c.copyConstruct m))

/-- [range.view]/4 (example): "a `range` type that wraps a pair of
iterators" has constant costs throughout and meets the semantic
requirements. -/
example (T : QualType) :
    ViewCosts.models env
      { moveConstruct := (fun _ => 1), moveAssign := (fun _ => 1), destroy := (fun _ => 1),
        destroyCopies := (fun n _ => n), copyConstruct := (fun _ => 1),
        copyAssign := (fun _ => 1) } T :=
  ⟨⟨1, fun _ => Nat.le_refl _⟩, ⟨1, fun _ => by simp⟩, ⟨1, fun N M => by simp; omega⟩,
   .inr ⟨1, fun _ => Nat.le_refl _⟩, .inr ⟨1, fun _ => by simp⟩⟩

/-- [range.view]/4 (example): "A container such as `vector<string>` does not
meet the semantic requirements of `view` since copying the container copies
all of the elements, which cannot be done in constant time." -/
theorem container_not_view (c : ViewCosts) (T : QualType) (hcc : env.copyConstructible T = true)
    (hlin : ∀ m, m ≤ c.copyConstruct m) : ¬ c.models env T := by
  intro ⟨_, _, _, h4, _⟩
  rcases h4 with h | ⟨k, hk⟩
  · simp [hcc] at h
  · have := hk (k + 1); have := hlin (k + 1); omega

/-- [range.view]/5: one public `view_interface<U>` base and nothing else
qualifies; two different `view_interface` bases do not. -/
theorem isDerivedFromViewInterface_single (T : CppType) (U : QualType)
    (h : env.viewInterfaceBases T = [(U, true)]) : isDerivedFromViewInterface env T = true := by
  simp [isDerivedFromViewInterface, h]

/-- [range.view]/5: a type with no `view_interface` base is not derived from
`view_interface`. -/
theorem isDerivedFromViewInterface_none (T : CppType) (h : env.viewInterfaceBases T = []) :
    isDerivedFromViewInterface env T = false := by
  simp [isDerivedFromViewInterface, h]

/-! ## [range.refinements] -/

/-- A constraint of the form `C<iterator_t<T>>`. -/
def iteratorModels (p : CppType → Bool) (T : QualType) : Bool :=
  ((iteratorT env T).map p).getD false

/-- [range.refinements]/1: `concept output_range = range<R> &&
output_iterator<iterator_t<R>, T>;`. -/
def outputRange (R T : QualType) : Bool :=
  range env R && iteratorModels env (fun I => env.outputIterator I T) R

/-- [range.refinements]/1: `concept forward_range = input_range<T> &&
forward_iterator<iterator_t<T>>;`. -/
def forwardRange (T : QualType) : Bool :=
  inputRange env T && iteratorModels env env.forwardIterator T

/-- [range.refinements]/1: `concept bidirectional_range = forward_range<T> &&
bidirectional_iterator<iterator_t<T>>;`. -/
def bidirectionalRange (T : QualType) : Bool :=
  forwardRange env T && iteratorModels env env.bidirectionalIterator T

/-- [range.refinements]/1: `concept random_access_range =
bidirectional_range<T> && random_access_iterator<iterator_t<T>>;`. -/
def randomAccessRange (T : QualType) : Bool :=
  bidirectionalRange env T && iteratorModels env env.randomAccessIterator T

/-- [range.refinements]/2: `concept contiguous_range = random_access_range<T>
&& contiguous_iterator<iterator_t<T>> && requires(T& t) { { ranges::data(t) }
-> same_as<add_pointer_t<range_reference_t<T>>>; };`. -/
def contiguousRange (T : QualType) : Bool :=
  randomAccessRange env T && iteratorModels env env.contiguousIterator T &&
  (match (data env (lvalueOf T)).type?, rangeReferenceT env T with
   | some P, some R => decide (P = addPointer R)
   | _, _ => false)

/-- [range.refinements]/3: "`T` models `contiguous_range` only if
`to_address(ranges::begin(t)) == ranges::data(t)` is `true`", over the
addresses the two expressions evaluate to. -/
def modelsContiguous {Addr : Type} (toAddressOfBegin dataValue : Addr) : Prop :=
  toAddressOfBegin = dataValue

/-- [range.refinements]/4: `concept common_range = range<T> &&
same_as<iterator_t<T>, sentinel_t<T>>;`. -/
def commonRange (T : QualType) : Bool :=
  range env T &&
  (match iteratorT env T, sentinelT env T with
   | some I, some S => decide (I = S)
   | _, _ => false)

/-- [range.refinements]/5: "*is-initializer-list*`<R>` is `true` if and only
if `remove_cvref_t<R>` is a specialization of `initializer_list`." -/
def isInitializerList (R : QualType) : Bool := env.isInitializerList (removeCVRef R).ty

/-- [range.refinements]/6: `concept viewable_range = range<T> &&
((view<remove_cvref_t<T>> && constructible_from<remove_cvref_t<T>, T>) ||
(!view<remove_cvref_t<T>> && (is_lvalue_reference_v<T> ||
(movable<remove_reference_t<T>> && !`*is-initializer-list*`<T>))));`. -/
def viewableRange (T : QualType) : Bool :=
  range env T &&
  ((view env (removeCVRef T) && env.constructibleFrom (removeCVRef T) T) ||
   (!view env (removeCVRef T) &&
     (isLvalueReference T || (env.movable (removeReference T) && !isInitializerList env T))))

/-- [range.refinements]/7: `concept constant_range = input_range<T> &&
`*constant-iterator*`<iterator_t<T>>;`. -/
def constantRange (T : QualType) : Bool :=
  inputRange env T && iteratorModels env env.constantIterator T

/-- [range.refinements]/8: `concept `*sized-random-access-range*` =
random_access_range<T> && sized_range<T>;`. -/
def sizedRandomAccessRange (T : QualType) : Bool :=
  randomAccessRange env T && sizedRange env T

/-! ### Subsumption / refinement facts -/

/-- [range.refinements]/1–2: the refinement chain
`contiguous_range ⊂ random_access_range ⊂ bidirectional_range ⊂
forward_range ⊂ input_range ⊂ range`. -/
theorem refinement_chain (T : QualType) :
    (contiguousRange env T = true → randomAccessRange env T = true) ∧
    (randomAccessRange env T = true → bidirectionalRange env T = true) ∧
    (bidirectionalRange env T = true → forwardRange env T = true) ∧
    (forwardRange env T = true → inputRange env T = true) ∧
    (inputRange env T = true → range env T = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · simp only [contiguousRange, Bool.and_eq_true] at h; exact h.1.1
  · simp only [randomAccessRange, Bool.and_eq_true] at h; exact h.1
  · simp only [bidirectionalRange, Bool.and_eq_true] at h; exact h.1
  · simp only [forwardRange, Bool.and_eq_true] at h; exact h.1
  · simp only [inputRange, inputRangeObj, Bool.and_eq_true] at h; exact h.1

/-- [range.refinements]/1: `input_range<T>` as written in the draft:
`range<T> && input_iterator<iterator_t<T>>`. -/
theorem inputRange_eq (T : QualType) :
    inputRange env T = (range env T && iteratorModels env env.inputIterator T) := rfl

/-- [range.sized]/1, [range.approximately.sized]/1, [range.view]/1,
[range.refinements]/4,6,7,8: each of these concepts refines `range`. -/
theorem refines_range (T : QualType) :
    (sizedRange env T = true → approximatelySizedRange env T = true) ∧
    (approximatelySizedRange env T = true → range env T = true) ∧
    (view env T = true → range env T = true) ∧
    (borrowedRange env T = true → range env T = true) ∧
    (commonRange env T = true → range env T = true) ∧
    (viewableRange env T = true → range env T = true) ∧
    (constantRange env T = true → inputRange env T = true) ∧
    (sizedRandomAccessRange env T = true →
      randomAccessRange env T = true ∧ sizedRange env T = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · simp only [sizedRange, Bool.and_eq_true] at h; exact h.1
  · simp only [approximatelySizedRange, Bool.and_eq_true] at h; exact h.1
  · simp only [view, Bool.and_eq_true] at h; exact h.1.1
  · simp only [borrowedRange, Bool.and_eq_true] at h; exact h.1
  · simp only [commonRange, Bool.and_eq_true] at h; exact h.1
  · simp only [viewableRange, Bool.and_eq_true] at h; exact h.1
  · simp only [constantRange, Bool.and_eq_true] at h; exact h.1
  · simpa only [sizedRandomAccessRange, Bool.and_eq_true] using h

/-- [range.refinements]/6: an lvalue reference to a non-view range is
viewable (it can be wrapped in a `ref_view`). -/
theorem viewableRange_lvalue (T : QualType) (hr : range env T = true)
    (hl : isLvalueReference T = true) (hv : view env (removeCVRef T) = false) :
    viewableRange env T = true := by
  simp [viewableRange, hr, hl, hv]

/-- [range.refinements]/6: an rvalue `initializer_list` is never viewable
(it is not a view and is excluded explicitly). -/
theorem viewableRange_initializerList (T : QualType) (hl : isLvalueReference T = false)
    (hi : isInitializerList env T = true) (hv : view env (removeCVRef T) = false) :
    viewableRange env T = false := by
  simp [viewableRange, hl, hi, hv]

end CppStd.Ranges.Part01

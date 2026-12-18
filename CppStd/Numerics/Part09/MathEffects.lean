import CppStd.Numerics.Part09.Math

/-!
# [simd.math]/4-6: output parameters of `frexp`, `remquo` and `modf`

`Math.lean` states the Effects and Returns elements of `frexp`, `remquo` and `modf`
through the predicates `FrexpSpec`, `RemquoSpec` and `ModfSpec`, whose write functions
are abstract (`Unit`-valued).  This file models the pointer arguments (`rebind_t<int, deduced-vec-t<V>>* exp`,
`basic_vec<T, Abi>* iptr`) as objects with an abstract state, so that "Sets `*exp` to
`ret.second`" becomes a relation between the object's value before and after the call,
and it captures the clause of [simd.math]/5 that `ret[i]` is unspecified when the scalar
call would raise an error, together with the Remarks element on `errno`.
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-! ## Objects designated by pointer arguments -/

/-- A vector object designated by a pointer argument: `rebind_t<int, deduced-vec-t<V>>* exp`
([simd.math]/4, /5) or `basic_vec<T, Abi>* iptr` ([simd.math]/6).  Its abstract state is
the value of the object. -/
structure VecCell (T : Type) : Type where
  /-- The value of the designated object. -/
  contents : SimdVec T
  deriving Repr, DecidableEq

namespace VecCell

theorem ext {T : Type} {c d : VecCell T} (h : c.contents = d.contents) : c = d := by
  cases c <;> cases d <;> exact congrArg VecCell.mk h

/-- The assignment through the pointer (`*exp = r`): the designated object's value is
replaced by `r`, whatever its previous value was. -/
def write {T : Type} (_ : VecCell T) (r : SimdVec T) : VecCell T := ⟨r⟩

@[simp] theorem write_contents {T : Type} (c : VecCell T) (r : SimdVec T) :
    (c.write r).contents = r := rfl

theorem write_indep {T : Type} (c d : VecCell T) (r : SimdVec T) : c.write r = d.write r := rfl

end VecCell

/-! ## Unary functions returning a pair: `frexp-vec` and `modf-vec` ([simd.math]/4, /6) -/

/-- A call of `f(value, ptr)` for a scalar function `g` that returns its second result
through a pointer: the return value is `value.map (g ·).1` and the designated object
afterwards holds `value.map (g ·).2` (the `r0` / `r1` of the `*-vec` exposition). -/
def pairCall {F E : Type} (g : F → F × E) (value : SimdVec F) (ptr : VecCell E) :
    SimdVec F × VecCell E :=
  (value.map (fun v => (g v).1), ptr.write (value.map (fun v => (g v).2)))

/-- [simd.math]/4 and /6 (Effects, Returns), as a relation between the output object `ptr`
before the call, its value `after` the call and the returned value `ret`:
`ret` is `ret.first` and `*ptr` is `ret.second` afterwards. -/
structure PairCallEffects (F E : Type) (g : F → F × E) (value : SimdVec F) (ptr : VecCell E)
    (ret : SimdVec F) (after : VecCell E) : Prop where
  /-- Returns: the returned value is `ret.first`, i.e. `r0` of the exposition. -/
  returns : ret = value.map (fun v => (g v).1)
  /-- Effects: `*ptr` is set to `ret.second`, i.e. `r1` of the exposition. -/
  effects : after.contents = value.map (fun v => (g v).2)

/-- The concrete call satisfies the Effects and Returns elements. -/
theorem pairCall_spec {F E : Type} (g : F → F × E) (value : SimdVec F) (ptr : VecCell E) :
    PairCallEffects F E g value ptr (pairCall g value ptr).1 (pairCall g value ptr).2 :=
  ⟨rfl, rfl⟩

/-- The Effects element determines the returned value and the new value of the output
object: any two outcomes satisfying it agree. -/
theorem PairCallEffects.unique {F E : Type} {g : F → F × E} {value : SimdVec F} {ptr : VecCell E}
    {ret ret' : SimdVec F} {after after' : VecCell E}
    (h : PairCallEffects F E g value ptr ret after) (h' : PairCallEffects F E g value ptr ret' after') :
    ret = ret' ∧ after = after' :=
  ⟨h.returns.trans h'.returns.symm, VecCell.ext (h.effects.trans h'.effects.symm)⟩

/-- The new value of the output object does not depend on its previous value: `frexp-vec`
and `modf-vec` write every element of `r1`. -/
theorem pairCall_indep {F E : Type} (g : F → F × E) (value : SimdVec F) (p q : VecCell E) :
    (pairCall g value p).2 = (pairCall g value q).2 := rfl

theorem pairCall_returns {F E : Type} (g : F → F × E) (value : SimdVec F) (p : VecCell E) :
    (pairCall g value p).1 = value.map (fun v => (g v).1) := rfl

theorem pairCall_effects {F E : Type} (g : F → F × E) (value : SimdVec F) (p : VecCell E) :
    (pairCall g value p).2.contents = value.map (fun v => (g v).2) := rfl

/-- The returned value has the width of `value`. -/
theorem pairCall_returns_size {F E : Type} (g : F → F × E) (value : SimdVec F) (p : VecCell E) :
    (pairCall g value p).1.size = value.size := size_map _ value

/-- The output object has the width of `value` after the call (`int r1[Ret::size()]`
converted to `rebind_t<int, Ret>`). -/
theorem pairCall_effects_size {F E : Type} (g : F → F × E) (value : SimdVec F) (p : VecCell E) :
    (pairCall g value p).2.contents.size = value.size := size_map _ value

/-- Element-wise: the `i`-th returned element is `g(value[i]).1`. -/
theorem pairCall_returns_nth {F E : Type} (g : F → F × E) {value : SimdVec F} {i : Nat}
    (h : i < value.size) (p : VecCell E) :
    (pairCall g value p).1[i]'(pairCall_returns_size g value p ▸ h) = (g (value[i]'h)).1 :=
  map_nth _ h

/-- Element-wise Effects: after the call, the `i`-th element of `*ptr` is `g(value[i]).2`. -/
theorem pairCall_effects_nth {F E : Type} (g : F → F × E) {value : SimdVec F} {i : Nat}
    (h : i < value.size) (p : VecCell E) :
    (pairCall g value p).2.contents[i]'(pairCall_effects_size g value p ▸ h) = (g (value[i]'h)).2 :=
  map_nth _ h

/-- Consequence of the Effects and Returns elements alone: at every index, the returned
element is `g(value[i]).1` and the output object's element is `g(value[i]).2`. -/
theorem PairCallEffects.nth {F E : Type} {g : F → F × E} {value : SimdVec F} {ptr : VecCell E}
    {ret : SimdVec F} {after : VecCell E} (h : PairCallEffects F E g value ptr ret after)
    {i : Nat} (hi : i < value.size) (hret : i < ret.size) (hafter : i < after.contents.size) :
    ret[i]'hret = (g (value[i]'hi)).1 ∧ after.contents[i]'hafter = (g (value[i]'hi)).2 := by
  refine ⟨?_, ?_⟩
  · have hr := h.returns; subst hr; exact map_nth _ hi
  · have hf := h.effects; cases after; subst hf; exact map_nth _ hi

/-- If the output object had the width of `value` before the call, it still has it after. -/
theorem PairCallEffects.size_of {F E : Type} {g : F → F × E} {value : SimdVec F} {ptr : VecCell E}
    {ret : SimdVec F} {after : VecCell E} (h : PairCallEffects F E g value ptr ret after)
    (hptr : ptr.contents.size = value.size) : after.contents.size = ptr.contents.size := by
  rw [h.effects, size_map, ← hptr]

/-! ### `frexp` ([simd.math]/4) -/

/-- [simd.math]/4: `frexp(value, exp)` returns `r0` and sets `*exp` to `r1`, where
`r0[i] = frexp(x[i]).1` and `r1[i] = frexp(x[i]).2`. -/
def frexpCall {F : Type} (frexp : FrexpScalar F) (value : SimdVec F) (exp : VecCell Int) :
    SimdVec F × VecCell Int := pairCall frexp value exp

/-- The Returns element is `ret.first` of `frexpVec`. -/
theorem frexpCall_returns {F : Type} (frexp : FrexpScalar F) (value : SimdVec F) (p : VecCell Int) :
    (frexpCall frexp value p).1 = (frexpVec frexp value).1 := rfl

/-- The Effects element: `*exp` is `ret.second` of `frexpVec`. -/
theorem frexpCall_effects {F : Type} (frexp : FrexpScalar F) (value : SimdVec F) (p : VecCell Int) :
    (frexpCall frexp value p).2.contents = (frexpVec frexp value).2 := rfl

/-- The Effects and Returns elements of [simd.math]/4, spelled with `frexpVec`. -/
theorem frexp_effects_iff {F : Type} (frexp : FrexpScalar F) (value : SimdVec F) (p : VecCell Int)
    (ret : SimdVec F) (after : VecCell Int) :
    PairCallEffects F Int frexp value p ret after ↔
      ret = (frexpVec frexp value).1 ∧ after.contents = (frexpVec frexp value).2 :=
  ⟨fun h => ⟨h.returns, h.effects⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The predicate `FrexpSpec` of `Math.lean` is the observable projection of the Effects
and Returns elements onto the value of `*exp` after the call. -/
theorem frexpSpec_of_effects {F : Type} (frexp : FrexpScalar F) (value : SimdVec F) (p : VecCell Int)
    (ret : SimdVec F) (after : VecCell Int) (h : PairCallEffects F Int frexp value p ret after) :
    FrexpSpec F frexp value ret after.contents (fun _ => ()) := by
  refine ⟨_, _, rfl, h.returns, rfl⟩

/-! ### `modf` ([simd.math]/6) -/

/-- [simd.math]/6: `modf(value, iptr)` returns `r0` and sets `*iptr` to `r1`, where
`r0[i] = modf(x[i]).1` and `r1[i] = modf(x[i]).2`. -/
def modfCall {F : Type} (modf : F → F × F) (value : SimdVec F) (iptr : VecCell F) :
    SimdVec F × VecCell F := pairCall modf value iptr

theorem modfCall_returns {F : Type} (modf : F → F × F) (value : SimdVec F) (p : VecCell F) :
    (modfCall modf value p).1 = (modfVec modf value).1 := rfl

/-- The Effects element: `*iptr` is `ret.second` of `modfVec`. -/
theorem modfCall_effects {F : Type} (modf : F → F × F) (value : SimdVec F) (p : VecCell F) :
    (modfCall modf value p).2.contents = (modfVec modf value).2 := rfl

/-- The Effects and Returns elements of [simd.math]/6, spelled with `modfVec`. -/
theorem modf_effects_iff {F : Type} (modf : F → F × F) (value : SimdVec F) (p : VecCell F)
    (ret : SimdVec F) (after : VecCell F) :
    PairCallEffects F F modf value p ret after ↔
      ret = (modfVec modf value).1 ∧ after.contents = (modfVec modf value).2 :=
  ⟨fun h => ⟨h.returns, h.effects⟩, fun h => ⟨h.1, h.2⟩⟩

theorem modfSpec_of_effects {F : Type} (modf : F → F × F) (value : SimdVec F) (p : VecCell F)
    (ret : SimdVec F) (after : VecCell F) (h : PairCallEffects F F modf value p ret after) :
    ModfSpec F modf value ret after.contents (fun _ => ()) :=
  ⟨_, _, rfl, h.returns, rfl⟩

/-! ## `remquo` ([simd.math]/5): unspecified results and the output object -/

/-- The error predicate of a scalar binary call: whether a domain, pole or range error
would occur in `remquo(a, b)`. -/
abbrev RemquoErrors (F : Type) := F → F → Bool

/-- [simd.math]/5: `ret`, a value of type `pair<V0, rebind_t<int, V0>>` that is the same
value as the result of `remquo-vec(x, y)`, except that `ret[i]` is unspecified where the
scalar call for index `i` would raise a domain, pole or range error. -/
structure RemquoOutcome (F : Type) (remquo : F → F → F × Int) (errors : RemquoErrors F)
    (x y : SimdVec F) (ret : SimdVec F × Rebind Int F) : Prop where
  /-- `ret.first` has the width of the arguments (`V0::size()`). -/
  first_size : ret.1.size = min x.size y.size
  /-- `ret.second` has the width of the arguments (`int r1[V0::size()]`). -/
  second_size : ret.2.size = min x.size y.size
  /-- Element-wise first result, unless the scalar call would error. -/
  first : ∀ i (hx : i < x.size) (hy : i < y.size), errors (x[i]'hx) (y[i]'hy) = true ∨
    ret.1[i]'(by rw [first_size]; omega) = (remquo (x[i]'hx) (y[i]'hy)).1
  /-- Element-wise second result, unless the scalar call would error. -/
  second : ∀ i (hx : i < x.size) (hy : i < y.size), errors (x[i]'hx) (y[i]'hy) = true ∨
    ret.2[i]'(by rw [second_size]; omega) = (remquo (x[i]'hx) (y[i]'hy)).2

/-- [simd.math]/5 (Effects, Returns) as a relation on the output object `*quo`:
`remquo(x, y, quo)` returns `ret.first` and sets `*quo` to `ret.second`. -/
structure RemquoEffects (F : Type) (remquo : F → F → F × Int) (errors : RemquoErrors F)
    (x y : SimdVec F) (quo : VecCell Int) (result : SimdVec F) (after : VecCell Int) : Prop where
  /-- The outcome `ret` of the call. -/
  outcome : RemquoOutcome F remquo errors x y (result, after.contents)
  /-- Effects: `*quo` is set to `ret.second` (so the object after the call holds it). -/
  effects : after.contents.size = min x.size y.size

/-- The concrete call: computes both results element-wise. -/
def remquoCall {F : Type} (remquo : F → F → F × Int) (x y : SimdVec F) (quo : VecCell Int) :
    SimdVec F × VecCell Int :=
  (x.map2 (fun a b => (remquo a b).1) y, quo.write (x.map2 (fun a b => (remquo a b).2) y))

theorem remquoCall_returns {F : Type} (remquo : F → F → F × Int) (x y : SimdVec F) (q : VecCell Int) :
    (remquoCall remquo x y q).1 = (remquoVec remquo x y).1 := rfl

/-- The Effects element: `*quo` is `ret.second` of `remquoVec`. -/
theorem remquoCall_effects {F : Type} (remquo : F → F → F × Int) (x y : SimdVec F) (q : VecCell Int) :
    (remquoCall remquo x y q).2.contents = (remquoVec remquo x y).2 := rfl

/-- `remquoCall` satisfies the Effects and Returns elements for every error predicate. -/
theorem remquoCall_spec {F : Type} (remquo : F → F → F × Int) (errors : RemquoErrors F)
    (x y : SimdVec F) (q : VecCell Int) :
    RemquoEffects F remquo errors x y q (remquoCall remquo x y q).1 (remquoCall remquo x y q).2 := by
  refine ⟨⟨?_, ?_, fun i hx hy => Or.inr ?_, fun i hx hy => Or.inr ?_⟩, size_map2 _ _ _⟩
  · exact size_map2 _ _ _
  · exact size_map2 _ _ _
  · exact map2_nth _ hx hy
  · exact map2_nth _ hx hy

/-- A Boolean that is `false` is not `true`. -/
theorem bool_false_ne_true (e : Bool) (he : e = false) : e ≠ true := by
  rw [he]; exact Bool.noConfusion

/-- The unspecified clause leaves the implementation free only at indices where the scalar
call would error: everywhere else the returned value and the new value of `*quo` are
determined by the Effects and Returns elements. -/
theorem RemquoEffects.agree_of_no_error {F : Type} {remquo : F → F → F × Int} {errors : RemquoErrors F}
    {x y : SimdVec F} {q : VecCell Int} {result result' : SimdVec F} {after after' : VecCell Int}
    (h : RemquoEffects F remquo errors x y q result after)
    (h' : RemquoEffects F remquo errors x y q result' after') {i : Nat} (hx : i < x.size)
    (hy : i < y.size) (herr : errors (x[i]'hx) (y[i]'hy) = false) :
    result[i]'(by rw [h.outcome.first_size]; omega) = result'[i]'(by rw [h'.outcome.first_size]; omega) ∧
      after.contents[i]'(by rw [h.effects]; omega) = after'.contents[i]'(by rw [h'.effects]; omega) := by
  rcases h.outcome.first i hx hy with herr' | h1
  · exact absurd herr' (bool_false_ne_true _ herr)
  · rcases h.outcome.second i hx hy with herr'' | h2
    · exact absurd herr'' (bool_false_ne_true _ herr)
    · rcases h'.outcome.first i hx hy with herr''' | h1'
      · exact absurd herr''' (bool_false_ne_true _ herr)
      · rcases h'.outcome.second i hx hy with herr'''' | h2'
        · exact absurd herr'''' (bool_false_ne_true _ herr)
        · exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩

/-- If no scalar call would error, `ret` is exactly the result of `remquo-vec(x, y)`, and
the predicate `RemquoSpec` of `Math.lean` holds. -/
theorem remquoSpec_of_effects {F : Type} (remquo : F → F → F × Int) (errors : RemquoErrors F)
    (x y : SimdVec F) (q : VecCell Int) (result : SimdVec F) (after : VecCell Int)
    (h : RemquoEffects F remquo errors x y q result after)
    (hno : ∀ i (hx : i < x.size) (hy : i < y.size), errors (x[i]'hx) (y[i]'hy) = false) :
    result = (remquoVec remquo x y).1 ∧ after.contents = (remquoVec remquo x y).2 := by
  have hst : (remquoVec remquo x y).1.size = min x.size y.size := by
    simp only [remquoVec, size_map2]
  have hss : (remquoVec remquo x y).2.size = min x.size y.size := by
    simp only [remquoVec, size_map2]
  constructor
  · refine SimdVec.ext_getElem (by rw [h.outcome.first_size, hst]) (fun i hi => ?_)
    have hx : i < x.size := by rw [h.outcome.first_size] at hi; omega
    have hy : i < y.size := by rw [h.outcome.first_size] at hi; omega
    rcases h.outcome.first i hx hy with herr | h1
    · exact absurd herr (bool_false_ne_true _ (hno i hx hy))
    · rw [h1]; exact (congrArg Prod.fst (remquoVec_nth remquo hx hy)).symm
  · refine SimdVec.ext_getElem (by rw [h.effects, hss]) (fun i hi => ?_)
    have hx : i < x.size := by rw [h.effects] at hi; omega
    have hy : i < y.size := by rw [h.effects] at hi; omega
    rcases h.outcome.second i hx hy with herr | h2
    · exact absurd herr (bool_false_ne_true _ (hno i hx hy))
    · rw [h2]; exact (congrArg Prod.snd (remquoVec_nth remquo hx hy)).symm

/-- The predicate `RemquoSpec` holds for a conforming call without errors. -/
theorem remquoSpec_of_effects' {F : Type} (remquo : F → F → F × Int) (errors : RemquoErrors F)
    (x y : SimdVec F) (q : VecCell Int) (result : SimdVec F) (after : VecCell Int)
    (h : RemquoEffects F remquo errors x y q result after)
    (hno : ∀ i (hx : i < x.size) (hy : i < y.size), errors (x[i]'hx) (y[i]'hy) = false) :
    RemquoSpec F remquo x y result after.contents (fun _ => ()) := by
  obtain ⟨h1, h2⟩ := remquoSpec_of_effects remquo errors x y q result after h hno
  exact ⟨_, _, rfl, h1, rfl⟩

/-! ## The Remarks element of [simd.math]/5: `errno` -/

/-- A scalar binary `<cmath>` function together with its effect on `errno`: on a domain,
pole or range error it sets `errno` to a positive value ([errno]/2); otherwise `errno` is
unchanged. -/
structure ScalarErrnoCall2 (F : Type) extends MathFloatingPoint F where
  /-- Whether the scalar call raises a domain, pole or range error. -/
  errors2 : F → F → Bool
  /-- The scalar function. -/
  call : F → F → F
  /-- The value of `errno` after the call, given the incoming value. -/
  errno : F → F → Errno → Errno
  /-- A domain, pole or range error makes `errno` positive. -/
  errno_pos : ∀ a b e, errors2 a b = true → 0 < errno a b e
  /-- Without an error `errno` is not modified. -/
  errno_const : ∀ a b e, errors2 a b = false → errno a b e = e

/-- Folding the `errno` updates of two element sequences in index order preserves a
positive `errno`. -/
theorem zipWithErrnoPos {F : Type} (c : ScalarErrnoCall2 F) : ∀ (l l' : List F) (e : Errno), 0 < e →
    0 < (List.zipWith c.errno l l').foldl (fun e f => f e) e := by
  intro l
  induction l with
  | nil => intro l' e he; simp only [List.zipWith_nil_left, List.foldl_nil]; exact he
  | cons a l ih =>
    intro l'
    cases l' with
    | nil => intro e he; simp only [List.zipWith_nil_right, List.foldl_nil]; exact he
    | cons b l' =>
      intro e he
      rw [List.zipWith_cons_cons, List.foldl_cons]
      by_cases herr : c.errors2 a b = true
      · exact ih l' (c.errno a b e) (c.errno_pos a b e herr)
      · rw [c.errno_const a b e (by simpa using herr)]; exact ih l' e he

/-- If the scalar call for index `i` would raise an error, the folded `errno` update of the
element sequences makes a non-negative `errno` positive. -/
theorem zipWithErrnoPosOfError {F : Type} (c : ScalarErrnoCall2 F) : ∀ (l l' : List F) (i : Nat)
    (hi : i < l.length) (hj : i < l'.length), c.errors2 (l[i]'hi) (l'[i]'hj) = true →
    ∀ e, 0 < (List.zipWith c.errno l l').foldl (fun e f => f e) e := by
  intro l
  induction l with
  | nil => intro l' i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a l ih =>
    intro l' i hi hj herr e
    cases l' with
    | nil => simp at hj
    | cons b l' =>
      rw [List.zipWith_cons_cons, List.foldl_cons]
      cases i with
      | zero => exact zipWithErrnoPos c l l' _ (c.errno_pos a b e herr)
      | succ k =>
        by_cases herr' : c.errors2 a b = true
        · exact zipWithErrnoPos c l l' _ (c.errno_pos a b e herr')
        · rw [c.errno_const a b e (by simpa using herr')]
          exact ih l' k (by simpa using hi) (by simpa using hj) herr e

/-- The `errno` effect of the binary element-wise call: either the scalar calls update
`errno` in index order, or `errno` is never touched. -/
def vecErrno2 {F : Type} (c : ScalarErrnoCall2 F) (access : Bool) (x y : SimdVec F) : Errno → Errno :=
  fun e => if access then (x.map2 c.errno y).elems.foldl (fun e f => f e) e else e

theorem vecErrno2_false {F : Type} (c : ScalarErrnoCall2 F) (x y : SimdVec F) (e : Errno) :
    vecErrno2 c false x y e = e := by simp [vecErrno2]

theorem vecErrno2_true {F : Type} (c : ScalarErrnoCall2 F) (x y : SimdVec F) (e : Errno) :
    vecErrno2 c true x y e = (x.map2 c.errno y).elems.foldl (fun e f => f e) e := by simp [vecErrno2]

/-- With `errno` accessed, an element whose scalar call raises an error makes the final
`errno` positive. -/
theorem vecErrno2_true_pos_of_error {F : Type} (c : ScalarErrnoCall2 F) {x y : SimdVec F} {i : Nat}
    (hx : i < x.size) (hy : i < y.size) (herr : c.errors2 (x[i]'hx) (y[i]'hy) = true)
    (e : Errno) : 0 < vecErrno2 c true x y e := by
  rw [vecErrno2_true, map2_elems]
  exact zipWithErrnoPosOfError c x.elems y.elems i hx hy herr e

/-- [simd.math]/5 (Remarks): it is unspecified whether `errno` is accessed. -/
structure ErrnoUnspecified2 {F : Type} (c : ScalarErrnoCall2 F) (x y : SimdVec F) (e errnoAfter : Errno) :
    Prop where
  /-- Some implementation choice of `access` produces the observed `errno`. -/
  some_access : ∃ access, vecErrno2 c access x y e = errnoAfter

/-- If an element's scalar call would error, then after the call `errno` is either
unchanged (`errno` not accessed) or positive (`errno` accessed). -/
theorem errnoUnspecified2_of_error {F : Type} (c : ScalarErrnoCall2 F) {x y : SimdVec F} {i : Nat}
    (hx : i < x.size) (hy : i < y.size) (herr : c.errors2 (x[i]'hx) (y[i]'hy) = true)
    (e e' : Errno) (h : ErrnoUnspecified2 c x y e e') : e' = e ∨ 0 < e' := by
  obtain ⟨access, hacc⟩ := h.some_access
  cases access with
  | false => exact Or.inl (hacc.symm.trans (vecErrno2_false c x y e).symm)
  | true => exact Or.inr (hacc ▸ vecErrno2_true_pos_of_error c hx hy herr e)

end CppStd.Numerics.Part09

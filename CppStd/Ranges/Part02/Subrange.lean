import CppStd.Ranges.Part02.Common

/-!
# [range.subrange] Sub-ranges

`subrange<I, S, K>` ([range.subrange.general]/1) combines an iterator and a
sentinel into an object that models `view`, and `sized_range` when `K` is
`subrange_kind::sized`. The members are specified in terms of the iterator
operations collected in `IterOps` ([iterator.concepts],
[iterator.primitives.range]).
-/

namespace CppStd.Ranges.Part02

/-- `subrange_kind` ([range.subrange.general]/1). -/
inductive SubrangeKind where
  /-- `subrange` models `sized_range`. -/
  | sized
  /-- `subrange` does not model `sized_range`. -/
  | unsized
  deriving Repr, DecidableEq, Inhabited

/-- The exposition-only constant `StoreSize`:
`K == subrange_kind::sized && !sized_sentinel_for<S, I>`; when true the
`size_` member is present. -/
def storeSize (K : SubrangeKind) (sizedSentinel : Bool) : Bool :=
  K == .sized && !sizedSentinel

/-- The abstract state of `subrange<I, S, K>`: `begin_`, `end_` and, when
`StoreSize` is true, `size_`. -/
structure Subrange (I S : Type) (K : SubrangeKind) where
  /-- `begin_`, initialized with `I()`. -/
  begin_ : I
  /-- `end_`, initialized with `S()`. -/
  end_ : S
  /-- `size_`, present only if `StoreSize` is true; initialized with 0. -/
  size_ : Nat := 0
  deriving Repr

/-! ## Exposition-only concepts of the synopsis -/

/-- [range.subrange.general]/1: `uses-nonqualification-pointer-conversion<From, To>`
is `is_pointer_v<From> && is_pointer_v<To> && !convertible_to<remove_pointer_t<From>(*)[], remove_pointer_t<To>(*)[]>`. -/
def usesNonqualificationPointerConversion (isPointer : Ty → Bool) (convertibleToArrays : Ty → Ty → Bool)
    (removePointer : Ty → Ty) (From To : Ty) : Bool :=
  isPointer From && isPointer To && !convertibleToArrays (removePointer From) (removePointer To)

/-- [range.subrange.general]/1: `convertible-to-non-slicing<From, To>` is
`convertible_to<From, To> && !uses-nonqualification-pointer-conversion<decay_t<From>, decay_t<To>>`. -/
def convertibleToNonSlicing (convertibleTo : Ty → Ty → Bool) (decay : Ty → Ty) (isPointer : Ty → Bool)
    (convertibleToArrays : Ty → Ty → Bool) (removePointer : Ty → Ty) (From To : Ty) : Bool :=
  convertibleTo From To &&
    !usesNonqualificationPointerConversion isPointer convertibleToArrays removePointer (decay From) (decay To)

/-- [range.subrange.general]/1: `pair-like-convertible-from<T, U, V>` is
`!range<T> && !is_reference_v<T> && pair-like<T> && constructible_from<T, U, V>
&& convertible-to-non-slicing<U, tuple_element_t<0, T>> &&
convertible_to<V, tuple_element_t<1, T>>`; `pair-like` is defined in
[tuple.helper] and enters as a predicate. -/
def pairLikeConvertibleFrom (isRange : Ty → Bool) (isReference : Ty → Bool) (pairLike : Ty → Bool)
    (constructibleFrom : Ty → Ty → Ty → Bool) (convNonSlicing : Ty → Ty → Bool)
    (convertibleTo : Ty → Ty → Bool) (tupleElement : Nat → Ty → Ty) (T U V : Ty) : Bool :=
  !isRange T && !isReference T && pairLike T && constructibleFrom T U V &&
    convNonSlicing U (tupleElement 0 T) && convertibleTo V (tupleElement 1 T)

theorem convertibleToNonSlicing_convertible (convertibleTo : Ty → Ty → Bool) (decay : Ty → Ty)
    (isPointer : Ty → Bool) (convertibleToArrays : Ty → Ty → Bool) (removePointer : Ty → Ty)
    {From To : Ty} (h : convertibleToNonSlicing convertibleTo decay isPointer convertibleToArrays
      removePointer From To = true) : convertibleTo From To = true := by
  rw [convertibleToNonSlicing, Bool.and_eq_true] at h; exact h.1

theorem usesNonqualification_of_convertible (isPointer : Ty → Bool)
    (convertibleToArrays : Ty → Ty → Bool) (removePointer : Ty → Ty) {From To : Ty}
    (h : convertibleToArrays (removePointer From) (removePointer To) = true) :
    usesNonqualificationPointerConversion isPointer convertibleToArrays removePointer From To = false := by
  simp [usesNonqualificationPointerConversion, h]

/-- When the pointees are not convertible through an array qualification
conversion, the concept reduces to both types being pointers. -/
theorem usesNonqualification_of_notConvertible (isPointer : Ty → Bool)
    (convertibleToArrays : Ty → Ty → Bool) (removePointer : Ty → Ty) {From To : Ty}
    (h : convertibleToArrays (removePointer From) (removePointer To) = false) :
    (usesNonqualificationPointerConversion isPointer convertibleToArrays removePointer From To =
      (isPointer From && isPointer To)) := by
  unfold usesNonqualificationPointerConversion
  rw [h, Bool.not_false, Bool.and_true]

/-- A pointer conversion between pointees that are not convertible as arrays
(a non-qualification pointer conversion, e.g. slicing) makes
`convertible-to-non-slicing` false even when `convertible_to` holds. -/
theorem convertibleToNonSlicing_false (convertibleTo : Ty → Ty → Bool) (decay : Ty → Ty)
    (isPointer : Ty → Bool) (convertibleToArrays : Ty → Ty → Bool) (removePointer : Ty → Ty)
    {From To : Ty} (hc : convertibleTo From To = true) (hp : isPointer (decay From) = true)
    (hq : isPointer (decay To) = true) (ha : convertibleToArrays (removePointer (decay From)) (removePointer (decay To)) = false) :
    convertibleToNonSlicing convertibleTo decay isPointer convertibleToArrays removePointer From To = false := by
  unfold convertibleToNonSlicing usesNonqualificationPointerConversion
  simp only [hc, hp, hq, ha]
  decide

/-! ## [range.subrange.general] Class template `subrange` -/

namespace Subrange

/-- `StoreSize` for a `subrange<I, S, K>` given whether `S` models
`sized_sentinel_for<S, I>`. -/
def storeSizeOf (K : SubrangeKind) (o : IterOps I S) : Bool := storeSize K o.sizedSentinel

theorem storeSizeOf_true_iff (K : SubrangeKind) (o : IterOps I S) :
    storeSizeOf K o = true ↔ K = .sized ∧ o.sizedSentinel = false := by
  simp [storeSizeOf, storeSize]

/-- `StoreSize` is false when `K` is `unsized`. -/
theorem storeSizeOf_unsized (o : IterOps I S) : storeSizeOf .unsized o = false := by
  simp [storeSizeOf, storeSize]

/-- `StoreSize` is false when `S` models `sized_sentinel_for<S, I>`. -/
theorem storeSizeOf_sizedSentinel (K : SubrangeKind) (o : IterOps I S) (h : o.sizedSentinel = true) :
    storeSizeOf K o = false := by simp [storeSizeOf, storeSize, h]

/-- The default constructor `subrange() requires default_initializable<I> = default`:
`begin_` is `I()`, `end_` is `S()` and `size_` is 0. -/
def defaultOf [Inhabited I] [Inhabited S] (K : SubrangeKind) : Subrange I S K :=
  ⟨default, default, 0⟩

/-- [range.subrange.ctor]/1–2: `subrange(i, s) requires (!StoreSize)`.
Expects `[i, s)` is a valid range: `s` is reachable from `i`
([range.range]/2); effects: initializes `begin_` with `std::move(i)` and
`end_` with `s`. -/
def ofIterSentinel (i : I) (s : S) : Subrange I S K := ⟨i, s, 0⟩

/-- [range.subrange.ctor]/3–4: `subrange(i, s, n) requires (K == sized)`.
Expects `[i, s)` is a valid range and
`n == to-unsigned-like(ranges::distance(i, s))`. -/
def mkSized (i : I) (s : S) (n : Nat) : Subrange I S .sized := ⟨i, s, n⟩

/-- The precondition `n == to-unsigned-like(ranges::distance(i, s))` of
`subrange(i, s, n)`. -/
def sizePre (o : IterOps I S) (fuel : Nat) (w : UnsignedWidth) (i : I) (s : S) (n : Nat) : Prop :=
  n = toUnsignedLike w (o.rangesDistance fuel i s)

/-- With a sized sentinel the precondition reads `n == to-unsigned-like(s - i)`. -/
theorem sizePre_sized (o : IterOps I S) (h : o.sizedSentinel = true) (fuel : Nat) (w : UnsignedWidth)
    (i : I) (s : S) (n : Nat) : sizePre o fuel w i s n ↔ n = toUnsignedLike w (o.diff i s) := by
  simp [sizePre, IterOps.rangesDistance, h]

/-- [range.subrange.ctor]/5: `subrange(R&& r)`. If `StoreSize` is true it is
equivalent to `subrange(r, static_cast<decltype(size_)>(ranges::size(r)))`,
otherwise to `subrange(ranges::begin(r), ranges::end(r))`. -/
def ofRange (o : IterOps I S) (K : SubrangeKind) (b : I) (e : S) (size : Nat) : Subrange I S K :=
  if storeSizeOf K o then ⟨b, e, size⟩ else ⟨b, e, 0⟩

theorem ofRange_store (o : IterOps I S) (K : SubrangeKind) (h : storeSizeOf K o = true)
    (b : I) (e : S) (size : Nat) : ofRange o K b e size = ⟨b, e, size⟩ := by
  simp [ofRange, h]

theorem ofRange_not_store (o : IterOps I S) (K : SubrangeKind) (h : storeSizeOf K o = false)
    (b : I) (e : S) (size : Nat) : ofRange o K b e size = ofIterSentinel b e := by
  simp [ofRange, h, ofIterSentinel]

/-- [range.subrange.ctor]/6: `operator PairLike() const` is equivalent to
`return PairLike(begin_, end_);`; `PairLike` is modelled as a pair. -/
def toPairLike (r : Subrange I S K) : I × S := (r.begin_, r.end_)

/-! ## [range.subrange.access] Accessors -/

/-- `begin() const requires copyable<I>`: `return begin_;`. -/
def begin (r : Subrange I S K) : I := r.begin_

/-- `begin() requires (!copyable<I>)`: `return std::move(begin_);` — the
returned iterator is the stored one ([lib.types.movedfrom]). -/
def beginMove (r : Subrange I S K) : I := r.begin_

/-- `end() const`: `return end_;`. -/
def endOf (r : Subrange I S K) : S := r.end_

/-- `empty() const`: `return begin_ == end_;`. -/
def empty (o : IterOps I S) (r : Subrange I S K) : Bool := o.eq r.begin_ r.end_

/-- `size() const requires (K == sized)`: if `StoreSize` is true,
`return size_;` otherwise `return to-unsigned-like(end_ - begin_);`. -/
def size (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind) (r : Subrange I S K) : Nat :=
  if storeSizeOf K o then r.size_ else toUnsignedLike w (o.diff r.begin_ r.end_)

theorem size_store (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind) (h : storeSizeOf K o = true)
    (r : Subrange I S K) : size o w K r = r.size_ := by simp [size, h]

theorem size_not_store (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind)
    (h : storeSizeOf K o = false) (r : Subrange I S K) :
    size o w K r = toUnsignedLike w (o.diff r.begin_ r.end_) := by simp [size, h]

/-- [range.subrange.access] `advance(n)`: equivalent to
```
if constexpr (bidirectional_iterator<I>) {
  if (n < 0) {
    ranges::advance(begin_, n);
    if constexpr (StoreSize) size_ += to-unsigned-like(-n);
    return *this;
  }
}
auto d = n - ranges::advance(begin_, n, end_);
if constexpr (StoreSize) size_ -= to-unsigned-like(d);
return *this;
```
-/
def advance (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind) (r : Subrange I S K)
    (n : Int) : Subrange I S K :=
  if o.bidirectional && n < 0 then
    ⟨o.decN (-n).toNat r.begin_, r.end_,
      if storeSizeOf K o then uadd w r.size_ (toUnsignedLike w (-n)) else r.size_⟩
  else
    let res := o.advanceBound r.begin_ r.end_ n.toNat
    ⟨res.1, r.end_,
      if storeSizeOf K o then usub w r.size_ (toUnsignedLike w (n.toNat - res.2)) else r.size_⟩

/-- `next(n) const & requires forward_iterator<I>`:
`auto tmp = *this; tmp.advance(n); return tmp;`. -/
def next (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind) (r : Subrange I S K) (n : Int) :
    Subrange I S K := advance o w K r n

/-- `next(n) &&`: `advance(n); return std::move(*this);`. -/
def nextRvalue (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind) (r : Subrange I S K)
    (n : Int) : Subrange I S K := advance o w K r n

/-- `prev(n) const requires bidirectional_iterator<I>`:
`auto tmp = *this; tmp.advance(-n); return tmp;`. -/
def prev (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind) (r : Subrange I S K) (n : Int) :
    Subrange I S K := advance o w K r (-n)

/-- `prev(n)` is `next(-n)` and `next(n)` is `prev(-n)`. -/
theorem prev_eq_next_neg (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind) (r : Subrange I S K)
    (n : Int) : prev o w K r n = next o w K r (-n) := rfl

/-- `get<N>`: `if constexpr (N == 0) return r.begin(); else return r.end();`
for `N < 2`; the `const&` overload requires `(N == 0 && copyable<I>) || N == 1`,
the rvalue overload `N < 2`. -/
def get (r : Subrange I S K) (N : Nat) : Option (I ⊕ S) :=
  if N = 0 then some (Sum.inl r.begin_) else if N = 1 then some (Sum.inr r.end_) else none

/-- Constraint on `N` of the `const&` overload. -/
def getRequiresConst (copyable : Bool) (N : Nat) : Bool := (N == 0 && copyable) || N == 1

/-- Constraint on `N` of the rvalue overload. -/
def getRequiresRvalue (N : Nat) : Bool := N < 2

theorem get_zero (r : Subrange I S K) : get r 0 = some (Sum.inl r.begin_) := by simp [get]

theorem get_one (r : Subrange I S K) : get r 1 = some (Sum.inr r.end_) := by simp [get]

theorem get_two (r : Subrange I S K) : get r 2 = none := by simp [get]

/-- `get<N>` returns a value exactly when `N < 2`, the constraint of the
rvalue overload. -/
theorem get_isSome_iff (r : Subrange I S K) (N : Nat) : (get r N).isSome ↔ getRequiresRvalue N := by
  cases N with
  | zero => simp [get, getRequiresRvalue]
  | succ N => cases N with
    | zero => simp [get, getRequiresRvalue]
    | succ N => simp [get, getRequiresRvalue]

end Subrange

/-! ## Deduction guides -/

/-- The arguments of the four deduction guides of the synopsis
([range.subrange.general]/1). -/
inductive SubrangeArgs (I S : Type) (R : Type) where
  /-- `subrange(I, S)`. -/
  | iterSentinel (i : I) (s : S)
  /-- `subrange(I, S, make-unsigned-like-t<iter_difference_t<I>>)`. -/
  | iterSentinelSize (i : I) (s : S) (n : Nat)
  /-- `subrange(R&&)`; `sizedRange` is whether `R` models `sized_range`. -/
  | range (r : R) (sizedRange : Bool)
  /-- `subrange(R&&, make-unsigned-like-t<range_difference_t<R>>)`. -/
  | rangeSize (r : R) (n : Nat)

/-- The kind deduced by each guide: `(I, S)` gives `sized` iff
`sized_sentinel_for<S, I>` (the default template argument); `(I, S, n)` gives
`sized`; `(R&&)` gives `sized` iff
`sized_range<R> || sized_sentinel_for<sentinel_t<R>, iterator_t<R>>`;
`(R&&, n)` gives `sized`. -/
def deducedKind (sizedSentinel : Bool) : SubrangeArgs I S R → SubrangeKind
  | .iterSentinel .. => if sizedSentinel then .sized else .unsized
  | .iterSentinelSize .. => .sized
  | .range _ sr => if sr || sizedSentinel then .sized else .unsized
  | .rangeSize .. => .sized

theorem deducedKind_iterSentinelSize (sizedSentinel : Bool) (i : I) (s : S) (n : Nat) :
    deducedKind sizedSentinel (.iterSentinelSize (R := R) i s n) = .sized := rfl

theorem deducedKind_iterSentinel (sizedSentinel : Bool) (i : I) (s : S) :
    deducedKind sizedSentinel (.iterSentinel (R := R) i s) =
      if sizedSentinel then .sized else .unsized := rfl

theorem deducedKind_rangeSize (sizedSentinel : Bool) (r : R) (n : Nat) :
    deducedKind sizedSentinel (.rangeSize (I := I) (S := S) r n) = .sized := rfl

/-- A `sized_range` argument deduces a `sized` subrange. -/
theorem deducedKind_range_sized (sizedSentinel : Bool) (r : R) :
    deducedKind sizedSentinel (.range (I := I) (S := S) r true) = .sized := by
  simp [deducedKind]

/-! ## Preservation of the size invariant by `advance` -/

namespace IterOps

/-- Advancing `m ≤ k` times from `i`, where `s` is reachable in `k` steps,
leaves `k - m` steps. -/
theorem steps_repeatInc (o : IterOps I S) : ∀ (k : Nat) (i : I) (s : S), o.Steps i s k →
    ∀ m, m ≤ k → o.Steps (o.repeatInc m i) s (k - m) := by
  intro k
  induction k with
  | zero =>
    intro i s h m hm
    cases m with
    | zero => exact h
    | succ m => exact absurd hm (by simp)
  | succ k ih =>
    intro i s h m hm
    cases m with
    | zero => exact h
    | succ m =>
      cases h with
      | succ hne h' =>
        have hmk : m ≤ k := by omega
        rw [show o.repeatInc (m + 1) i = o.repeatInc m (o.inc i) from rfl]
        rw [show (k + 1 - (m + 1)) = k - m from by omega]
        exact ih (o.inc i) s h' m hmk

/-- The invariant `size_ = k` where `s` is `k` increments from `begin_`. -/
def SizeInvariant (o : IterOps I S) (r : Subrange I S K) (k : Nat) : Prop :=
  o.Steps r.begin_ r.end_ k ∧ r.size_ = k

/-- [range.subrange.access] `advance(n)` with `n ≥ 0`: advances `begin_` by
`m = min n k` and (when the size is stored) subtracts the number of increments
done from `size_`, so the invariant is preserved. -/
theorem advance_nonneg_invariant (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind)
    (r : Subrange I S K) (hstore : Subrange.storeSizeOf K o = true) {k : Nat}
    (hinv : SizeInvariant o r k) (hk : k < w.modulus) (n : Nat) :
    ∃ m, m ≤ k ∧ m ≤ n ∧ (k ≤ n → m = k) ∧ (n ≤ k → m = n) ∧
      (Subrange.advance o w K r n).begin_ = o.repeatInc m r.begin_ ∧
      o.Steps (Subrange.advance o w K r n).begin_ r.end_ (k - m) ∧
      (Subrange.advance o w K r n).size_ = k - m := by
  have hcond : (o.bidirectional && ((n : Int) < 0)) = false := by
    have : ((n : Int) < 0) = false := by simp
    simp [this]
  obtain ⟨m, hm, hval, hkm, hnk⟩ := advanceBound_eq o hinv.1 (n := n)
  rw [Subrange.advance, hcond, Int.toNat_natCast, hstore]
  rw [ite_eq_right (by decide)]
  simp only [hval, reduceIte]
  refine ⟨m, by omega, hm, hkm, hnk, rfl, steps_repeatInc o k _ _ hinv.1 m (by omega), ?_⟩
  rw [← Int.natCast_sub (show n - m ≤ n from by omega),
    show ((n : Nat) - (n - m) : Nat) = m from by omega]
  simp only [hinv.2]
  rw [toUnsignedLike_ofNat w (by omega), usub_of_le w (by omega) hk]

/-- [range.subrange.access] `advance(n)` with `n < 0` on a bidirectional
iterator: `begin_` is decremented `-n` times and `size_` is increased by
`to-unsigned-like(-n)`; when `s` is then reachable in `size_ + (-n)` steps
the invariant is preserved. -/
theorem advance_neg_invariant (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind)
    (r : Subrange I S K) (hstore : Subrange.storeSizeOf K o = true) (hbid : o.bidirectional = true)
    {k : Nat} (hinv : SizeInvariant o r k) (_hk : k < w.modulus) {n : Int} (hn : n < 0)
    (hreach : o.Steps (o.decN (-n).toNat r.begin_) r.end_ (k + (-n).toNat))
    (hlt : k + (-n).toNat < w.modulus) :
    (Subrange.advance o w K r n).begin_ = o.decN (-n).toNat r.begin_ ∧
      o.Steps (Subrange.advance o w K r n).begin_ r.end_ (k + (-n).toNat) ∧
      (Subrange.advance o w K r n).size_ = k + (-n).toNat := by
  rw [Subrange.advance, ite_eq_left (by simp [hbid, hn]), hstore]
  simp only [reduceIte]
  refine ⟨trivial, hreach, ?_⟩
  rw [toUnsignedLike_of_lt w (by omega) (by omega), uadd_eq, hinv.2, Nat.mod_eq_of_lt hlt]

/-- `size()` after a non-negative `advance` is the number of increments still
to be done: `k - m` where `m` is the number performed. -/
theorem size_after_advance (o : IterOps I S) (w : UnsignedWidth) (K : SubrangeKind)
    (r : Subrange I S K) (hstore : Subrange.storeSizeOf K o = true) {k : Nat}
    (hinv : SizeInvariant o r k) (hk : k < w.modulus) (n : Nat) :
    Subrange.size o w K (Subrange.advance o w K r n) = k - min n k := by
  obtain ⟨m, _, _, hkm, hnk, _, _, hs⟩ := advance_nonneg_invariant o w K r hstore hinv hk n
  rw [Subrange.size_store o w K hstore, hs, Nat.min_def]
  by_cases h : n ≤ k
  · rw [ite_eq_left h, hnk h]
  · rw [ite_eq_right h, hkm (by omega)]

/-- A toy model: iterators are integers with `++` = `+1`, the sentinel is an
integer bound, and `--` = `-1`. -/
def intOps : IterOps Int Int :=
  ⟨(· + 1), (· - 1), (fun a b => a == b), fun i s => s - i, true, true, true, false⟩

/-- In the toy model `s` is reachable from `i` in exactly `k` steps when
`s - i = k`. -/
theorem intOps_steps (k : Nat) : ∀ (i s : Int), s - i = (k : Int) → intOps.Steps i s k := by
  induction k with
  | zero =>
    intro i s h
    have he : (i : Int) = s := by omega
    exact IterOps.Steps.zero (by
      show (i == s) = true
      exact beq_iff_eq.2 he)
  | succ k ih =>
    intro i s h
    have hin : (i : Int) ≠ s := by omega
    exact IterOps.Steps.succ (by
      show (i == s) = false
      exact beq_false_of_ne hin)
      (ih (i + 1) s (by show s - (i + 1) = (k : Int); omega))

/-- Example: `[2, 7)` has size 5; advancing by 3 leaves `[5, 7)` with size 2. -/
example : Subrange.size intOps ⟨32, by decide⟩ .sized
    (Subrange.advance intOps ⟨32, by decide⟩ .sized (⟨2, 7, 5⟩ : Subrange Int Int .sized) ((3 : Nat) : Int)) = 2 := by
  have h : Subrange.storeSizeOf .sized intOps = true := by decide
  have hinv : SizeInvariant intOps (⟨2, 7, 5⟩ : Subrange Int Int .sized) 5 :=
    ⟨intOps_steps 5 2 7 (by decide), rfl⟩
  rw [size_after_advance intOps ⟨32, by decide⟩ .sized _ h hinv (by decide) 3]
  decide

/-- Advancing by more than the size stops at the end: `[2, 7)` advanced by 9
leaves `[7, 7)`, the empty range. -/
example : Subrange.empty intOps
    (Subrange.advance intOps ⟨32, by decide⟩ .sized (⟨2, 7, 5⟩ : Subrange Int Int .sized) ((9 : Nat) : Int)) = true := by
  have h : Subrange.storeSizeOf .sized intOps = true := by decide
  have hinv : SizeInvariant intOps (⟨2, 7, 5⟩ : Subrange Int Int .sized) 5 :=
    ⟨intOps_steps 5 2 7 (by decide), rfl⟩
  obtain ⟨m, _, _, hkm, _, hb, _, _⟩ := advance_nonneg_invariant intOps ⟨32, by decide⟩ .sized _ h hinv (by decide) 9
  rw [hkm (by decide)] at hb
  rw [Subrange.empty, hb]
  show (intOps.repeatInc 5 2 == (7 : Int)) = true
  decide

end IterOps

end CppStd.Ranges.Part02

import CppStd.Ranges.Part06.Basic

/-!
# [range.zip] Zip view

`zip_view`, its iterator and its sentinel.
-/

namespace CppStd.Ranges.Part06

/-! ## [range.zip.overview] -/

/-- [range.zip.overview]/2 What the expression `views::zip(Es...)` is
expression-equivalent to. `T` is the representation of types. -/
inductive ZipExpansion (E T : Type) where
  /-- `auto(views::empty<tuple<>>)`. -/
  | emptyTupleView
  /-- `zip_view<views::all_t<decltype((Es))>...>(Es...)`. -/
  | zipView (templateArgs : List T) (args : List E)
  deriving Repr, DecidableEq

/-- [range.zip.overview]/2 The customization point object `views::zip`
applied to the pack `es`; `allT e` is `views::all_t<decltype((e))>`
([range.all]). -/
def viewsZip {E T : Type} (allT : E → T) (es : List E) : ZipExpansion E T :=
  if es.isEmpty then .emptyTupleView else .zipView (es.map allT) es

/-- [range.zip.overview]/2 `views::zip()` is an empty view of `tuple<>`. -/
example : viewsZip (E := String) (T := String) id [] = .emptyTupleView := by decide

/-- [range.zip.overview]/2 Example: `views::zip(v, l)` is
`zip_view<all_t<…>, all_t<…>>(v, l)`. -/
example : viewsZip (fun e => "all_t<" ++ e ++ ">") ["v", "l"] =
    .zipView ["all_t<v>", "all_t<l>"] ["v", "l"] := by decide

/-- [range.zip.overview]/2 The deduction guide / CPO passes one template
argument per subexpression. -/
theorem viewsZip_args {E T : Type} (allT : E → T) (es : List E) (ts : List T) (as : List E)
    (h : viewsZip allT es = .zipView ts as) : as = es ∧ ts.length = es.length := by
  unfold viewsZip at h
  split at h
  · cases h
  · cases h; simp

/-! ## [range.zip.view] type level -/

/-- [range.zip.view] The exposition-only concept *`zip-is-common`*`<Rs...>`. -/
def zipIsCommon (rs : List RangeTraits) : Bool :=
  (rs.length == 1 && rs.all (·.common)) ||
  (!(rs.all (·.isBidirectional)) && rs.all (·.common)) ||
  (rs.all (·.isRandomAccess) && rs.all (·.sized))

/-- [range.zip.view] The constraints on the template arguments of
`zip_view<Views...>`: each is an `input_range` (every `RangeTraits` is at
least that) and a `view`, and the pack is non-empty. -/
def zipViewConstraints (vs : List ViewTraits) : Bool :=
  vs.all (·.isView) && decide (vs.length > 0)

/-- [range.zip.view] Consequence of violating the template constraints. -/
def zipViewConformance (vs : List ViewTraits) : Conformance :=
  if zipViewConstraints vs then .wellFormed else .illFormed

/-- [range.zip.view] Which of the constrained members of `zip_view`
participate (their *requires-clause* is satisfied). -/
structure ZipViewMembers where
  /-- `begin()` : `requires (!(simple-view<Views> && ...))`. -/
  beginNonConst : Bool
  /-- `begin() const` : `requires (range<const Views> && ...)`. -/
  beginConst : Bool
  /-- `end()` : `requires (!(simple-view<Views> && ...))`. -/
  endNonConst : Bool
  /-- `end() const` : `requires (range<const Views> && ...)`. -/
  endConst : Bool
  /-- `size()` : `requires (sized_range<Views> && ...)`. -/
  sizeNonConst : Bool
  /-- `size() const` : `requires (sized_range<const Views> && ...)`. -/
  sizeConst : Bool
  deriving Repr, DecidableEq

/-- [range.zip.view] The synopsis' requires-clauses evaluated for a pack of
views. -/
def zipViewMembers (vs : List ViewTraits) : ZipViewMembers where
  beginNonConst := !(vs.all (·.simple))
  beginConst := vs.all (·.const.isSome)
  endNonConst := !(vs.all (·.simple))
  endConst := vs.all (·.const.isSome)
  sizeNonConst := allModel false vs (·.sized)
  sizeConst := allModel true vs (·.sized)

/-- [range.zip.view] The three branches of `end()`. -/
inductive ZipEndKind where
  /-- `sentinel<Const>(tuple-transform(ranges::end, views_))`. -/
  | sentinel
  /-- `begin() + iter_difference_t<iterator<Const>>(size())`. -/
  | beginPlusSize
  /-- `iterator<Const>(tuple-transform(ranges::end, views_))`. -/
  | iteratorOfEnds
  deriving Repr, DecidableEq

/-- [range.zip.view] Branch selection in the body of `end()` for the pack
`rs` (already const-qualified as appropriate). -/
def zipEndKind (rs : List RangeTraits) : ZipEndKind :=
  if !zipIsCommon rs then .sentinel
  else if rs.all (·.isRandomAccess) then .beginPlusSize
  else .iteratorOfEnds

/-- [range.zip.view] The pack *`maybe-const`*`<Const, Views>...`, when every
member is a range. -/
def mcPack (c : Bool) (vs : List ViewTraits) : Option (List RangeTraits) := vs.mapM (·.mc c)

/-- [range.zip.view] With a single view, *`zip-is-common`* coincides with
`common_range`, except for a sized random-access view that is not common
(which the third disjunct makes common). -/
theorem zipIsCommon_single (r : RangeTraits) (h : r.sized = true → r.isRandomAccess = true → r.common = true) :
    zipIsCommon [r] = r.common := by
  unfold zipIsCommon
  cases hc : r.common <;> cases hs : r.sized <;> cases hr : r.isRandomAccess <;>
    cases hb : r.isBidirectional <;> simp_all

/-- [range.zip.iterator]/13 note: when not all views are bidirectional,
`zip_view` is common as soon as all constituent views are. -/
theorem zipIsCommon_of_common (rs : List RangeTraits)
    (hb : rs.all (·.isBidirectional) = false) (hc : rs.all (·.common) = true) :
    zipIsCommon rs = true := by
  simp [zipIsCommon, hb, hc]

/-- [range.zip.view] `end()` never uses the `begin() + size()` branch unless
all views are sized or the common-ness comes from another disjunct with all
views random access. -/
theorem zipEndKind_sentinel_iff (rs : List RangeTraits) :
    zipEndKind rs = .sentinel ↔ zipIsCommon rs = false := by
  unfold zipEndKind
  cases zipIsCommon rs <;> simp
  split <;> simp

/-! ## [range.zip.view] value level -/

/-- [range.zip.view] `zip_view<Views...>`: the exposition-only member
`views_` (a tuple of `n` views). -/
structure ZipView (n : Nat) where
  /-- *`views_`*. -/
  views : Fin n → Range

/-- [range.zip.view]/2 `explicit zip_view(Views... views)`: initializes
*`views_`* with `std::move(views)...`. -/
def ZipView.ofViews {n : Nat} (views : Fin n → Range) : ZipView n := ⟨views⟩

/-- [range.zip.view]/1 Two `zip_view` objects have the same underlying
sequence iff the corresponding elements of *`views_`* are equal
([concepts.equality]) and have the same underlying sequence.  `eq` and
`same` are those two relations on the constituent views. -/
def ZipView.SameUnderlyingSequence {n : Nat} {V : Fin n → Type}
    (eq same : (i : Fin n) → V i → V i → Prop) (a b : Tuple V) : Prop :=
  ∀ i, eq i (a i) (b i) ∧ same i (a i) (b i)

/-- [range.zip.view]/1 "Same underlying sequence" on `zip_view`s is an
equivalence relation whenever it is one on each constituent view (and
equality is one too). -/
theorem ZipView.sameUnderlyingSequence_equivalence {n : Nat} {V : Fin n → Type}
    (eq same : (i : Fin n) → V i → V i → Prop)
    (heq : ∀ i, Equivalence (eq i)) (hsame : ∀ i, Equivalence (same i)) :
    Equivalence (ZipView.SameUnderlyingSequence eq same) where
  refl _ i := ⟨(heq i).refl _, (hsame i).refl _⟩
  symm h i := ⟨(heq i).symm (h i).1, (hsame i).symm (h i).2⟩
  trans h₁ h₂ i := ⟨(heq i).trans (h₁ i).1 (h₂ i).1, (hsame i).trans (h₁ i).2 (h₂ i).2⟩

/-- Minimum of a list of sizes (`ranges::min({CT(sizes)...})`); 0 for the
empty list, which cannot occur. -/
def minList : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: as => min a (minList as)

theorem minList_le : ∀ (l : List Nat) (a : Nat), a ∈ l → minList l ≤ a
  | [], _, h => by cases h
  | [b], a, h => by simp at h; simp [minList, h]
  | b :: c :: l, a, h => by
    have ih := minList_le (c :: l)
    simp only [minList]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih a h)

theorem minList_mem : ∀ (l : List Nat), l ≠ [] → minList l ∈ l
  | [], h => absurd rfl h
  | [b], _ => by simp [minList]
  | b :: c :: l, _ => by
    have ih := minList_mem (c :: l) (by simp)
    simp only [minList]
    rcases Nat.le_total b (minList (c :: l)) with h | h
    · rw [Nat.min_eq_left h]; simp
    · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem _ ih

/-- [range.zip.view]/3 `size()`: the minimum of the sizes of the constituent
views.  (The conversion to
*`make-unsigned-like-t`*`<common_type_t<…>>` is not modeled: sizes are
mathematical naturals.) -/
def ZipView.size {n : Nat} (v : ZipView n) : Nat :=
  minList (List.ofFn fun i => (v.views i).size)

/-- [range.zip.view]/3 `size()` does not exceed the size of any constituent
view. -/
theorem ZipView.size_le {n : Nat} (v : ZipView n) (i : Fin n) : v.size ≤ (v.views i).size :=
  minList_le _ _ (by simp [List.mem_ofFn])

/-- [range.zip.view]/3 `size()` is the size of one of the constituent
views. -/
theorem ZipView.size_attained {n : Nat} (v : ZipView n) (hn : 0 < n) :
    ∃ i, v.size = (v.views i).size := by
  have h : (List.ofFn fun i => (v.views i).size) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have := minList_mem _ h
  simp only [List.mem_ofFn] at this
  obtain ⟨i, hi⟩ := this
  exact ⟨i, hi.symm⟩

/-! ## [range.zip.iterator] type level -/

/-- [range.zip.iterator]/1 `iterator::iterator_concept`. -/
def zipIteratorConcept (c : Bool) (vs : List ViewTraits) : IterTag :=
  if allRandomAccess c vs then .randomAccess
  else if allBidirectional c vs then .bidirectional
  else if allForward c vs then .forward
  else .input

/-- [range.zip.iterator]/2 `iterator::iterator_category` is present iff
*`all-forward`*`<Const, Views...>` is modeled; when present it is
`input_iterator_tag` (synopsis). -/
def zipIteratorCategory (c : Bool) (vs : List ViewTraits) : Option IterTag :=
  if allForward c vs then some .input else none

/-- [range.zip.iterator]/1 `iterator_concept` is never
`contiguous_iterator_tag`. -/
theorem zipIteratorConcept_ne_contiguous (c : Bool) (vs : List ViewTraits) :
    zipIteratorConcept c vs ≠ .contiguous := by
  unfold zipIteratorConcept
  repeat' split
  all_goals simp

/-- [range.zip.iterator]/1–2 `iterator_category` is present exactly when
`iterator_concept` is at least `forward_iterator_tag`, provided the usual
subsumption of range concepts holds for the pack. -/
theorem zipIteratorCategory_isSome (c : Bool) (vs : List ViewTraits)
    (h₁ : allRandomAccess c vs = true → allForward c vs = true)
    (h₂ : allBidirectional c vs = true → allForward c vs = true) :
    (zipIteratorCategory c vs).isSome = (zipIteratorConcept c vs).derivedFrom .forward := by
  unfold zipIteratorCategory zipIteratorConcept
  cases hf : allForward c vs <;> cases hr : allRandomAccess c vs <;>
    cases hb : allBidirectional c vs <;> simp_all [IterTag.derivedFrom, IterTag.rank]

/-- [range.zip.iterator] The member typedefs of `zip_view::iterator<Const>`
over a representation `T` of types. -/
structure ZipIterTypedefs (T : Type) where
  /-- `iterator_category` ("not always present"). -/
  iteratorCategory : Option IterTag
  /-- `iterator_concept`. -/
  iteratorConcept : IterTag
  /-- `value_type = tuple<range_value_t<maybe-const<Const, Views>>...>`. -/
  valueType : T
  /-- `difference_type =
  common_type_t<range_difference_t<maybe-const<Const, Views>>...>`. -/
  differenceType : T

/-- [range.zip.iterator] The typedefs of the synopsis; `tupleOf` is
`tuple<…>` ([tuple.tuple]), `commonType` is `common_type_t<…>`
([meta.trans.other]), `valueTs`/`diffTs` are the packs
`range_value_t<…>...` and `range_difference_t<…>...`. -/
def zipIterTypedefs {T : Type} (tupleOf commonType : List T → T) (c : Bool)
    (vs : List ViewTraits) (valueTs diffTs : List T) : ZipIterTypedefs T where
  iteratorCategory := zipIteratorCategory c vs
  iteratorConcept := zipIteratorConcept c vs
  valueType := tupleOf valueTs
  differenceType := commonType diffTs

/-- [range.zip.iterator] The constrained members of
`zip_view::iterator<Const>` (synopsis). -/
inductive ZipIterMember where
  | convertingCtor | deref | preInc | postIncVoid | postIncIter | preDec | postDec
  | plusAssign | minusAssign | subscript | eq | threeWay
  | plus | plusRev | minus | difference | iterMove | iterSwap
  deriving Repr, DecidableEq

/-- [range.zip.iterator] The *requires-clause* of each member of
`zip_view::iterator<Const>`.  The defaulted postfix `operator--(int)` is
usable only when the prefix form it is defined in terms of is. -/
def zipIterMemberAvailable (c : Bool) (vs : List ViewTraits) : ZipIterMember → Bool
  | .convertingCtor => c && vs.all (·.iterConvertible)
  | .deref | .preInc | .postIncVoid | .iterMove => true
  | .postIncIter => allForward c vs
  | .preDec | .postDec => allBidirectional c vs
  | .plusAssign | .minusAssign | .subscript | .threeWay | .plus | .plusRev | .minus =>
      allRandomAccess c vs
  | .eq => allModel c vs (·.iterEqComparable)
  | .difference => allModel c vs (·.iterSized)
  | .iterSwap => allModel c vs (·.swappable)

/-- [range.zip.iterator]/20 The exception specification of `iter_move`. -/
def zipIterMoveNoexcept (c : Bool) (vs : List ViewTraits) : Bool :=
  allModel c vs (·.nothrowIterMove) && allModel c vs (·.nothrowMoveRvalueRef)

/-- [range.zip.iterator]/22 The exception specification of `iter_swap`: the
logical AND of `noexcept(ranges::iter_swap(get<i>(l.current_),
get<i>(r.current_)))` over all `i`. -/
def zipIterSwapNoexcept (c : Bool) (vs : List ViewTraits) : Bool :=
  allModel c vs (·.nothrowIterSwap)

/-! ## [range.zip.iterator] value level -/

/-- [range.zip.iterator] `zip_view::iterator`: the exposition-only member
*`current_`*, a tuple of iterators into the constituent views. -/
structure ZipIter {n : Nat} (vs : Fin n → Range) where
  /-- *`current_`*. -/
  current : (i : Fin n) → (vs i).Iter

/-- The element state of all constituent views. -/
abbrev ZipStore {n : Nat} (vs : Fin n → Range) : Type := (i : Fin n) → (vs i).Store
/-- `tuple<range_reference_t<Views>...>`: the result type of `operator*`. -/
abbrev ZipElem {n : Nat} (vs : Fin n → Range) : Type := (i : Fin n) → (vs i).Elem
/-- `tuple<range_rvalue_reference_t<Views>...>`: the result type of
`iter_move`. -/
abbrev ZipRRef {n : Nat} (vs : Fin n → Range) : Type := (i : Fin n) → (vs i).RRef

namespace ZipIter
variable {n : Nat} {vs : Fin n → Range}

/-- [range.zip.iterator]/4 `explicit iterator(tuple<…> current)`: initializes
*`current_`* with `std::move(current)`. -/
def ofCurrent (current : (i : Fin n) → (vs i).Iter) : ZipIter vs := ⟨current⟩

/-- [range.zip.iterator]/5 `iterator(iterator<!Const> i)`: initializes
*`current_`* with `std::move(i.current_)`; `conv i` is the implicit
conversion `iterator_t<Views> → iterator_t<const Views>`. -/
def convert {ws : Fin n → Range} (conv : (i : Fin n) → (vs i).Iter → (ws i).Iter)
    (it : ZipIter vs) : ZipIter ws := ⟨fun i => conv i (it.current i)⟩

/-- [range.zip.iterator]/6 `operator*`:
`tuple-transform([](auto& i) -> decltype(auto) { return *i; }, current_)`. -/
def deref (st : ZipStore vs) (it : ZipIter vs) : Option (ZipElem vs) :=
  optTuple fun i => (vs i).deref (st i) (it.current i)

/-- [range.zip.iterator]/7 `operator++()`:
`tuple-for-each([](auto& i) { ++i; }, current_); return *this;`. -/
def inc (it : ZipIter vs) : ZipIter vs := ⟨fun i => (vs i).next (it.current i)⟩

/-- [range.zip.iterator]/8 `void operator++(int)`: equivalent to `++*this`;
the result is the updated iterator object (nothing is returned). -/
def postInc (it : ZipIter vs) : ZipIter vs := it.inc

/-- [range.zip.iterator]/9 `operator--()`:
`tuple-for-each([](auto& i) { --i; }, current_); return *this;`. -/
def dec (it : ZipIter vs) : ZipIter vs := ⟨fun i => (vs i).prev (it.current i)⟩

/-- [range.zip.iterator]/10 `operator+=(x)`:
`tuple-for-each([&]<class I>(I& i) { i += iter_difference_t<I>(x); }, current_)`. -/
def addAssign (it : ZipIter vs) (x : Int) : ZipIter vs :=
  ⟨fun i => (vs i).advance (it.current i) x⟩

/-- [range.zip.iterator]/11 `operator-=(x)`:
`tuple-for-each([&]<class I>(I& i) { i -= iter_difference_t<I>(x); }, current_)`. -/
def subAssign (it : ZipIter vs) (x : Int) : ZipIter vs :=
  ⟨fun i => (vs i).advance (it.current i) (-x)⟩

/-- [range.zip.iterator]/12 `operator[](n)`: the tuple of
`i[iter_difference_t<I>(n)]`, where `i[n]` is `*(i + n)`
([random.access.iterators]). -/
def index (st : ZipStore vs) (it : ZipIter vs) (k : Int) : Option (ZipElem vs) :=
  optTuple fun i => (vs i).deref (st i) ((vs i).advance (it.current i) k)

/-- [range.zip.iterator]/13 `operator==`: `x.current_ == y.current_` if
*`all-bidirectional`*; otherwise `true` iff some pair of corresponding
iterators compares equal. -/
def eq (allBidi : Bool) (x y : ZipIter vs) : Bool :=
  if allBidi then allIdx n fun i => (vs i).ieq (x.current i) (y.current i)
  else anyIdx n fun i => (vs i).ieq (x.current i) (y.current i)

/-- [range.zip.iterator]/14 `operator<=>`: `x.current_ <=> y.current_`
(tuple comparison, [tuple.rel]). -/
def cmp (x y : ZipIter vs) : Ordering :=
  lexCmp (List.ofFn fun i => (vs i).icmp (x.current i) (y.current i))

/-- [range.zip.iterator]/15 `operator+(i, n)`:
`auto r = i; r += n; return r;`. -/
def plus (it : ZipIter vs) (k : Int) : ZipIter vs := it.addAssign k

/-- [range.zip.iterator]/15 `operator+(n, i)`: same effects. -/
def plusRev (k : Int) (it : ZipIter vs) : ZipIter vs := it.addAssign k

/-- [range.zip.iterator]/16 `operator-(i, n)`:
`auto r = i; r -= n; return r;`. -/
def minus (it : ZipIter vs) (k : Int) : ZipIter vs := it.subAssign k

/-- [range.zip.iterator]/17 *`DIST`*`(i)`:
`difference_type(get<i>(x.current_) - get<i>(y.current_))`. -/
def DIST (x y : ZipIter vs) (i : Fin n) : Int := (vs i).idist (x.current i) (y.current i)

/-- [range.zip.iterator]/18 `operator-(x, y)`: the value with the smallest
absolute value among *`DIST`*`(i)` (the first such on a tie between `d` and
`-d`, which the draft does not resolve). -/
def dist (x y : ZipIter vs) : Int := smallestAbs (List.ofFn (DIST x y))

/-- [range.zip.iterator]/18 The returned value is one of the *`DIST`*`(i)`
and none has a smaller absolute value. -/
theorem dist_spec (hn : 0 < n) (x y : ZipIter vs) :
    (∃ i, dist x y = DIST x y i) ∧ ∀ i, (dist x y).natAbs ≤ (DIST x y i).natAbs := by
  have h : List.ofFn (DIST x y) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨hm, hle⟩ := smallestAbs_spec h
  refine ⟨?_, fun i => hle _ (by simp [List.mem_ofFn])⟩
  simp only [List.mem_ofFn] at hm
  obtain ⟨i, hi⟩ := hm
  exact ⟨i, hi.symm⟩

/-- [range.zip.iterator]/19 `iter_move(i)`:
`tuple-transform(ranges::iter_move, i.current_)`. -/
def iterMove (st : ZipStore vs) (it : ZipIter vs) : Option (ZipRRef vs) :=
  optTuple fun i => (vs i).iterMove (st i) (it.current i)

/-- [range.zip.iterator]/21 `iter_swap(l, r)`: for every `i`, performs
`ranges::iter_swap(get<i>(l.current_), get<i>(r.current_))`. -/
def iterSwap (st : ZipStore vs) (l r : ZipIter vs) : ZipStore vs :=
  fun i => (vs i).swap (st i) (l.current i) (r.current i)

/-- [range.zip.iterator]/15 Both `operator+` overloads agree. -/
theorem plusRev_eq (it : ZipIter vs) (k : Int) : plusRev k it = plus it k := rfl

/-- [range.zip.iterator]/13 With *`all-bidirectional`*, equality is
componentwise equality of all underlying iterators. -/
theorem eq_bidi_iff (x y : ZipIter vs) :
    eq true x y = true ↔ ∀ i, (vs i).ieq (x.current i) (y.current i) = true := by
  simp [eq, allIdx_iff]

/-- [range.zip.iterator]/13 Without *`all-bidirectional`*, equality holds
iff there exists an `i` whose iterators compare equal. -/
theorem eq_nonbidi_iff (x y : ZipIter vs) :
    eq false x y = true ↔ ∃ i, (vs i).ieq (x.current i) (y.current i) = true := by
  simp [eq, anyIdx_iff]

/-- [range.zip.iterator]/6,12 `it[k]` is `*(it + k)`. -/
theorem index_eq_deref_plus (st : ZipStore vs) (it : ZipIter vs) (k : Int) :
    it.index st k = (it.plus k).deref st := rfl

end ZipIter

/-! ## [range.zip.sentinel] -/

/-- [range.zip.sentinel] The constrained members of
`zip_view::sentinel<Const>` (synopsis). -/
inductive ZipSentMember where
  | convertingCtor
  /-- `operator==(const iterator<OtherConst>&, const sentinel&)`. -/
  | eq (otherConst : Bool)
  /-- Both `operator-` overloads. -/
  | difference (otherConst : Bool)
  deriving Repr, DecidableEq

/-- [range.zip.sentinel] The *requires-clause* of each member of
`zip_view::sentinel<Const>`. -/
def zipSentMemberAvailable (c : Bool) (vs : List ViewTraits) : ZipSentMember → Bool
  | .convertingCtor => c && vs.all (·.sentConvertible)
  | .eq oc => vs.all (·.sentinelFor c oc)
  | .difference oc => vs.all (·.sizedSentinelFor c oc)

/-- [range.zip.sentinel] `zip_view::sentinel`: the exposition-only member
*`end_`*, a tuple of sentinels of the constituent views. -/
structure ZipSent {n : Nat} (vs : Fin n → Range) where
  /-- *`end_`*. -/
  end_ : (i : Fin n) → (vs i).Sent

/-- [range.zip.sentinel]/3 `operator==(x, y)` on the raw tuples: `true` iff
there exists `i` with `get<i>(x.current_) == get<i>(y.end_)`.  Stated for
arbitrary iterator and sentinel type packs so that it covers every
`OtherConst`. -/
def tupleSentEq {n : Nat} {I S : Fin n → Type} (eq : (i : Fin n) → I i → S i → Bool)
    (x : Tuple I) (y : Tuple S) : Bool := anyIdx n fun i => eq i (x i) (y i)

/-- [range.zip.sentinel]/4–5 `operator-(x, y)` on the raw tuples: the value
with the smallest absolute value among
*`DIST`*`(i)` = `D(get<i>(x.current_) - get<i>(y.end_))`. -/
def tupleSentDist {n : Nat} {I S : Fin n → Type} (d : (i : Fin n) → I i → S i → Int)
    (x : Tuple I) (y : Tuple S) : Int := smallestAbs (List.ofFn fun i => d i (x i) (y i))

namespace ZipSent
variable {n : Nat} {vs : Fin n → Range}

/-- [range.zip.sentinel]/1 `explicit sentinel(tuple<…> end)`: initializes
*`end_`* with `end`. -/
def ofEnd (e : (i : Fin n) → (vs i).Sent) : ZipSent vs := ⟨e⟩

/-- [range.zip.sentinel]/2 `sentinel(sentinel<!Const> i)`: initializes
*`end_`* with `std::move(i.end_)`; `conv i` is the implicit conversion
`sentinel_t<Views> → sentinel_t<const Views>`. -/
def convert {ws : Fin n → Range} (conv : (i : Fin n) → (vs i).Sent → (ws i).Sent)
    (s : ZipSent vs) : ZipSent ws := ⟨fun i => conv i (s.end_ i)⟩

/-- [range.zip.sentinel]/3 `operator==(x, y)`. -/
def eq (x : ZipIter vs) (y : ZipSent vs) : Bool :=
  tupleSentEq (fun i => (vs i).seq) x.current y.end_

/-- [range.zip.sentinel]/4 *`DIST`*`(i)`. -/
def DIST (x : ZipIter vs) (y : ZipSent vs) (i : Fin n) : Int :=
  (vs i).sdist (x.current i) (y.end_ i)

/-- [range.zip.sentinel]/5 `operator-(x, y)` (iterator minus sentinel). -/
def dist (x : ZipIter vs) (y : ZipSent vs) : Int :=
  tupleSentDist (fun i => (vs i).sdist) x.current y.end_

/-- [range.zip.sentinel]/6 `operator-(y, x)` (sentinel minus iterator):
equivalent to `return -(x - y);`. -/
def distRev (y : ZipSent vs) (x : ZipIter vs) : Int := -(dist x y)

/-- [range.zip.sentinel]/3 Characterization of sentinel equality. -/
theorem eq_iff (x : ZipIter vs) (y : ZipSent vs) :
    eq x y = true ↔ ∃ i, (vs i).seq (x.current i) (y.end_ i) = true := by
  simp [eq, tupleSentEq, anyIdx_iff]

/-- [range.zip.sentinel]/5 The returned value is one of the *`DIST`*`(i)`
and none has a smaller absolute value. -/
theorem dist_spec (hn : 0 < n) (x : ZipIter vs) (y : ZipSent vs) :
    (∃ i, dist x y = DIST x y i) ∧ ∀ i, (dist x y).natAbs ≤ (DIST x y i).natAbs := by
  have h : (List.ofFn fun i => (vs i).sdist (x.current i) (y.end_ i)) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨hm, hle⟩ := smallestAbs_spec h
  refine ⟨?_, fun i => hle _ (by simp [List.mem_ofFn, DIST])⟩
  simp only [List.mem_ofFn] at hm
  obtain ⟨i, hi⟩ := hm
  exact ⟨i, hi.symm⟩

/-- [range.zip.sentinel]/6 The two differences are opposite. -/
theorem distRev_add_dist (x : ZipIter vs) (y : ZipSent vs) : distRev y x + dist x y = 0 := by
  simp [distRev]; omega

end ZipSent

/-! ## [range.zip.view] `begin`, `end` and traversal -/

/-- [range.zip.view] The result of `end()`: a sentinel or an iterator. -/
inductive ZipEnd {n : Nat} (vs : Fin n → Range) where
  | sent (s : ZipSent vs)
  | iter (i : ZipIter vs)

namespace ZipView
variable {n : Nat}

/-- [range.zip.view] `begin()`:
`iterator<Const>(tuple-transform(ranges::begin, views_))`. -/
def begin (v : ZipView n) : ZipIter v.views := ⟨fun i => (v.views i).begin⟩

/-- [range.zip.view] `end()` for each of its three branches.  The third
branch needs `ranges::end` of every view to be an iterator
(`common_range`); it is `none` otherwise. -/
def end_ (v : ZipView n) : ZipEndKind → Option (ZipEnd v.views)
  | .sentinel => some (.sent ⟨fun i => (v.views i).end_⟩)
  | .beginPlusSize => some (.iter (v.begin.plus v.size))
  | .iteratorOfEnds => (optTuple fun i => (v.views i).endIter).map fun c => .iter ⟨c⟩

/-- [range.zip.view] `it == end()` for the selected branch of `end()`. -/
def atEnd (v : ZipView n) (k : ZipEndKind) (allBidi : Bool) (it : ZipIter v.views) : Bool :=
  match v.end_ k with
  | some (.sent s) => ZipSent.eq it s
  | some (.iter e) => ZipIter.eq allBidi it e
  | none => true

/-- The initial element state of all constituent views. -/
def initStore (v : ZipView n) : ZipStore v.views := fun i => (v.views i).init

/-- [range.zip.overview]/1 The sequence of tuples a `zip_view` produces
(a range-based `for` over it, [stmt.ranged]). -/
def toList (v : ZipView n) (k : ZipEndKind) (allBidi : Bool) (fuel : Nat) : List (ZipElem v.views) :=
  collect (v.atEnd k allBidi) (ZipIter.deref v.initStore) ZipIter.inc fuel v.begin

end ZipView

/-- [range.zip.view] The range properties of
*`maybe-const`*`<Const, zip_view<Views...>>` seen as a range, derived from
the synopsis (used by `zip_transform_view`, whose *`InnerView`* is a
`zip_view`).  `none` when the corresponding `begin` overload does not
exist. -/
def zipRangeTraits (vs : List ViewTraits) (c : Bool) : Option RangeTraits :=
  -- The iterator type obtained from a non-const `zip_view` is
  -- `iterator<false>` unless all views are simple, in which case only the
  -- const overload exists.
  let ic := c || vs.all (·.simple)
  match mcPack ic vs with
  | none => none
  | some rs => some
    { concept := zipIteratorConcept ic vs
      category := .input
      common := zipIsCommon rs
      sized := rs.all (·.sized)
      approxSized := rs.all (·.sized)
      iterEqComparable := rs.all (·.iterEqComparable)
      iterThreeWay := rs.all (·.isRandomAccess)
      iterSized := rs.all (·.iterSized)
      swappable := rs.all (·.swappable)
      nothrowIterMove := zipIterMoveNoexcept ic vs
      nothrowMoveRvalueRef := true
      nothrowIterSwap := zipIterSwapNoexcept ic vs }

/-- [range.zip.view] `zip_view<Views...>` as a view type. -/
def zipViewTraits (vs : List ViewTraits) : Option ViewTraits :=
  (zipRangeTraits vs false).map fun r =>
    { nonConst := r
      const := zipRangeTraits vs true
      simple := vs.all (·.simple)
      iterConvertible := vs.all (·.iterConvertible)
      sentConvertible := vs.all (·.sentConvertible)
      sentinelFor := fun c oc => vs.all (·.sentinelFor c oc)
      sizedSentinelFor := fun c oc => vs.all (·.sizedSentinelFor c oc) }

/-! ## Examples -/

/-- [range.zip.overview]/2 Example: `vector v = {1, 2}; list l = {'a', 'b',
'c'};`. -/
def exZipViews : Fin 2 → Range := fun i =>
  match i.val with
  | 0 => Range.ofList [1, 2]
  | _ => Range.ofList ['a', 'b', 'c']

/-- The view types of the example: `ref_view<vector<int>>`,
`ref_view<list<char>>`. -/
def exZipTraits : List ViewTraits := [.simpleOf vectorTraits, .simpleOf listTraits]

-- `zip_view<ref_view<vector>, ref_view<list>>` is not common (bidirectional,
-- not all random access), so `end()` returns a sentinel.
example : zipIsCommon [vectorTraits, listTraits] = false := by decide
example : zipEndKind [vectorTraits, listTraits] = .sentinel := by decide
example : zipIteratorConcept true exZipTraits = .bidirectional := by decide
example : zipIteratorCategory true exZipTraits = some .input := by decide
example : zipViewMembers exZipTraits =
    ⟨false, true, false, true, true, true⟩ := by decide
-- Two vectors: random access and sized, so `end()` is `begin() + size()`.
example : zipEndKind [vectorTraits, vectorTraits] = .beginPlusSize := by decide
example : zipIteratorConcept false [.simpleOf vectorTraits, .simpleOf vectorTraits] = .randomAccess := by
  decide

-- [range.zip.overview]/2 Example: iterating prints `(1, a) (2, b)`;
-- `z.front()` refers to the first elements of `v` and `l`.
#guard ((ZipView.ofViews exZipViews).toList .sentinel true 10).map
    (fun t => ((t 0 : Nat), (t 1 : Char))) == [(1, 'a'), (2, 'b')]
#guard (ZipView.ofViews exZipViews).size == 2
#guard ((ZipView.ofViews exZipViews).begin.deref (ZipView.ofViews exZipViews).initStore).map
    (fun t => ((t 0 : Nat), (t 1 : Char))) == some (1, 'a')

-- [range.zip.iterator]/18 the difference of smallest absolute value.
#guard smallestAbs [3, -2, 5] == -2
-- [range.zip.sentinel]/5: `begin() - end()` for the example is `-2`.
#guard ZipSent.dist (ZipView.ofViews exZipViews).begin ⟨fun i => (exZipViews i).end_⟩ == -2
#guard ZipSent.distRev ⟨fun i => (exZipViews i).end_⟩ (ZipView.ofViews exZipViews).begin == 2

end CppStd.Ranges.Part06

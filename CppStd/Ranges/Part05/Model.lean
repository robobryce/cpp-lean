import CppStd.Core

/-!
# Shared model for [range.concat], [range.counted], [range.common], [range.reverse],
[range.as.const], [range.elements] and [range.enumerate]

Two layers are used throughout the unit.

* **Type layer.** The range concepts that a range *type* models are recorded in
  `RangeFacts` (one `Bool` per concept of [range.concepts] and
  [iterator.concepts]) with the implications that hold between the concepts as
  fields. A view type is a `ViewType`: facts about `V` and about `const V`
  (the exposition-only `maybe-const<Const, T>` of [range.utility]).
* **Value layer.** A range *object* is modeled by `Under α`: its elements from
  `ranges::begin` to `ranges::end`; an iterator is an offset (`Nat`) from the
  begin position and the sentinel denotes the offset `elems.length`. The
  exposition-only concepts and the members of the view classes are functions on
  these models, and the properties the draft states or implies are theorems.
-/

namespace CppStd.Ranges.Part05

/-! ## Iterator tags ([iterator.concepts.general], [iterator.synopsis]) -/

/-- The `iterator_concept` / `iterator_category` tags. -/
inductive IteratorTag where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Ord, Inhabited

namespace IteratorTag

/-- Position of a tag in the derivation chain. -/
def rank : IteratorTag → Nat
  | .input => 0 | .forward => 1 | .bidirectional => 2 | .randomAccess => 3 | .contiguous => 4

/-- `derived_from<C, B>` for the tags of [iterator.synopsis]: `C` is `B` or is
derived from it. -/
inductive TagDerived : IteratorTag → IteratorTag → Prop where
  | refl (c : IteratorTag) : TagDerived c c
  | fw : TagDerived .forward .input
  | bd : TagDerived .bidirectional .forward
  | ra : TagDerived .randomAccess .bidirectional
  | co : TagDerived .contiguous .randomAccess
  | trans {a b c : IteratorTag} : TagDerived a b → TagDerived b c → TagDerived a c

/-- `derived_from<C, B>` is the comparison of ranks. -/
theorem tagDerived_iff {a b : IteratorTag} : TagDerived a b ↔ rank b ≤ rank a := by
  constructor
  · intro h
    induction h with
    | refl => simp [rank]
    | fw => simp [rank]
    | bd => simp [rank]
    | ra => simp [rank]
    | co => simp [rank]
    | trans _ _ ih₁ ih₂ => omega
  · intro h
    cases a <;> cases b <;> simp [rank] at h ⊢
    · exact TagDerived.refl _
    · exact TagDerived.trans TagDerived.fw (TagDerived.refl _)
    · exact TagDerived.refl _
    · exact TagDerived.trans (TagDerived.trans TagDerived.bd TagDerived.fw) (TagDerived.refl _)
    · exact TagDerived.trans TagDerived.bd (TagDerived.refl _)
    · exact TagDerived.refl _
    · exact TagDerived.trans (TagDerived.trans (TagDerived.trans TagDerived.ra TagDerived.bd)
        TagDerived.fw) (TagDerived.refl _)
    · exact TagDerived.trans (TagDerived.trans TagDerived.ra TagDerived.bd) (TagDerived.refl _)
    · exact TagDerived.trans TagDerived.ra (TagDerived.refl _)
    · exact TagDerived.refl _
    · exact TagDerived.trans (TagDerived.trans (TagDerived.trans (TagDerived.trans
        TagDerived.co TagDerived.ra) TagDerived.bd) TagDerived.fw) (TagDerived.refl _)
    · exact TagDerived.trans (TagDerived.trans (TagDerived.trans TagDerived.co TagDerived.ra)
        TagDerived.bd) (TagDerived.refl _)
    · exact TagDerived.trans (TagDerived.trans TagDerived.co TagDerived.ra) (TagDerived.refl _)
    · exact TagDerived.trans TagDerived.co (TagDerived.refl _)
    · exact TagDerived.refl _

/-- `derived_from<Derived, Base>` as a decision procedure. -/
def derivedFrom (c b : IteratorTag) : Bool := rank b ≤ rank c

theorem derivedFrom_iff {a b : IteratorTag} : derivedFrom a b = true ↔ TagDerived a b := by
  simp [derivedFrom, tagDerived_iff]

end IteratorTag

/-! ## Range concept facts ([range.concepts], [range.refinements], [range.utility]) -/

/-- The concepts a range type `R` models, as far as this unit uses them. The
fields starting with `h` record the implications between the concepts; they are
part of the model, so every `RangeFacts` is a consistent set of facts. -/
structure RangeFacts where
  /-- `range<R>` (equivalently, with `input` below, `input_range<R>`). -/
  range : Bool
  /-- `input_range<R>` ([range.range.input]). -/
  input : Bool
  /-- `forward_range<R>` ([range.range.forward]). -/
  forward : Bool
  /-- `bidirectional_range<R>` ([range.range.bidir]). -/
  bidirectional : Bool
  /-- `random_access_range<R>` ([range.range.random.access]). -/
  randomAccess : Bool
  /-- `contiguous_range<R>` ([range.range.contiguous]). -/
  contiguous : Bool
  /-- `common_range<R>` ([range.common], [range.range.common]). -/
  common : Bool
  /-- `sized_range<R>` ([range.sized]). -/
  sized : Bool
  /-- `approximately_sized_range<R>` ([range.approximately.sized]). -/
  approxSized : Bool
  /-- `constant_range<R>` ([range.constant]). -/
  constant : Bool
  /-- `input_range<R>` is `range<R>` with an input iterator. -/
  hi : input = true → range = true
  /-- [range.range.forward]: `forward_range` refines `input_range`. -/
  hf : forward = true → input = true
  /-- [range.range.bidir]: `bidirectional_range` refines `forward_range`. -/
  hb : bidirectional = true → forward = true
  /-- [range.range.random.access]: `random_access_range` refines `bidirectional_range`. -/
  hr : randomAccess = true → bidirectional = true
  /-- [range.range.contiguous]: `contiguous_range` refines `random_access_range`. -/
  hc : contiguous = true → randomAccess = true
  /-- [range.prim.size.hint]/2: where `ranges::size(E)` is valid so is
  `ranges::reserve_hint(E)`, so a sized range is approximately sized. -/
  hs : sized = true → approxSized = true
  deriving Repr, DecidableEq

namespace RangeFacts

/-- Facts of a type that models none of the range concepts. -/
def none : RangeFacts where
  range := false
  input := false
  forward := false
  bidirectional := false
  randomAccess := false
  contiguous := false
  common := false
  sized := false
  approxSized := false
  constant := false
  hi := fun h => absurd h (by simp)
  hf := fun h => absurd h (by simp)
  hb := fun h => absurd h (by simp)
  hr := fun h => absurd h (by simp)
  hc := fun h => absurd h (by simp)
  hs := fun h => absurd h (by simp)

/-- Facts of a list-backed range ([range.contiguous], [range.sized]): input,
forward, bidirectional, random access, contiguous, common, sized, approximately
sized. -/
def listOf (constant : Bool) : RangeFacts where
  range := true
  input := true
  forward := true
  bidirectional := true
  randomAccess := true
  contiguous := true
  common := true
  sized := true
  approxSized := true
  constant := constant
  hi := fun _ => rfl
  hf := fun _ => rfl
  hb := fun _ => rfl
  hr := fun _ => rfl
  hc := fun _ => rfl
  hs := fun _ => rfl

theorem contiguous_input (f : RangeFacts) (h : f.contiguous = true) : f.input = true :=
  f.hf (f.hb (f.hr (f.hc h)))

theorem randomAccess_forward (f : RangeFacts) (h : f.randomAccess = true) : f.forward = true :=
  f.hb (f.hr h)

theorem bidirectional_input (f : RangeFacts) (h : f.bidirectional = true) : f.input = true :=
  f.hf (f.hb h)

end RangeFacts

/-- A view type `V` ([range.view], [range.utility]) as the adaptors of this
unit see it: the facts about `V`, the facts about `const V` when `const V` is a
range, and whether `V` is a view. -/
structure ViewType where
  /-- Whether `V` models `view` ([range.view]). -/
  isView : Bool
  /-- Facts of `V` itself. -/
  self : RangeFacts
  /-- Facts of `const V`, if `range<const V>` holds. -/
  const : Option RangeFacts
  /-- `same_as<iterator_t<V>, iterator_t<const V>>`. -/
  sameIter : Bool
  /-- `same_as<sentinel_t<V>, sentinel_t<const V>>`. -/
  sameSent : Bool
  /-- Iterator types can only be the same if `const V` is a range. -/
  hsameIter : sameIter = true → const.isSome
  /-- Sentinel types can only be the same if `const V` is a range. -/
  hsameSent : sameSent = true → const.isSome
  /-- A view is a range. -/
  hisView : isView = true → self.input = true
  deriving Repr

namespace ViewType

/-- `maybe-const<Const, V>` ([range.utility]/2): the facts of `const V` if
`Const`, otherwise of `V`; `none` when `const V` is not a range. -/
def maybeConst (V : ViewType) (c : Bool) : Option RangeFacts :=
  if c then V.const else some V.self

/-- `concat-indirectly-readable` etc. only need `random_access_range<maybe-const<Const, V>>`:
`false` when `maybe-const<Const, V>` is not a range. -/
def randomAccessAt (V : ViewType) (c : Bool) : Bool :=
  match V.maybeConst c with
  | some f => f.randomAccess
  | none => false

/-- `bidirectional_range<maybe-const<Const, V>>`. -/
def bidirectionalAt (V : ViewType) (c : Bool) : Bool :=
  match V.maybeConst c with
  | some f => f.bidirectional
  | none => false

/-- `forward_range<maybe-const<Const, V>>`. -/
def forwardAt (V : ViewType) (c : Bool) : Bool :=
  match V.maybeConst c with
  | some f => f.forward
  | none => false

/-- `common_range<maybe-const<Const, V>>`. -/
def commonAt (V : ViewType) (c : Bool) : Bool :=
  match V.maybeConst c with
  | some f => f.common
  | none => false

/-- `sized_range<maybe-const<Const, V>>`. -/
def sizedAt (V : ViewType) (c : Bool) : Bool :=
  match V.maybeConst c with
  | some f => f.sized
  | none => false

/-- `approximately_sized_range<maybe-const<Const, V>>`. -/
def approxSizedAt (V : ViewType) (c : Bool) : Bool :=
  match V.maybeConst c with
  | some f => f.approxSized
  | none => false

/-- The exposition-only concept `simple-view<V>` ([range.utility]/1):
`view<V> && range<const V> && same_as<iterator_t<V>, iterator_t<const V>> &&
same_as<sentinel_t<V>, sentinel_t<const V>>`. -/
def simpleView (V : ViewType) : Bool :=
  V.isView && V.const.isSome && V.sameIter && V.sameSent

theorem simpleView_constRange (V : ViewType) (h : V.simpleView = true) : V.const.isSome := by
  simp only [simpleView, Bool.and_eq_true] at h
  exact h.1.1.2

theorem bidirectionalAt_of_randomAccess (V : ViewType) (c : Bool)
    (h : V.randomAccessAt c = true) : V.bidirectionalAt c = true := by
  unfold randomAccessAt at h
  unfold bidirectionalAt
  cases hc : V.maybeConst c with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some f => rw [hc] at h; exact f.hr h

theorem forwardAt_of_bidirectional (V : ViewType) (c : Bool)
    (h : V.bidirectionalAt c = true) : V.forwardAt c = true := by
  unfold bidirectionalAt at h
  unfold forwardAt
  cases hc : V.maybeConst c with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some f => rw [hc] at h; exact f.hb h

end ViewType

/-- `all-random-access<Const, Views...>` ([range.utility]/2): every
`maybe-const<Const, V>` models `random_access_range`. -/
def allRandomAccess (c : Bool) (vs : List ViewType) : Bool :=
  vs.all fun V => V.randomAccessAt c

/-- `all-bidirectional<Const, Views...>` ([range.utility]/2). -/
def allBidirectional (c : Bool) (vs : List ViewType) : Bool :=
  vs.all fun V => V.bidirectionalAt c

/-- `all-forward<Const, Views...>` ([range.utility]/2). -/
def allForward (c : Bool) (vs : List ViewType) : Bool :=
  vs.all fun V => V.forwardAt c

/-- `all-random-access<Const, Views...>` implies `all-bidirectional<Const, Views...>`,
since `random_access_range` refines `bidirectional_range`. -/
theorem allBidirectional_of_randomAccess {c : Bool} {vs : List ViewType}
    (h : allRandomAccess c vs = true) : allBidirectional c vs = true := by
  simp only [allRandomAccess, allBidirectional, List.all_eq_true] at h ⊢
  exact fun V hV => V.bidirectionalAt_of_randomAccess c (h V hV)

/-- `all-bidirectional<Const, Views...>` implies `all-forward<Const, Views...>`. -/
theorem allForward_of_bidirectional {c : Bool} {vs : List ViewType}
    (h : allBidirectional c vs = true) : allForward c vs = true := by
  simp only [allBidirectional, allForward, List.all_eq_true] at h ⊢
  exact fun V hV => V.forwardAt_of_bidirectional c (h V hV)

/-- A nonempty pack of views. -/
structure NonemptyViews where
  /-- The pack `Views...`. -/
  views : List ViewType
  /-- `sizeof...(Views) > 0`. -/
  nonempty : views ≠ []

/-- The pack `Fs` of a nonempty pack `Rs`: all elements except the last. -/
def NonemptyViews.init (p : NonemptyViews) : List ViewType := p.views.dropLast

theorem init_cons_singleton (p : NonemptyViews) (h : p.views = [v]) : p.init = [] := by
  simp [NonemptyViews.init, h]


/-! ## Value layer: range objects and iterators -/

/-- A range object whose element type is `α`: the elements from `ranges::begin`
to `ranges::end`. -/
structure Under (α : Type) where
  /-- The elements, in order. -/
  elems : List α
  deriving Repr, Inhabited

namespace Under

/-- `ranges::size` / `ranges::distance` of the range: the number of elements. -/
def size (u : Under α) : Nat := u.elems.length

/-- `*it` for an iterator at offset `p` (`none` when not dereferenceable). -/
def read (u : Under α) (p : Nat) : Option α := u.elems[p]?

/-- `ranges::reserve_hint` ([range.prim.size.hint]/2, first bullet): equal to
`ranges::size` for a range on which `ranges::size` is valid. -/
def reserveHint (u : Under α) : Nat := u.size

/-- `ranges::begin` -/
def begin (_u : Under α) : Nat := 0

/-- The offset denoted by `ranges::end` when the sentinel is an iterator. -/
def endPos (u : Under α) : Nat := u.size

/-- A read at an offset inside the range succeeds and yields the element. -/
theorem read_lt (u : Under α) {p : Nat} (h : p < u.size) : ∃ a, u.read p = some a := by
  refine ⟨u.elems[p], ?_⟩
  exact List.getElem?_eq_some_iff.2 ⟨h, rfl⟩

theorem read_eq (u : Under α) {p : Nat} (h : p < u.size) : u.read p = some u.elems[p] :=
  List.getElem?_eq_some_iff.2 ⟨h, rfl⟩

theorem read_ge (u : Under α) {p : Nat} (h : u.size ≤ p) : u.read p = none := by
  simp only [read, size] at h ⊢
  exact List.getElem?_eq_none h

end Under

/-- For a valid index `getD` yields the element. -/
theorem List.getD_eq_getElem {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l.getD i default = l[i] := by
  show l[i]?.getD default = l[i]
  rw [List.getElem?_eq_getElem h, Option.getD_some]

/-- Setting the `i`-th element of a list to its own value leaves the list
unchanged. -/
theorem List.set_getElem_self {α : Type} : ∀ (l : List α) (i : Nat) (h : i < l.length),
    l.set i l[i] = l
  | [], i, h => by simp at h
  | _ :: _, 0, _ => rfl
  | a :: as, i + 1, h => by
      rw [List.set, List.getElem_cons_succ a as i (by simpa using h)]
      exact congrArg _ (List.set_getElem_self as i (Nat.lt_of_succ_lt_succ h))

/-- The offset of view `n` in a list of views: the number of elements in views
`0..n-1`. -/
def offsetOfList (l : List (Under α)) (n : Nat) : Nat := (l.take n).map Under.size |>.sum

theorem offsetOfList_zero (l : List (Under α)) : offsetOfList l 0 = 0 := by
  simp [offsetOfList]

theorem offsetOfList_succ_cons (l : List (Under α)) (n : Nat) (u : Under α) :
    offsetOfList (u :: l) (n + 1) = u.size + offsetOfList l n := by
  simp only [offsetOfList, List.take_succ_cons, List.map_cons, List.sum_cons]

/-- The tuple `views_` of a `concat_view<Views...>` ([range.concat.view]) as a
range object: view number `n` has `sizeAt n` elements and its iterator at
offset `p` denotes `readAt n p`. -/
structure Pack (α : Type) where
  /-- One `Under α` per view; the pack is nonempty (`sizeof...(Views) > 0`). -/
  views : List (Under α)
  /-- `sizeof...(Views) > 0`. -/
  notEmpty : views ≠ []
  deriving Repr

namespace Pack

/-- `sizeof...(Views)`. -/
def count (P : Pack α) : Nat := P.views.length

theorem count_pos (P : Pack α) : 0 < P.count := by
  cases h : P.views with
  | nil => exact absurd h P.notEmpty
  | cons _ _ => simp [count, h]

/-- `ranges::distance(std::get<n>(views_))`, the size of view `n`; `0` for an
index outside the pack. -/
def sizeAt (P : Pack α) (n : Nat) : Nat :=
  match P.views[n]? with
  | some u => u.size
  | none => 0

/-- `*std::get<n>(it_)`: the element of view `n` at offset `p`. -/
def readAt (P : Pack α) (n p : Nat) : Option α :=
  match P.views[n]? with
  | some u => u.read p
  | none => none

/-- `ranges::reserve_hint(std::get<n>(views_))`. -/
def reserveHintAt (P : Pack α) (n : Nat) : Nat :=
  match P.views[n]? with
  | some u => u.reserveHint
  | none => 0

/-- The global offset of the first element of view `n`: the number of elements
in views `0..n-1`. -/
def offsetOf (P : Pack α) (n : Nat) : Nat := (P.views.take n).map Under.size |>.sum

theorem offsetOf_zero (P : Pack α) : P.offsetOf 0 = 0 := by simp [offsetOf]

theorem offsetOf_succ (P : Pack α) (n : Nat) :
    P.offsetOf (n + 1) = P.offsetOf n + P.sizeAt n := by
  simp only [offsetOf, sizeAt]
  rw [List.take_add_one, List.map_append, List.sum_append]
  cases P.views[n]? <;> simp

/-- `offsetOf` is monotone in the view index. -/
theorem offsetOf_mono (P : Pack α) (n : Nat) : P.offsetOf n ≤ P.offsetOf (n + 1) := by
  rw [offsetOf_succ]; omega

theorem sizeAt_eq (P : Pack α) (n : Nat) (h : n < P.count) :
    P.sizeAt n = P.views[n].size := by
  simp only [sizeAt]
  rw [List.getElem?_eq_getElem h]

theorem readAt_eq (P : Pack α) (n p : Nat) (h : n < P.count) :
    P.readAt n p = P.views[n].read p := by
  simp only [readAt]
  rw [List.getElem?_eq_getElem h]

theorem readAt_out (P : Pack α) (n : Nat) (h : P.count ≤ n) : P.readAt n = fun _ => none := by
  simp only [count] at h
  unfold readAt
  rw [List.getElem?_eq_none h]

theorem sizeAt_out (P : Pack α) (n : Nat) (h : P.count ≤ n) : P.sizeAt n = 0 := by
  simp only [count] at h
  unfold sizeAt
  rw [List.getElem?_eq_none h]

theorem offsetOf_le_of_le (P : Pack α) (j n : Nat) (h : j ≤ n) : P.offsetOf j ≤ P.offsetOf n := by
  induction n with
  | zero => have hj : j = 0 := Nat.le_zero.1 h; subst hj; simp [offsetOf_zero]
  | succ n ih =>
      by_cases hj : j = n + 1
      · subst hj; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (P.offsetOf_mono n)

/-- The global offset of an iterator of the concatenation at view `n`, offset
`p`. -/
def global (P : Pack α) (n p : Nat) : Nat := P.offsetOf n + p

theorem global_def (P : Pack α) (n p : Nat) : P.global n p = P.offsetOf n + p := rfl

/-- Moving from the begin of view `n + 1` back to the end of view `n` keeps the
global offset. -/
theorem global_succ (P : Pack α) (n : Nat) : P.global (n + 1) 0 = P.global n (P.sizeAt n) := by
  simp only [global_def, offsetOf_succ, Nat.add_zero]

/-- `size()` ([range.concat.view]/6): the sum of the sizes of all views. -/
def size (P : Pack α) : Nat := P.offsetOf P.count

/-- `reserve_hint()`: the sum of the reserve hints of all views. -/
def reserveHint (P : Pack α) : Nat := (P.views.map Under.reserveHint).sum

/-- The elements of the concatenation, in order. -/
def elems (P : Pack α) : List α := P.views.flatMap Under.elems

theorem size_eq_length (P : Pack α) : P.size = P.elems.length := by
  simp only [size, elems, offsetOf, count]
  rw [List.take_length]
  induction P.views with
  | nil => rfl
  | cons u vs ih => simp [List.flatMap, ih, Under.size, List.length_append]

/-- Search for the view containing global offset `g`, with fuel `m`: from
view `n` whose first element has global offset `off`. -/
def locateAux (P : Pack α) (g : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | m + 1, n, off =>
      if off + P.sizeAt n ≤ g then P.locateAux g m (n + 1) (off + P.sizeAt n)
      else some (n, g - off)

/-- The view and offset of the element at global offset `g`. -/
def locate (P : Pack α) (g : Nat) : Option (Nat × Nat) := P.locateAux g P.count 0 0

theorem locateAux_zero (P : Pack α) (g n off : Nat) : P.locateAux g 0 n off = none := rfl

theorem locateAux_succ (P : Pack α) (g m n off : Nat) :
    P.locateAux g (m + 1) n off =
      if off + P.sizeAt n ≤ g then P.locateAux g m (n + 1) (off + P.sizeAt n)
      else some (n, g - off) := rfl

/-- Reading the search from view `n` with the right offset finds the element of
view `n` when `g` lies in view `n`. -/
theorem locateAux_in (P : Pack α) {n p : Nat} (hn : n < P.count) (hp : p < P.sizeAt n)
    {g : Nat} (hg : g = P.offsetOf n + p) {m : Nat} (hm : n + m = P.count) :
    P.locateAux g m n (P.offsetOf n) = some (n, p) := by
  cases m with
  | zero => rw [Nat.add_zero] at hm; omega
  | succ m =>
      rw [locateAux_succ]
      rw [ite_eq_right (by omega)]
      simp [hg]

/-- The search from an earlier view `k` (`k + d = n`) reaches view `n` unchanged
when `g` lies in view `n`. -/
theorem locateAux_skip (P : Pack α) (n g : Nat) (hn : n < P.count)
    (hg : P.offsetOf n ≤ g) (glt : g < P.offsetOf n + P.sizeAt n) :
    ∀ (d k m off : Nat), k + d = n → off = P.offsetOf k →
      P.locateAux g (m + d) k off = P.locateAux g m n (P.offsetOf n) := by
  intro d
  induction d with
  | zero =>
      intro k m off hk hoff
      have hkn : k = n := by omega
      subst hkn
      rw [hoff]
      simp
  | succ d ih =>
      intro k m off hk hoff
      have hk1 : k + 1 + d = n := by omega
      have hmono : P.offsetOf (k + 1) ≤ P.offsetOf n := P.offsetOf_le_of_le _ _ (by omega)
      rw [show m + (d + 1) = (m + d) + 1 from rfl, locateAux_succ, hoff]
      have hle : P.offsetOf k + P.sizeAt k ≤ g := by
        rw [← P.offsetOf_succ]
        omega
      rw [ite_eq_left hle, ← P.offsetOf_succ k]
      exact ih (k + 1) m _ hk1 rfl

/-- The element at global offset `g` inside the concatenation is found in the
view that contains `g`. -/
theorem locate_eq (P : Pack α) {n p : Nat} (hn : n < P.count) (hp : p < P.sizeAt n) :
    P.locate (P.offsetOf n + p) = some (n, p) := by
  have hnle : n ≤ P.count := by omega
  unfold locate
  rw [← Nat.sub_add_cancel hnle]
  rw [P.locateAux_skip n (P.offsetOf n + p) hn (Nat.le_add_right _ p)
    (by omega) n 0 (P.count - n) 0 (Nat.zero_add n) P.offsetOf_zero]
  exact P.locateAux_in hn hp rfl (by omega)

/-- Every global offset inside the concatenation is found by the search. -/
theorem locateAux_lt (P : Pack α) : ∀ (m n off g : Nat), n + m = P.count →
    off = P.offsetOf n → off ≤ g → g < P.size →
    ∃ n' p', P.locateAux g m n off = some (n', p') := by
  intro m
  induction m with
  | zero =>
      intro n off g hnm hoff hge hg
      rw [Nat.add_zero] at hnm
      subst hnm
      simp only [hoff, size] at hge hg
      omega
  | succ m ih =>
      intro n off g hnm hoff hge hg
      rw [locateAux_succ]
      by_cases h : off + P.sizeAt n ≤ g
      · rw [ite_eq_left h]
        refine ih (n + 1) (off + P.sizeAt n) g (by omega) ?_ h (by omega)
        rw [hoff, P.offsetOf_succ]
      · rw [ite_eq_right h]
        exact ⟨n, g - off, rfl⟩

/-- A successful search yields a position inside a view of the pack. -/
theorem locate_lt (P : Pack α) (g : Nat) (hg : g < P.size) : ∃ n p, P.locate g = some (n, p) := by
  unfold locate
  exact P.locateAux_lt P.count 0 0 g (Nat.zero_add _) P.offsetOf_zero (Nat.zero_le _) hg

/-- Reading at global offset `g`: the element found by `locate`. -/
def elementAt (P : Pack α) (g : Nat) : Option α :=
  match P.locate g with
  | some (n, p) => P.readAt n p
  | none => none

/-- Reading at a position inside view `n` yields the element of the concatenation
at the corresponding global offset. -/
theorem elementAt_eq (P : Pack α) {n p : Nat} (hn : n < P.count) (hp : p < P.sizeAt n) :
    P.elementAt (P.offsetOf n + p) = P.readAt n p := by
  simp only [elementAt, P.locate_eq hn hp]

theorem offsetOf_eq_list (P : Pack α) (n : Nat) : P.offsetOf n = offsetOfList P.views n := rfl

end Pack

/-- The concatenation of a list of views is the concatenation of the views'
elements; reading at the global offset `k` of view `n`, offset `p`. -/
theorem getElem_flatMap (l : List (Under α)) (n p : Nat) (hn : n < l.length)
    (hp : p < l[n].elems.length) :
    (l.flatMap Under.elems)[offsetOfList l n + p]? = l[n].elems[p]? := by
  induction l generalizing n with
  | nil => simp at hn
  | cons u vs ih =>
      cases n with
      | zero =>
          have hp' : p < u.elems.length := hp
          simp only [offsetOfList, List.take, List.map_nil, List.sum_nil, Nat.zero_add]
          simp only [List.flatMap_cons, List.getElem?_append_left hp', List.getElem_cons_zero u vs hn]
      | succ n =>
          have hn' : n < vs.length := by simpa using hn
          have hp' : p < vs[n].elems.length := by
            rw [← List.getElem_cons_succ u vs n hn]; exact hp
          have hs : u.size = u.elems.length := rfl
          simp only [offsetOfList_succ_cons, List.flatMap_cons, List.getElem_cons_succ u vs n hn]
          rw [List.getElem?_append_right (by omega)]
          rw [show u.size + offsetOfList vs n + p - u.elems.length = offsetOfList vs n + p by omega]
          exact ih n hn' hp'

/-- The global offset of an element inside view `n` is inside the concatenation. -/
theorem Pack.global_lt_size (P : Pack α) {n p : Nat} (hn : n < P.count) (hp : p < P.sizeAt n) :
    P.global n p < P.size := by
  rw [global, size]
  have h1 : P.offsetOf n + p < P.offsetOf (n + 1) := by
    rw [P.offsetOf_succ n]; exact Nat.add_lt_add_left hp _
  have hnc : n + 1 ≤ P.count := Nat.succ_le_of_lt hn
  have h2 : P.offsetOf (n + 1) ≤ P.offsetOf P.count := P.offsetOf_le_of_le _ _ hnc
  exact Nat.lt_of_lt_of_le h1 h2

/-- The elements of the concatenation, enumerated by global offset, are the
elements of the view that contains the offset. -/
theorem Pack.elementAt_eq_elems (P : Pack α) {n p : Nat} (hn : n < P.count) (hp : p < P.sizeAt n) :
    P.elementAt (P.global n p) = some (P.elems.get ⟨P.global n p, by
      rw [← P.size_eq_length]; exact P.global_lt_size hn hp⟩) := by
  unfold global at *
  rw [P.elementAt_eq hn hp, P.readAt_eq n p hn]
  have hsize : p < P.views[n].elems.length := by
    rw [P.sizeAt_eq n hn] at hp; exact hp
  rw [Under.read_eq _ hsize]
  have h := getElem_flatMap P.views n p (by exact hn) hsize
  unfold elems at *
  unfold offsetOf at *
  have hidx : offsetOfList P.views n + p < (List.flatMap Under.elems P.views).length := by
    show offsetOfList P.views n + p < P.elems.length
    rw [← P.size_eq_length]
    show P.offsetOf n + p < P.size
    exact P.global_lt_size hn hp
  rw [← List.getElem?_eq_getElem hsize, ← h]
  exact List.getElem?_eq_getElem hidx
end CppStd.Ranges.Part05

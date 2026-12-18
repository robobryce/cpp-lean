import CppStd.Core

/-!
# Shared vocabulary for [range.join] … [range.split]

Minimal local models of entities owned by other subclauses that the four
adaptors of this unit are specified in terms of: iterator category tags,
the range refinement concepts, `non-propagating-cache`, type-level
expressions for the member typedefs and deduction guides, and the three
algorithms (`ranges::find`, `ranges::mismatch`, `ranges::search`) used by the
split views.

Dynamic model used throughout the unit: a range is a `List`; an iterator
into it is a position (`Nat`), with `0` for `ranges::begin` and the length for
`ranges::end`.  An operation whose C++ evaluation would violate a
precondition of an underlying operation (dereferencing an empty `optional`,
incrementing a past-the-end iterator, …) yields `none`.
-/

namespace CppStd.Ranges.Part04

/-! ## Undefined behavior -/

/-- [defns.undefined] Classification of the outcome of a modelled operation:
`none` stands for an evaluation with undefined behavior (a violated
precondition of some underlying library operation), `some _` for a defined
one. -/
def behaviorOf {α : Type} : Option α → BehaviorClass
  | some _ => .defined
  | none => .undefined

/-! ## Iterator tags ([std.iterator.tags]) -/

/-- [std.iterator.tags] The iterator category tag types
`input_iterator_tag` … `contiguous_iterator_tag`. -/
inductive IterTag where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq, Inhabited

/-- [std.iterator.tags] Position of a tag in the inheritance chain
`input_iterator_tag` ← `forward_iterator_tag` ← … -/
def IterTag.rank : IterTag → Nat
  | .input => 0 | .forward => 1 | .bidirectional => 2 | .randomAccess => 3 | .contiguous => 4

/-- [concept.derived] restricted to the tag hierarchy of [std.iterator.tags]:
`derived_from<a, b>`. -/
def IterTag.derivedFrom (a b : IterTag) : Bool := b.rank ≤ a.rank

/-- [std.iterator.tags] `derived_from` on tags is reflexive. -/
theorem IterTag.derivedFrom_refl (a : IterTag) : a.derivedFrom a = true := by
  simp [IterTag.derivedFrom]

/-- [std.iterator.tags] `derived_from` on tags is transitive. -/
theorem IterTag.derivedFrom_trans {a b c : IterTag}
    (h₁ : a.derivedFrom b = true) (h₂ : b.derivedFrom c = true) : a.derivedFrom c = true := by
  simp [IterTag.derivedFrom] at *; omega

/-! ## Range concepts ([range.range], [range.refinements]) -/

/-- [range.refinements] The properties of a range type `R` that the
specifications of this unit inspect. -/
structure RangeInfo where
  /-- The strongest of `input_range` … `contiguous_range` that `R` models. -/
  concept : IterTag
  /-- `iterator_traits<iterator_t<R>>::iterator_category` ([iterator.traits]),
  if that member exists. -/
  category : Option IterTag := none
  /-- `common_range<R>` ([range.refinements]). -/
  common : Bool := false
  /-- `sized_range<R>` ([range.sized]). -/
  sized : Bool := false
  /-- `is_reference_v<range_reference_t<R>>`. -/
  refIsReference : Bool := true
  /-- `copyable<iterator_t<R>>` ([concepts.object]). -/
  iterCopyable : Bool := true
  /-- *`has-arrow`*`<iterator_t<R>>` ([range.utility.helpers]). -/
  iterHasArrow : Bool := false
  /-- `equality_comparable<iterator_t<R>>` ([concept.equalitycomparable]). -/
  iterEqComparable : Bool := true
  /-- `indirectly_swappable<iterator_t<R>>` ([alg.req.ind.swap]). -/
  iterSwappable : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [range.refinements] `R` models the range concept corresponding to tag
`t` (`input_range`, `forward_range`, `bidirectional_range`, …). -/
def RangeInfo.models (r : RangeInfo) (t : IterTag) : Bool := t.rank ≤ r.concept.rank

/-- [range.refinements] `forward_range<R>`. -/
abbrev RangeInfo.forward (r : RangeInfo) : Bool := r.models .forward

/-- [range.refinements] `bidirectional_range<R>`. -/
abbrev RangeInfo.bidirectional (r : RangeInfo) : Bool := r.models .bidirectional

/-- [range.refinements] The range concepts subsume one another along the tag
hierarchy: a range modelling the concept for `t` models that for every
weaker tag. -/
theorem RangeInfo.models_mono {r : RangeInfo} {s t : IterTag}
    (h : r.models t = true) (hst : t.derivedFrom s = true) : r.models s = true := by
  simp [RangeInfo.models, IterTag.derivedFrom] at *; omega

/-- [range.join.with.view] The exposition-only concept
*`bidirectional-common`*`<R>` = `bidirectional_range<R> && common_range<R>`. -/
def RangeInfo.bidirectionalCommon (r : RangeInfo) : Bool := r.bidirectional && r.common

/-- [range.view], [range.utility.helpers] A view type `V` together with what
is known about `const V`. -/
structure ViewInfo where
  /-- The range properties of `V`. -/
  self : RangeInfo
  /-- The range properties of `const V`, or `none` if `const V` is not a
  range. -/
  const : Option RangeInfo := none
  /-- `view<V>` ([range.view]). -/
  isView : Bool := true
  /-- *`simple-view`*`<V>` ([range.utility.helpers]). -/
  simple : Bool := false
  /-- `default_initializable<V>` ([concept.default.init]). -/
  defaultInitializable : Bool := true
  /-- `copy_constructible<V>` ([concept.copyconstructible]). -/
  copyConstructible : Bool := true
  /-- `convertible_to<iterator_t<V>, iterator_t<const V>>`. -/
  iterConvertible : Bool := true
  /-- `convertible_to<sentinel_t<V>, sentinel_t<const V>>`. -/
  sentConvertible : Bool := true
  /-- `sentinel_for<sentinel_t<`*`maybe-const`*`<C, V>>,
  iterator_t<`*`maybe-const`*`<O, V>>>` as a function of `C` and `O`. -/
  sentinelFor : Bool → Bool → Bool := fun _ _ => true

/-- [range.utility.helpers] *`maybe-const`*`<Const, V>`: the range properties
of `const V` if `Const`, else of `V`. `none` if that type is not a range. -/
def ViewInfo.maybeConst (v : ViewInfo) (c : Bool) : Option RangeInfo :=
  if c then v.const else some v.self

/-- [range.nonprop.cache] The abstract state of
*`non-propagating-cache`*`<T>`: empty or holding a `T`. -/
abbrev NonPropagatingCache (α : Type) := Option α

/-- [range.nonprop.cache] *`emplace-deref`*`(i)`: store `*i` in the cache and
return a reference to the stored value. Here the caller supplies `*i`. -/
def NonPropagatingCache.emplaceDeref {α : Type} (_ : NonPropagatingCache α) (x : α) :
    NonPropagatingCache α × α := (some x, x)

/-! ## Type-level expressions -/

/-- [range.join.iterator]/3, [range.join.with.iterator]/3 Type constructors and type traits of other subclauses that the member
typedefs, class-template headers and deduction guides of this unit are
written in terms of. -/
inductive TyCtor where
  /-- [range.range] `iterator_t`. -/
  | iteratorT
  /-- [range.range] `sentinel_t`. -/
  | sentinelT
  /-- [range.range] `range_reference_t`. -/
  | rangeReferenceT
  /-- [range.range] `range_value_t`. -/
  | rangeValueT
  /-- [range.range] `range_difference_t`. -/
  | rangeDifferenceT
  /-- [readable.traits] `iter_value_t`. -/
  | iterValueT
  /-- [incrementable.traits] `iter_difference_t`. -/
  | iterDifferenceT
  /-- [iterator.synopsis] `iter_reference_t`. -/
  | iterReferenceT
  /-- [iterator.synopsis] `iter_rvalue_reference_t`. -/
  | iterRvalueReferenceT
  /-- [range.all] `views::all_t`. -/
  | allT
  /-- [range.single] `single_view`. -/
  | singleView
  /-- [meta.trans.cv] `remove_cv_t`. -/
  | removeCvT
  /-- [basic.type.qualifier] `const T`. -/
  | constQ
  /-- [dcl.type.decltype] `decltype((E))` of the subexpression of type/category `T`. -/
  | decltypeParen
  /-- [dcl.ref] forwarding reference `T&&`. -/
  | fwdRef
  /-- [range.subrange] `subrange`. -/
  | subrange
  /-- [meta.trans.other] `common_type_t`. -/
  | commonTypeT
  /-- [meta.trans.other] `common_reference_t`. -/
  | commonReferenceT
  /-- [range.join.view] `join_view`. -/
  | joinView
  /-- [range.join.with.view] `join_with_view`. -/
  | joinWithView
  /-- [range.lazy.split.view] `lazy_split_view`. -/
  | lazySplitView
  /-- [range.split.view] `split_view`. -/
  | splitView
  deriving Repr, DecidableEq

/-- [range.join.iterator]/3, [range.join.with.iterator]/3 Type-level expressions: template parameters and applications of the
constructors of `TyCtor` (used for typedef members and deduction guides). -/
inductive TyExpr where
  /-- A template parameter, by name. -/
  | param (name : String)
  | app1 (f : TyCtor) (a : TyExpr)
  | app2 (f : TyCtor) (a b : TyExpr)
  | app3 (f : TyCtor) (a b c : TyExpr)
  deriving Repr, DecidableEq

/-- [range.utility.helpers] *`maybe-const`*`<Const, T>` at the type level. -/
def TyExpr.maybeConst (c : Bool) (t : TyExpr) : TyExpr :=
  if c then .app1 .constQ t else t

/-- [temp.deduct.guide] A deduction guide `template<…> View(P₁, …) -> Result`. -/
structure DeductionGuide where
  /-- The class template being deduced. -/
  template : TyCtor
  /-- Whether the guide's template parameter `R` is constrained by a range
  concept (`some tag`), or unconstrained (`class R`). -/
  rConstraint : Option IterTag
  /-- Function parameter types of the guide. -/
  params : List TyExpr
  /-- The deduced specialization. -/
  result : TyExpr
  deriving Repr, DecidableEq

/-- [range.adaptor.object], [defns.expression.equivalent] The right-hand side
of "`views::x(E, …)` is expression-equivalent to …": construction of a view
from the subexpressions, either with explicit template arguments or by class
template argument deduction, with braces or parentheses. -/
structure AdaptorExpansion where
  /-- Number of subexpressions (`E`; `E` and `F`). -/
  arity : Nat
  /-- The class template constructed. -/
  template : TyCtor
  /-- Explicit template arguments, or `none` when CTAD is used. -/
  explicitArgs : Option (List TyExpr)
  /-- `true` for list-initialization `T{…}`, `false` for `T(…)`. -/
  braced : Bool
  deriving Repr, DecidableEq

/-! ## Algorithms used by the split views -/

section Algorithms
variable {α : Type} [BEq α]

/-- [alg.find] `ranges::find(first, last, value)` on positions of `l`:
the first position `j ≥ i` with `l[j] == x`, or `l.length`. -/
def findFrom (l : List α) (i : Nat) (x : α) : Nat :=
  i + (l.drop i).findIdx (· == x)

/-- [alg.mismatch] Length of the longest common prefix of two ranges under
`==`. -/
def commonPrefixLen : List α → List α → Nat
  | x :: xs, y :: ys => if x == y then commonPrefixLen xs ys + 1 else 0
  | _, _ => 0

/-- [alg.mismatch] `ranges::mismatch(first1, last1, first2, last2)`: the
pair of positions (in `l` from `i`, in `p` from `0`) of the first mismatch. -/
def mismatchFrom (l : List α) (i : Nat) (p : List α) : Nat × Nat :=
  let k := commonPrefixLen (l.drop i) p
  (i + k, k)

/-- [alg.search] Worker for `ranges::search`: first position at or after `j`
(the position of the head of the first argument) where `pat` occurs. -/
def searchGo (pat : List α) : List α → Nat → Nat × Nat
  | [], j => (j, j)
  | x :: xs, j =>
    if pat.isPrefixOf (x :: xs) then (j, j + pat.length) else searchGo pat xs (j + 1)

/-- [alg.search] `ranges::search(subrange(i, end(l)), pat)`: the subrange
`[b, e)` of the first occurrence of `pat` in `l` at or after `i`, or
`[end, end)` if there is none. -/
def searchFrom (l : List α) (i : Nat) (pat : List α) : Nat × Nat :=
  searchGo pat (l.drop i) i

end Algorithms

/-- [alg.find] `ranges::find` returns a position in `[i, last]`. -/
theorem findFrom_bounds {α : Type} [BEq α] (l : List α) (i : Nat) (x : α) (h : i ≤ l.length) :
    i ≤ findFrom l i x ∧ findFrom l i x ≤ l.length := by
  have := List.findIdx_le_length (p := (· == x)) (xs := l.drop i)
  simp [findFrom] at *; omega

/-- [alg.search] An occurrence of the pattern is no longer than the text it
occurs at the start of. -/
theorem isPrefixOf_length_le {α : Type} [BEq α] :
    ∀ (p l : List α), p.isPrefixOf l = true → p.length ≤ l.length
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [List.isPrefixOf] at h
  | a :: p, b :: l, h => by
    simp only [List.isPrefixOf, Bool.and_eq_true] at h
    have := isPrefixOf_length_le p l h.2
    simp; omega

/-- [alg.search] The result `[b, e)` of `ranges::search` satisfies
`j ≤ b ≤ e ≤ last`, and `e - b` is the pattern length or zero. -/
theorem searchGo_bounds {α : Type} [BEq α] (pat : List α) (l : List α) (j : Nat) :
    j ≤ (searchGo pat l j).1 ∧ (searchGo pat l j).1 ≤ (searchGo pat l j).2 ∧
    (searchGo pat l j).2 ≤ j + l.length := by
  induction l generalizing j with
  | nil => simp [searchGo]
  | cons x xs ih =>
    simp only [searchGo]
    split
    · rename_i h
      have := isPrefixOf_length_le _ _ h
      simp at *; omega
    · have := ih (j + 1); simp at *; omega

#guard findFrom "the quick".toList 0 ' ' == 3
#guard findFrom "the quick".toList 4 ' ' == 9
#guard mismatchFrom "abcabd".toList 3 "abc".toList == (5, 2)
#guard searchFrom "the quick brown".toList 4 "ck b".toList == (7, 11)
#guard searchFrom "abc".toList 1 "x".toList == (3, 3)
#guard searchFrom "abc".toList 1 ([] : List Char) == (1, 1)

/-! ## Reference semantics of splitting -/

/-- [range.lazy.split.overview]/1, [range.split.overview]/1 Worker for
`splitSpec` with a non-empty delimiter: scan the input; `acc` is the
(reversed) subrange collected so far, `skip` the number of delimiter
elements still to be skipped after a match. -/
def splitSpecGo {α : Type} [BEq α] (pat : List α) : List α → List α → Nat → List (List α)
  | [], acc, _ => [acc.reverse]
  | _ :: xs, acc, skip + 1 => splitSpecGo pat xs acc skip
  | x :: xs, acc, 0 =>
    if pat.isPrefixOf (x :: xs) then acc.reverse :: splitSpecGo pat xs [] (pat.length - 1)
    else splitSpecGo pat xs (x :: acc) 0

/-- [range.lazy.split.overview]/1, [range.split.overview]/1 "Splits the view
into subranges on the delimiter": the maximal subranges between successive
leftmost non-overlapping occurrences of the delimiter. An empty range has no
subranges; an empty delimiter separates every two adjacent elements. -/
def splitSpec {α : Type} [BEq α] (l pat : List α) : List (List α) :=
  if l.isEmpty then []
  else if pat.isEmpty then l.map ([·])
  else splitSpecGo pat l [] 0

#guard splitSpec "the quick brown fox".toList [' '] ==
  ["the", "quick", "brown", "fox"].map String.toList
#guard splitSpec "a--b-c--".toList "--".toList == ["a", "b-c", ""].map String.toList
#guard splitSpec "abc".toList [] == ["a", "b", "c"].map String.toList
#guard splitSpec ([] : List Char) [' '] == []
#guard splitSpec " ".toList [' '] == [[], []]

end CppStd.Ranges.Part04

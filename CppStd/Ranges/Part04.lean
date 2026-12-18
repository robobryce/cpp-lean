import CppStd.Ranges.Part04.Basic
import CppStd.Ranges.Part04.Join
import CppStd.Ranges.Part04.JoinProofs
import CppStd.Ranges.Part04.JoinWith
import CppStd.Ranges.Part04.LazySplit
import CppStd.Ranges.Part04.Split

/-!
# [range.join] – [range.split]: join, join-with, lazy-split and split views

Unit `ranges-04` (ranges.tex lines 6639–8590). The four views are
formalized in the helper modules:

* `Ranges.Part04.Basic` — shared vocabulary (range concept data, type
  expressions, `ranges::find`/`mismatch`/`search`, reference splitting);
* `Ranges.Part04.Join`, `Ranges.Part04.JoinProofs` — [range.join];
* `Ranges.Part04.JoinWith` — [range.join.with];
* `Ranges.Part04.LazySplit` — [range.lazy.split];
* `Ranges.Part04.Split` — [range.split].

This module relates the views to one another.
-/

namespace CppStd.Ranges.Part04

/-- [range.lazy.split.overview]/1, [range.split.overview]/1 `split_view` and
`lazy_split_view` (in every configuration its constraints permit) split a
given range on a given delimiter into the same subranges. -/
def splitViewsAgree {α : Type} [BEq α] (base pat : List α) : Bool :=
  (LazySplit.configsFor pat).all fun c =>
    LazySplit.toLists c (LazySplit.viewsLazySplit base pat) ==
      Split.toLists (Split.viewsSplit base pat)

/-- [range.join.with.overview]/1, [range.split.overview]/1 Joining the
subranges of `views::split(base, pat)` with `views::join_with(pat)` gives
back `base`: the delimiter removed between subranges is re-inserted. The
result is `none` if any step would have undefined behavior. -/
def splitThenJoinWith {α : Type} [BEq α] (base pat : List α) : Option (List α) :=
  (Split.toLists (Split.viewsSplit base pat)).bind fun parts =>
    JoinWith.toList ⟨true, true⟩ (JoinWith.viewsJoinWith parts pat)

/-- [range.join.overview]/1, [range.join.with.overview]/1 `join_with_view`
with an empty delimiter flattens exactly like `join_view`. -/
def joinWithEmptyAgrees {α : Type} [BEq α] (base : List (List α)) : Bool :=
  JoinWith.toList ⟨true, true⟩ (JoinWith.viewsJoinWith base []) ==
    Join.toList ⟨true, true⟩ (Join.viewsJoin base)

#guard splitViewsAgree "the quick brown fox".toList [' ']
#guard splitViewsAgree " a  b ".toList [' ']
#guard splitViewsAgree "abc".toList []
#guard splitViewsAgree "".toList []
#guard splitViewsAgree "a--b-c--".toList "--".toList
#guard splitViewsAgree "aaaa".toList "aa".toList

#guard splitThenJoinWith "the quick brown fox".toList [' '] == some "the quick brown fox".toList
#guard splitThenJoinWith " a  b ".toList [' '] == some " a  b ".toList
#guard splitThenJoinWith "a--b-c--".toList "--".toList == some "a--b-c--".toList
#guard splitThenJoinWith "abc".toList [] == some "abc".toList
#guard splitThenJoinWith "abc".toList "xyz".toList == some "abc".toList

#guard joinWithEmptyAgrees [[1, 2], [], [3], [], []]
#guard joinWithEmptyAgrees ([] : List (List Nat))
#guard joinWithEmptyAgrees (["hello", " ", "world", "!"].map String.toList)

/-- [range.join.overview]/1, [range.join.with.overview]/1 The reference
semantics of `join_with_view` with an empty delimiter is concatenation, the
semantics of `join_view` (`Join.toList_eq_flatten`). -/
theorem JoinWith.spec_nil {α : Type} (base : List (List α)) :
    JoinWith.spec base [] = base.flatten := by
  induction base with
  | nil => simp [JoinWith.spec]
  | cons r rest ih =>
    cases rest with
    | nil => simp [JoinWith.spec]
    | cons s rest' => simp [JoinWith.spec, ih]

/-- [range.join.with.overview]/1 The number of elements of a
`join_with_view`: all inner elements, plus one delimiter between each two
adjacent inner ranges. -/
theorem JoinWith.spec_length {α : Type} (base : List (List α)) (pat : List α) :
    (JoinWith.spec base pat).length =
      base.flatten.length + (base.length - 1) * pat.length := by
  induction base with
  | nil => simp [JoinWith.spec]
  | cons r rest ih =>
    cases rest with
    | nil => simp [JoinWith.spec]
    | cons s rest' =>
      simp only [JoinWith.spec, List.length_append, ih, List.flatten_cons, List.length_cons,
        Nat.add_sub_cancel]
      rw [Nat.add_mul]
      omega

end CppStd.Ranges.Part04

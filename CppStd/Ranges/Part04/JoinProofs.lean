import CppStd.Ranges.Part04.Join

/-!
# [range.join] Correctness of the join view

`join_view` "flattens a view of ranges into a view" ([range.join.overview]/1):
for every configuration (forward or not, *`ref-is-glvalue`* or not) the
iteration `[begin(), end())` is well-defined and yields the concatenation of
the inner ranges.
-/

namespace CppStd.Ranges.Part04
namespace Join

variable {α : Type}

/-- [range.join.iterator]/4,6 What *`satisfy`*'s loop establishes: either
every remaining inner range is empty and *`outer`* reaches the end, or it
stops at the first non-empty inner range `r` with *`inner_`* at its
beginning (and `r` cached when not *`ref-is-glvalue`*). -/
theorem satisfyGo_spec (refGl : Bool) (rs : List (List α)) (o : Nat) (i : Option Nat)
    (cache : Option (List α)) :
    ((satisfyGo refGl rs o i cache).1 = o + rs.length ∧ rs.flatten = []) ∨
    (∃ k r, rs[k]? = some r ∧ r ≠ [] ∧ (satisfyGo refGl rs o i cache).1 = o + k ∧
      (satisfyGo refGl rs o i cache).2.1 = some 0 ∧
      (refGl = false → (satisfyGo refGl rs o i cache).2.2 = some r) ∧
      rs.flatten = r ++ (rs.drop (k + 1)).flatten) := by
  induction rs generalizing o i cache with
  | nil => left; simp [satisfyGo]
  | cons r rest ih =>
    by_cases hr : r.isEmpty = true
    · have hr' : r = [] := by simpa using hr
      simp only [satisfyGo, hr, ite_true]
      rcases ih (o + 1) (some 0) (if refGl = true then cache else some r) with h | ⟨k, r', h1, h2, h3, h4, h5, h6⟩
      · left; refine ⟨by simp [h.1]; omega, by simp [hr', h.2]⟩
      · right; refine ⟨k + 1, r', by simpa using h1, h2, by rw [h3]; omega, h4, h5, ?_⟩
        simp [hr', h6]
    · right
      refine ⟨0, r, by simp, by simpa using hr, ?_, ?_, ?_, by simp⟩ <;>
        simp [satisfyGo, hr]
      intro h; simp [h]

/-- [range.join.sentinel]/3 The iterator is past the end: *`outer`*`()` equals `ranges::end(base_)`. -/
def AtEnd (c : Config) (base : List (List α)) (it : Iter) (v : View α) : Prop :=
  v.base = base ∧ it.attached = true ∧ outerGet c it v = some base.length

/-- [range.join.iterator]/6 The iterator denotes element `i` of inner range `o` of the base. -/
def Valid (c : Config) (base : List (List α)) (it : Iter) (v : View α) (o i : Nat) : Prop :=
  v.base = base ∧ it.attached = true ∧ outerGet c it v = some o ∧ it.inner = some i ∧
  o < base.length ∧ i < (base[o]?.getD []).length ∧ (c.refGl = false → v.inner = base[o]?)

/-- [range.join.iterator]/6 The iterator state is consistent and the elements from it to the end of
the view are `out`. -/
def Good (c : Config) (base : List (List α)) (it : Iter) (v : View α) (out : List α) : Prop :=
  (AtEnd c base it v ∧ out = []) ∨
  ∃ o i, Valid c base it v o i ∧
    out = (base[o]?.getD []).drop i ++ (base.drop (o + 1)).flatten

/-- [range.join.iterator]/6 *`satisfy`*`()` called with *`outer`*`()` at
position `o` succeeds and leaves the iterator at the first element of the
remaining inner ranges, or at the end if there is none. -/
theorem satisfy_good (c : Config) (base : List (List α)) (it : Iter) (v : View α) (o : Nat)
    (hb : v.base = base) (ha : it.attached = true) (ho : outerGet c it v = some o)
    (hle : o ≤ base.length) :
    ∃ r, satisfy c it v = some r ∧ Good c base r.1 r.2 (base.drop o).flatten := by
  subst hb
  have hs := satisfyGo_spec c.refGl (v.base.drop o) o it.inner v.inner
  refine ⟨_, by simp [satisfy, ha, ho, hle]; rfl, ?_⟩
  generalize satisfyGo c.refGl (v.base.drop o) o it.inner v.inner = res at hs
  obtain ⟨c1, c2⟩ := c
  rcases hs with ⟨h1, h2⟩ | ⟨k, r, h1, h2, h3, h4, h5, h6⟩
  · left
    refine ⟨⟨?_, ?_, ?_⟩, h2⟩
    · cases c1 <;> simp [outerSet]
    · cases c1 <;> simp [outerSet, ha]
    · have : o + (v.base.drop o).length = v.base.length := by simp; omega
      cases c1 <;> simp [outerSet, outerGet, h1] <;> omega
  · right
    have hk : v.base[o + k]? = some r := by simpa [List.getElem?_drop] using h1
    have hlt : o + k < v.base.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1; exact this
    refine ⟨o + k, 0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · cases c1 <;> simp [outerSet]
    · cases c1 <;> simp [outerSet, ha]
    · cases c1 <;> simp [outerSet, outerGet, h3]
    · cases c1 <;> simp [outerSet, h4]
    · exact hlt
    · simpa [hk, List.length_pos_iff] using h2
    · intro hc; simp at hc; subst hc
      cases c1 <;> simp [outerSet, hk, h5]
    · have : o + (k + 1) = o + k + 1 := by omega
      simp only [hk, h6, List.drop_drop, Option.getD_some, List.drop_zero, this]

/-- [range.join.view] `begin()` succeeds and denotes the first element of
the flattened sequence. -/
theorem begin_good (c : Config) (v : View α) :
    ∃ r, v.begin c = some r ∧ Good c v.base r.1 r.2 v.base.flatten := by
  unfold View.begin
  cases hc : c.fwd
  · have := satisfy_good c v.base { attached := true } { v with outer := some 0 } 0 rfl rfl
      (by simp [outerGet, hc]) (by omega)
    simpa [Iter.ctorParent] using this
  · have := satisfy_good c v.base { attached := true, outer := 0 } v 0 rfl rfl
      (by simp [outerGet, hc]) (by omega)
    simpa [Iter.ctorOuter] using this

/-- [range.join.iterator]/13, [range.join.sentinel]/3 From a consistent
state, the loop `for (; it != end; ++it)` is well-defined and produces
exactly the remaining elements. -/
theorem drain_good (c : Config) (base : List (List α)) :
    ∀ (fuel : Nat) (it : Iter) (v : View α) (out : List α),
      Good c base it v out → out.length ≤ fuel →
      drain c ⟨base.length⟩ fuel it v = some out := by
  intro fuel
  induction fuel with
  | zero =>
    intro it v out hg hl
    rcases hg with ⟨⟨_, _, h3⟩, rfl⟩ | ⟨o, i, ⟨_, _, _, _, h5, h6, _⟩, rfl⟩
    · simp [drain, eqSentinel, h3]
    · simp at hl; omega
  | succ f ih =>
    intro it v out hg hl
    rcases hg with ⟨⟨_, _, h3⟩, rfl⟩ | ⟨o, i, ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    · simp [drain, eqSentinel, h3]
    · subst h1
      obtain ⟨att, io, ii⟩ := it
      simp only at h2 h4
      subst h2 h4
      obtain ⟨r, hr⟩ : ∃ r, v.base[o]? = some r := ⟨_, List.getElem?_eq_getElem h5⟩
      simp only [hr, Option.getD_some] at h6 hl ⊢
      have hir : innerRange c ⟨true, io, some i⟩ v = some r := by
        unfold innerRange
        cases hc : c.refGl
        · simpa [hr] using h7 hc
        · simp [h3, hr]
      have hne : (o == v.base.length) = false := by simp; omega
      have hx : r[i]? = some r[i] := List.getElem?_eq_getElem h6
      have hdrop : r.drop i = r[i] :: r.drop (i + 1) := List.drop_eq_getElem_cons h6
      simp only [drain, eqSentinel, h3, Option.map_some, hne, deref, ite_true, hir, hx]
      by_cases hlast : i + 1 = r.length
      · -- last element of this inner range: `++outer(); satisfy();`
        have hog : outerGet c ⟨true, io, some (i + 1)⟩ v = some o := by
          cases hc : c.fwd <;> simp_all [outerGet]
        have hsat := satisfy_good c v.base
          (outerSet c (o + 1) ⟨true, io, some (i + 1)⟩ v).1
          (outerSet c (o + 1) ⟨true, io, some (i + 1)⟩ v).2 (o + 1)
          (by cases hc : c.fwd <;> simp [outerSet, hc])
          (by cases hc : c.fwd <;> simp [outerSet, hc])
          (by cases hc : c.fwd <;> simp [outerSet, outerGet, hc]) (by omega)
        obtain ⟨res, hres, hgood⟩ := hsat
        have hinc : incr c ⟨true, io, some i⟩ v = some res := by
          rw [incr]; simp only [ite_true, hir, h6]
          rw [if_pos hlast]; simp only [hog, h5, ite_true, hres]
        have hd : r.drop (i + 1) = [] := by simp [List.drop_eq_nil_iff]; omega
        rw [hdrop, hd] at hl ⊢
        simp only [hinc]
        rw [ih res.1 res.2 _ hgood (by simp at hl ⊢; omega)]
        simp
      · have hinc : incr c ⟨true, io, some i⟩ v = some (⟨true, io, some (i + 1)⟩, v) := by
          rw [incr]; simp only [ite_true, hir, h6]
          rw [if_neg hlast]
        have hgood : Good c v.base ⟨true, io, some (i + 1)⟩ v
            (r.drop (i + 1) ++ (v.base.drop (o + 1)).flatten) := by
          right
          refine ⟨o, i + 1, ⟨rfl, rfl, ?_, rfl, h5, ?_, h7⟩, ?_⟩
          · simpa only [outerGet] using h3
          · simp only [hr, Option.getD_some]; omega
          · simp only [hr, Option.getD_some]
        rw [hdrop] at hl ⊢
        simp only [hinc]
        rw [ih _ _ _ hgood (by simp at hl ⊢; omega)]
        rfl

/-- [range.join.overview]/1 **`join_view` flattens a view of ranges into a
view**: for every configuration, iterating `[begin(), end())` has defined
behavior and yields the concatenation of the inner ranges, whatever the
caches held before. -/
theorem toList_eq_flatten (c : Config) (v : View α) : toList c v = some v.base.flatten := by
  obtain ⟨r, hr, hg⟩ := begin_good c v
  simp only [toList, hr, Sentinel.ctor]
  exact drain_good c v.base _ _ _ _ hg (Nat.le_refl _)

/-- [range.join.overview]/1 Iterating a `join_view` never has undefined
behavior. -/
theorem toList_defined (c : Config) (v : View α) : behaviorOf (toList c v) = .defined := by
  rw [toList_eq_flatten]; rfl

/-- [range.join.view] In the common case `end()` returns an *`iterator`*
whose state is `outer_ == ranges::end(base_)` with an empty *`inner_`*; it
compares equal to the end sentinel. -/
theorem endIter_spec (v : View α) :
    v.endIter ⟨true, true⟩ = some (⟨true, v.base.length, none⟩, v) ∧
      eqSentinel ⟨true, true⟩ ⟨true, v.base.length, none⟩ v (Sentinel.ctor v) = some true := by
  simp [View.endIter, Iter.ctorOuter, satisfy, outerGet, satisfyGo, outerSet,
    eqSentinel, Sentinel.ctor]

end Join
end CppStd.Ranges.Part04

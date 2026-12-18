import CppStd.Ranges.Part07.ChunkFwd
import CppStd.Ranges.Part07.Slide
import CppStd.Ranges.Part07.ChunkBy

/-!
# The range adaptor objects `views::chunk`, `views::slide`, `views::chunk_by`
([range.chunk.overview]/2, [range.slide.overview]/2,
[range.chunk.by.overview]/2) and the deduction guides of the three views.
-/

namespace CppStd.Ranges.Part07

/-- [range.chunk.view.input], [range.chunk.view.fwd], [range.slide.view],
[range.chunk.by.view] synopses: the deduction guides
`X_view(R&&, ...) -> X_view<views::all_t<R>, ...>`: the view type argument
is `views::all_t<R>` ([range.all]), supplied as `allT`; further template
arguments (`Pred`) are deduced unchanged. -/
def deductionGuide (allT : ρ → ν) (R : ρ) (rest : τ) : ν × τ := (allT R, rest)

/-- [range.chunk.overview]/1 and the two class synopses: `chunk_view<V>`
names the primary template ([range.chunk.view.input]) when `V` models only
`input_range`, and the partial specialization ([range.chunk.view.fwd]) when
`V` models `forward_range`. -/
inductive AnyChunkView (α : Type) where
  | input (v : ChunkView α)
  | forward (v : FwdChunkView α)

/-- [range.chunk.overview]/2: `views::chunk(E, N)` is expression-equivalent
to `chunk_view(E, N)`; `V` describes `views::all_t<decltype((E))>`.  The
expression is ill-formed (`none`) when no `chunk_view` specialization's
constraints are satisfied. -/
def viewsChunk (V : ViewType) (E : List α) (N : Int) : Option (Checked (AnyChunkView α)) :=
  if FwdChunkView.classConstraint V then some ((FwdChunkView.ctor E N).map .forward)
  else if ChunkView.classConstraint V then some ((ChunkView.ctor E N).map .input)
  else none

/-- [range.chunk.overview]/2: `views::chunk` is a range adaptor object
([range.adaptor.object]): `views::chunk(N)` is a range adaptor closure
object with `E | views::chunk(N)` equivalent to `views::chunk(E, N)`. -/
def viewsChunkClosure (V : ViewType) (N : Int) :
    AdaptorClosure (List α) (Option (Checked (AnyChunkView α))) :=
  ⟨fun E => viewsChunk V E N⟩

/-- [range.adaptor.object]: `E | views::chunk(N)` is `views::chunk(E, N)`. -/
theorem pipe_viewsChunk (V : ViewType) (E : List α) (N : Int) :
    pipe E (viewsChunkClosure V N) = viewsChunk V E N := rfl

/-- [range.slide.overview]/2: `views::slide(E, N)` is expression-equivalent
to `slide_view(E, N)`; ill-formed (`none`) when the constraints of
`slide_view` ([range.slide.view]) are not satisfied. -/
def viewsSlide (V : ViewType) (E : List α) (N : Int) : Option (Checked (SlideView α)) :=
  if SlideView.classConstraint V then some (SlideView.ctor E N) else none

/-- [range.slide.overview]/2: `views::slide` is a range adaptor object:
`views::slide(N)` is a closure with `E | views::slide(N)` equivalent to
`views::slide(E, N)`. -/
def viewsSlideClosure (V : ViewType) (N : Int) :
    AdaptorClosure (List α) (Option (Checked (SlideView α))) :=
  ⟨fun E => viewsSlide V E N⟩

/-- [range.adaptor.object]: `E | views::slide(N)` is `views::slide(E, N)`. -/
theorem pipe_viewsSlide (V : ViewType) (E : List α) (N : Int) :
    pipe E (viewsSlideClosure V N) = viewsSlide V E N := rfl

/-- [range.chunk.by.overview]/2: `views::chunk_by(E, F)` is
expression-equivalent to `chunk_by_view(E, F)`; ill-formed (`none`) when the
constraints of `chunk_by_view` ([range.chunk.by.view]) are not satisfied. -/
def viewsChunkBy (T : ChunkByTypes) (E : List α) (F : α → α → Bool) : Option (ChunkByView α) :=
  if ChunkByView.classConstraint T then some (ChunkByView.ctor E F) else none

/-- [range.chunk.by.overview]/2: `views::chunk_by` is a range adaptor
object: `views::chunk_by(F)` is a closure with `E | views::chunk_by(F)`
equivalent to `views::chunk_by(E, F)`. -/
def viewsChunkByClosure (T : ChunkByTypes) (F : α → α → Bool) :
    AdaptorClosure (List α) (Option (ChunkByView α)) :=
  ⟨fun E => viewsChunkBy T E F⟩

/-- [range.adaptor.object]: `E | views::chunk_by(F)` is
`views::chunk_by(E, F)`. -/
theorem pipe_viewsChunkBy (T : ChunkByTypes) (E : List α) (F : α → α → Bool) :
    pipe E (viewsChunkByClosure T F) = viewsChunkBy T E F := rfl

/-- A `vector`-like view type (random access, common, sized, simple). -/
def vectorView : ViewType :=
  { self := SlideView.vectorConcepts, constSelf := some SlideView.vectorConcepts,
    simpleView := true, copyConstructible := true, iterConvertibleToConst := true,
    sentConvertibleToConst := true }

/-- An input-only view type such as `views::istream<int>`. -/
def istreamView : ViewType :=
  { self := { forward := false, bidirectional := false, randomAccess := false, common := false,
              sized := false, approximatelySized := false, sizedSentinel := false,
              sizedIter := false, threeWayComparableIter := false,
              indirectlySwappable := false },
    constSelf := none, simpleView := false, copyConstructible := true,
    iterConvertibleToConst := false, sentConvertibleToConst := false }

/-- [range.chunk.overview]/2: `views::chunk` over a vector selects the
forward specialization, over an input-only view the primary template;
`views::slide` over an input-only view is ill-formed. -/
example :
    (match pipe [1, 2, 3, 4, 5] (viewsChunkClosure vectorView 2) with
      | some (.ok (.forward v)) => v.base = [1, 2, 3, 4, 5] ∧ v.n = 2 | _ => False) ∧
    (match viewsChunk istreamView [1, 2, 3] 2 with
      | some (.ok (.input v)) => v.base = [1, 2, 3] ∧ v.n = 2 | _ => False) ∧
    (viewsSlide istreamView [1, 2, 3] 2).isNone ∧
    (viewsSlide vectorView [1, 2, 3] 2).isSome := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

end CppStd.Ranges.Part07

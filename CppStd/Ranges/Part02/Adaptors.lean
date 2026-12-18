import CppStd.Ranges.Part02.Common
import CppStd.Ranges.Part02.Factories

/-!
# [range.adaptors.general] General, [range.adaptor.object] Range adaptor objects
-/

namespace CppStd.Ranges.Part02

/-! ## [range.adaptors.general] -/

/-- [range.adaptors.general]/1: range adaptors are utilities that transform a
range into a view with custom behaviors; they can be chained to create
pipelines of range transformations that evaluate lazily as the resulting view
is iterated. -/
structure RangeAdaptor (R V : Type) where
  /-- The adaptor maps a range to a view. -/
  adapt : R → V
  /-- The transformation is lazy: it is evaluated as the view is iterated. -/
  lazy : Bool := true

/-- [range.adaptors.general]/2: range adaptors are declared in namespace
`std::ranges::views`. -/
theorem adaptors_in_namespace : viewsNamespace = "std::ranges::views" := rfl

/-- [range.adaptors.general]/3: the `|` operator is overloaded for creating
adaptor chain pipelines; the adaptors also support function call syntax with
equivalent semantics. -/
def pipe (r : R) (c : R → V) : V := c r

theorem pipe_eq_call (r : R) (c : R → V) : pipe r c = c r := rfl

/-! ### The example of [range.adaptors.general]/4 -/

/-- `ints | views::filter(even) | views::transform(square)`. -/
def examplePipeline (ints : List Int) : List Int :=
  (ints.filter (fun i => 0 == i % 2)).map (fun i => i * i)

/-- The loop prints `0 4 16`. -/
theorem examplePipeline_prints : examplePipeline [0, 1, 2, 3, 4, 5] = [0, 4, 16] := by
  decide

/-- `ranges::equal(ints | views::filter(even), views::filter(ints, even))`:
the pipeline and the call syntax are equivalent. -/
theorem examplePipeline_call_syntax (ints : List Int) :
    examplePipeline ints = pipe (pipe ints (fun xs => xs.filter (fun i => 0 == i % 2)))
      (fun xs => xs.map (fun i => i * i)) := rfl

theorem example_equal (ints : List Int) :
    ints.filter (fun i => 0 == i % 2) = pipe ints (fun xs => xs.filter (fun i => 0 == i % 2)) := rfl

/-! ## [range.adaptor.object] Range adaptor objects -/

/-- [range.adaptor.object]/1: a range adaptor closure object is a unary
function object that accepts a range argument. -/
structure RangeAdaptorClosure (R V : Type) where
  /-- The call `C(R)`. -/
  call : R → V

/-- [range.adaptor.object]/1: for a closure `C` and a range expression `R`,
`C(R)` and `R | C` are equivalent. -/
def pipeClosure (r : R) (c : RangeAdaptorClosure R V) : V := c.call r

theorem pipeClosure_eq_call (r : R) (c : RangeAdaptorClosure R V) :
    pipeClosure r c = c.call r := rfl

/-- [range.adaptor.object]/1: `C | D` produces another closure `E`, a perfect
forwarding call wrapper whose target object is `d` of type
`decay_t<decltype((D))>`, with one bound argument entity `c` of type
`decay_t<decltype((C))>`, and call pattern `d(c(arg))`. -/
structure ComposedClosure (R V W : Type) where
  /-- Target object `d`: the closure `D`. -/
  target : RangeAdaptorClosure V W
  /-- Bound argument entity `c`: the closure `C`. -/
  bound : RangeAdaptorClosure R V

/-- The call pattern `d(c(arg))` of `E = C | D`. -/
def ComposedClosure.call (e : ComposedClosure R V W) (arg : R) : W :=
  e.target.call (e.bound.call arg)

/-- [range.adaptor.object]/1: `C | D` is a range adaptor closure object. -/
def ComposedClosure.toClosure (e : ComposedClosure R V W) : RangeAdaptorClosure R W :=
  ⟨e.call⟩

theorem composed_apply (r : R) (c : RangeAdaptorClosure R V) (d : RangeAdaptorClosure V W) :
    (ComposedClosure.toClosure ⟨d, c⟩).call r = d.call (c.call r) := rfl

/-- `(R | C) | D` is `R | (C | D)`: the pipeline composes. -/
theorem pipe_pipe (r : R) (c : RangeAdaptorClosure R V) (d : RangeAdaptorClosure V W) :
    pipeClosure (pipeClosure r c) d = pipeClosure r (ComposedClosure.toClosure ⟨d, c⟩) := rfl

/-- [range.adaptor.object]/1: `C | D` is well-formed if and only if the
initializations of the state entities of `E` are all well-formed. -/
def composedWellFormed (targetInit boundInit : Bool) : Bool := targetInit && boundInit

/-- [range.adaptor.object]/2: given an object `t` of type `T` where `t` is a
unary function object accepting a range argument, `T` models
`derived_from<range_adaptor_closure<T>>`, `T` has no other base classes of
type `range_adaptor_closure<U>` for any other `U`, and `T` does not model
`range`, the implementation ensures `t` is a range adaptor closure object. -/
structure ClosureByBaseFacts (T : Type) where
  /-- `t` is a unary function object accepting a range argument. -/
  unaryRangeFunction : Bool
  /-- `T` models `derived_from<range_adaptor_closure<T>>`. -/
  derivedFromOwnClosure : Bool
  /-- `T` has no other base class `range_adaptor_closure<U>`, `U ≠ T`. -/
  noOtherClosureBase : Bool
  /-- `T` does not model `range`. -/
  notRange : Bool
  deriving Repr

/-- The implementation ensures such a `t` is a range adaptor closure object. -/
def ensuredClosure (f : ClosureByBaseFacts T) : Bool :=
  f.unaryRangeFunction && f.derivedFromOwnClosure && f.noOtherClosureBase && f.notRange

theorem ensuredClosure_iff (f : ClosureByBaseFacts T) :
    ensuredClosure f = true ↔
      ((f.unaryRangeFunction && f.derivedFromOwnClosure && f.noOtherClosureBase) &&
        f.notRange) = true := by
  simp [ensuredClosure, Bool.and_eq_true]

/-- [range.adaptor.object]/3: the template parameter `D` may be incomplete; but
if an expression of type `cv D` is used as an operand to `|`, `D` shall be
complete and model `derived_from<range_adaptor_closure<D>>`. -/
structure PipeOperandRequirement (D : Type) where
  /-- `D` is complete at the point of use. -/
  complete : Bool
  /-- `D` models `derived_from<range_adaptor_closure<D>>`. -/
  derivedFromClosure : Bool

/-- The requirement on an operand of `|`. -/
def pipeOperandRequirement (r : PipeOperandRequirement D) : CppStd.Requirement :=
  ⟨r.complete && r.derivedFromClosure, .illFormed⟩

/-- [range.adaptor.object]/3: the behavior of an expression involving an
operand of type `cv D` is undefined if overload resolution selects a
program-defined `operator|`. -/
def programDefinedPipe : CppStd.BehaviorClass := .undefined

/-- [range.adaptor.object]/4: the behavior is undefined if an expression of
type `cv U` is used as an operand of `|` and `U` has a base class
`range_adaptor_closure<T>` for some `T` other than `U`. -/
def foreignClosureBase : CppStd.BehaviorClass := .undefined

/-- [range.adaptor.object]/5: the behavior of a program that adds a
specialization for `range_adaptor_closure` is undefined. -/
def closureSpecialization : CppStd.BehaviorClass := .undefined

/-- [range.adaptor.object]/6: a range adaptor object is a customization point
object that accepts a `viewable_range` as its first argument and returns a
view. -/
structure RangeAdaptorObject (R V Args : Type) where
  /-- `adaptor(range, args...)`. -/
  apply : R → Args → V
  /-- The first argument models `viewable_range`. -/
  firstIsViewableRange : Bool := true
  /-- The result is a view. -/
  returnsView : Bool := true

/-- [range.adaptor.object]/7: if a range adaptor object accepts only one
argument, then it is a range adaptor closure object. -/
def RangeAdaptorObject.toClosure (a : RangeAdaptorObject R V Unit) :
    RangeAdaptorClosure R V := ⟨fun r => a.apply r ()⟩

/-- [range.adaptor.object]/8: if `adaptor` accepts more than one argument,
`adaptor(args...)` produces a range adaptor closure object `f` that is a
perfect forwarding call wrapper with bound argument entities `bound_args` of
types `decay_t<decltype((args))>...` and call pattern
`adaptor(arg, bound_args...)`. -/
structure PartialAdaptor (R V Args : Type) where
  /-- The bound arguments. -/
  boundArgs : Args
  /-- The adaptor object. -/
  adaptor : RangeAdaptorObject R V Args

/-- The closure `f = adaptor(args...)`. -/
def PartialAdaptor.toClosure (p : PartialAdaptor R V Args) : RangeAdaptorClosure R V :=
  ⟨fun arg => p.adaptor.apply arg p.boundArgs⟩

/-- The call pattern: `f(arg)` is `adaptor(arg, bound_args...)`. -/
theorem PartialAdaptor.call_pattern (p : PartialAdaptor R V Args) (arg : R) :
    (p.toClosure).call arg = p.adaptor.apply arg p.boundArgs := rfl

/-- Binding arguments to a multi-argument adaptor object yields the closure. -/
def RangeAdaptorObject.bind (a : RangeAdaptorObject R V Args) (args : Args) :
    RangeAdaptorClosure R V := (⟨args, a⟩ : PartialAdaptor R V Args).toClosure

theorem RangeAdaptorObject.bind_apply (a : RangeAdaptorObject R V Args) (args : Args) (r : R) :
    (a.bind args).call r = a.apply r args := rfl

end CppStd.Ranges.Part02

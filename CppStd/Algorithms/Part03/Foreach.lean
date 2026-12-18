import CppStd.Algorithms.Part03.Scan2

/-!
# [alg.foreach]: `for_each` and `for_each_n`

`ranges::for_each(first, last, f, proj)` applies `invoke(f, invoke(proj, *i))`
to every element of the range in order and returns `{last, std::move(f)}`;
the execution-policy overloads return `void`, and `for_each_n` applies the
function to the first `n` elements and returns `{first + n, std::move(f)}`.

A function object is modelled as a `Fun`: a function acting on an element and
on a carried state, together with that state, so that the function object
returned at the end is the one obtained after the applications (the draft's
`std::move(f)`), and the permission for `f` to modify objects through its
arguments is visible as a change of state. Results of `f` are discarded.
-/

namespace CppStd.Algorithms.Part03

/-- A function object: an application `f(*i)` acting on the element and the
state carried by the object, plus the state itself. -/
structure Fun (α β : Type) where
  /-- The application `invoke(f, *i)`, as a function of the element and of the
  state carried by the function object. -/
  apply : α → β → β
  /-- The state carried by the function object. -/
  state : β

/-- The ten overloads of the synopsis of [alg.foreach]: `std::for_each`
(sequential and with an execution policy), `ranges::for_each` (iterator pair,
range, and both with an execution policy) and `for_each_n` in the same five
forms. -/
def forEachOverloads : List Overload :=
  [ mkOverload2 "for_each" .std false .input false false false false,
    mkOverload2 "for_each" .std true .forward false false false false,
    mkOverload2 "for_each" .ranges false .input false false false true,
    mkOverload2 "for_each" .ranges false .input true false false true,
    mkOverload2 "for_each" .ranges true .randomAccess false false false true,
    mkOverload2 "for_each" .ranges true .randomAccess true false false true,
    mkOverload2 "for_each_n" .std false .input false false false false,
    mkOverload2 "for_each_n" .std true .forward false false false false,
    mkOverload2 "for_each_n" .ranges false .input false false false true,
    mkOverload2 "for_each_n" .ranges true .randomAccess false false false true ]

example : Overload.WellFormedAll forEachOverloads ∧ forEachOverloads.length = 10 ∧
    (forEachOverloads.map Overload.parallel) = [false, true, false, false, true, true,
      false, true, false, true] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.foreach]/1 (Expects): `Function` meets `Cpp17MoveConstructible`; it
need not meet `Cpp17CopyConstructible`. -/
def forEach_expects (C : Constructibility) (α β : Type) : Precondition where
  holds := C.moveConstructible (Fun α β)
  onViolation := .undefined

/-- [alg.foreach]/2 (Effects): applies `f` to the result of dereferencing every
iterator in `[first, last)`, in order; results are ignored, the carried state
is threaded through the applications. Returns the pair of the final function
object and the number of applications. -/
def forEach (f : Fun α β) (xs : List α) : Fun α β × Nat :=
  (⟨f.apply, List.foldl (fun s x => f.apply x s) f.state xs⟩, xs.length)

/-- [alg.foreach]/2: for an empty range the function object is unchanged. -/
theorem forEach_state_nil (f : Fun α β) : (forEach f []).1.state = f.state := rfl

/-- [alg.foreach]/2: for a non-empty range `f` is applied to `*first` and then
to the rest, in order (the note on mutable iterators: `f` may act on the
objects through the carried state). -/
theorem forEach_state_cons (f : Fun α β) (x : α) (xs : List α) :
    (forEach f (x :: xs)).1.state =
      (forEach (⟨f.apply, f.apply x f.state⟩) xs).1.state := by
  simp only [forEach, List.foldl_cons]

/-- [alg.foreach]/3 (Returns): `f`, i.e. the function object after its
applications. -/
theorem forEach_returns (f : Fun α β) (xs : List α) :
    (forEach f xs).1 = ⟨f.apply, List.foldl (fun s x => f.apply x s) f.state xs⟩ := rfl

/-- [alg.foreach]/4 (Complexity): applies `f` exactly `last - first` times. -/
theorem forEach_complexity (f : Fun α β) (xs : List α) : (forEach f xs).2 = xs.length := rfl

/-- Congruence of the threaded state: two function objects with the same
`apply` and the same state thread to the same state. -/
theorem foldl_congr (F G : α → β → β) (xs : List α) (s : β)
    (h : ∀ s x, F x s = G x s) :
    List.foldl (fun s x => F x s) s xs = List.foldl (fun s x => G x s) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [h, ih]

/-- [alg.foreach]/5 (Remarks): if `f` returns a result, the result is ignored;
only the state threaded through the applications is kept. -/
theorem forEach_ignores_results (f g : Fun α β) (xs : List α)
    (h : ∀ s x, f.apply x s = g.apply x s) (hs : f.state = g.state) :
    (forEach f xs).1.state = (forEach g xs).1.state := by
  simp only [forEach]
  rw [hs]
  exact foldl_congr f.apply g.apply xs g.state h

/-- [alg.foreach]/6 (Expects): `Function` meets `Cpp17CopyConstructible`. -/
def forEachParallel_expects (C : Constructibility) (α β : Type) : Precondition where
  holds := C.copyConstructible (Fun α β)
  onViolation := .undefined

/-- [alg.foreach]/7–10 (the execution-policy overload): applies `f` to every
element in `[first, last)` and returns `void`; implementations may not make
arbitrary copies of elements from the input sequence, and no copy of the
`Function` parameter is returned. Modelled as the number of applications
only. -/
def forEachParallel (_f : Fun α β) (xs : List α) : Nat :=
  xs.length

/-- [alg.foreach]/8 (Complexity): applies `f` exactly `last - first` times. -/
theorem forEachParallel_complexity (f : Fun α β) (xs : List α) :
    forEachParallel f xs = xs.length := rfl

/-- [alg.foreach]/15 (Remarks): the `ranges` overloads require `Fun` to model
`copy_constructible`. -/
def forEachRanges_expects (C : Constructibility) (α β γ : Type) : Precondition where
  holds := C.copyConstructible (Fun β γ)
  onViolation := .undefined

/-- [alg.foreach]/11–13 (`ranges::for_each`): calls `invoke(f, invoke(proj, *i))`
for every iterator in the range, in order; returns `{last, std::move(f)}` and
applies `f` and `proj` exactly `last - first` times. -/
def forEachRanges (f : Fun β γ) (proj : α → β) (xs : List α) : Fun β γ × Nat :=
  (⟨f.apply, List.foldl (fun s x => f.apply (proj x) s) f.state xs⟩, xs.length)

/-- [alg.foreach]/11: the carried state after the applications. -/
theorem forEachRanges_state (f : Fun β γ) (proj : α → β) (xs : List α) :
    (forEachRanges f proj xs).1.state =
      List.foldl (fun s x => f.apply (proj x) s) f.state xs := rfl

/-- [alg.foreach]/12 (Returns): `{last, std::move(f)}` — `last` is the position
`xs.length`. -/
theorem forEachRanges_returns (f : Fun β γ) (proj : α → β) (xs : List α) :
    (forEachRanges f proj xs).2 = xs.length := rfl

/-- [alg.foreach]/13 (Complexity): applies `f` and `proj` exactly `last - first`
times. -/
theorem forEachRanges_complexity (f : Fun β γ) (proj : α → β) (xs : List α) :
    (forEachRanges f proj xs).2 = xs.length := rfl

/-- [alg.foreach]/14 (Remarks): if `f` returns a result, the result is ignored. -/
theorem forEachRanges_ignores_results (f g : Fun β γ) (proj : α → β) (xs : List α)
    (h : ∀ s x, f.apply x s = g.apply x s) (hs : f.state = g.state) :
    (forEachRanges f proj xs).1.state = (forEachRanges g proj xs).1.state := by
  simp only [forEachRanges]
  rw [hs]
  exact foldl_congr (fun x s => f.apply (proj x) s) (fun x s => g.apply (proj x) s) xs g.state
    (fun s x => h s (proj x))

/-- [alg.foreach]/16–19 (the `ranges` execution-policy overloads): same
effects as `ranges::for_each`, returns `last`, applies `f` and `proj` exactly
`last - first` times; `f` may modify objects via its arguments and no copy of
the `Fun` parameter is returned. -/
def forEachRangesParallel (_f : Fun β γ) (_proj : α → β) (xs : List α) : Nat :=
  xs.length

/-- [alg.foreach]/17 (Returns): `last`. -/
theorem forEachRangesParallel_returns (f : Fun β γ) (proj : α → β) (xs : List α) :
    forEachRangesParallel f proj xs = xs.length := rfl

/-- [alg.foreach]/20 (Mandates): the type `Size` is convertible to an integral
type. -/
theorem forEachN_sizeIntegral (C : Conversions) (size : QualType)
    (h : (SizeIntegral C size).holds) : ∃ f : Fundamental, f.isIntegral = true ∧
      C.convertibleTo size (.unqual (.fundamental f)) := h

/-- [alg.foreach]/21 (Expects): `n >= 0` is `true` and `Function` meets
`Cpp17MoveConstructible`; it need not meet `Cpp17CopyConstructible`. -/
def forEachN_expects (C : Constructibility) (α β : Type) : Precondition where
  holds := C.moveConstructible (Fun α β)
  onViolation := .undefined

/-- [alg.foreach]/22–23 (`std::for_each_n`): applies `f` to the result of
dereferencing every iterator in `[first, first + n)`, in order, and returns
`{first + n, std::move(f)}`. The model assumes `n ≤ last - first`. -/
def forEachN (f : Fun α β) (xs : List α) (n : Nat) : Fun α β × Nat :=
  (⟨f.apply, List.foldl (fun s x => f.apply x s) f.state (xs.take n)⟩, n)

/-- [alg.foreach]/22: the carried state after the applications. -/
theorem forEachN_state (f : Fun α β) (xs : List α) (n : Nat) :
    (forEachN f xs n).1.state = List.foldl (fun s x => f.apply x s) f.state (xs.take n) := rfl

/-- [alg.foreach]/23 (Returns): `first + n`, the position `n`. -/
theorem forEachN_returns (f : Fun α β) (xs : List α) (n : Nat) : (forEachN f xs n).2 = n := rfl

/-- [alg.foreach]/22: exactly the first `n` elements are visited when the range
is long enough. -/
theorem forEachN_applies (f : Fun α β) (xs : List α) (n : Nat) (h : n ≤ xs.length) :
    (xs.take n).length = n := List.length_take_of_le h

/-- [alg.foreach]/24 (Remarks): if `f` returns a result, the result is ignored. -/
theorem forEachN_ignores_results (f g : Fun α β) (xs : List α) (n : Nat)
    (h : ∀ s x, f.apply x s = g.apply x s) (hs : f.state = g.state) :
    (forEachN f xs n).1.state = (forEachN g xs n).1.state := by
  simp only [forEachN]
  rw [hs]
  exact foldl_congr f.apply g.apply (xs.take n) g.state h

/-- [alg.foreach]/25–29 (the execution-policy overload of `for_each_n`):
`Function` meets `Cpp17CopyConstructible`; same effects and return, `f` is
applied exactly `n` times, no arbitrary copies of elements and no copy of
the `Fun` parameter returned. -/
def forEachNParallel_expects (C : Constructibility) (α β : Type) : Precondition where
  holds := C.copyConstructible (Fun α β)
  onViolation := .undefined

def forEachNParallel (_f : Fun α β) (_xs : List α) (n : Nat) : Nat := n

theorem forEachNParallel_returns (_f : Fun α β) (xs : List α) (n : Nat) :
    forEachNParallel f xs n = n := rfl

/-- [alg.foreach]/30–33 (`ranges::for_each_n`): expects `n >= 0`, calls
`invoke(f, invoke(proj, *i))` for every iterator in `[first, first + n)` in
order and returns `{first + n, std::move(f)}`. -/
def forEachNRanges (f : Fun β γ) (proj : α → β) (xs : List α) (n : Nat) : Fun β γ × Nat :=
  (⟨f.apply, List.foldl (fun s x => f.apply (proj x) s) f.state (xs.take n)⟩, n)

/-- [alg.foreach]/31: the carried state after the applications. -/
theorem forEachNRanges_state (f : Fun β γ) (proj : α → β) (xs : List α) (n : Nat) :
    (forEachNRanges f proj xs n).1.state =
      List.foldl (fun s x => f.apply (proj x) s) f.state (xs.take n) := rfl

/-- [alg.foreach]/32 (Returns): `{first + n, std::move(f)}`. -/
theorem forEachNRanges_returns (f : Fun β γ) (proj : α → β) (xs : List α) (n : Nat) :
    (forEachNRanges f proj xs n).2 = n := rfl

/-- [alg.foreach]/33 (Remarks): if `f` returns a result, the result is ignored. -/
theorem forEachNRanges_ignores_results (f g : Fun β γ) (proj : α → β) (xs : List α) (n : Nat)
    (h : ∀ s x, f.apply x s = g.apply x s) (hs : f.state = g.state) :
    (forEachNRanges f proj xs n).1.state = (forEachNRanges g proj xs n).1.state := by
  simp only [forEachNRanges]
  rw [hs]
  exact foldl_congr (fun x s => f.apply (proj x) s) (fun x s => g.apply (proj x) s) (xs.take n)
    g.state (fun s x => h s (proj x))

/-- [alg.foreach]/35–38 (the `ranges` execution-policy overload of
`for_each_n`): expects `n >= 0`, applies `invoke(f, invoke(proj, *i))` to the
first `n` elements and returns `first + n`; `f` may modify objects via its
arguments and no copy of the `Fun` parameter is returned. -/
def forEachNRangesParallel (_f : Fun β γ) (_proj : α → β) (xs : List α) (n : Nat) : Nat := n

theorem forEachNRangesParallel_returns (_f : Fun β γ) (_proj : α → β) (xs : List α) (n : Nat) :
    forEachNRangesParallel f proj xs n = n := rfl

end CppStd.Algorithms.Part03

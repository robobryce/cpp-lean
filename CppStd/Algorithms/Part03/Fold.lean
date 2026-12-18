import CppStd.Algorithms.Part03.Foreach

/-!
# [alg.fold]: `fold_left`, `fold_right` and friends

The six fold algorithms of the draft ([alg.fold], added by P2325R3) are
`ranges::fold_left`, `fold_left_first`, `fold_right`, `fold_right_last`,
`fold_left_with_iter` and `fold_left_first_with_iter`.

The exposition-only concepts `indirectly-binary-left-foldable<T, I, F>` and
`indirectly-binary-right-foldable<T, I, F>` constrain the function object `F`
to be invocable with `(U, iter_reference_t<I>)` (resp.
`(iter_reference_t<I>, U)`) with a result convertible to `U`. In the model the
folded function *is* a function of that type (`β → α → β` or `α → β → β`), so
the constraint is carried by the type; it is not stated as a separate
declaration (see the coverage record).
-/

namespace CppStd.Algorithms.Part03

/-! ## `fold_left_with_iter` and `fold_left` -/

/-- [alg.fold]/5 (`ranges::fold_left_with_iter`): the effects code
```
if (first == last)
  return {std::move(first), U(std::move(init))};
U accum = invoke(f, std::move(init), *first);
for (++first; first != last; ++first)
  accum = invoke(f, std::move(accum), *first);
return {std::move(first), std::move(accum)};
```
returns the pair `{last, value}`; the iterator `last` is modelled as the
position `xs.length`. -/
def foldLeftWithIter (f : β → α → β) (init : β) (xs : List α) : Nat × β :=
  (xs.length, List.foldl f init xs)

/-- `fold_left_with_iter` returns `last` as its iterator. -/
theorem foldLeftWithIter_iterator (f : β → α → β) (init : β) (xs : List α) :
    (foldLeftWithIter f init xs).1 = xs.length := rfl

/-- [alg.fold]/5: for an empty range the value is `U(std::move(init))`. -/
theorem foldLeftWithIter_nil (f : β → α → β) (init : β) :
    foldLeftWithIter f init [] = (0, init) := rfl

/-- [alg.fold]/5: for a non-empty range the loop performs
`invoke(f, accum, *first)` for each element in order. -/
theorem foldLeftWithIter_cons (f : β → α → β) (init : β) (x : α) (xs : List α) :
    foldLeftWithIter f init (x :: xs) =
      ((x :: xs).length, (foldLeftWithIter f (f init x) xs).2) := by
  simp only [foldLeftWithIter, List.foldl_cons]

/-- [alg.fold]/1 (`ranges::fold_left`): returns
`fold_left_with_iter(first, last, init, f).value`. -/
def foldLeft (f : β → α → β) (init : β) (xs : List α) : β :=
  (foldLeftWithIter f init xs).2

/-- [alg.fold]/1: the value is the left fold. -/
theorem foldLeft_eq (f : β → α → β) (init : β) (xs : List α) :
    foldLeft f init xs = List.foldl f init xs := rfl

theorem foldLeft_nil (f : β → α → β) (init : β) : foldLeft f init [] = init := rfl

theorem foldLeft_cons (f : β → α → β) (init : β) (x : α) (xs : List α) :
    foldLeft f init (x :: xs) = foldLeft f (f init x) xs := rfl

/-! ## `fold_left_first_with_iter` and `fold_left_first` -/

/-- [alg.fold]/6 (`ranges::fold_left_first_with_iter`): the effects code
```
if (first == last)
  return {std::move(first), optional<U>()};
optional<U> init(in_place, *first);
for (++first; first != last; ++first)
  *init = invoke(f, std::move(*init), *first);
return {std::move(first), std::move(init)};
```
-/
def foldLeftFirstWithIter : (α → α → α) → List α → Nat × Option α
  | _, [] => (0, none)
  | f, x :: xs => ((x :: xs).length, some (foldLeft f x xs))

/-- [alg.fold]/2 (`ranges::fold_left_first`): returns
`fold_left_first_with_iter(first, last, f).value`: `none` for an empty range
and the left fold of the remaining elements onto the first otherwise. -/
def foldLeftFirst : (α → α → α) → List α → Option α
  | _, [] => none
  | f, x :: xs => some (foldLeft f x xs)

/-- [alg.fold]/6: `fold_left_first_with_iter` returns `{last, none}` for an
empty range. -/
theorem foldLeftFirstWithIter_nil (f : α → α → α) :
    foldLeftFirstWithIter f [] = (0, none) := rfl

/-- [alg.fold]/6: for a non-empty range it returns `{last, some accum}` with
`accum` the fold of the elements after the first onto the first. -/
theorem foldLeftFirstWithIter_cons (f : α → α → α) (x : α) (xs : List α) :
    foldLeftFirstWithIter f (x :: xs) = ((x :: xs).length, some (foldLeft f x xs)) := rfl

/-- [alg.fold]/6: the iterator component is `last`. -/
theorem foldLeftFirstWithIter_iterator (f : α → α → α) (xs : List α) :
    (foldLeftFirstWithIter f xs).1 = xs.length := by cases xs <;> rfl

/-- [alg.fold]/2: `fold_left_first` is `none` for an empty range. -/
theorem foldLeftFirst_nil (f : α → α → α) : foldLeftFirst f [] = none := rfl

/-- [alg.fold]/2: for a non-empty range it folds the remaining elements onto
the first with `fold_left`. -/
theorem foldLeftFirst_cons (f : α → α → α) (x : α) (xs : List α) :
    foldLeftFirst f (x :: xs) = some (foldLeft f x xs) := rfl

/-- [alg.fold]/2: `fold_left_first(first, last, f)` equals
`fold_left_with_iter(first, last, *first, f).value` when the range is
non-empty. -/
theorem foldLeftFirst_eq_withIter (f : α → α → α) (x : α) (xs : List α) :
    foldLeftFirst f (x :: xs) = some (foldLeftWithIter f x xs).2 := rfl

/-! ## `fold_right` and `fold_right_last` -/

/-- [alg.fold]/3 (`ranges::fold_right`): the effects code
```
using U = decay_t<invoke_result_t<F&, iter_reference_t<I>, T>>;
if (first == last)
  return U(std::move(init));
I tail = ranges::next(first, last);
U accum = invoke(f, *--tail, std::move(init));
while (first != tail)
  accum = invoke(f, *--tail, std::move(accum));
return accum;
```
-/
def foldRight : (α → β → β) → β → List α → β
  | _, init, [] => init
  | f, init, x :: xs => f x (foldRight f init xs)

/-- [alg.fold]/3: `fold_right` returns `init` for an empty range. -/
theorem foldRight_nil (f : α → β → β) (init : β) : foldRight f init [] = init := rfl

/-- [alg.fold]/3: for a non-empty range `fold_right` satisfies the recursion
`invoke(f, *first, fold_right(first + 1, last, init))`. -/
theorem foldRight_cons (f : α → β → β) (init : β) (x : α) (xs : List α) :
    foldRight f init (x :: xs) = f x (foldRight f init xs) := rfl

/-- [alg.fold]/3: the effects code computes the same value as `List.foldr`. -/
theorem foldRight_eq_foldr (f : α → β → β) (init : β) (xs : List α) :
    foldRight f init xs = List.foldr f init xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [foldRight_cons, ih, List.foldr_cons]

/-- All but the last element of a list (`ranges::prev(next(first, last))`). -/
def butLast : List α → List α
  | [] => []
  | [_] => []
  | x :: y :: ys => x :: butLast (y :: ys)

theorem butLast_cons_cons (x y : α) (ys : List α) :
    butLast (x :: y :: ys) = x :: butLast (y :: ys) := rfl

theorem butLast_singleton (x : α) : butLast [x] = [] := rfl

/-- [alg.fold]/4 (`ranges::fold_right_last`): returns `none` for an empty range;
otherwise `fold_right(first, tail, *tail, f)` where `tail` is the last
element, i.e. the right fold of all but the last element with the last element
as the initial value. -/
def foldRightLast : (α → α → α) → List α → Option α
  | _, [] => none
  | _, [x] => some x
  | f, x :: y :: ys => (foldRightLast f (y :: ys)).map (fun acc => f x acc)

/-- [alg.fold]/4: `fold_right_last` is `none` for an empty range. -/
theorem foldRightLast_nil (f : α → α → α) : foldRightLast f [] = none := rfl

/-- [alg.fold]/4: for a non-empty range it is the right fold of the elements
before the last one with the last element as the initial value. -/
theorem foldRightLast_cons (f : α → α → α) (xs : List α) :
    foldRightLast f (x :: xs) =
      (List.getLast? (x :: xs)).map (fun l => foldRight f l (butLast (x :: xs))) := by
  induction xs generalizing x with
  | nil => simp [foldRightLast, butLast_singleton, foldRight_nil]
  | cons y ys ih =>
    simp only [foldRightLast]
    rw [ih]
    simp only [List.getLast?_cons_cons, butLast_cons_cons, foldRight_cons, Option.map_map]
    rfl

/-- [alg.fold]/4: on a single-element range the result is that element. -/
theorem foldRightLast_singleton (f : α → α → α) (x : α) :
    foldRightLast f [x] = some x := rfl

/-- [alg.fold]/4: `fold_right_last(first, last, f)` is
`fold_right(first, prev(last), *prev(last), f)` for a non-empty range:
the initial value is the last element and the folded range is `butLast`. -/
theorem foldRightLast_eq_foldRight (f : α → α → α) (xs : List α) (l : α)
    (h : List.getLast? xs = some l) :
    foldRightLast f xs = some (foldRight f l (butLast xs)) := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    rw [foldRightLast_cons, h]
    rfl

end CppStd.Algorithms.Part03

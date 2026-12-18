/-
Copyright (c) 2025

Formalization of [range.cartesian.iterator] for `CppStd.Ranges.Part08`:
heterogeneous tuples.
-/
import CppStd.Ranges.Part08.CartesianDigits

/-!
# Heterogeneous tuples of underlying iterators

[range.cartesian.iterator] stores `current_` as a
`tuple<iterator_t<maybe-const<Const, First>>, iterator_t<maybe-const<Const, Vs>>...>`,
a heterogeneous tuple: the `N`-th component has the type of the `N`-th
underlying range's iterator.  The executable model in `Cartesian.lean`
abstracts this tuple to a list of offsets (one `Int` per component).  This
file makes the heterogeneous tuple precise and proves that the abstraction is
faithful: component access and update commute with taking offsets, and the
exposition-only `next<N>()` written on heterogeneous tuples agrees with
`nextAt` on the offsets.
-/

namespace CppStd.Ranges.Part08

/-- The underlying iterator type of one range, with the data needed to
identify iterators with offsets: the offset of an iterator, the iterator at
an offset (`ranges::begin(r) + n`) and the size of the range. -/
structure OffsetType where
  /-- The iterator type. -/
  ty : Type
  /-- The offset of an iterator (`i - ranges::begin(r)`). -/
  offset : ty → Int
  /-- The iterator at an offset (`ranges::begin(r) + n`). -/
  atOffset : Int → ty
  /-- `ranges::size(r)`. -/
  size : Int
  /-- Iterators are identified with offsets: `ranges::begin(r) + n` has offset `n`. -/
  offset_atOffset : ∀ k, offset (atOffset k) = k

/-- The default element of `List OffsetType` used by `getD`. -/
def OffsetType.default : OffsetType := ⟨Int, fun x => x, fun x => x, 0, fun _ => rfl⟩

instance : Inhabited OffsetType := ⟨OffsetType.default⟩

/-- A tuple whose `N`-th component is an iterator of the range `ts[N]`. -/
inductive TupleT : List OffsetType → Type 1
  | nil : TupleT []
  | cons {ts₀ : OffsetType} {ts : List OffsetType} (a : ts₀.ty) (t : TupleT ts) : TupleT (ts₀ :: ts)

instance : Inhabited (TupleT []) := ⟨TupleT.nil⟩

/-- `std::get<N>(t)`: the `N`-th component of a heterogeneous tuple, with
its own type `(ts.getD N d).ty`. -/
def TupleT.get : (ts : List OffsetType) → TupleT ts → (N : Nat) → (ts.getD N OffsetType.default).ty
  | _, nil, _ => OffsetType.default.atOffset 0
  | _ :: _, cons a _, 0 => a
  | _ :: _, cons _ t, N + 1 => get _ t N

/-- `tuple-transform` of a single component: `t` with the `N`-th component
replaced by `v : ts[N].ty`. -/
def TupleT.set : (ts : List OffsetType) → TupleT ts → (N : Nat) →
    (ts.getD N OffsetType.default).ty → TupleT ts
  | _, nil, _, _ => nil
  | _ :: _, cons _ t, 0, v => cons v t
  | _ :: _, cons a t, N + 1, v => cons a (set _ t N v)

/-- The radices of a list of ranges: `ranges::size` of each of them. -/
def OffsetType.sizes : List OffsetType → List Int
  | [] => []
  | t :: ts => t.size :: sizes ts

/-- The offsets of the components of a heterogeneous tuple of iterators. -/
def TupleT.offsets : (ts : List OffsetType) → TupleT ts → List Int
  | _, nil => []
  | ts₀ :: _, cons a t => ts₀.offset a :: offsets _ t

/-- `ranges::size` of the `N`-th range. -/
theorem OffsetType.sizes_get : ∀ (ts : List OffsetType) (N : Nat),
    (OffsetType.sizes ts).getD N 0 = (ts.getD N OffsetType.default).size
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, N + 1 => sizes_get ts N

theorem TupleT.length_offsets : ∀ (_ts : List OffsetType) (_t : TupleT _ts), (offsets _ts _t).length = _ts.length
  | _, .nil => rfl
  | _ :: _, cons _ t => by simp only [offsets, List.length_cons, length_offsets _ t]

/-- Taking offsets commutes with component access. -/
theorem TupleT.offsets_get : ∀ (ts : List OffsetType) (t : TupleT ts) (N : Nat),
    (offsets ts t).getD N 0 = (ts.getD N OffsetType.default).offset (get ts t N)
  | _, nil, _ => rfl
  | _ :: _, .cons _ _, 0 => rfl
  | _ :: _, .cons _ t, N + 1 => offsets_get _ t N

/-- Taking offsets commutes with component update. -/
theorem TupleT.offsets_set : ∀ (ts : List OffsetType) (t : TupleT ts) (N : Nat)
    (v : (ts.getD N OffsetType.default).ty),
    offsets ts (set ts t N v) = (offsets ts t).set N ((ts.getD N OffsetType.default).offset v)
  | _, nil, _, _ => rfl
  | _ :: _, cons _ t, 0, _ => rfl
  | _ :: _, cons _ t, N + 1, v => by
    simp only [set, offsets, List.set_cons_succ]
    exact congrArg _ (offsets_set _ t N v)

/-- [range.cartesian.iterator]/4: `next<N>()` on a heterogeneous tuple: the
`N`-th component moves to the next element; when it reaches the end it is
reset to `begin` and `next<N - 1>()` is applied recursively. -/
def nextHT : (ts : List OffsetType) → TupleT ts → (N : Nat) → TupleT ts
  | ts, t, 0 =>
    match ts, t with
    | ts₀ :: _, TupleT.cons a t' => TupleT.set _ (TupleT.cons a t') 0 (ts₀.atOffset (ts₀.offset a + 1))
    | [], TupleT.nil => TupleT.nil
  | ts, t, N + 1 =>
    let r := ts.getD (N + 1) OffsetType.default
    let it := r.offset (TupleT.get _ t (N + 1)) + 1
    if it = r.size then nextHT ts (TupleT.set _ t (N + 1) (r.atOffset 0)) N
    else TupleT.set _ t (N + 1) (r.atOffset it)

/-- [range.cartesian.iterator]/4: the heterogeneous `next<N>()` is exactly the
homogeneous `nextAt` on offsets: the list-of-offsets abstraction of
`current_` loses nothing. -/
theorem nextHT_offsets : ∀ (N : Nat) (ts : List OffsetType) (t : TupleT ts),
    TupleT.offsets ts (nextHT ts t N)
      = CartesianIterator.nextAt (OffsetType.sizes ts) (TupleT.offsets ts t) N := by
  intro N
  induction N with
  | zero =>
    intro ts t
    cases ts with
    | nil => cases t; rfl
    | cons ts₀ ts =>
      cases t with
      | cons a t =>
        simp only [nextHT, TupleT.offsets, CartesianIterator.nextAt, TupleT.set, ts₀.offset_atOffset]
        rfl
  | succ N ih =>
    intro ts t
    rw [nextHT, CartesianIterator.nextAt]
    rw [TupleT.offsets_get, OffsetType.sizes_get]
    by_cases h : (ts.getD (N + 1) OffsetType.default).offset (TupleT.get ts t (N + 1)) + 1
      = (ts.getD (N + 1) OffsetType.default).size
    · simp only [h, ↓reduceIte]
      rw [ih, TupleT.offsets_set, (ts.getD (N + 1) OffsetType.default).offset_atOffset]
    · simp only [h, ↓reduceIte]
      rw [TupleT.offsets_set, (ts.getD (N + 1) OffsetType.default).offset_atOffset]

end CppStd.Ranges.Part08

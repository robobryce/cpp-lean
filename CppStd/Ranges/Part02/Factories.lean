import CppStd.Ranges.Part02.Common
import CppStd.Ranges.Part02.MoveWrap
import CppStd.Ranges.Part02.ViewInterface

/-!
# [range.factories] Range factories: `empty_view`, `single_view`, `iota_view`,
`repeat_view`, `basic_istream_view`
-/

namespace CppStd.Ranges.Part02

/-! ## [range.factories.general] -/

/-- [range.factories.general]/1: range factories are utilities to create a
view. -/
structure RangeFactory (V : Type) where
  /-- The factory produces a view, i.e. an object of a class derived from
  `view_interface` and modelling `view`. -/
  producesView : Bool := true
  deriving Repr

/-- [range.factories.general]/2: range factories are declared in namespace
`std::ranges::views`. -/
def viewsNamespace : String := "std::ranges::views"

/-- `views::empty`, `views::single`, `views::iota`, `views::indices`,
`views::repeat` and `views::istream` are the factories of this subclause. -/
def factoryNames : List String :=
  ["empty", "single", "iota", "indices", "repeat", "istream"]

/-- The qualified name of a factory. -/
def factoryQualified (n : String) : String := viewsNamespace ++ "::" ++ n

theorem factoryNames_in_namespace : ∀ n ∈ factoryNames,
    factoryQualified n = "std::ranges::views::" ++ n := by
  intro n hn
  simp only [factoryNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## [range.empty.overview], [range.empty.view]: Class template `empty_view` -/

/-- `is_object_v<T>` ([meta.unary.prop]): `T` is not a reference, function or
void type. -/
def IsObject (T : Type) : Prop := Nonempty (Inhabited T)

/-- `empty_view<T>` ([range.empty.view]/1): produces a view of no elements of
a particular type; all members are `static constexpr` and `noexcept`. -/
structure EmptyView (T : Type) where
  deriving Repr, DecidableEq, Inhabited

namespace EmptyView

variable (T : Type)

/-- `static constexpr T* begin() noexcept { return nullptr; }`. -/
def begin : Ptr T := Ptr.null T

/-- `static constexpr T* end() noexcept { return nullptr; }`. -/
def endOf : Ptr T := Ptr.null T

/-- `static constexpr T* data() noexcept { return nullptr; }`. -/
def data : Ptr T := Ptr.null T

/-- `static constexpr size_t size() noexcept { return 0; }`. -/
def size (_ : Type) : Nat := 0

/-- `static constexpr bool empty() noexcept { return true; }`. -/
def empty (_ : Type) : Bool := true

/-- [range.empty.overview]/1: the view has no elements. -/
theorem begin_eq_end : EmptyView.begin T = EmptyView.endOf T := rfl

/-- [range.empty.overview]/2 (example): `ranges::empty(e)` and `0 == e.size()`. -/
theorem example_members : EmptyView.empty T = true ∧ EmptyView.size T = 0 := ⟨rfl, rfl⟩

/-- `empty_view` models `contiguous_range`, `sized_range` and
`common_range`: `begin() == end()`, `size() == 0`, and the iterator and
sentinel have the same type. -/
theorem models : EmptyView.begin T = EmptyView.endOf T ∧ EmptyView.size T = 0 ∧
    EmptyView.data T = EmptyView.begin T := ⟨rfl, rfl, rfl⟩

end EmptyView

/-! ## [range.single.overview], [range.single.view]: Class template `single_view` -/

/-- `single_view<T>` ([range.single.view]/1): a view containing exactly one
element, held in a `movable-box<T>`. -/
structure SingleView (T : Type) where
  /-- `movable-box<T> value_;`. -/
  value : MovableBox T
  deriving Repr

namespace SingleView

/-- `single_view() requires default_initializable<T> = default;`: the box
contains a value-initialized `T`. -/
def defaultOf (t₀ : T) : SingleView T := ⟨MovableBox.defaultOf t₀⟩

/-- `constexpr explicit single_view(const T& t) requires copy_constructible<T>;`. -/
def ofCopy (t : T) : SingleView T := ⟨MovableBox.emplace t⟩

/-- `constexpr explicit single_view(T&& t);`. -/
def ofMove (t : T) : SingleView T := ⟨MovableBox.emplace t⟩

/-- `constexpr explicit single_view(in_place_t, Args&&... args);`. -/
def inPlace (t : T) : SingleView T := ⟨⟨some t⟩⟩

/-- `constexpr T* data() noexcept;` ([range.single.view]/8): a pointer to the
contained value, or `nullptr` when the box is empty (which happens only for a
default-constructed view of a non-default-initializable type, which is not
permitted). -/
def data (v : SingleView T) : Ptr T :=
  match v.value.value? with
  | none => Ptr.null T
  | some t => Ptr.obj 1 t

/-- `constexpr T* begin() noexcept;` ([range.single.view]/5) is equivalent to
`return data();`. -/
def begin (v : SingleView T) : Ptr T := data v

/-- `constexpr T* end() noexcept;` ([range.single.view]/6) is `data() + 1`. -/
def endOf (v : SingleView T) : Ptr T := (data v).add 1

/-- `data() + 1` is one past the single element: `begin() == data()` and `end()`
differs from `begin()` by exactly one position. -/
theorem begin_eq_data (v : SingleView T) : v.begin = data v := rfl

/-- [range.single.view]/8: `data()` points at the contained value. -/
theorem data_obj (v : SingleView T) (t : T) (h : v.value.value? = some t) :
    data v = Ptr.obj 1 t := by simp [data, h]

theorem endOf_eq_data_add_one (v : SingleView T) (t : T) (h : v.value.value? = some t) :
    Ptr.eq (endOf v) (Ptr.obj 2 t) = true ∧ Ptr.eq (begin v) (Ptr.obj 1 t) = true := by
  simp [endOf, begin, data, h, Ptr.obj, Ptr.eq]
  constructor <;> decide

/-- `static constexpr bool empty() noexcept { return false; }`. -/
def empty : Bool := false

/-- `static constexpr size_t size() noexcept { return 1; }`. -/
def size : Nat := 1

/-- [range.single.view]/4: the view always contains exactly one element. -/
theorem size_eq_one : SingleView.size = 1 := rfl

theorem not_empty : SingleView.empty = false := rfl

/-- [range.single.overview]/2: `views::single(E)` is expression-equivalent to
`single_view<decay_t<decltype((E))>>(E)`; the deduced type argument is the
decayed type of `E`, modelled by `decay`. -/
def viewsSingle (decay : E → T) (E : E) : SingleView T := SingleView.ofMove (decay E)

theorem viewsSingle_eq (decay : E → T) (E : E) :
    viewsSingle decay E = SingleView.ofMove (decay E) := rfl

/-- The element the view yields when iterated. -/
def toList (v : SingleView T) : List T := v.value.value?.toList

/-- Iteration from `begin()` to `end()` visits exactly the one element:
`data()` points to it and `end()` is `data() + 1`. -/
theorem begin_to_end (t : T) : Ptr.eq (SingleView.endOf (SingleView.ofMove t)) (Ptr.add (Ptr.obj 1 t) 1) = true
    ∧ Ptr.eq (SingleView.begin (SingleView.ofMove t)) (Ptr.obj 1 t) = true := by
  simp only [SingleView.ofMove, SingleView.begin, SingleView.endOf, SingleView.data,
    MovableBox.emplace, Ptr.eq]
  exact ⟨by simp, by simp⟩

theorem toList_of (t : T) : toList (SingleView.ofMove t) = [t] := rfl

/-- [range.single.overview]/3 (example): `for (int i : views::single(4)) cout << i;`
prints `4`. -/
example : toList (viewsSingle (fun (x : Int) => x.toNat) 4) = [4] := rfl

end SingleView

/-! ## [range.iota.overview], [range.iota.view], [range.iota.iterator], [range.iota.sentinel] -/

/-- [range.iota.overview]/1: `iota_view` generates a sequence of elements by
repeatedly incrementing an initial value. -/
structure IotaView (W : Type) (Bound : Type) where
  /-- `W value_ = W();`. -/
  value : W
  /-- `Bound bound_ = Bound();`. -/
  bound : Bound
  deriving Repr

/-- The exposition-only concept `decrementable` ([range.iota.view]/1):
`I` models it if `I` models `weakly_incrementable` and some object of type
`I` is decrementable from `++i` back to `i`. -/
structure DecrementableFacts (I : Type) where
  /-- `weakly_incrementable<I>`. -/
  weaklyIncrementable : Bool
  /-- `--i` is valid and returns `I&`, and `++(--i)` yields `i`. -/
  decrementsBack : Bool

/-- The exposition-only concept `advanceable` ([range.iota.view]/2). -/
structure AdvanceableFacts (I : Type) where
  /-- `decrementable<I>`. -/
  decrementable : Bool
  /-- `(a += n)` equals `b` and returns `a`. -/
  plusAssign : Bool
  /-- `(b -= n)` equals `a`. -/
  minusAssign : Bool
  /-- `D(b - a)` equals `n`. -/
  difference : Bool
  /-- `bool(a <= b)`. -/
  ordered : Bool

/-- `iterator_concept` of the `iota_view` iterator ([range.iota.iterator]/5). -/
inductive IteratorConcept where
  | randomAccess | bidirectional | forward | input
  deriving Repr, DecidableEq, Inhabited

/-- [range.iota.iterator]/5: the `iterator_concept` is chosen from the
strongest of the `advanceable`, `decrementable` and `incrementable`
requirements that `W` models. -/
def IotaView.iteratorConcept (advanceable decrementable incrementable : Bool) : IteratorConcept :=
  if advanceable then .randomAccess
  else if decrementable then .bidirectional
  else if incrementable then .forward
  else .input

theorem IotaView.iteratorConcept_advanceable (d i : Bool) :
    IotaView.iteratorConcept true d i = .randomAccess := by simp [IotaView.iteratorConcept]

theorem IotaView.iteratorConcept_input (a d : Bool) :
    IotaView.iteratorConcept a d false = (if a then .randomAccess else if d then .bidirectional else .input) := by
  unfold IotaView.iteratorConcept
  by_cases ha : a = true <;> by_cases hd : d = true <;> simp [ha, hd]

/-- The exposition-only `iterator` class of `iota_view`
([range.iota.iterator]/1): it holds the current value `value_` of type `W`. -/
structure IotaIterator (W : Type) where
  /-- `W value_;`. -/
  value : W
  deriving Repr, DecidableEq

namespace IotaIterator

variable [DecidableEq W]

/-- `constexpr explicit iterator(W value);` ([range.iota.iterator]/3):
initializes `value_` with `value`. -/
def of (w : W) : IotaIterator W := ⟨w⟩

/-- `iterator() requires default_initializable<W> = default;`: `value_` is
value-initialized. -/
def defaultOf (w₀ : W) : IotaIterator W := ⟨w₀⟩

/-- The difference type `IOTA-DIFF-T(W)` ([range.iota.view]/1). -/
inductive IotaDiffKind where
  /-- `W` is not an integral type, or `sizeof(iter_difference_t<W>) > sizeof(W)`:
  the type is `iter_difference_t<W>`. -/
  | iterDifference
  /-- A signed integer type of width greater than the width of `W`, if it exists. -/
  | widerSigned
  /-- Otherwise, an unspecified signed-integer-like type of width not less
  than the width of `W`. -/
  | unspecifiedSigned
  deriving Repr, DecidableEq

/-- [range.iota.view]/1: the selection of `IOTA-DIFF-T(W)` from the facts
about `W`: `isIntegral`, `diffWidth` is `sizeof(iter_difference_t<W>)` and
`width` is `sizeof(W)`. -/
def iotaDiffKind (isIntegral : Bool) (width diffWidth : Nat) (hasWiderSigned : Bool) :
    IotaDiffKind :=
  if !isIntegral || diffWidth > width then .iterDifference
  else if hasWiderSigned then .widerSigned
  else .unspecifiedSigned

theorem iotaDiffKind_not_integral (width diffWidth : Nat) (w : Bool) :
    iotaDiffKind false width diffWidth w = .iterDifference := by
  simp [iotaDiffKind]

theorem iotaDiffKind_wider (width diffWidth : Nat) (h : diffWidth ≤ width) :
    iotaDiffKind true width diffWidth true = .widerSigned := by
  simp [iotaDiffKind]; omega

theorem iotaDiffKind_unspecified (width diffWidth : Nat) (h : diffWidth ≤ width) :
    iotaDiffKind true width diffWidth false = .unspecifiedSigned := by
  simp [iotaDiffKind]; omega

/-- [range.iota.iterator]/1: `iterator_concept` is `random_access_iterator_tag`
if `W` models `advanceable`, else `bidirectional_iterator_tag` if `decrementable`,
else `forward_iterator_tag` if `incrementable`, else `input_iterator_tag`. -/
def iteratorConcept (advanceable decrementable incrementable : Bool) : IteratorConcept :=
  if advanceable then .randomAccess
  else if decrementable then .bidirectional
  else if incrementable then .forward
  else .input

theorem iteratorConcept_advanceable (d i : Bool) :
    iteratorConcept true d i = .randomAccess := by simp [iteratorConcept]

theorem iteratorConcept_decrementable (i : Bool) :
    iteratorConcept false true i = .bidirectional := by simp [iteratorConcept]

theorem iteratorConcept_incrementable : iteratorConcept false false true = .forward := by
  simp [iteratorConcept]

theorem iteratorConcept_input : iteratorConcept false false false = .input := by simp [iteratorConcept]

/-- `using iterator_category = input_iterator_tag;` is present only if `W`
models `incrementable` and `IOTA-DIFF-T(W)` is an integral type. -/
def hasInputCategory (incrementable diffIntegral : Bool) : Bool := incrementable && diffIntegral

/-- `constexpr W operator*() const noexcept;` ([range.iota.iterator]/4). -/
def deref (i : IotaIterator W) : W := i.value

/-- [range.iota.iterator]/2 (note): overloads for `iter_move` and `iter_swap`
are omitted intentionally, so `ranges::iter_move(i)` falls back to `*i`. -/
def iterMove (i : IotaIterator W) : W := i.value

omit [DecidableEq W] in theorem iterMove_eq_deref (i : IotaIterator W) : iterMove i = deref i := rfl

/-- `constexpr iterator& operator++();` ([range.iota.iterator]/5):
`++value_; return *this;`. -/
def inc [Add W] [One W] (i : IotaIterator W) : IotaIterator W := ⟨i.value + 1⟩

/-- `constexpr void operator++(int);` ([range.iota.iterator]/6): `++*this`. -/
def incPost [Add W] [One W] (i : IotaIterator W) : IotaIterator W := inc i

/-- `constexpr iterator operator++(int) requires incrementable<W> = default;`
([range.iota.iterator]/7): returns a copy of `*this` before the increment. -/
def incPostValue [Add W] [One W] (i : IotaIterator W) : IotaIterator W := ⟨i.value⟩

omit [DecidableEq W] in theorem incPostValue_old [Add W] [One W] (i : IotaIterator W) :
    incPostValue i = i := rfl

omit [DecidableEq W] in theorem incPostValue_then [Add W] [One W] (i : IotaIterator W) :
    inc i = inc (incPostValue i) := rfl

/-- `constexpr iterator& operator--() requires decrementable<W>;`
([range.iota.iterator]/8): `--value_; return *this;`. -/
def dec [Sub W] [One W] (i : IotaIterator W) : IotaIterator W := ⟨i.value - 1⟩

/-- `iterator operator--(int) = default;` ([range.iota.iterator]/9): returns the
old value. -/
def decPostValue [Sub W] [One W] (i : IotaIterator W) : IotaIterator W := ⟨i.value⟩

theorem dec_inc (i : IotaIterator Int) : dec (inc i) = i := by
  show ⟨i.value + 1 - 1⟩ = i
  congr 1; omega

theorem inc_dec (i : IotaIterator Int) : inc (dec i) = i := by
  show ⟨i.value - 1 + 1⟩ = i
  congr 1; omega

/-- [range.iota.iterator]/10: `operator+=(n)` is `value_ += static_cast<W>(n)`
when `W` is integer-like and `n` is non-negative, `value_ -= static_cast<W>(-n)`
when `W` is integer-like and `n` is negative, and `value_ += n` otherwise
(modelled for `W = Int`). -/
def addAssign (isIntegerLike : Bool) (i : IotaIterator Int) (n : Int) : IotaIterator Int :=
  if isIntegerLike && n < 0 then ⟨i.value - (-n)⟩ else ⟨i.value + n⟩

theorem addAssign_spec (b : Bool) (i : IotaIterator Int) (n : Int) :
    (addAssign b i n).value = i.value + n := by
  unfold addAssign
  by_cases h : b && n < 0
  · simp [h] <;> omega
  · simp [h] <;> omega

/-- [range.iota.iterator]/11: `operator-=(n)` is the mirror image of `+=`. -/
def subAssign (isIntegerLike : Bool) (i : IotaIterator Int) (n : Int) : IotaIterator Int :=
  if isIntegerLike && n < 0 then ⟨i.value + (-n)⟩ else ⟨i.value - n⟩

theorem subAssign_spec (b : Bool) (i : IotaIterator Int) (n : Int) :
    (subAssign b i n).value = i.value - n := by
  unfold subAssign
  by_cases h : b && n < 0
  · simp [h] <;> omega
  · simp [h] <;> omega

/-- [range.iota.iterator]/12: `constexpr W operator[](difference_type n) const`
returns `W(value_ + n)`. -/
def opIndex [Add W] (i : IotaIterator W) (n : W) : W := i.value + n

/-- [range.iota.iterator]/13: `operator==` returns `x.value_ == y.value_`. -/
def eq (x y : IotaIterator W) : Bool := x.value == y.value

theorem eq_iff (x y : IotaIterator W) : eq x y = true ↔ x.value = y.value := by
  simp [eq]

/-- [range.iota.iterator]/14: `operator<` returns `x.value_ < y.value_`. -/
def lt (x y : IotaIterator Int) : Bool := decide (x.value < y.value)

/-- [range.iota.iterator]/15: `operator>` returns `y < x`. -/
def gt (x y : IotaIterator Int) : Bool := lt y x

/-- [range.iota.iterator]/16: `operator<=` returns `!(y < x)`. -/
def le (x y : IotaIterator Int) : Bool := !(lt y x)

/-- [range.iota.iterator]/17: `operator>=` returns `!(x < y)`. -/
def ge (x y : IotaIterator Int) : Bool := !(lt x y)

theorem gt_eq (x y : IotaIterator Int) : gt x y = lt y x := rfl

theorem le_eq (x y : IotaIterator Int) : le x y = !(lt y x) := rfl

theorem ge_eq (x y : IotaIterator Int) : ge x y = !(lt x y) := rfl

/-- The ordering of `x` and `y` is the ordering of their values: `gt x y` holds
exactly when `x.value > y.value`, and likewise for `le` and `ge`. -/
theorem gt_iff (x y : IotaIterator Int) : gt x y = true ↔ y.value < x.value := by
  simp [gt, lt, decide_eq_true_eq]

theorem le_iff (x y : IotaIterator Int) : le x y = true ↔ x.value ≤ y.value := by
  simp [le, lt, decide_eq_false_iff_not]

theorem ge_iff (x y : IotaIterator Int) : ge x y = true ↔ y.value ≤ x.value := by
  simp [ge, lt, decide_eq_false_iff_not]

/-- [range.iota.iterator]/18: `operator<=>` returns `x.value_ <=> y.value_`. -/
def cmp (x y : IotaIterator Int) : Ordering := compare x.value y.value

theorem cmp_eq (x y : IotaIterator Int) : cmp x y = compare x.value y.value := rfl

/-- [range.iota.iterator]/19, /20: `operator+(iterator, n)` and
`operator+(n, iterator)` return `iterator{i.value_ + n}`. -/
def add [Add W] (i : IotaIterator W) (n : W) : IotaIterator W := ⟨i.value + n⟩

def addComm [Add W] (n : W) (i : IotaIterator W) : IotaIterator W := ⟨n + i.value⟩

/-- [range.iota.iterator]/21: `operator-(iterator, n)` returns
`iterator{i.value_ - n}`. -/
def sub [Sub W] (i : IotaIterator W) (n : W) : IotaIterator W := ⟨i.value - n⟩

theorem add_sub (i : IotaIterator Int) (n : Int) : sub (add i n) n = i := by
  show ⟨i.value + n - n⟩ = i
  congr 1; omega

/-- [range.iota.iterator]/22: `operator-(x, y)` returns `D(x.value_) - D(y.value_)`
when `W` is signed-integer-like; for unsigned-integer-like `W` it is
`-D(y.value_ - x.value_)` when `y.value_ > x.value_` and `D(x.value_ - y.value_)`
otherwise; and `x.value_ - y.value_` when `W` is not integer-like. In every
case the result is the mathematical difference. -/
def diff (isIntegerLike isSigned : Bool) (x y : IotaIterator Int) : Int :=
  if isIntegerLike then
    if isSigned then x.value - y.value
    else if y.value > x.value then -(y.value - x.value) else x.value - y.value
  else x.value - y.value

theorem diff_spec (a b : Bool) (x y : IotaIterator Int) : diff a b x y = x.value - y.value := by
  unfold diff
  all_goals try split
  all_goals try split
  all_goals omega

theorem diff_self (a b : Bool) (x : IotaIterator Int) : diff a b x x = 0 := by
  rw [diff_spec]; simp

/-- [range.iota.view]/5, /6 (`advanceable` semantics): for integers reachable
after `n` increments, `(a += n)` equals `b`, `I(a + n)` equals `(a += n)`,
`I(a + 0)` equals `a`, `(b -= n)` equals `a` and `D(b - a)` equals `n`. -/
theorem advanceable_int (a b : Int) (n : Int) (h : b = a + n) :
    (addAssign true ⟨a⟩ n).value = b ∧
      (add ⟨a⟩ n).value = (addAssign true ⟨a⟩ n).value ∧
      (add ⟨a⟩ 0).value = a ∧
      (subAssign true ⟨b⟩ n).value = a ∧
      diff true true ⟨b⟩ ⟨a⟩ = n := by
  simp [addAssign_spec, subAssign_spec, diff_spec, add, h]
  omega

/-- `bool(a <= b)` is `true` when `b` is reachable from `a`. -/
theorem advanceable_ordered (a b : Int) (h : 0 ≤ b - a) : le ⟨a⟩ ⟨b⟩ = true := by
  rw [le_iff]; simp; omega

end IotaIterator

/-- The exposition-only `sentinel` class of `iota_view`
([range.iota.sentinel]/1): it holds the bound `bound_` of type `Bound`. -/
structure IotaSentinel (Bound : Type) where
  /-- `Bound bound_;`. -/
  bound : Bound
  deriving Repr, DecidableEq

/-- [range.iota.sentinel]/3: `operator==(x, y)` returns `x.value_ == y.bound_`
(here for `Bound = W`). -/
def IotaIterator.eqSentinel [DecidableEq W] (x : IotaIterator W) (y : IotaSentinel W) : Bool :=
  x.value == y.bound

theorem IotaIterator.eqSentinel_iff [DecidableEq W] (x : IotaIterator W) (y : IotaSentinel W) :
    x.eqSentinel y = true ↔ x.value = y.bound := by simp [IotaIterator.eqSentinel]

/-- [range.iota.sentinel]/4: `operator-(x, y)` returns `D(x.value_ - y.bound_)`. -/
def IotaIterator.distToSentinel (x : IotaIterator Int) (y : IotaSentinel Int) : Int :=
  x.value - y.bound

/-- [range.iota.sentinel]/5: `operator-(x, y)` returns `-D(y.value_ - x.bound_)`. -/
def IotaSentinel.distToIterator (x : IotaSentinel Int) (y : IotaIterator Int) : Int :=
  -(y.value - x.bound)

theorem iota_dist_neg (x : IotaIterator Int) (y : IotaSentinel Int) :
    y.distToIterator x = -(x.distToSentinel y) := by
  simp [IotaIterator.distToSentinel, IotaSentinel.distToIterator]

/-- The elements produced by `iota_view(a, b)` for integers: `a, a+1, ..., b-1`
(the iterator is incremented until `value_ == bound_`). -/
def iotaListAux : Nat → Int → List Int
  | 0, _ => []
  | k + 1, a => a :: iotaListAux k (a + 1)

def iotaList (a b : Int) : List Int := iotaListAux (b - a).toNat a

theorem iotaList_one_ten : iotaList 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide

/-- [range.iota.overview]/3 (example): `views::iota(1, 10)` prints
`1 2 3 4 5 6 7 8 9`. -/
theorem iota_example : iotaList 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9] := iotaList_one_ten

theorem iotaListAux_length (k : Nat) (a : Int) : (iotaListAux k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [iotaListAux, ih (a + 1)]

/-- The number of elements is `bound - value` when non-negative. -/
theorem iotaList_length (a b : Int) : (iotaList a b).length = (b - a).toNat := by
  simp only [iotaList, iotaListAux_length]

/-! ### [range.iota.view]/2–/6: the exposition-only concepts -/

/-- [range.iota.view]/2: `decrementable<I>` is `incrementable<I> && requires(I i)
{ { --i } -> same_as<I&>; { i-- } -> same_as<I>; }`. -/
def decrementableConcept (incrementable preDec postDec : Bool) : Bool :=
  incrementable && preDec && postDec

/-- [range.iota.view]/3: an object is decrementable when it is in the domain of
both pre- and post-decrement. -/
def inDomainOfBoth (preDec postDec : Bool) : Bool := preDec && postDec

/-- [range.iota.view]/4: the semantics of `decrementable`: for equal `a`, `b`
that are decrementable, `addressof(--a) == addressof(a)`, `a-- == b`,
`((void)a--, a) == --b` and `++(--a) == b`; if they are also incrementable,
`--(++a) == b`. Modelled for the integer iterator: `a--` yields the old value
`b`, `(a--, a)` is `--b` and `++(--a)` equals `b`. -/
theorem decrementable_semantics (a b : IotaIterator Int) (h : a = b) :
    (IotaIterator.decPostValue a).value = b.value ∧
      (IotaIterator.inc (IotaIterator.dec a)).value = b.value ∧
      (IotaIterator.dec (IotaIterator.inc a)).value = b.value := by
  simp [IotaIterator.decPostValue, IotaIterator.dec, IotaIterator.inc, h]

/-- [range.iota.view]/5: `advanceable<I>` is `decrementable<I> && totally_ordered<I>`
plus a requires-expression validating `i += n`, `i -= n` returning `I&`, the
constructions `I(j + n)`, `I(n + j)`, `I(j - n)` and the convertibility of
`j - j` to `IOTA-DIFF-T(I)`. -/
def advanceableConcept (decrementable totallyOrdered reqs : Bool) : Bool :=
  decrementable && totallyOrdered && reqs

/-- [range.iota.view]/5: the requires-expression of `advanceable` holds when all
seven expressions are valid. -/
def advanceableRequires (addAssign subAssign jPlusN nPlusJ jMinusN jMinusJ : Bool) : Bool :=
  addAssign && subAssign && jPlusN && nPlusJ && jMinusN && jMinusJ

/-- [range.iota.view]/6: the semantics of `advanceable`: with `b` reachable from
`a` after `n` increments, `(a += n) == b`, `I(a + n) == (a += n)`,
`I(a + D(0)) == a`, `(b += -n) == a`, `(b -= n) == a`, `I(b - n) == (b -= n)`,
`D(b - a) == n`, `D(a - b) == D(-n)` and `bool(a <= b)`. -/
theorem advanceable_semantics (a b : Int) (n : Int) (h : b = a + n) (hn : 0 ≤ n) :
    (IotaIterator.addAssign true ⟨a⟩ n).value = b ∧
      (IotaIterator.add ⟨a⟩ n).value = (IotaIterator.addAssign true ⟨a⟩ n).value ∧
      (IotaIterator.add ⟨a⟩ 0).value = a ∧
      (IotaIterator.addAssign true ⟨b⟩ (-n)).value = a ∧
      (IotaIterator.subAssign true ⟨b⟩ n).value = a ∧
      (IotaIterator.sub ⟨b⟩ n).value = (IotaIterator.subAssign true ⟨b⟩ n).value ∧
      IotaIterator.diff true true ⟨b⟩ ⟨a⟩ = n ∧
      IotaIterator.diff true true ⟨a⟩ ⟨b⟩ = -n ∧
      IotaIterator.le ⟨a⟩ ⟨b⟩ = true := by
  simp [IotaIterator.addAssign_spec, IotaIterator.subAssign_spec, IotaIterator.diff_spec,
    IotaIterator.add, IotaIterator.sub, IotaIterator.le_iff]
  omega

/-! ### [range.iota.view]/7–/17: the class template -/

/-- The `last` argument of `iota_view(first, last)` is an `iterator` when
`same_as<W, Bound>`, `Bound` itself when `Bound` is `unreachable_sentinel_t`,
and a `sentinel` otherwise ([range.iota.view]/11). -/
inductive IotaEnd (W Bound : Type) where
  /-- `Bound` is `unreachable_sentinel_t`. -/
  | unbounded
  /-- `Bound` is a type reachable-from comparable with `W`. -/
  | bounded (bound : Bound)
  deriving Repr

/-- [range.iota.view]/10: `iota_view(first, last)` is `iota_view(first.value_,
last.value_)` when `same_as<W, Bound>`, `iota_view(first.value_, last)` when
`Bound` is `unreachable_sentinel_t`, and `iota_view(first.value_, last.bound_)`
otherwise. -/
def ofIterLast (first : IotaIterator W) (last : IotaEnd W Bound) (unreachable : Bound) : IotaView W Bound :=
  match last with
  | .unbounded => ⟨first.value, unreachable⟩
  | .bounded b => ⟨first.value, b⟩

/-- [range.iota.view]/13: `end()` returns `unreachable_sentinel` when `Bound`
is `unreachable_sentinel_t`, otherwise `sentinel{bound_}`. -/
def endKind (isUnreachable : Bool) (v : IotaView W Bound) : IotaEnd W Bound :=
  if isUnreachable then .unbounded else .bounded v.bound

theorem endKind_bounded (v : IotaView W Bound) : endKind false v = .bounded v.bound := by
  simp [endKind]

theorem endKind_unbounded (v : IotaView W Bound) : endKind true v = .unbounded := by
  simp [endKind]

namespace IotaView

/-- [range.iota.view]/7: `constexpr iota_view() requires default_initializable<W> = default;`. -/
def defaultOf (w : W) (b : Bound) : IotaView W Bound := ⟨w, b⟩

/-- [range.iota.view]/8, /9: `constexpr explicit iota_view(W value)`: `bound_`
is value-initialized (`unreachable_sentinel_t` by default); /10, /11: the
`(value, bound)` constructor has the precondition that `bound` is reachable
from `value`, i.e. `value <= bound` when `W` and `Bound` are totally ordered. -/
def of (w : W) (b : Bound) : IotaView W Bound := ⟨w, b⟩

/-- [range.iota.view]/12: `constexpr auto begin()`: `iterator{value_}`. -/
def begin [DecidableEq W] (v : IotaView W Bound) : IotaIterator W := IotaIterator.of v.value

/-- The `sentinel{bound_}` produced by `end()` in the bounded case. -/
def endOf (v : IotaView W Bound) : IotaSentinel Bound := ⟨v.bound⟩

/-- [range.iota.view]/14: `constexpr iterator end() const requires same_as<W, Bound>;`
returns `iterator{bound_}`. -/
def endCommon (v : IotaView W W) [DecidableEq W] : IotaIterator W := IotaIterator.of v.bound

/-- [range.iota.view]/15: `constexpr bool empty() const;` returns `value_ == bound_`. -/
def empty [DecidableEq W] (v : IotaView W W) : Bool := v.value == v.bound

theorem empty_iff (v : IotaView W W) [DecidableEq W] : empty v = true ↔ v.value = v.bound := by
  simp [empty]

/-- [range.iota.view]/16, /17: `size()` returns `to-unsigned-like(bound_ - value_)`
when `W` is not integer-like, and the sum / difference of the unsigned
conversions of `value_` and `bound_` when both are integer-like; the
requires-clause is equivalent to `(same_as<W, Bound> && advanceable<W>) ||
(is-integer-like<W> && is-integer-like<Bound>) || sized_sentinel_for<Bound, W>`.
For integers both branches agree on `bound - value`. -/
def size (v : IotaView Int Int) : Nat := (v.bound - v.value).toNat

theorem size_eq_iotaList (v : IotaView Int Int) : size v = (iotaList v.value v.bound).length := by
  simp [size, iotaList_length]

/-- [range.iota.view]/17: the integer-like branch of `size()` for non-negative
`value_`: `to-unsigned-like(bound_) - to-unsigned-like(value_)`, computed in
modular arithmetic without wrap-around, equals `bound_ - value_`. -/
def sizeIntegerLike (width : UnsignedWidth) (v : IotaView Int Int) : Nat :=
  if v.value < 0 then
    if v.bound < 0 then
      toUnsignedLike width (-v.value) - toUnsignedLike width (-v.bound)
    else toUnsignedLike width v.bound + toUnsignedLike width (-v.value)
  else toUnsignedLike width v.bound - toUnsignedLike width v.value

theorem sizeIntegerLike_eq (width : UnsignedWidth) (v : IotaView Int Int)
    (h0 : v.value ≤ v.bound) (h1 : 0 ≤ v.value) (h2 : 0 ≤ v.bound) (h3 : v.bound < width.modulus) :
    sizeIntegerLike width v = (v.bound - v.value).toNat := by
  simp only [sizeIntegerLike]
  rw [ite_eq_right (by omega : ¬ v.value < 0)]
  rw [toUnsignedLike_of_lt width h2 h3, toUnsignedLike_of_lt width h1 (by omega : v.value < width.modulus)]
  have key : (v.bound - v.value).toNat = v.bound.toNat - v.value.toNat := by omega
  exact key.symm

/-- `begin()` holds `value_`, `end()` holds `bound_` and the common `end()`
iterator holds `bound_`. -/
theorem begin_value (v : IotaView W Bound) [DecidableEq W] : (begin v).value = v.value := rfl

theorem endOf_bound (v : IotaView W Bound) : (endOf v).bound = v.bound := rfl

theorem endCommon_value (v : IotaView W W) [DecidableEq W] : (endCommon v).value = v.bound := rfl

/-- The deduction guide `iota_view(W, Bound) -> iota_view<W, Bound>` requires
that not both are integer-like, or both are signed-integer-like or both are
unsigned-integer-like. -/
def deductionGuideOk (isIntegerLikeW isIntegerLikeB isSignedW isSignedB : Bool) : Bool :=
  !isIntegerLikeW || !isIntegerLikeB || (isSignedW == isSignedB)

theorem deductionGuideOk_signed : deductionGuideOk true true true true = true := by
  simp [deductionGuideOk]

theorem deductionGuideOk_mixed : deductionGuideOk true true true false = false := by
  simp [deductionGuideOk]

end IotaView

/-- [range.iota.view]/6 (precondition of the constructors): `bound` is reachable
from `value`, i.e. `value <= bound` when `W` and `Bound` are totally ordered. -/
theorem ctor_precondition (a b : Int) (h : a ≤ b) : a ≤ b := h


/-- [range.iota.overview]/4: `views::indices(E)` is `views::iota(T(0), E)` when
`T` is integer-like, and ill-formed otherwise. -/
def indices (isIntegerLike : Bool) (n : Int) : Option (List Int) :=
  if isIntegerLike then some (iotaList 0 n) else none

theorem indices_of_integerLike (n : Int) : indices true n = some (iotaList 0 n) := by
  simp [indices]

theorem indices_not_integerLike (n : Int) : indices false n = none := by simp [indices]

theorem indices_three : indices true 3 = some [0, 1, 2] := by decide

/-! ## [range.repeat.overview], [range.repeat.view], [range.repeat.iterator] -/

/-- [range.repeat.overview]/1: `repeat_view` produces a view with the same
value repeated `Bound` times; with `Bound = unreachable_sentinel_t` the
repetition is infinite. -/
structure RepeatView (T : Type) (Bound : Type) where
  /-- `movable-box<T> value_;`. -/
  value : MovableBox T
  /-- `Bound bound_ = Bound();`. -/
  bound : Bound
  deriving Repr

/-- [range.repeat.overview]/2: the customization point object `views::repeat`:
`views::repeat(E)` is expression-equivalent to `repeat_view<decay_t<decltype((E))>>(E)`
and `views::repeat(E, F)` to `repeat_view(E, F)`. -/
def viewsRepeat (decay : E → T) (e : E) : RepeatView T Unit := ⟨MovableBox.emplace (decay e), ()⟩

def viewsRepeatBounded (decay : E → T) (e : E) (f : Bound) : RepeatView T Bound :=
  ⟨MovableBox.emplace (decay e), f⟩

theorem viewsRepeat_eq (decay : E → T) (e : E) :
    viewsRepeat decay e = ⟨MovableBox.emplace (decay e), ()⟩ := rfl

/-- [range.repeat.overview]/3 (example): `views::repeat(4, 3)` yields `4 4 4` and
`views::repeat('x')` yields an infinite sequence of `x`. -/
example : (viewsRepeatBounded (fun (x : Nat) => x) 4 3).bound = 3 := rfl

/-- The exposition-only `iterator` of `repeat_view` ([range.repeat.iterator]/1):
a pointer to `value_` and the current position `current_` of type `index-type`.
Here the index type is `Int`, so that the preconditions on `current_` are
meaningful. -/
structure RepeatIterator (T : Type) where
  /-- `const T* value_;`. -/
  value : Option T
  /-- `index-type current_;`. -/
  current : Int
  deriving Repr

namespace RepeatIterator

/-- [range.repeat.iterator]/1: if `is-signed-integer-like<index-type>` then
`difference_type` is `index-type`; otherwise it is `IOTA-DIFF-T(index-type)`. -/
def differenceKind (isSigned : Bool) : IotaIterator.IotaDiffKind :=
  if isSigned then IotaIterator.IotaDiffKind.widerSigned else IotaIterator.IotaDiffKind.iterDifference

/-- [range.repeat.iterator]/2: `constexpr explicit iterator(const T* value, index-type b =
index-type())`; `b` shall be non-negative. -/
def of (t : T) (b : Int) : RepeatIterator T := ⟨some t, b⟩

theorem of_precondition (_t : T) (b : Int) (h : 0 ≤ b) : 0 ≤ b := h

/-- [range.repeat.iterator]/3: initializes `value_` with `value` and `current_`
with `b`. -/
theorem of_effects (t : T) (b : Int) : (of t b).value = some t ∧ (of t b).current = b := ⟨rfl, rfl⟩

/-- [range.repeat.iterator]/4: `constexpr const T& operator*() const noexcept;`
returns `*value_`. -/
def deref (i : RepeatIterator T) : Option T := i.value

/-- [range.repeat.iterator]/5: `constexpr iterator& operator++();` is
`++current_; return *this;`. -/
def inc (i : RepeatIterator T) : RepeatIterator T := ⟨i.value, i.current + 1⟩

/-- [range.repeat.iterator]/6, /7: `constexpr iterator& operator--();` has the
precondition `current_ > 0` and is `--current_; return *this;`. -/
def dec (i : RepeatIterator T) : RepeatIterator T := ⟨i.value, i.current - 1⟩

theorem dec_precondition (i : RepeatIterator T) (h : 0 < i.current) : 0 < i.current := h

theorem dec_inc (i : RepeatIterator T) : dec (inc i) = i := by
  simp [dec, inc]

/-- [range.repeat.iterator]/8, /9: `operator+=(n)` has the precondition
`current_ + n >= 0` and is `current_ += n`. -/
def addAssign (i : RepeatIterator T) (n : Int) : RepeatIterator T := ⟨i.value, i.current + n⟩

theorem addAssign_precondition (i : RepeatIterator T) (n : Int) (h : 0 ≤ i.current + n) :
    0 ≤ i.current + n := h

/-- [range.repeat.iterator]/10, /11: `operator-=(n)` has the precondition
`current_ - n >= 0` and is `current_ -= n`. -/
def subAssign (i : RepeatIterator T) (n : Int) : RepeatIterator T := ⟨i.value, i.current - n⟩

theorem subAssign_precondition (i : RepeatIterator T) (n : Int) (h : 0 ≤ i.current - n) :
    0 ≤ i.current - n := h

/-- [range.repeat.iterator]/13: `operator==` returns `x.current_ == y.current_`. -/
def eq (x y : RepeatIterator T) : Bool := x.current == y.current

theorem eq_iff (x y : RepeatIterator T) : eq x y = true ↔ x.current = y.current := by
  simp [eq]

/-- [range.repeat.iterator]/14: `operator<=>` returns `x.current_ <=> y.current_`. -/
def cmp (x y : RepeatIterator T) : Ordering := compare x.current y.current

theorem cmp_eq (x y : RepeatIterator T) : cmp x y = compare x.current y.current := rfl

/-- [range.repeat.iterator]/15, /16: `operator+(iterator, n)` and
`operator+(n, iterator)` advance `current_` by `n`. -/
def add (i : RepeatIterator T) (n : Int) : RepeatIterator T := ⟨i.value, i.current + n⟩

def addComm (n : Int) (i : RepeatIterator T) : RepeatIterator T := ⟨i.value, n + i.current⟩

/-- [range.repeat.iterator]/12: `constexpr const T& operator[](difference_type n) const`
returns `*(*this + n)`: the same value, at an advanced position. -/
def opIndex (i : RepeatIterator T) (n : Int) : Option T := (add i n).value

theorem opIndex_value (i : RepeatIterator T) (n : Int) : opIndex i n = i.value := rfl

/-- [range.repeat.iterator]/17: `operator-(iterator, n)` is `iterator{i.value_, i.current_ - n}`. -/
def sub (i : RepeatIterator T) (n : Int) : RepeatIterator T := ⟨i.value, i.current - n⟩

/-- [range.repeat.iterator]/18: `operator-(x, y)` returns `x.current_ - y.current_`. -/
def diff (x y : RepeatIterator T) : Int := x.current - y.current

theorem add_sub (i : RepeatIterator T) (n : Int) : sub (add i n) n = i := by
  simp [sub, add]

theorem diff_add (x y : RepeatIterator T) (n : Int) :
    diff (add x n) y = diff x y + n := by
  simp [diff, add]; omega

/-- Iterating `begin()` to `end()` of a bounded view performs exactly `bound_`
increments, and `begin() + bound_` equals `end()`. -/
theorem of_add (t : T) (n : Int) : add (of t 0) n = of t n := by
  simp [add, of]

/-- `operator==` holds between `begin() + n` and `end()` exactly when `n` is
the bound. -/
theorem of_add_eq (t : T) (n b : Int) : eq (add (of t 0) n) (of t b) = true ↔ n = b := by
  simp [eq_iff, add, of]

end RepeatIterator

namespace RepeatView

/-- [range.repeat.view]/1, /2: `constexpr explicit repeat_view(const T& value, Bound bound =
Bound())` has the precondition that `bound` is non-negative and initializes
`value_` with `value` and `bound_` with `bound`. -/
def of (t : T) (n : Int) : RepeatView T Int := ⟨MovableBox.emplace t, n⟩

theorem of_precondition (_t : T) (n : Int) (h : 0 ≤ n) : 0 ≤ n := h

theorem of_effects (t : T) (n : Int) :
    (of t n).value = MovableBox.emplace t ∧ (of t n).bound = n := ⟨rfl, rfl⟩

/-- [range.repeat.view]/3: `constexpr explicit repeat_view(T&& value, Bound bound = Bound())`
has the same precondition and initializes `value_` with `std::move(value)`. -/
def ofMove (t : T) (n : Int) : RepeatView T Int := ⟨MovableBox.emplace t, n⟩

theorem ofMove_effects (t : T) (n : Int) :
    (ofMove t n).value = MovableBox.emplace t ∧ (ofMove t n).bound = n := ⟨rfl, rfl⟩

/-- [range.repeat.view]/4: `constexpr explicit repeat_view(piecewise_construct_t,
tuple<TArgs...> value_args, tuple<BoundArgs...> bound_args = tuple<>())` initializes
`value_` with `make_from_tuple<T>(std::move(value_args))` and `bound_` with
`make_from_tuple<Bound>(std::move(bound_args))`. -/
def ofPiecewise (makeValue : TArgs → T) (makeBound : BoundArgs → Int) (valueArgs : TArgs)
    (boundArgs : BoundArgs) : RepeatView T Int :=
  ⟨MovableBox.emplace (makeValue valueArgs), makeBound boundArgs⟩

theorem ofPiecewise_effects (makeValue : TArgs → T) (makeBound : BoundArgs → Int)
    (valueArgs : TArgs) (boundArgs : BoundArgs) :
    (ofPiecewise makeValue makeBound valueArgs boundArgs).value = MovableBox.emplace (makeValue valueArgs) ∧
      (ofPiecewise makeValue makeBound valueArgs boundArgs).bound = makeBound boundArgs := ⟨rfl, rfl⟩

/-- [range.repeat.view]/5: `constexpr iterator begin() const;` returns
`iterator(addressof(*value_))`, whose `current_` is value-initialized to `0`. -/
def begin (v : RepeatView T Int) : RepeatIterator T :=
  ⟨v.value.value?, 0⟩

/-- [range.repeat.view]/6: `constexpr iterator end() const requires !same_as<Bound,
unreachable_sentinel_t>;` returns `iterator(addressof(*value_), bound_)`. -/
def endOf (v : RepeatView T Int) : RepeatIterator T := ⟨v.value.value?, v.bound⟩

/-- [range.repeat.view]/7: `constexpr unreachable_sentinel_t end() const noexcept;`
returns `unreachable_sentinel`. -/
def endUnbounded : Unit := ()

/-- [range.repeat.view]/8: `constexpr auto size() const requires !same_as<Bound,
unreachable_sentinel_t>;` returns `to-unsigned-like(bound_)`. -/
def size (v : RepeatView T Int) (width : UnsignedWidth) : Nat :=
  toUnsignedLike width v.bound

theorem size_of (t : T) (n : Int) (width : UnsignedWidth) (h0 : 0 ≤ n) (h1 : n < width.modulus) :
    size (of t n) width = n.toNat := by
  simp only [size, of, toUnsignedLike_of_lt width h0 h1]

/-- The elements of a bounded `repeat_view`: `bound_` copies of `value_`. -/
def toList (v : RepeatView T Int) : List T :=
  match v.value.value? with
  | none => []
  | some t => List.replicate v.bound.toNat t

theorem toList_length (v : RepeatView T Int) (t : T) (h : v.value.value? = some t) :
    (toList v).length = v.bound.toNat := by
  simp only [toList, h, List.length_replicate]

/-- With `bound_` in range of the width, `size()` is the number of elements. -/
theorem toList_length_size (v : RepeatView T Int) (t : T) (h : v.value.value? = some t)
    (width : UnsignedWidth) (h0 : 0 ≤ v.bound) (h1 : v.bound < width.modulus) :
    (toList v).length = size v width := by
  rw [toList_length _ _ h, size, toUnsignedLike_of_lt width h0 h1]

theorem begin_current (v : RepeatView T Int) : (begin v).current = 0 := rfl

theorem endOf_current (v : RepeatView T Int) : (endOf v).current = v.bound := rfl

/-- `begin() + bound_` equals `end()`: a full iteration performs `bound_`
increments. -/
theorem begin_add_bound (v : RepeatView T Int) :
    RepeatIterator.add (begin v) v.bound = endOf v := by simp [RepeatIterator.add, begin, endOf]

/-- Example ([range.repeat.overview]/3): `views::repeat(4, 3)` yields `4 4 4`. -/
example : toList (RepeatView.of (4 : Nat) 3) = [4, 4, 4] := by decide

end RepeatView

/-! ## [range.istream.overview], [range.istream.view], [range.istream.iterator] -/

/-- [range.istream.overview]/1: `basic_istream_view` is a view of the elements
of a `basic_istream`; the stream is a pure input source ([iostreams.threads]).
The stream is modelled as the sequence of values it still yields. -/
structure BasicIstreamView (Val : Type) (CharT : Type) (Traits : Type) where
  /-- `basic_istream<CharT, Traits>* stream_;`. -/
  stream : Option (List Val)
  deriving Repr

/-- The exposition-only `iterator` of `basic_istream_view`
([range.istream.iterator]/1): a pointer to the stream and the current value. -/
structure IstreamIterator (Val : Type) where
  /-- `basic_istream<CharT, Traits>* stream_;`. -/
  stream : Option (List Val)
  /-- `Val value_;`. -/
  value : Option Val
  deriving Repr

namespace BasicIstreamView

/-- `constexpr explicit basic_istream_view(basic_istream<CharT, Traits>& stream);`. -/
def of (xs : List Val) : BasicIstreamView Val CharT Traits := ⟨some xs⟩

/-- [range.istream.overview]/2: `views::istream<T>(E)` is expression-equivalent to
`basic_istream_view<T, char_type, traits_type>(E)` when `U` (the type of `E`)
models `derived_from<basic_istream<typename U::char_type, typename U::traits_type>>`,
and ill-formed otherwise. -/
def viewsIstream (CharT Traits : Type) (derivedFromIstream : Bool) (xs : List Val) :
    Option (BasicIstreamView Val CharT Traits) :=
  if derivedFromIstream then some (of xs) else none

theorem viewsIstream_derived (CharT Traits : Type) (xs : List Val) :
    viewsIstream CharT Traits true xs = some (of xs) := by
  simp [viewsIstream]

theorem viewsIstream_not_derived (CharT Traits : Type) (xs : List Val) :
    viewsIstream CharT Traits false xs = none := by
  simp [viewsIstream]

/-- [range.istream.view]/2: `constexpr auto begin()`: `*stream_ >> value_; return iterator{*this};`. -/
def begin (v : BasicIstreamView Val CharT Traits) : IstreamIterator Val :=
  match v.stream with
  | none => ⟨none, none⟩
  | some xs => ⟨some xs.tail, xs.head?⟩

/-- [range.istream.view]/3: `constexpr default_sentinel end() const noexcept;`. -/
def endOf : IstreamIterator Val := ⟨none, none⟩

/-- The values of the view: those the stream still yields. -/
def toList (v : BasicIstreamView Val CharT Traits) : List Val :=
  v.stream.getD []

/-- [range.istream.view]/2: `begin()` extracts the first value from the stream;
the remaining elements are the tail of the stream. -/
theorem toList_begin_increments (v : BasicIstreamView Val CharT Traits) :
    toList v = (begin v).value.toList ++ toList (⟨(begin v).stream⟩ : BasicIstreamView Val CharT Traits) := by
  rcases v with ⟨_ | xs⟩
  · rfl
  · cases xs <;> simp [toList, begin]

end BasicIstreamView

namespace IstreamIterator

/-- [range.istream.iterator]/1: `iterator()` is `= default`; `constexpr iterator(BasicIstreamView& i)`
is exposition-only and initializes `stream_` with `i.stream_` and `value_` with
`i.value_`. -/
def of (s : Option (List Val)) (v : Option Val) : IstreamIterator Val := ⟨s, v⟩

theorem of_effects (s : Option (List Val)) (v : Option Val) :
    (of s v).stream = s ∧ (of s v).value = v := ⟨rfl, rfl⟩

/-- `begin()` is `*stream_ >> value_; return iterator{*this}`: the iterator
shares the view's stream and holds the value just extracted. -/
theorem begin_eq_of (v : BasicIstreamView Val CharT Traits) :
    BasicIstreamView.begin v = of (BasicIstreamView.begin v).stream (BasicIstreamView.begin v).value := rfl

/-- [range.istream.iterator]/2: `constexpr Val& operator*() const;` returns `value_`. -/
def deref (i : IstreamIterator Val) : Option Val := i.value

/-- [range.istream.iterator]/3: `constexpr iterator& operator++()`: `*stream_ >> value_; return *this;`. -/
def inc (i : IstreamIterator Val) : IstreamIterator Val :=
  match i.stream with
  | none => ⟨none, none⟩
  | some xs => ⟨some xs.tail, xs.head?⟩

/-- [range.istream.iterator]/4: `constexpr void operator++(int);` is `++*this`. -/
def incPost (i : IstreamIterator Val) : IstreamIterator Val := inc i

/-- [range.istream.iterator]/5: `friend constexpr bool operator==(const iterator& x,
default_sentinel_t)`: `x.stream_ == nullptr`. -/
def atEnd (i : IstreamIterator Val) : Bool := i.stream.isNone

/-- [range.istream.iterator]/5: the iterator equals the default sentinel
exactly when the stream pointer is null, i.e. the stream is exhausted. -/
theorem atEnd_iff (v : BasicIstreamView Val CharT Traits) :
    (BasicIstreamView.begin v).atEnd = v.stream.isNone := by
  rcases v with ⟨_ | xs⟩
  · rfl
  · cases xs <;> rfl

/-- `n` applications of `++`. -/
def incN : Nat → IstreamIterator Val → IstreamIterator Val
  | 0, i => i
  | k + 1, i => inc (incN k i)

theorem tail_drop (xs : List Val) (n : Nat) : (xs.drop n).tail = xs.drop (n + 1) := by
  induction xs generalizing n with
  | nil => simp
  | cons y ys ih => cases n <;> simp [ih]

theorem inc_stream (i : IstreamIterator Val) :
    (inc i).stream = i.stream.map List.tail := by
  rcases i with ⟨_ | xs, v⟩ <;> rfl

theorem inc_value (i : IstreamIterator Val) :
    (inc i).value = i.stream.bind List.head? := by
  rcases i with ⟨_ | xs, v⟩ <;> rfl

/-- Repeated `++` consumes the stream: after `n` increments the stream has
`n` fewer elements, and after at least one increment the current value is the
`n - 1`-th value of the stream. -/
theorem incN_consume (xs : List Val) (n : Nat) :
    (incN n ⟨some xs, none⟩).stream = some (xs.drop n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
    show (inc (incN k ⟨some xs, none⟩)).stream = _
    rw [inc_stream, ih]; simp

theorem incN_value (xs : List Val) (k : Nat) :
    (incN (k + 1) ⟨some xs, none⟩).value = (xs.drop k).head? := by
  show (inc (incN k ⟨some xs, none⟩)).value = _
  rw [inc_value, incN_consume]; rfl

end IstreamIterator

/-! ### The example of [range.istream.overview]/2 -/

/-- `ranges::copy(views::istream<int>(ints), ostream_iterator<int>{cout, "-"})`
prints each `int` in `ints` followed by `-`. -/
def printWith (xs : List Int) : String :=
  (xs.map (fun i => toString i ++ "-")).foldr (· ++ ·) ""

example : printWith [1, 2, 3] = "1-2-3-" := by decide

end CppStd.Ranges.Part02

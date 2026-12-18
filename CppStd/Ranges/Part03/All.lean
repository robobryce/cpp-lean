import CppStd.Ranges.Part03.Basic

/-!
# [range.all], [range.as.rvalue]

`views::all`, `ref_view`, `owning_view`, `views::as_rvalue` and
`as_rvalue_view`.
-/

namespace CppStd.Ranges.Part03

/-! ## Range access on an object -/

/-- The results of the range access customization point objects of
[range.access] on an object of a range type `R` with iterator type `I`,
sentinel type `S` and pointer type `D`. The optional members are present
exactly when the corresponding expression is well-formed, which is what the
*requires-clauses* of the forwarding members below test. -/
structure RangeCPO (R I S D : Type) where
  /-- `ranges::begin(r)` ([range.access.begin]). -/
  begin : R → I
  /-- `ranges::end(r)` ([range.access.end]). -/
  end_ : R → S
  /-- `ranges::empty(r)`, if well-formed ([range.prim.empty]). -/
  empty : Option (R → Bool) := none
  /-- `ranges::size(r)`, if `sized_range<R>` ([range.prim.size]). -/
  size : Option (R → Nat) := none
  /-- `ranges::reserve_hint(r)`, if `approximately_sized_range<R>`
  ([range.prim.size.hint]). -/
  reserveHint : Option (R → Nat) := none
  /-- `ranges::data(r)`, if `contiguous_range<R>` ([range.prim.data]). -/
  data : Option (R → D) := none

/-! ## [range.all.general] -/

/-- The three forms `views::all(E)` can take ([range.all.general]/2). -/
inductive AllForm where
  /-- *decay-copy*`(E)`. -/
  | decayCopy
  /-- `ref_view{E}`. -/
  | refView
  /-- `owning_view{E}`. -/
  | owningView
  deriving DecidableEq, Repr

/-- [range.all.general]: The facts about a subexpression `E` that `views::all(E)` depends on. -/
structure AllArg where
  /-- The decayed type of `E` models `view` ([range.view]). -/
  decayedIsView : Bool
  /-- The expression `ref_view{E}` is well-formed ([range.ref.view]). -/
  refViewWellFormed : Bool
  deriving DecidableEq, Repr

/-- [range.all.general]/2: `views::all(E)` is expression-equivalent to
*decay-copy*`(E)` if the decayed type of `E` models `view`; otherwise
`ref_view{E}` if that expression is well-formed; otherwise `owning_view{E}`. -/
def viewsAll (a : AllArg) : AllForm :=
  if a.decayedIsView then .decayCopy
  else if a.refViewWellFormed then .refView
  else .owningView

/-- [range.all.general]/2: the cases are tried in order, so a view is always
decay-copied even when `ref_view{E}` would be well-formed. -/
theorem viewsAll_view (a : AllArg) (h : a.decayedIsView = true) : viewsAll a = .decayCopy := by
  simp [viewsAll, h]

/-- [range.all.general]/2: `owning_view` is chosen exactly when the argument
is neither a view nor acceptable to `ref_view`. -/
theorem viewsAll_owning (a : AllArg) :
    viewsAll a = .owningView ↔ a.decayedIsView = false ∧ a.refViewWellFormed = false := by
  cases a with | mk v r => cases v <;> cases r <;> simp [viewsAll]

/-! ## [range.ref.view] -/

/-- [range.ref.view]/1 (class synopsis): the template is constrained by
`range<R>` and `is_object_v<R>`. -/
def RefView.templateConstraint (isRange : Bool) (r : CppType) : Bool :=
  isRange && r.isObjectType

/-- [range.ref.view]/1: `ref_view` is a view of the elements of some other
range; its only data member is the exposition-only pointer `R* r_`. `A` is
the type of addresses of `R` objects. -/
structure RefView (A : Type) where
  /-- The exposition-only member `r_`. -/
  r_ : A
  deriving DecidableEq, Repr

/-- [range.ref.view]: The facts about the argument type `T` of `ref_view`'s constructor that
its *requires-clause* depends on. -/
structure RefViewCtorArg where
  /-- *different-from*`<T, ref_view>` ([range.utility.helpers]). -/
  differentFrom : Bool
  /-- `convertible_to<T, R&>` ([concept.convertible]). -/
  convertibleToLRef : Bool
  /-- `FUN(R&&)` is a viable candidate for the argument `declval<T>()`
  ([over.match.viable]). -/
  rvalueOverloadViable : Bool
  deriving DecidableEq, Repr

/-- [range.ref.view]/3: with `void FUN(R&); void FUN(R&&) = delete;`, the
*requires-clause* is `convertible_to<T, R&> && requires { FUN(declval<T>()); }`.
The call `FUN(declval<T>())` is well-formed when `FUN(R&)` is viable (which
`convertible_to<T, R&>` gives) and the deleted `FUN(R&&)` is not: if both are
viable, either the deleted function is selected or the call is ambiguous
([over.match.best], [dcl.fct.def.delete]). -/
def RefView.ctorRequires (a : RefViewCtorArg) : Bool :=
  a.convertibleToLRef && !a.rvalueOverloadViable

/-- [range.ref.view]/1,3: the constructor participates in overload resolution
when `T` is *different-from* `ref_view` and the *requires-clause* holds. -/
def RefView.ctorViable (a : RefViewCtorArg) : Bool :=
  a.differentFrom && RefView.ctorRequires a

/-- [range.ref.view]/3: an rvalue of type `R` is rejected (it binds to
`FUN(R&&)`), an lvalue of type `R` is accepted. -/
example : RefView.ctorRequires ⟨true, true, false⟩ = true ∧
    RefView.ctorRequires ⟨true, true, true⟩ = false ∧
    RefView.ctorRequires ⟨true, false, true⟩ = false := by decide

/-- [range.ref.view]/2 *Effects*: initializes `r_` with
`addressof(static_cast<R&>(std::forward<T>(t)))`. `toRef` is the conversion
of the argument to `R&`, giving the address of the designated object. -/
def RefView.ctor {A T : Type} (toRef : T → A) (t : T) : RefView A := ⟨toRef t⟩

/-- [range.ref.view]/1 (synopsis): the deduction guide
`template<class R> ref_view(R&) -> ref_view<R>` deduces from lvalues only;
for an lvalue of type `R` the conversion to `R&` is the identity, so the
view refers to the argument itself. -/
theorem RefView.ctor_lvalue {A : Type} (a : A) : (RefView.ctor (fun x : A => x) a).r_ = a := rfl

namespace RefView

variable {A R I S D : Type}

/-- [range.ref.view]/1: `base() const { return *r_; }`. `mem` gives the
object at an address. -/
def base (mem : A → R) (v : RefView A) : R := mem v.r_

/-- [range.ref.view]/1: `begin() const { return ranges::begin(*r_); }`. -/
def begin (cpo : RangeCPO R I S D) (mem : A → R) (v : RefView A) : I := cpo.begin (mem v.r_)

/-- [range.ref.view]/1: `end() const { return ranges::end(*r_); }`. -/
def end_ (cpo : RangeCPO R I S D) (mem : A → R) (v : RefView A) : S := cpo.end_ (mem v.r_)

/-- [range.ref.view]/1: `empty() const requires requires { ranges::empty(*r_); }`;
`none` when the *requires-clause* is not satisfied. -/
def empty (cpo : RangeCPO R I S D) (mem : A → R) (v : RefView A) : Option Bool :=
  cpo.empty.map fun f => f (mem v.r_)

/-- [range.ref.view]/1: `size() const requires sized_range<R>`. -/
def size (cpo : RangeCPO R I S D) (mem : A → R) (v : RefView A) : Option Nat :=
  cpo.size.map fun f => f (mem v.r_)

/-- [range.ref.view]/1: `reserve_hint() const requires approximately_sized_range<R>`. -/
def reserveHint (cpo : RangeCPO R I S D) (mem : A → R) (v : RefView A) : Option Nat :=
  cpo.reserveHint.map fun f => f (mem v.r_)

/-- [range.ref.view]/1: `data() const requires contiguous_range<R>`. -/
def data (cpo : RangeCPO R I S D) (mem : A → R) (v : RefView A) : Option D :=
  cpo.data.map fun f => f (mem v.r_)

end RefView

/-! ## [range.owning.view] -/

/-- [range.owning.view]/1: `owning_view` is a move-only view of the elements
of some other range; its data member is `R r_ = R()`. -/
structure OwningView (R : Type) where
  /-- The exposition-only member `r_`. -/
  r_ : R
  deriving DecidableEq, Repr

/-- [range.owning.view]/1 (synopsis): the template requires `range<R>`,
`movable<R>` and `!`*is-initializer-list*`<R>`. -/
def OwningView.templateConstraint (isRange movable isInitializerList : Bool) : Bool :=
  isRange && movable && !isInitializerList

/-- The special member functions of a class ([special]). -/
inductive SpecialMember where
  | defaultCtor | copyCtor | moveCtor | copyAssign | moveAssign
  deriving DecidableEq, Repr

/-- [range.owning.view]/1: `owning_view` is move-only. The synopsis declares
the move constructor and move assignment operator as defaulted, so the
implicitly-declared copy operations are deleted ([class.copy.ctor],
[class.copy.assign]); the default constructor requires
`default_initializable<R>`. -/
def OwningView.usable (defaultInitR : Bool) : SpecialMember → Bool
  | .defaultCtor => defaultInitR
  | .copyCtor => false
  | .moveCtor => true
  | .copyAssign => false
  | .moveAssign => true

/-- [range.owning.view]/1: move-only: movable but not copyable. -/
theorem OwningView.moveOnly (d : Bool) :
    OwningView.usable d .moveCtor = true ∧ OwningView.usable d .moveAssign = true ∧
    OwningView.usable d .copyCtor = false ∧ OwningView.usable d .copyAssign = false :=
  ⟨rfl, rfl, rfl, rfl⟩

namespace OwningView

variable {R I S D : Type}

/-- [range.owning.view]/1: the default constructor value-initializes `r_`
(`R r_ = R()`). -/
def default (valueInit : R) : OwningView R := ⟨valueInit⟩

/-- [range.owning.view]/2 *Effects*: `owning_view(R&& t)` initializes `r_`
with `std::move(t)`. `move` is the move construction of an `R` from `t`. -/
def ctor (move : R → R) (t : R) : OwningView R := ⟨move t⟩

/-- [range.owning.view]/1: the four `base()` overloads. Given whether the
object expression is const and its value category, the result is a reference
to `r_` with the same constness; it is an lvalue for lvalue objects and an
xvalue (`std::move(r_)`) for rvalue objects. All are `noexcept`. -/
def baseRef (objConst : Bool) (objCat : ValueCategory) : Bool × ValueCategory :=
  (objConst, if objCat = .lvalue then .lvalue else .xvalue)

/-- [range.owning.view]/1: the value designated by `base()`. -/
def base (v : OwningView R) : R := v.r_

/-- [range.owning.view]/1: `base() &` gives `R&`, `base() const &&` gives
`const R&&`. -/
example : baseRef false .lvalue = (false, .lvalue) ∧ baseRef true .xvalue = (true, .xvalue) ∧
    baseRef false .prvalue = (false, .xvalue) := by decide

/-- [range.owning.view]/1: `begin() { return ranges::begin(r_); }`. -/
def begin (cpo : RangeCPO R I S D) (v : OwningView R) : I := cpo.begin v.r_

/-- [range.owning.view]/1: `end() { return ranges::end(r_); }`. -/
def end_ (cpo : RangeCPO R I S D) (v : OwningView R) : S := cpo.end_ v.r_

/-- [range.owning.view]/1: `begin() const requires range<const R>`; `ccpo`
is range access on `const R`, absent when `const R` is not a range. -/
def beginConst {I' S' D' : Type} (ccpo : Option (RangeCPO R I' S' D')) (v : OwningView R) :
    Option I' := ccpo.map fun c => c.begin v.r_

/-- [range.owning.view]/1: `end() const requires range<const R>`. -/
def endConst {I' S' D' : Type} (ccpo : Option (RangeCPO R I' S' D')) (v : OwningView R) :
    Option S' := ccpo.map fun c => c.end_ v.r_

/-- [range.owning.view]/1: `empty() requires requires { ranges::empty(r_); }`. -/
def empty (cpo : RangeCPO R I S D) (v : OwningView R) : Option Bool :=
  cpo.empty.map fun f => f v.r_

/-- [range.owning.view]/1: `empty() const requires requires { ranges::empty(r_); }`
(with `r_` const). -/
def emptyConst {I' S' D' : Type} (ccpo : Option (RangeCPO R I' S' D')) (v : OwningView R) :
    Option Bool := ccpo.bind fun c => c.empty.map fun f => f v.r_

/-- [range.owning.view]/1: `size() requires sized_range<R>`. -/
def size (cpo : RangeCPO R I S D) (v : OwningView R) : Option Nat :=
  cpo.size.map fun f => f v.r_

/-- [range.owning.view]/1: `size() const requires sized_range<const R>`. -/
def sizeConst {I' S' D' : Type} (ccpo : Option (RangeCPO R I' S' D')) (v : OwningView R) :
    Option Nat := ccpo.bind fun c => c.size.map fun f => f v.r_

/-- [range.owning.view]/1: `reserve_hint() requires approximately_sized_range<R>`. -/
def reserveHint (cpo : RangeCPO R I S D) (v : OwningView R) : Option Nat :=
  cpo.reserveHint.map fun f => f v.r_

/-- [range.owning.view]/1: `reserve_hint() const requires approximately_sized_range<const R>`. -/
def reserveHintConst {I' S' D' : Type} (ccpo : Option (RangeCPO R I' S' D'))
    (v : OwningView R) : Option Nat := ccpo.bind fun c => c.reserveHint.map fun f => f v.r_

/-- [range.owning.view]/1: `data() requires contiguous_range<R>`. -/
def data (cpo : RangeCPO R I S D) (v : OwningView R) : Option D :=
  cpo.data.map fun f => f v.r_

/-- [range.owning.view]/1: `data() const requires contiguous_range<const R>`. -/
def dataConst {I' S' D' : Type} (ccpo : Option (RangeCPO R I' S' D')) (v : OwningView R) :
    Option D' := ccpo.bind fun c => c.data.map fun f => f v.r_

/-- [range.owning.view]/1–2: an `owning_view` constructed from a range has
the elements of that range (it owns the moved-to range): every accessor
forwards to `r_`. -/
theorem ctor_forwards (cpo : RangeCPO R I S D) (move : R → R) (t : R) :
    begin cpo (ctor move t) = cpo.begin (move t) ∧ end_ cpo (ctor move t) = cpo.end_ (move t) ∧
    base (ctor move t) = move t := ⟨rfl, rfl, rfl⟩

end OwningView

/-- [range.all.general]/1: `views::all` returns a view that includes all
elements of its range argument. For the `ref_view{E}` form (E an lvalue
designating the object at address `a`) and the `owning_view{E}` form (E an
rvalue `r`, moved by a value-preserving move), the resulting view's
`begin`/`end` are `ranges::begin`/`ranges::end` of the argument range, so
the view denotes exactly the argument's elements. (The *decay-copy* form
yields a copy of the view argument itself.) -/
theorem viewsAll_includes_all {A R I S D : Type} (cpo : RangeCPO R I S D) (mem : A → R)
    (a : A) (r : R) :
    (RefView.begin cpo mem (RefView.ctor (fun x : A => x) a) = cpo.begin (mem a) ∧
     RefView.end_ cpo mem (RefView.ctor (fun x : A => x) a) = cpo.end_ (mem a)) ∧
    (OwningView.begin cpo (OwningView.ctor (fun x : R => x) r) = cpo.begin r ∧
     OwningView.end_ cpo (OwningView.ctor (fun x : R => x) r) = cpo.end_ r) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## [range.as.rvalue.overview] -/

/-- The kind of a range's reference type `range_reference_t<R>`
([range.range]): an lvalue reference, an rvalue reference, or a
non-reference (prvalue) type. -/
inductive RefKind where
  | lvalueRef | rvalueRef | value
  deriving DecidableEq, Repr

/-- `range_rvalue_reference_t<R>` from `range_reference_t<R>` for iterators
that do not customize `iter_move` ([iterator.cust.move]): `ranges::iter_move(i)`
is `std::move(*i)` if `*i` is an lvalue, and `*i` otherwise. -/
def RefKind.rvalueReference : RefKind → RefKind
  | .lvalueRef => .rvalueRef
  | k => k

/-- The two forms of `views::as_rvalue(E)` ([range.as.rvalue.overview]/2). -/
inductive AsRvalueForm where
  /-- `views::all(E)`. -/
  | all
  /-- `as_rvalue_view(E)`. -/
  | asRvalueView
  deriving DecidableEq, Repr

/-- [range.as.rvalue.overview]/2: with `T = decltype((E))`,
`views::as_rvalue(E)` is expression-equivalent to `views::all(E)` if `T`
models `input_range` and
`same_as<range_rvalue_reference_t<T>, range_reference_t<T>>` is `true`;
otherwise to `as_rvalue_view(E)`. -/
def viewsAsRvalue (isInputRange sameRvalueRefAsRef : Bool) : AsRvalueForm :=
  if isInputRange && sameRvalueRefAsRef then .all else .asRvalueView

/-- [range.as.rvalue.overview]/2 for ranges that do not customize
`iter_move`: the `same_as` test holds exactly when the reference type is not
an lvalue reference. -/
def viewsAsRvalueOfRef (k : RefKind) : AsRvalueForm :=
  viewsAsRvalue true (decide (k.rvalueReference = k))

/-- [range.as.rvalue.overview]/1: the elements of an `as_rvalue_view` are
rvalues: its reference type is the rvalue reference type of the underlying
range (the iterator is a `move_iterator`, [move.iterator]). -/
def asRvalueViewRef (k : RefKind) : RefKind := k.rvalueReference

/-- [range.as.rvalue.overview]/1: the elements of an `as_rvalue_view` are
never lvalues. -/
theorem asRvalueViewRef_ne_lvalue (k : RefKind) : asRvalueViewRef k ≠ .lvalueRef := by
  cases k <;> simp [asRvalueViewRef, RefKind.rvalueReference]

/-- [range.as.rvalue.overview]/2: a range whose elements are already rvalues
(in particular an `as_rvalue_view`) is passed through `views::all` rather
than wrapped again. -/
theorem viewsAsRvalue_idem (k : RefKind) : viewsAsRvalueOfRef (asRvalueViewRef k) = .all := by
  cases k <;> decide

/-- [range.as.rvalue.overview]/3 (example): `words | views::as_rvalue` for a
`vector<string>` (lvalue-reference elements) is an `as_rvalue_view`, whose
elements are rvalue references, so `ranges::copy` moves each string. -/
example : viewsAsRvalueOfRef .lvalueRef = .asRvalueView ∧
    asRvalueViewRef .lvalueRef = .rvalueRef := by decide

/-! ## [range.as.rvalue.view] -/

/-- `move_iterator<I>` ([move.iterator]): wraps an iterator; dereferencing
yields an rvalue. Minimal local stand-in. -/
structure MoveIterator (I : Type) where
  /-- The underlying iterator `current`. -/
  current : I
  deriving DecidableEq, Repr

/-- `move_sentinel<S>` ([move.sentinel]). Minimal local stand-in. -/
structure MoveSentinel (S : Type) where
  /-- The underlying sentinel `last`. -/
  last : S
  deriving DecidableEq, Repr

/-- [range.as.rvalue.view] (synopsis): the template requires `view<V>` and
`input_range<V>`. -/
def AsRvalueView.templateConstraint (isView isInputRange : Bool) : Bool := isView && isInputRange

/-- [range.as.rvalue.view] (synopsis): the data member `V base_ = V()`. -/
structure AsRvalueView (V : Type) where
  /-- The exposition-only member `base_`. -/
  base_ : V
  deriving DecidableEq, Repr

/-- [range.as.rvalue.view]: The result of `as_rvalue_view::end`: a `move_iterator` when the
underlying range is common, a `move_sentinel` otherwise. -/
inductive AsRvalueEnd (S : Type) where
  | iterator (i : MoveIterator S)
  | sentinel (s : MoveSentinel S)
  deriving DecidableEq, Repr

namespace AsRvalueView

variable {V I S D : Type}

/-- [range.as.rvalue.view]/1 *Effects*: `as_rvalue_view(V base)` initializes
`base_` with `std::move(base)`. -/
def ctor (move : V → V) (base : V) : AsRvalueView V := ⟨move base⟩

/-- [range.as.rvalue.view] (synopsis): `base() const &` requires
`copy_constructible<V>` and returns a copy of `base_`; `base() &&` returns
`std::move(base_)`. Both yield the value of `base_`. -/
def base (v : AsRvalueView V) : V := v.base_

/-- [range.as.rvalue.view] (synopsis): which `base()` overloads are usable
for an lvalue (`const &`) and for an rvalue (`&&`) object expression. -/
def baseUsable (vt : ViewType) (objCat : ValueCategory) : Bool :=
  if objCat = .lvalue then vt.copyConstructible else true

/-- [range.as.rvalue.view] (synopsis): the non-const `begin`/`end` require
`!`*simple-view*`<V>`. -/
def hasNonConstBeginEnd (vt : ViewType) : Bool := !vt.simple

/-- [range.as.rvalue.view] (synopsis): the const `begin`/`end` require
`range<const V>`. -/
def hasConstBeginEnd (vt : ViewType) : Bool := vt.const.isSome

/-- [range.as.rvalue.view] (synopsis): a simple view still has `begin`/`end`
through the const overloads. -/
theorem simple_has_const (vt : ViewType) (wf : vt.WellFormed) (h : vt.simple = true) :
    hasConstBeginEnd vt = true := by
  simp [hasConstBeginEnd, wf h]

/-- [range.as.rvalue.view] (synopsis):
`begin() { return move_iterator(ranges::begin(base_)); }` (both overloads;
`cpo` is range access on `V` or on `const V` respectively). -/
def begin (cpo : RangeCPO V I S D) (v : AsRvalueView V) : MoveIterator I :=
  ⟨cpo.begin v.base_⟩

/-- [range.as.rvalue.view] (synopsis): `end()`: if the underlying range
(`V`, or `const V` for the const overload) models `common_range`, returns
`move_iterator(ranges::end(base_))`, otherwise
`move_sentinel(ranges::end(base_))`. -/
def end_ (cpo : RangeCPO V I S D) (common : Bool) (v : AsRvalueView V) : AsRvalueEnd S :=
  if common then .iterator ⟨cpo.end_ v.base_⟩ else .sentinel ⟨cpo.end_ v.base_⟩

/-- [range.as.rvalue.view] (synopsis): `size()` requires `sized_range<V>`
(resp. `sized_range<const V>`) and returns `ranges::size(base_)`. -/
def size (cpo : RangeCPO V I S D) (v : AsRvalueView V) : Option Nat :=
  cpo.size.map fun f => f v.base_

/-- [range.as.rvalue.view] (synopsis): `reserve_hint()` requires
`approximately_sized_range<V>` (resp. `<const V>`) and returns
`ranges::reserve_hint(base_)`. -/
def reserveHint (cpo : RangeCPO V I S D) (v : AsRvalueView V) : Option Nat :=
  cpo.reserveHint.map fun f => f v.base_

/-- [range.as.rvalue.view] (synopsis): the view is common exactly when the
underlying range is. -/
theorem end_iterator_iff (cpo : RangeCPO V I S D) (common : Bool) (v : AsRvalueView V) :
    (∃ i, end_ cpo common v = .iterator i) ↔ common = true := by
  cases common <;> simp [end_]

/-- [range.as.rvalue.overview]/1: the view has the same behavior as the
underlying sequence: its iterators wrap the underlying range's `begin` and
`end`, so it traverses the same positions. -/
theorem begin_current (cpo : RangeCPO V I S D) (v : AsRvalueView V) :
    (begin cpo v).current = cpo.begin v.base_ := rfl

end AsRvalueView

end CppStd.Ranges.Part03

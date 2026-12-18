import CppStd.Ranges.Part01.Access

/-!
# [range.prim.size] … [range.prim.cdata]: `size`, `ssize`, `reserve_hint`, `empty`, `data`, `cdata`
-/

namespace CppStd.Ranges.Part01

variable (env : Env)

/-! ## [range.prim.size] -/

/-- [range.prim.size]/2: `ranges::size(E)`, which depends only on the type
`T` of `E` (there is no rvalue bullet):
1. array of unknown bound: ill-formed;
2. array: `auto(extent_v<T>)`, of type `size_t`;
3. `disable_sized_range<remove_cv_t<T>>` is `false` and `auto(t.size())` is
   of integer-like type;
4. class or enumeration, not disabled, `auto(size(t))` by ADL of integer-like
   type;
5. *to-unsigned-like*`(ranges::end(t) - ranges::begin(t))` valid with
   `sized_sentinel_for<S, I>` and `forward_iterator<I>`;
6. otherwise ill-formed. -/
def sizeCore (T : QualType) : Outcome :=
  match T with
  | .mk _ (.array _ none) => .illFormed
  | .mk _ (.array _ (some n)) => .ok (.extent n) (.fundamental env.ints.sizeT)
  | _ =>
    let enabled := !env.disableSizedRange (removeCV T).ty
    memberThenAdl env .size T (fun R => enabled && env.ints.isIntegerLike R) <|
      match (beginCore env T).type?, (endCore env T).type? with
      | some I, some S =>
        match env.difference S I with
        | some D =>
          -- *to-unsigned-like* requires an integer-like operand ([ranges.syn]/1)
          if env.sizedSentinelFor S I && env.forwardIterator I && env.ints.isIntegerLike D then
            .ok (.toUnsignedLike (.sub (.call .end_ T) (.call .begin T)))
              (env.ints.makeUnsignedLike D)
          else .illFormed
        | none => .illFormed
      | _, _ => .illFormed

/-- [range.prim.size]/2: `ranges::size(E)`. -/
def size (E : Subexpr) : Outcome := sizeCore env E.type

/-! ## [range.prim.ssize] -/

/-- [range.prim.ssize]/2: "let `D` be *make-signed-like-t*`<decltype(ranges::size(t))>`,
or `ptrdiff_t` if it is wider than that type". -/
def ssizeType (U : CppType) : CppType :=
  let s := env.ints.makeSignedLike U
  if env.ints.widthOf s < env.ints.impl.width env.ints.ptrdiffT then
    .fundamental env.ints.ptrdiffT
  else s

/-- [range.prim.ssize]/2: "If `ranges::size(t)` is ill-formed,
`ranges::ssize(E)` is ill-formed. Otherwise … `ranges::ssize(E)` is
expression-equivalent to `static_cast<D>(ranges::size(t))`." -/
def ssize (E : Subexpr) : Outcome :=
  match sizeCore env E.type with
  | .ok _ U => .ok (.staticCast (ssizeType env U) (.call .size E.type)) (ssizeType env U)
  | _ => .illFormed

/-- [range.prim.ssize]/2: the value of `ranges::ssize(E)` given the value of
`ranges::size(t)`: the conversion to the signed type `D` of width `w`
([iterator.concept.winc]/6). -/
def ssizeValue (w : Nat) (sizeValue : Int) : Int := convertValue true w sizeValue

/-! ## [range.prim.size.hint] -/

/-- [range.prim.size.hint]/2: `ranges::reserve_hint(E)`:
1. if `ranges::size(E)` is valid, expression-equivalent to it;
2. `auto(t.reserve_hint())` of integer-like type;
3. class or enumeration and `auto(reserve_hint(t))` by ADL of integer-like
   type;
4. otherwise ill-formed. -/
def reserveHint (E : Subexpr) : Outcome :=
  match sizeCore env E.type with
  | .ok _ U => .ok (.call .size E.type) U
  | _ => memberThenAdl env .reserveHint E.type env.ints.isIntegerLike .illFormed

/-! ## [range.prim.empty] -/

/-- The type `bool`. -/
def boolType : CppType := .fundamental .bool

/-- [range.prim.empty]/2: `ranges::empty(E)`:
1. array of unknown bound: ill-formed;
2. `bool(t.empty())` valid;
3. `(ranges::size(t) == 0)` valid — which holds whenever `ranges::size(t)`
   is valid, its type being integer-like ([range.prim.size]/4,
   [iterator.concept.winc]/7);
4. `bool(ranges::begin(t) == ranges::end(t))` valid and the type of
   `ranges::begin(t)` models `forward_iterator`;
5. otherwise ill-formed. -/
def empty (E : Subexpr) : Outcome :=
  let T := E.type
  if isArrayOfUnknownBound T then .illFormed
  else
    match memberCandidate env .empty T env.boolConvertible with
    | some _ => .ok (.boolCast (.member .empty)) boolType
    | none =>
      if (sizeCore env T).isValid then .ok (.eqZero (.call .size T)) boolType
      else
        match (beginCore env T).type?, (endCore env T).type? with
        | some I, some S =>
          if env.eqComparable I S && env.forwardIterator I then
            .ok (.boolCast (.eq (.call .begin T) (.call .end_ T))) boolType
          else .illFormed
        | _, _ => .illFormed

/-! ## [range.prim.data] -/

/-- [range.prim.data]/2, bullets 2–5:
2. array with incomplete `remove_all_extents_t<T>`: IFNDR;
3. `auto(t.data())` valid "of pointer to object type";
4. `ranges::begin(t)` valid with a type modeling `contiguous_iterator`:
   `to_address(ranges::begin(t))`;
5. otherwise ill-formed. -/
def dataCore (T : QualType) : Outcome :=
  if incompleteArray env T then .illFormedNDR
  else
    match memberCandidate env .data T isPointerToObject with
    | some P => .ok (.member .data) P
    | none =>
      match (beginCore env T).type? with
      | some I =>
        if env.contiguousIterator I then
          match env.toAddress I with
          | some P => .ok (.toAddress (.call .begin T)) P
          | none => .illFormed
        else .illFormed
      | none => .illFormed

/-- [range.prim.data]/2: `ranges::data(E)`. -/
def data (E : Subexpr) : Outcome := rvalueGuard env E (dataCore env E.type)

/-! ## [range.prim.cdata] -/

/-- [range.prim.cdata]: `template<class T> constexpr auto
as-const-pointer(const T* p) noexcept { return p; }` — the result type for
an argument type: a pointer `X*` is converted to `const X*`; other argument
types do not match the parameter. -/
def asConstPointerType : CppType → Option CppType
  | .pointer q => some (.pointer (q.addCV .c))
  | _ => none

/-- [range.prim.cdata]/1: `ranges::cdata(E)` is ill-formed for a non-borrowed
rvalue, otherwise expression-equivalent to
`as-const-pointer(ranges::data(possibly-const-range(t)))`. -/
def cdata (E : Subexpr) : Outcome :=
  rvalueGuard env E <|
    viaPossiblyConst env (dataCore env) (fun R P =>
      match asConstPointerType P with
      | some C => .ok (.asConstPointer (.call .data R)) C
      | none => .illFormed) E.type

/-! ## The customization point objects together -/

/-- The meaning of `ranges::X(E)` for each customization point object `X` of
[range.access] (paragraph 1 of each subclause names the object; this is what
invoking it denotes). -/
def CPO.resolve : CPO → Subexpr → Outcome
  | .begin => Ranges.Part01.begin env | .end_ => Ranges.Part01.end_ env
  | .cbegin => Ranges.Part01.cbegin env | .cend => Ranges.Part01.cend env
  | .rbegin => Ranges.Part01.rbegin env | .rend => Ranges.Part01.rend env
  | .crbegin => Ranges.Part01.crbegin env | .crend => Ranges.Part01.crend env
  | .size => Ranges.Part01.size env | .reserveHint => Ranges.Part01.reserveHint env | .ssize => Ranges.Part01.ssize env
  | .empty => Ranges.Part01.empty env | .data => Ranges.Part01.data env | .cdata => Ranges.Part01.cdata env

/-- The customization point objects whose first bullet rejects non-borrowed
rvalues. -/
def CPO.rejectsUnborrowedRvalues : CPO → Bool
  | .size | .reserveHint | .ssize | .empty => false
  | _ => true

/-- First bullet of [range.access.begin]/2, [range.access.end]/2,
[range.access.cbegin]/1, [range.access.cend]/1, [range.access.rbegin]/2,
[range.access.rend]/2, [range.access.crbegin]/1, [range.access.crend]/1,
[range.prim.data]/2, [range.prim.cdata]/1: on an rvalue whose type does not
enable borrowing, the call is ill-formed (diagnosably). -/
theorem CPO.rvalue_illFormed (c : CPO) (E : Subexpr) (hc : c.rejectsUnborrowedRvalues = true)
    (hE : rvalueNotBorrowed env E = true) : c.resolve env E = .illFormed := by
  cases c <;>
    simp_all [CPO.resolve, CPO.rejectsUnborrowedRvalues, Ranges.Part01.begin, Ranges.Part01.end_,
      Ranges.Part01.cbegin, Ranges.Part01.cend, Ranges.Part01.rbegin, Ranges.Part01.rend, Ranges.Part01.crbegin,
      Ranges.Part01.crend, Ranges.Part01.data, Ranges.Part01.cdata, rvalueGuard]

/-- For an lvalue argument the first bullet never applies: `ranges::begin(t)`
is given by the remaining bullets (this is how the other objects use
`ranges::begin(t)`). -/
theorem begin_lvalue (E : Subexpr) : begin env E.t = beginCore env E.type := by
  simp [begin, rvalueGuard, rvalueNotBorrowed, Subexpr.t, ValueCategory.isRvalue]

/-- Likewise for `ranges::end(t)`. -/
theorem end_lvalue (E : Subexpr) : end_ env E.t = endCore env E.type := by
  simp [end_, rvalueGuard, rvalueNotBorrowed, Subexpr.t, ValueCategory.isRvalue]

/-- [range.prim.size]/2, [range.prim.ssize]/2, [range.prim.size.hint]/2,
[range.prim.empty]/2 have no value-category bullet: the result for `E` is
the result for `t`. -/
theorem CPO.valueCategory_irrelevant (c : CPO) (E : Subexpr)
    (hc : c.rejectsUnborrowedRvalues = false) : c.resolve env E = c.resolve env E.t := by
  cases c <;> simp_all [CPO.resolve, CPO.rejectsUnborrowedRvalues, Ranges.Part01.size,
    Ranges.Part01.ssize, Ranges.Part01.reserveHint, Ranges.Part01.empty, Subexpr.t]

end CppStd.Ranges.Part01

import CppStd.Ranges.Part01.Env

/-!
# [range.access] Range access: `begin`, `end`, `cbegin`, `cend`, `rbegin`, `rend`, `crbegin`, `crend`

Each customization point object is a total function from the argument
subexpression (its type and value category) to an `Outcome`: ill-formed,
ill-formed no diagnostic required, or expression-equivalent to a given
expression of a given type. The bullets of each paragraph are tried in the
draft's order.
-/

namespace CppStd.Ranges.Part01

/-! ## [range.access.general] -/

/-- The customization point objects of [range.access] ([ranges.syn]:
`inline constexpr unspecified begin = unspecified;` …). Paragraph 1 of each
of [range.access.begin] … [range.prim.cdata]: "The name `ranges::X` denotes a
customization point object". -/
inductive CPO where
  | begin | end_ | cbegin | cend | rbegin | rend | crbegin | crend
  | size | reserveHint | ssize | empty | data | cdata
  deriving Repr, DecidableEq

/-- All customization point objects of [range.access], in synopsis order. -/
def CPO.all : List CPO :=
  [.begin, .end_, .cbegin, .cend, .rbegin, .rend, .crbegin, .crend,
   .size, .reserveHint, .ssize, .empty, .data, .cdata]

/-- The name of the object in namespace `std::ranges`. -/
def CPO.spelling : CPO → String
  | .begin => "begin" | .end_ => "end" | .cbegin => "cbegin" | .cend => "cend"
  | .rbegin => "rbegin" | .rend => "rend" | .crbegin => "crbegin" | .crend => "crend"
  | .size => "size" | .reserveHint => "reserve_hint" | .ssize => "ssize"
  | .empty => "empty" | .data => "data" | .cdata => "cdata"

/-- [range.access.general]/1: "In addition to being available via inclusion
of the `<ranges>` header, the customization point objects in [range.access]
are available when the header `<iterator>` is included." -/
def CPO.availableIn (_ : CPO) : List Header := [.ranges, .iterator]

/-- [range.access.general]/1: every customization point object is available
from both headers. -/
theorem CPO.available_iterator (c : CPO) : Header.iterator ∈ c.availableIn ∧
    Header.ranges ∈ c.availableIn := by simp [CPO.availableIn]

/-- [ranges.syn]: `CPO.all` lists every customization point object. -/
theorem CPO.all_complete (c : CPO) : c ∈ CPO.all := by cases c <;> simp [CPO.all]

/-- A subexpression `E` as [range.access] sees it: its type `T` (never a
reference type, [expr.type]/1) and value category. -/
structure Subexpr where
  type : QualType
  cat : ValueCategory

/-- [range.access.general]/2: what the *reified object* of a subexpression
`E` denotes. -/
inductive ReifiedObject where
  /-- "the same object as `E` if `E` is a glvalue" -/
  | sameObject
  /-- "the result of applying the temporary materialization conversion
  ([conv.rval]) to `E` otherwise" -/
  | materializedTemporary
  deriving Repr, DecidableEq

/-- [range.access.general]/2: the reified object of `E`. -/
def Subexpr.reified (E : Subexpr) : ReifiedObject :=
  if E.cat.isGlvalue then .sameObject else .materializedTemporary

/-- "let `t` be an lvalue that denotes the reified object for `E`": `t` has
the type of `E` and is an lvalue. -/
def Subexpr.t (E : Subexpr) : Subexpr := { type := E.type, cat := .lvalue }

/-- [range.access.general]/2: temporary materialization is applied exactly to
prvalues. -/
theorem Subexpr.reified_materialized_iff (E : Subexpr) :
    E.reified = .materializedTemporary ↔ E.cat = .prvalue := by
  cases E with | mk T c => cases c <;> simp [Subexpr.reified, ValueCategory.isGlvalue]

/-- `t` denotes the same object as itself: reifying `t` is the identity. -/
theorem Subexpr.t_reified (E : Subexpr) : E.t.reified = .sameObject ∧ E.t.t = E.t := by
  simp [Subexpr.t, Subexpr.reified, ValueCategory.isGlvalue]

/-! ## Expressions and outcomes -/

/-- The expressions that the customization point objects are
"expression-equivalent to" ([defns.expression.equivalent]). `t` is the
lvalue denoting the reified object. -/
inductive Expr where
  /-- `t + n` for an array `t` (`t + 0`, `t + extent_v<T>`). -/
  | arrayPlus (n : Nat)
  /-- `auto(t.name())`. -/
  | member (name : Name)
  /-- `auto(name(t))` with `name` found by argument-dependent lookup only. -/
  | adl (name : Name)
  /-- `auto(extent_v<T>)` with the value of the extent. -/
  | extent (n : Nat)
  /-- `ranges::cpo(x)` where `x` is `t` or *possibly-const-range*`(t)`, an
  lvalue of the given type. -/
  | call (cpo : CPO) (argType : QualType)
  /-- `make_reverse_iterator(e)`. -/
  | makeReverseIterator (e : Expr)
  /-- `const_iterator<decltype(U)>(U)`; the type is `const_iterator<decltype(U)>`. -/
  | constIterator (type : CppType) (e : Expr)
  /-- `const_sentinel<decltype(U)>(U)`. -/
  | constSentinel (type : CppType) (e : Expr)
  /-- `a - b`. -/
  | sub (a b : Expr)
  /-- *to-unsigned-like*`(e)`. -/
  | toUnsignedLike (e : Expr)
  /-- `static_cast<D>(e)`. -/
  | staticCast (type : CppType) (e : Expr)
  /-- `bool(e)`. -/
  | boolCast (e : Expr)
  /-- `(e == 0)`. -/
  | eqZero (e : Expr)
  /-- `a == b`. -/
  | eq (a b : Expr)
  /-- `to_address(e)`. -/
  | toAddress (e : Expr)
  /-- *as-const-pointer*`(e)`. -/
  | asConstPointer (e : Expr)
  deriving DecidableEq

/-- The meaning the draft assigns to `ranges::X(E)`. -/
inductive Outcome where
  /-- "is ill-formed" (diagnosable). -/
  | illFormed
  /-- "is ill-formed with no diagnostic required". -/
  | illFormedNDR
  /-- "is expression-equivalent to" `expr`, whose type is `type`. -/
  | ok (expr : Expr) (type : CppType)
  deriving DecidableEq

namespace Outcome

/-- The translation-time status of the call. -/
def conformance : Outcome → Conformance
  | illFormed => .illFormed
  | illFormedNDR => .illFormedNDR
  | ok .. => .wellFormed

/-- "`ranges::X(E)` is a valid expression". -/
def isValid : Outcome → Bool
  | ok .. => true
  | _ => false

/-- The type of the call when valid. -/
def type? : Outcome → Option CppType
  | ok _ t => some t
  | _ => none

/-- The expression the call is equivalent to when valid. -/
def expr? : Outcome → Option Expr
  | ok e _ => some e
  | _ => none

/-- [range.access.begin]/3 and the identical notes of the sibling
subclauses: "Diagnosable ill-formed cases above result in substitution
failure when `ranges::X(E)` appears in the immediate context of a template
instantiation." -/
def substitutionFailure : Outcome → Bool
  | illFormed => true
  | _ => false

/-- [range.access.begin]/2: an outcome is a valid expression exactly when
the program is well-formed at that point. -/
theorem isValid_iff_wellFormed (o : Outcome) : o.isValid = true ↔ o.conformance = .wellFormed := by
  cases o <;> simp [isValid, conformance]

/-- The note: exactly the diagnosable ill-formed outcomes are substitution
failures; a valid call is not one, and the no-diagnostic-required case is not
diagnosable. -/
theorem substitutionFailure_iff (o : Outcome) :
    o.substitutionFailure = true ↔ o.conformance = .illFormed := by
  cases o <;> simp [substitutionFailure, conformance]

/-- [range.access.begin]/2: a call has a type exactly when it is valid. -/
theorem type?_isSome (o : Outcome) : o.type?.isSome = o.isValid := by
  cases o <;> rfl

end Outcome

variable (env : Env)

/-! ## Shared bullets -/

/-- First bullet of [range.access.begin]/2, [range.access.end]/2,
[range.access.cbegin]/1, [range.access.cend]/1, [range.access.rbegin]/2,
[range.access.rend]/2, [range.access.crbegin]/1, [range.access.crend]/1,
[range.prim.data]/2, [range.prim.cdata]/1: "`E` is an rvalue and
`enable_borrowed_range<remove_cv_t<T>>` is `false`". -/
def rvalueNotBorrowed (E : Subexpr) : Bool :=
  E.cat.isRvalue && !env.enableBorrowedRange (removeCV E.type).ty

/-- Apply the "rvalue and not borrowed ⇒ ill-formed" bullet, otherwise
continue with `k`. -/
def rvalueGuard (E : Subexpr) (k : Outcome) : Outcome :=
  if rvalueNotBorrowed env E then .illFormed else k

/-- Second bullet of [range.access.begin]/2 and siblings: "`T` is an array
type and `remove_all_extents_t<T>` is an incomplete type". -/
def incompleteArray (T : QualType) : Bool :=
  isArrayType T && !env.isComplete (removeAllExtents T).ty

/-- The bullet "if `auto(t.name())` is a valid expression whose type
satisfies `p`": a class member access ([expr.ref]) requires `T` to be a
class type. -/
def memberCandidate (name : Name) (T : QualType) (p : CppType → Bool) : Option CppType :=
  if T.ty.isClass then (env.memberCall name T).filter p else none

/-- The bullet "if `T` is a class or enumeration type and `auto(name(t))` is
a valid expression whose type satisfies `p`, where the meaning of `name` is
established as-if by performing argument-dependent lookup only". -/
def adlCandidate (name : Name) (T : QualType) (p : CppType → Bool) : Option CppType :=
  if isClassOrEnum T then (env.adlCall name T).filter p else none

/-- The pair of consecutive bullets "member, otherwise ADL, otherwise `k`"
shared by `begin`, `end`, `rbegin`, `rend`, `size` and `reserve_hint`. -/
def memberThenAdl (name : Name) (T : QualType) (p : CppType → Bool) (k : Outcome) : Outcome :=
  match memberCandidate env name T p with
  | some R => .ok (.member name) R
  | none =>
    match adlCandidate env name T p with
    | some R => .ok (.adl name) R
    | none => k

/-! ## [range.access.begin] -/

/-- [range.access.begin]/2, bullets 2–6, for the lvalue `t` of type `T`. -/
def beginCore (T : QualType) : Outcome :=
  match arrayElement T with
  | some e =>
    -- (2.2) array of incomplete element type: IFNDR; (2.3) `t + 0`
    if incompleteArray env T then .illFormedNDR else .ok (.arrayPlus 0) (.pointer e)
  | none =>
    -- (2.4) member, (2.5) ADL, (2.6) ill-formed
    memberThenAdl env .begin T env.inputOrOutputIterator .illFormed

/-- [range.access.begin]/2: `ranges::begin(E)`. -/
def begin (E : Subexpr) : Outcome := rvalueGuard env E (beginCore env E.type)

/-! ## [range.access.end] -/

/-- [range.access.end]/2, bullets 2–7, for the lvalue `t` of type `T`.
`iterator_t<T>` is the type of `ranges::begin(t)`; when that is not valid no
type "models `sentinel_for<iterator_t<T>>`". -/
def endCore (T : QualType) : Outcome :=
  match T with
  | .mk _ (.array _ bound) =>
    if incompleteArray env T then .illFormedNDR
    else match bound, arrayElement T with
      | some n, some e => .ok (.arrayPlus n) (.pointer e)   -- `t + extent_v<T>`
      | _, _ => .illFormed                                  -- array of unknown bound
  | _ =>
    match (beginCore env T).type? with
    | some I => memberThenAdl env .end_ T (fun S => env.sentinelFor S I) .illFormed
    | none => .illFormed

/-- [range.access.end]/2: `ranges::end(E)`. -/
def end_ (E : Subexpr) : Outcome := rvalueGuard env E (endCore env E.type)

/-! ## `iterator_t`, `range`, `input_range`, *possibly-const-range*

[range.access.cbegin] is stated through *possibly-const-range*
([ranges.syn]), which is constrained by `input_range` ([range.refinements]),
which is defined through `range` ([range.range]) and `iterator_t`
([ranges.syn]); those definitions are therefore placed here. -/

/-- The requires-expression `requires(T& t) { ranges::begin(t); ranges::end(t); }`
of [range.range]/1 evaluated for `U = remove_reference_t<T>`: `t` is an
lvalue of type `U` ([dcl.ref]/6 reference collapsing). -/
def rangeObj (U : QualType) : Bool :=
  (beginCore env U).isValid && (endCore env U).isValid

/-- [range.range]/1: `concept range = requires(T& t) { ranges::begin(t);
ranges::end(t); };` (satisfaction). `T` may be a reference type. -/
def range (T : QualType) : Bool := rangeObj env (removeReference T)

/-- [ranges.syn]: `iterator_t<T> = decltype(ranges::begin(declval<T&>()))`.
`declval<T&>()` is an lvalue of type `remove_reference_t<T>`. -/
def iteratorT (T : QualType) : Option CppType := (beginCore env (removeReference T)).type?

/-- [ranges.syn]: `sentinel_t<R> = decltype(ranges::end(declval<R&>()))`. -/
def sentinelT (T : QualType) : Option CppType := (endCore env (removeReference T)).type?

/-- `input_range` ([range.refinements]/1) for a non-reference type `U`. -/
def inputRangeObj (U : QualType) : Bool :=
  rangeObj env U && (((beginCore env U).type?).map env.inputIterator).getD false

/-- [range.refinements]/1: `concept input_range = range<T> &&
input_iterator<iterator_t<T>>;`. -/
def inputRange (T : QualType) : Bool := inputRangeObj env (removeReference T)

/-- [ranges.syn] *possibly-const-range*:
```
template<input_range R>
constexpr auto& possibly-const-range(R& r) noexcept {
  if constexpr (input_range<const R>) return const_cast<const R&>(r);
  else return r;
}
```
Given the type `R` of the lvalue argument, the type of the lvalue result;
`none` when the constraint `input_range<R>` is not satisfied. -/
def possiblyConstRange (R : QualType) : Option QualType :=
  if inputRangeObj env R then
    some (if inputRangeObj env (R.addCV .c) then R.addCV .c else R)
  else none

/-- [const.iterators.alias]: `template<input_iterator I> using const_iterator`
is `I` if `I` models *constant-iterator*, otherwise `basic_const_iterator<I>`;
`none` if the constraint fails. -/
def constIteratorType (I : CppType) : Option CppType :=
  if env.inputIterator I then
    some (if env.constantIterator I then I else env.basicConstIterator I)
  else none

/-- [const.iterators.alias]: `const_sentinel<S>` is `const_iterator<S>` if `S`
models `input_iterator`, otherwise `S`. -/
def constSentinelType (S : CppType) : CppType :=
  (constIteratorType env S).getD S

/-! ## [range.access.cbegin], [range.access.cend] -/

/-- The second bullet shared by [range.access.cbegin]/1,
[range.access.cend]/1, [range.access.crbegin]/1, [range.access.crend]/1:
"let `U` be `ranges::X(`*possibly-const-range*`(t))`"; continue with `wrap`
given the type `R` of the possibly-const range, and the type of `U`. -/
def viaPossiblyConst (inner : QualType → Outcome) (wrap : QualType → CppType → Outcome)
    (T : QualType) : Outcome :=
  match possiblyConstRange env T with
  | none => .illFormed
  | some R =>
    match inner R with
    | .ok _ U => wrap R U
    | o => o

/-- [range.access.cbegin]/1: `ranges::cbegin(E)` is ill-formed for a
non-borrowed rvalue, otherwise expression-equivalent to
`const_iterator<decltype(U)>(U)` with `U = ranges::begin(possibly-const-range(t))`. -/
def cbegin (E : Subexpr) : Outcome :=
  rvalueGuard env E <|
    viaPossiblyConst env (beginCore env) (fun R U =>
      match constIteratorType env U with
      | some C => .ok (.constIterator C (.call .begin R)) C
      | none => .illFormed) E.type

/-- [range.access.cend]/1: `ranges::cend(E)` is expression-equivalent to
`const_sentinel<decltype(U)>(U)` with `U = ranges::end(possibly-const-range(t))`. -/
def cend (E : Subexpr) : Outcome :=
  rvalueGuard env E <|
    viaPossiblyConst env (endCore env) (fun R U =>
      .ok (.constSentinel (constSentinelType env U) (.call .end_ R)) (constSentinelType env U))
      E.type

/-! ## [range.access.rbegin], [range.access.rend] -/

/-- The fifth bullet of [range.access.rbegin]/2 and [range.access.rend]/2:
"both `ranges::begin(t)` and `ranges::end(t)` are valid expressions of the
same type which models `bidirectional_iterator`"; returns that type. -/
def commonBidirectional (T : QualType) : Option CppType :=
  match (beginCore env T).type?, (endCore env T).type? with
  | some I, some S => if I = S ∧ env.bidirectionalIterator I = true then some I else none
  | _, _ => none

/-- [range.access.rbegin]/2, bullets 2–6. -/
def rbeginCore (T : QualType) : Outcome :=
  if incompleteArray env T then .illFormedNDR
  else
    memberThenAdl env .rbegin T env.inputOrOutputIterator <|
      match commonBidirectional env T with
      | some I => .ok (.makeReverseIterator (.call .end_ T)) (env.reverseIterator I)
      | none => .illFormed

/-- [range.access.rbegin]/2: `ranges::rbegin(E)`. -/
def rbegin (E : Subexpr) : Outcome := rvalueGuard env E (rbeginCore env E.type)

/-- [range.access.rend]/2, bullets 2–6. The sentinel requirement is
`sentinel_for<decltype(ranges::rbegin(E))>`; past the first bullet
`ranges::rbegin(E)` has the type of `ranges::rbegin(t)`. -/
def rendCore (T : QualType) : Outcome :=
  if incompleteArray env T then .illFormedNDR
  else
    let fallback : Outcome :=
      match commonBidirectional env T with
      | some I => .ok (.makeReverseIterator (.call .begin T)) (env.reverseIterator I)
      | none => .illFormed
    match (rbeginCore env T).type? with
    | some RI => memberThenAdl env .rend T (fun S => env.sentinelFor S RI) fallback
    | none => fallback

/-- [range.access.rend]/2: `ranges::rend(E)`. -/
def rend (E : Subexpr) : Outcome := rvalueGuard env E (rendCore env E.type)

/-! ## [range.access.crbegin], [range.access.crend] -/

/-- [range.access.crbegin]/1: `ranges::crbegin(E)` is expression-equivalent
to `const_iterator<decltype(U)>(U)` with
`U = ranges::rbegin(possibly-const-range(t))`. -/
def crbegin (E : Subexpr) : Outcome :=
  rvalueGuard env E <|
    viaPossiblyConst env (rbeginCore env) (fun R U =>
      match constIteratorType env U with
      | some C => .ok (.constIterator C (.call .rbegin R)) C
      | none => .illFormed) E.type

/-- [range.access.crend]/1: `ranges::crend(E)` is expression-equivalent to
`const_sentinel<decltype(U)>(U)` with
`U = ranges::rend(possibly-const-range(t))`. -/
def crend (E : Subexpr) : Outcome :=
  rvalueGuard env E <|
    viaPossiblyConst env (rendCore env) (fun R U =>
      .ok (.constSentinel (constSentinelType env U) (.call .rend R)) (constSentinelType env U))
      E.type

end CppStd.Ranges.Part01

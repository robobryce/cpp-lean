import CppStd.Core

/-!
# [iterator.range] Range access

Formalization of `source/iterators.tex` lines 7134–7408 of the C++ working
draft: the free function templates `begin`, `end`, `cbegin`, `cend`, `rbegin`,
`rend`, `crbegin`, `crend`, `size`, `ssize`, `empty` and `data`.

Model.
* A class type `C` is described by a `ClassModel C`: for each member function
  name the subclause uses and each constness of the object expression, whether
  `c.m()` is a valid expression and, if so, its result type, value and whether
  it is non-throwing. The generic overloads forward to these members; their
  trailing return types `decltype(c.m())` make them non-viable when the member
  call is invalid.
* Built-in arrays `T[N]` are `CArray T N`; pointers into them are `Ptr`.
* `reverse_iterator` ([reverse.iterators]) and `initializer_list`
  ([support.initlist]) get minimal local models.
* The integer types involved in `ssize` are described by a `TypeEnv`.
-/

namespace CppStd.Iterators.Part05

/-! ## Paragraph 1: headers -/

/-- [iterator.range]/1 Library headers relevant to range access; `other` is any
other header. -/
inductive Header where
  | iterator
  | array | deque | flatMap | flatSet | forwardList | hive | inplaceVector
  | list | map | optional | regex | set | simd | span | stacktrace | string
  | stringView | unorderedMap | unorderedSet | valarray | vector
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- [iterator.range]/1 The spelling of a header inside `<...>`. -/
def Header.spelling : Header → String
  | .iterator => "iterator" | .array => "array" | .deque => "deque"
  | .flatMap => "flat_map" | .flatSet => "flat_set"
  | .forwardList => "forward_list" | .hive => "hive"
  | .inplaceVector => "inplace_vector" | .list => "list" | .map => "map"
  | .optional => "optional" | .regex => "regex" | .set => "set"
  | .simd => "simd" | .span => "span" | .stacktrace => "stacktrace"
  | .string => "string" | .stringView => "string_view"
  | .unorderedMap => "unordered_map" | .unorderedSet => "unordered_set"
  | .valarray => "valarray" | .vector => "vector" | .other n => n

/-- [iterator.range]/1 The itemized list: headers, other than `<iterator>`,
whose inclusion makes the function templates of [iterator.range] available,
in the draft's order. -/
def additionalHeaders : List Header :=
  [.array, .deque, .flatMap, .flatSet, .forwardList, .hive, .inplaceVector,
   .list, .map, .optional, .regex, .set, .simd, .span, .stacktrace, .string,
   .stringView, .unorderedMap, .unorderedSet, .valarray, .vector]

/-- [iterator.range] The function templates specified in this subclause. -/
inductive RangeAccessFn where
  | begin | end_ | cbegin | cend | rbegin | rend | crbegin | crend
  | size | ssize | empty | data
  deriving Repr, DecidableEq, Inhabited

/-- [iterator.range]/1 Whether including header `h` makes the function
templates of [iterator.range] available: `<iterator>` or any listed header. -/
def Header.providesRangeAccess (h : Header) : Bool :=
  h == .iterator || additionalHeaders.contains h

/-- [iterator.range]/1 Whether the function template `f` is guaranteed
available in a translation unit that includes exactly the headers `included`
(the guarantee is the same for every function template of the subclause). -/
def available (_f : RangeAccessFn) (included : List Header) : Bool :=
  included.any Header.providesRangeAccess

/-- [iterator.range]/1 Availability holds iff `<iterator>` or one of the
listed headers is included. -/
theorem available_iff (f : RangeAccessFn) (included : List Header) :
    available f included = true ↔
      ∃ h ∈ included, h = .iterator ∨ h ∈ additionalHeaders := by
  simp [available, Header.providesRangeAccess]

/-- [iterator.range]/1 An arbitrary other header gives no guarantee. -/
theorem other_not_provides (n : String) :
    (Header.other n).providesRangeAccess = false := by
  simp [Header.providesRangeAccess, additionalHeaders]

#guard additionalHeaders.length = 21
#guard additionalHeaders.eraseDups.length = 21
#guard additionalHeaders.map Header.spelling =
  ["array", "deque", "flat_map", "flat_set", "forward_list", "hive",
   "inplace_vector", "list", "map", "optional", "regex", "set", "simd", "span",
   "stacktrace", "string", "string_view", "unordered_map", "unordered_set",
   "valarray", "vector"]
#guard available .ssize [.other "cstdio", .stringView]
#guard available .begin [.iterator]
#guard !available .begin [.other "algorithm", .other "memory"]
#guard !available .data []

/-! ## Class types: member calls and overload selection -/

/-- [iterator.range] Constness of the object expression `c` in a member call
`c.m()`. -/
inductive Access where
  | nonConst | const
  deriving Repr, DecidableEq, Inhabited

/-- [iterator.range] A valid call expression on an object of type `C`: its
result type (the `decltype`), its value, and whether `noexcept(expr)` is
`true`. Used both for member calls `c.m()` and for calls to the function
templates of this subclause. -/
structure Call (C : Type) where
  /-- `decltype` of the expression. -/
  R : Type
  /-- The value of the expression for a given object. -/
  eval : C → R
  /-- The value of `noexcept(expr)`. -/
  isNoexcept : Bool

/-- [iterator.range] The member functions that the generic overloads call. -/
inductive Member where
  | begin | end_ | rbegin | rend | crend | size | empty | data
  deriving Repr, DecidableEq, Inhabited

/-- [iterator.range] Description of a class type `C` ([class]): for each member
name and each constness of the lvalue `c`, `some call` when `c.m()` is a valid
expression (member overload resolution already done) and `none` when it is
not. -/
structure ClassModel (C : Type) where
  member : Member → Access → Option (Call C)

/-- [iterator.range] An argument expression of (possibly const) class type:
whether its type is const-qualified, and its value category ([basic.lval]). -/
structure Arg where
  isConst : Bool
  cat : ValueCategory
  deriving Repr, DecidableEq, Inhabited

/-- A non-const lvalue argument. -/
def Arg.lvalue : Arg := ⟨false, .lvalue⟩
/-- A const lvalue argument. -/
def Arg.constLvalue : Arg := ⟨true, .lvalue⟩

/-- [iterator.range] The two function parameter forms of the generic
overloads: `C& c` and `const C& c`. -/
inductive ParamForm where
  | lref | constLref
  deriving Repr, DecidableEq, Inhabited

/-- [iterator.range] Template argument deduction and reference binding
([temp.deduct.call], [dcl.init.ref]) for a parameter form: `C& c` accepts only
lvalues (deducing `C` as const for a const lvalue) and `const C& c` accepts
everything; the result is the constness of `c` inside the function. -/
def ParamForm.bind : ParamForm → Arg → Option Access
  | .lref, ⟨c, .lvalue⟩ => some (if c then .const else .nonConst)
  | .lref, _ => none
  | .constLref, _ => some .const

/-- [iterator.range] Overload resolution among the generic overloads for member
`m` with the given parameter forms. An overload is viable when its parameter
binds and `c.m()` is valid for the resulting constness (otherwise the
`decltype(c.m())` return type removes it). A viable overload binding a
non-const reference is the better match ([over.ics.rank]); otherwise all
viable overloads see a const `c` and denote the same call. The result is the
call the selected overload returns, with the same type (`decltype(c.m())`)
and the same exception specification (`noexcept(noexcept(c.m()))`). -/
def resolve {C : Type} (M : ClassModel C) (params : List ParamForm) (m : Member)
    (arg : Arg) : Option (Call C) :=
  let viable := params.filterMap fun p =>
    (p.bind arg).bind fun acc => (M.member m acc).map fun call => (acc, call)
  match viable.find? (·.1 == Access.nonConst) with
  | some (_, call) => some call
  | none => viable.head?.map (·.2)

/-- [iterator.range] The overload pair `(C& c)`, `(const C& c)`. -/
def bothForms : List ParamForm := [.lref, .constLref]

/-- [iterator.range] The single overload `(const C& c)`. -/
def constForm : List ParamForm := [.constLref]

/-- [iterator.range] With the overload pair, a non-const lvalue for which the
non-const `c.m()` is valid gets exactly that call. -/
theorem resolve_both_lvalue {C : Type} (M : ClassModel C) (m : Member) (f : Call C)
    (h : M.member m .nonConst = some f) :
    resolve M bothForms m Arg.lvalue = some f := by
  cases h' : M.member m .const <;>
    simp [resolve, bothForms, ParamForm.bind, Arg.lvalue, h, h']

/-- [iterator.range] With the overload pair, every argument other than a
non-const lvalue (const lvalues and all rvalues) gets the const `c.m()`. -/
theorem resolve_both_const {C : Type} (M : ClassModel C) (m : Member) (arg : Arg)
    (h : arg ≠ Arg.lvalue) :
    resolve M bothForms m arg = M.member m .const := by
  obtain ⟨c, cat⟩ := arg
  cases c <;> cases cat <;> cases h' : M.member m .const <;>
    simp_all [resolve, bothForms, ParamForm.bind, Arg.lvalue]

/-- [iterator.range] With only `(const C& c)`, every argument gets the const
`c.m()`. -/
theorem resolve_const {C : Type} (M : ClassModel C) (m : Member) (arg : Arg) :
    resolve M constForm m arg = M.member m .const := by
  obtain ⟨c, cat⟩ := arg
  cases h' : M.member m .const <;> simp [resolve, constForm, ParamForm.bind, h']

/-! ## Generic overloads for class types -/

section Generic
variable {C : Type} (M : ClassModel C)

/-- [iterator.range]/2 `begin(C& c)`, `begin(const C& c)`: *Returns:*
`c.begin()`; type `decltype(c.begin())`,
`noexcept(noexcept(c.begin()))`. -/
def begin (arg : Arg) : Option (Call C) := resolve M bothForms .begin arg

/-- [iterator.range]/3 `end(C& c)`, `end(const C& c)`: *Returns:*
`c.end()`. -/
def end_ (arg : Arg) : Option (Call C) := resolve M bothForms .end_ arg

/-- [iterator.range]/6 `cbegin(const C& c)`: *Returns:* `std::begin(c)`, where
`c` is a const lvalue; type `decltype(std::begin(c))`,
`noexcept(noexcept(std::begin(c)))`. -/
def cbegin (_arg : Arg) : Option (Call C) := begin M Arg.constLvalue

/-- [iterator.range]/7 `cend(const C& c)`: *Returns:* `std::end(c)`. -/
def cend (_arg : Arg) : Option (Call C) := end_ M Arg.constLvalue

/-- [iterator.range]/8 `rbegin(C& c)`, `rbegin(const C& c)`: *Returns:*
`c.rbegin()`. -/
def rbegin (arg : Arg) : Option (Call C) := resolve M bothForms .rbegin arg

/-- [iterator.range]/9 `rend(C& c)`, `rend(const C& c)`: *Returns:*
`c.rend()`. -/
def rend (arg : Arg) : Option (Call C) := resolve M bothForms .rend arg

/-- [iterator.range]/14 `crbegin(const C& c)`: *Returns:* `std::rbegin(c)`,
where `c` is a const lvalue. -/
def crbegin (_arg : Arg) : Option (Call C) := rbegin M Arg.constLvalue

/-- [iterator.range]/15 The result of `crend(const C& c)`. The declaration is
`noexcept(noexcept(c.crend())) -> decltype(std::rend(c))`: the return type and
value come from `std::rend(c)` but the exception specification is computed
from the member call `c.crend()`. `exceptionSpec = none` means `c.crend()` is
not a valid expression, so the *noexcept-specifier* cannot be evaluated. -/
structure CrendCall (C : Type) where
  /-- `decltype(std::rend(c))`. -/
  R : Type
  /-- *Returns:* `std::rend(c)`. -/
  eval : C → R
  /-- `noexcept(c.crend())` if that expression is valid. -/
  exceptionSpec : Option Bool

/-- [iterator.range]/15 `crend(const C& c)`: viable when `std::rend(c)` is
valid for the const lvalue `c`; *Returns:* `std::rend(c)`. -/
def crend (_arg : Arg) : Option (CrendCall C) :=
  (rend M Arg.constLvalue).map fun f =>
    { R := f.R, eval := f.eval
      exceptionSpec := (M.member .crend .const).map (·.isNoexcept) }

/-- [iterator.range]/15 Status of a program that needs the exception
specification of a selected `crend` specialization ([except.spec],
[temp.inst]): ill-formed when `c.crend()` is not a valid expression. -/
def CrendCall.conformance {C : Type} (r : CrendCall C) : Conformance :=
  if r.exceptionSpec.isSome then .wellFormed else .illFormed

/-- [iterator.range]/16 `size(const C& c)`: *Returns:* `c.size()`. -/
def size (arg : Arg) : Option (Call C) := resolve M constForm .size arg

/-- [iterator.range]/20 `empty(const C& c)`: *Returns:* `c.empty()`. -/
def empty (arg : Arg) : Option (Call C) := resolve M constForm .empty arg

/-- [iterator.range]/22 `data(C& c)`, `data(const C& c)`: *Returns:*
`c.data()`. -/
def data (arg : Arg) : Option (Call C) := resolve M bothForms .data arg

/-- [iterator.range]/2 On a non-const lvalue, `begin(c)` is the non-const
`c.begin()`. -/
theorem begin_lvalue (f : Call C) (h : M.member .begin .nonConst = some f) :
    begin M Arg.lvalue = some f := resolve_both_lvalue M _ f h

/-- [iterator.range]/3 On a non-const lvalue, `end(c)` is the non-const
`c.end()`. -/
theorem end_lvalue (f : Call C) (h : M.member .end_ .nonConst = some f) :
    end_ M Arg.lvalue = some f := resolve_both_lvalue M _ f h

/-- [iterator.range]/6 `cbegin(c)` is the const `c.begin()` whatever the
argument: it is viable exactly when that member call is valid, and has its
type, value and exception specification. -/
theorem cbegin_eq (arg : Arg) : cbegin M arg = M.member .begin .const :=
  resolve_both_const M _ _ (by decide)

/-- [iterator.range]/7 `cend(c)` is the const `c.end()`. -/
theorem cend_eq (arg : Arg) : cend M arg = M.member .end_ .const :=
  resolve_both_const M _ _ (by decide)

/-- [iterator.range]/14 `crbegin(c)` is the const `c.rbegin()`. -/
theorem crbegin_eq (arg : Arg) : crbegin M arg = M.member .rbegin .const :=
  resolve_both_const M _ _ (by decide)

/-- [iterator.range]/6 `cbegin(c)` and `begin(c)` agree on every argument that
is not a non-const lvalue. -/
theorem cbegin_eq_begin (arg : Arg) (h : arg ≠ Arg.lvalue) :
    cbegin M arg = begin M arg := by
  rw [cbegin_eq]; exact (resolve_both_const M _ arg h).symm

/-- [iterator.range]/15 `crend(c)` is viable exactly when the const `c.rend()`
is valid. -/
theorem crend_isSome (arg : Arg) :
    (crend M arg).isSome = (M.member .rend .const).isSome := by
  simp [crend, rend, resolve_both_const M .rend Arg.constLvalue (by decide)]

/-- [iterator.range]/16 `size(c)` is the const `c.size()`. -/
theorem size_eq (arg : Arg) : size M arg = M.member .size .const :=
  resolve_const M _ arg

/-- [iterator.range]/20 `empty(c)` is the const `c.empty()`. -/
theorem empty_eq (arg : Arg) : empty M arg = M.member .empty .const :=
  resolve_const M _ arg

/-- [iterator.range]/22 On a non-const lvalue, `data(c)` is the non-const
`c.data()`. -/
theorem data_lvalue (f : Call C) (h : M.member .data .nonConst = some f) :
    data M Arg.lvalue = some f := resolve_both_lvalue M _ f h

/-- [iterator.range]/22 On a const lvalue or an rvalue, `data(c)` is the const
`c.data()`. -/
theorem data_const (arg : Arg) (h : arg ≠ Arg.lvalue) :
    data M arg = M.member .data .const := resolve_both_const M _ arg h

end Generic

/-! ## `ssize` for class types -/

/-- [iterator.range]/18 The parts of the type system that `ssize` depends on
and that are owned by other subclauses. -/
structure TypeEnv where
  /-- Widths and signedness of the integral types ([basic.fundamental]). -/
  impl : Implementation
  /-- `ptrdiff_t`: an implementation-defined signed integer type
  ([support.types.layout], [expr.add]). -/
  ptrdiffT : Fundamental
  ptrdiff_signed : ptrdiffT.isSignedInteger = true
  /-- Integer conversion rank ([conv.rank]). -/
  rank : Fundamental → Nat
  /-- `make_signed_t<T>` ([meta.trans.sign]); `none` when its *Mandates*
  (`T` is an integral type other than `bool`, or an enumeration) fail. -/
  makeSigned : Fundamental → Option Fundamental
  makeSigned_signed : ∀ t, t.isSignedInteger = true → makeSigned t = some t
  makeSigned_unsigned : ∀ t, t.isUnsignedInteger = true →
    makeSigned t = some t.toSigned
  makeSigned_bool : makeSigned .bool = none

namespace TypeEnv

/-- [iterator.range]/18 Integral promotion of a signed integer type
([conv.prom]): types of rank below `int` promote to `int`. -/
def promote (E : TypeEnv) (t : Fundamental) : Fundamental :=
  if E.rank t < E.rank .int then .int else t

/-- [iterator.range]/18 `common_type_t<A, B>` for two signed integer types
([meta.trans.other], via the conditional operator [expr.cond] and the usual
arithmetic conversions [expr.arith.conv]): the type itself if both are the
same; otherwise, after integral promotion, the type of greater rank. -/
def commonType (E : TypeEnv) (a b : Fundamental) : Fundamental :=
  if a = b then a
  else if E.rank (E.promote b) ≤ E.rank (E.promote a) then E.promote a
  else E.promote b

/-- `common_type_t<T, T>` is `T`. -/
theorem commonType_self (E : TypeEnv) (a : Fundamental) : E.commonType a a = a := by
  simp [commonType]

end TypeEnv

/-- [iterator.range]/18 Conversion of an integer value to a signed integer
type of width `w` ([conv.integral]/3): the unique value of the destination
type congruent to the source modulo `2^w`. -/
def wrapSigned (w : Nat) (v : Int) : Int :=
  let r := v % (2 : Int) ^ w
  if r < (2 : Int) ^ (w - 1) then r else r - (2 : Int) ^ w

/-- [iterator.range]/18 A value representable in the signed destination type
(width `k + 1`) is unchanged by the `static_cast`. -/
theorem wrapSigned_of_representable (k : Nat) (v : Int)
    (h : -((2 : Int) ^ k) ≤ v ∧ v < (2 : Int) ^ k) : wrapSigned (k + 1) v = v := by
  have hm : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ]; omega
  have hp : (0 : Int) < (2 : Int) ^ k := Int.pow_pos (by decide)
  unfold wrapSigned
  simp only [Nat.add_sub_cancel, hm]
  generalize (2 : Int) ^ k = p at *
  by_cases hv : 0 ≤ v
  · rw [Int.emod_eq_of_lt hv (by omega)]; simp [h.2]
  · have : v % (2 * p) = v + 2 * p := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]
    have : ¬ (v + 2 * p < p) := by omega
    simp [this]

/-- [iterator.range]/18 The result of `wrapSigned` is always representable in
the signed type of width `k + 1`. -/
theorem wrapSigned_range (k : Nat) (v : Int) :
    -((2 : Int) ^ k) ≤ wrapSigned (k + 1) v ∧ wrapSigned (k + 1) v < (2 : Int) ^ k := by
  have hm : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ]; omega
  have hp : (0 : Int) < (2 : Int) ^ k := Int.pow_pos (by decide)
  unfold wrapSigned
  simp only [Nat.add_sub_cancel, hm]
  generalize (2 : Int) ^ k = p at *
  have h1 := Int.emod_nonneg v (b := 2 * p) (by omega)
  have h2 := Int.emod_lt_of_pos v (b := 2 * p) (by omega)
  split <;> omega

#guard wrapSigned 8 255 = -1
#guard wrapSigned 8 127 = 127
#guard wrapSigned 64 (2 ^ 64 - 1) = -1
#guard wrapSigned 64 42 = 42

/-- [iterator.range]/18 A successfully instantiated `ssize(const C& c)`. -/
structure SsizeCall (C : Type) where
  /-- `common_type_t<ptrdiff_t, make_signed_t<decltype(c.size())>>`. -/
  ty : Fundamental
  /-- The returned value, as a mathematical integer. -/
  value : C → Int
  /-- `noexcept(c.size())`. -/
  isNoexcept : Bool

/-- [iterator.range]/18 Outcome of a call `ssize(c)` for a class type. -/
inductive SsizeOutcome (C : Type) where
  /-- `c.size()` is not valid: `noexcept(noexcept(c.size()))` in the
  declaration fails substitution and the overload is not viable. -/
  | notViable
  /-- `make_signed_t` is applied to a type violating its *Mandates*. -/
  | illFormed
  | ok (call : SsizeCall C)

/-- [iterator.range]/18 The body of `ssize(const C& c)` given the valid call
`f` for `c.size()`, its type `sizeTy` (`decltype(c.size())`) and the integer
value `toInt` of its results. *Effects:* equivalent to
`return static_cast<common_type_t<ptrdiff_t,
make_signed_t<decltype(c.size())>>>(c.size());`. -/
def ssizeOf {C : Type} (E : TypeEnv) (sizeTy : Fundamental) (f : Call C)
    (toInt : f.R → Int) : SsizeOutcome C :=
  match E.makeSigned sizeTy with
  | none => .illFormed
  | some s =>
    let ty := E.commonType E.ptrdiffT s
    .ok { ty := ty
          value := fun c => wrapSigned (E.impl.width ty) (toInt (f.eval c))
          isNoexcept := f.isNoexcept }

/-- [iterator.range]/18 `ssize(const C& c)` for a class model: not viable when
`size(c)` (i.e. the const `c.size()`) is not valid, otherwise `ssizeOf` of
that call. -/
def ssize {C : Type} (E : TypeEnv) (M : ClassModel C) (arg : Arg)
    (sizeTy : Fundamental)
    (toInt : (f : Call C) → size M arg = some f → f.R → Int) : SsizeOutcome C :=
  match h : size M arg with
  | none => .notViable
  | some f => ssizeOf E sizeTy f (toInt f h)

/-- [iterator.range]/18 `ssizeOf` never reports "not viable". -/
theorem ssizeOf_ne_notViable {C : Type} (E : TypeEnv) (sizeTy : Fundamental)
    (f : Call C) (toInt : f.R → Int) : ssizeOf E sizeTy f toInt ≠ .notViable := by
  unfold ssizeOf; cases E.makeSigned sizeTy <;> simp

/-- [iterator.range]/18 `ssize` is viable exactly when `size` is. -/
theorem ssize_notViable_iff {C : Type} (E : TypeEnv) (M : ClassModel C) (arg : Arg)
    (sizeTy : Fundamental)
    (toInt : (f : Call C) → size M arg = some f → f.R → Int) :
    ssize E M arg sizeTy toInt = .notViable ↔ size M arg = none := by
  unfold ssize
  split
  · simp [*]
  · simp [*, ssizeOf_ne_notViable]

/-- [iterator.range]/18 When `c.size()` has type `bool`, `ssize(c)` is
ill-formed (the *Mandates* of `make_signed` fail). -/
theorem ssizeOf_bool {C : Type} (E : TypeEnv) (f : Call C) (toInt : f.R → Int) :
    ssizeOf E .bool f toInt = .illFormed := by
  simp [ssizeOf, E.makeSigned_bool]

/-- [iterator.range]/18 When `c.size()` returns an unsigned integer type, the
result type is `common_type_t<ptrdiff_t, S>` with `S` the corresponding signed
type, the value is the converted `c.size()` and the exception specification is
that of `c.size()`. -/
theorem ssizeOf_unsigned {C : Type} (E : TypeEnv) (sizeTy : Fundamental)
    (f : Call C) (toInt : f.R → Int) (hu : sizeTy.isUnsignedInteger = true) :
    ssizeOf E sizeTy f toInt = .ok
      { ty := E.commonType E.ptrdiffT sizeTy.toSigned
        value := fun c => wrapSigned
          (E.impl.width (E.commonType E.ptrdiffT sizeTy.toSigned)) (toInt (f.eval c))
        isNoexcept := f.isNoexcept } := by
  simp [ssizeOf, E.makeSigned_unsigned sizeTy hu]

/-- [iterator.range]/18 When `c.size()` already has type `ptrdiff_t`, `ssize`
returns that type. -/
theorem ssizeOf_ptrdiff {C : Type} (E : TypeEnv) (f : Call C) (toInt : f.R → Int) :
    ssizeOf E E.ptrdiffT f toInt = .ok
      { ty := E.ptrdiffT
        value := fun c => wrapSigned (E.impl.width E.ptrdiffT) (toInt (f.eval c))
        isNoexcept := f.isNoexcept } := by
  simp [ssizeOf, E.makeSigned_signed _ E.ptrdiff_signed, TypeEnv.commonType_self]

/-! ## Built-in arrays -/

/-- [iterator.range]/4 A pointer to (or one past) an element of an array
object ([basic.compound], [expr.add]): the array object, the element index,
and whether the pointee type is const-qualified. -/
structure Ptr where
  obj : Nat
  idx : Nat
  toConst : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [iterator.range]/5 Pointer addition `p + n` ([expr.add]). -/
def Ptr.add (p : Ptr) (n : Nat) : Ptr := { p with idx := p.idx + n }

/-- [iterator.range]/4 An lvalue of array type `T[N]` ([dcl.array]): the
identity of the array object, its elements, whether `T` is const-qualified,
and the requirement of [dcl.array] that the bound is greater than zero. -/
structure CArray (T : Type) (N : Nat) where
  obj : Nat
  elems : Vector T N
  elemConst : Bool
  bound_pos : 0 < N

namespace CArray
variable {T : Type} {N : Nat}

/-- [iterator.range]/4 Indirection through a pointer into the array
([expr.unary.op]); `none` for a pointer that does not point to an element. -/
def deref (a : CArray T N) (p : Ptr) : Option T :=
  if p.obj = a.obj then a.elems[p.idx]? else none

/-- [iterator.range]/4 The elements denoted by the pointer range
`[first, last)` into the array ([iterator.requirements.general]). -/
def rangeElems (a : CArray T N) (first last : Ptr) : List T :=
  if first.obj = a.obj ∧ last.obj = a.obj then
    (a.elems.toList.drop first.idx).take (last.idx - first.idx)
  else []

/-- The same array viewed through `const T (&)[N]`. -/
def asConst (a : CArray T N) : CArray T N := { a with elemConst := true }

end CArray

/-- [iterator.range] An unconditionally `noexcept` function with parameter
type `A` and return type `R`, as a `Call`. -/
def noexceptCall {A R : Type} (f : A → R) : Call A := ⟨R, f, true⟩

section Arrays
variable {T : Type} {N : Nat}

/-- [iterator.range]/4 `template<class T, size_t N> constexpr T*
begin(T (&array)[N]) noexcept;` *Returns:* `array` (the array-to-pointer
conversion [conv.array]: a pointer to the first element). -/
def beginArray (a : CArray T N) : Ptr := ⟨a.obj, 0, a.elemConst⟩

/-- [iterator.range]/5 `template<class T, size_t N> constexpr T*
end(T (&array)[N]) noexcept;` *Returns:* `array + N`. -/
def endArray (a : CArray T N) : Ptr := (beginArray a).add N

/-- [iterator.range]/6 `cbegin` applied to an array: `std::begin(c)` with `c`
of type `const T (&)[N]`, yielding `const T*`. -/
def cbeginArray (a : CArray T N) : Ptr := beginArray a.asConst

/-- [iterator.range]/7 `cend` applied to an array: `std::end(c)` with `c` of
type `const T (&)[N]`. -/
def cendArray (a : CArray T N) : Ptr := endArray a.asConst

/-- [iterator.range]/4 `end(array) - begin(array)` is `N`. -/
theorem endArray_idx (a : CArray T N) :
    (endArray a).idx = (beginArray a).idx + N := rfl

/-- [iterator.range]/4 `begin(array) + k` points to element `k`. -/
theorem deref_beginArray_add (a : CArray T N) (k : Nat) (hk : k < N) :
    a.deref ((beginArray a).add k) = some a.elems[k] := by
  simp [CArray.deref, beginArray, Ptr.add, hk]

/-- [iterator.range]/5 `end(array)` is past the end: not dereferenceable. -/
theorem deref_endArray (a : CArray T N) : a.deref (endArray a) = none := by
  simp [CArray.deref, endArray, beginArray, Ptr.add]

/-- [iterator.range]/4–5 `[begin(array), end(array))` denotes exactly the
elements of the array, in order. -/
theorem rangeElems_begin_end (a : CArray T N) :
    a.rangeElems (beginArray a) (endArray a) = a.elems.toList := by
  simp [CArray.rangeElems, beginArray, endArray, Ptr.add, List.take_of_length_le]

/-- [iterator.range]/6–7 `cbegin`/`cend` on an array give pointers to const
with the same positions as `begin`/`end`. -/
theorem cbeginArray_spec (a : CArray T N) :
    cbeginArray a = { beginArray a with toConst := true } ∧
    cendArray a = { endArray a with toConst := true } := ⟨rfl, rfl⟩

/-- [iterator.range]/10 Minimal model of `reverse_iterator<Iterator>`
([reverse.iterators]): the exposition-only member `current`. -/
structure ReverseIterator (It : Type) where
  current : It
  deriving Repr, DecidableEq, Inhabited

/-- [reverse.iter.elem] `*r` for `reverse_iterator<T*>`: `*--tmp` where `tmp`
is a copy of `current`; `none` if `current` is the start of the array. -/
def ReverseIterator.deref (a : CArray T N) (r : ReverseIterator Ptr) : Option T :=
  if r.current.idx = 0 then none
  else a.deref { r.current with idx := r.current.idx - 1 }

/-- [reverse.iter.nav] `r + n` for `reverse_iterator<T*>`:
`reverse_iterator(current - n)`. -/
def ReverseIterator.advance (r : ReverseIterator Ptr) (n : Nat) : ReverseIterator Ptr :=
  ⟨{ r.current with idx := r.current.idx - n }⟩

/-- [iterator.range]/10 The elements visited by iterating the reverse range
`[first, last)`. -/
def reverseElems (a : CArray T N) (first last : ReverseIterator Ptr) : List T :=
  (List.range (first.current.idx - last.current.idx)).filterMap fun k =>
    (first.advance k).deref a

/-- [iterator.range]/10 `template<class T, size_t N> constexpr
reverse_iterator<T*> rbegin(T (&array)[N]) noexcept;` *Returns:*
`reverse_iterator<T*>(array + N)`. -/
def rbeginArray (a : CArray T N) : ReverseIterator Ptr := ⟨endArray a⟩

/-- [iterator.range]/11 `template<class T, size_t N> constexpr
reverse_iterator<T*> rend(T (&array)[N]) noexcept;` *Returns:*
`reverse_iterator<T*>(array)`. -/
def rendArray (a : CArray T N) : ReverseIterator Ptr := ⟨beginArray a⟩

/-- [iterator.range]/14 `crbegin` applied to an array: `std::rbegin(c)` with
`c` of type `const T (&)[N]`, a `reverse_iterator<const T*>`. -/
def crbeginArray (a : CArray T N) : ReverseIterator Ptr := rbeginArray a.asConst

/-- [iterator.range]/15 `crend` applied to an array: its value would be
`std::rend(c)`, but the declared exception specification
`noexcept(noexcept(c.crend()))` names a member call that is not valid for an
array type, so `exceptionSpec` is `none`. -/
def crendArray : CrendCall (CArray T N) :=
  { R := ReverseIterator Ptr, eval := fun a => rendArray a.asConst
    exceptionSpec := none }

/-- [iterator.range]/15 As specified, needing the exception specification of
`crend` for an array argument is ill-formed. -/
theorem crendArray_conformance :
    (crendArray (T := T) (N := N)).conformance = .illFormed := rfl

/-- [iterator.range]/10 The `k`-th element of the reverse range starting at
`rbegin(array)` is element `N - 1 - k` of the array. -/
theorem deref_rbeginArray_advance (a : CArray T N) (k : Nat) (hk : k < N) :
    ((rbeginArray a).advance k).deref a = a.elems[N - 1 - k]? := by
  have h1 : ¬ (N - k = 0) := by omega
  have h2 : N - k - 1 = N - 1 - k := by omega
  simp [ReverseIterator.deref, ReverseIterator.advance, rbeginArray, endArray,
    beginArray, Ptr.add, CArray.deref, h1, h2]

/-- [iterator.range]/11 `rend(array)` is not dereferenceable. -/
theorem deref_rendArray (a : CArray T N) : (rendArray a).deref a = none := by
  simp [ReverseIterator.deref, rendArray, beginArray]

/-- [iterator.range]/10–11 The reverse range `[rbegin(array), rend(array))`
has `N` positions. -/
theorem rbegin_rend_distance (a : CArray T N) :
    (rbeginArray a).current.idx - (rendArray a).current.idx = N := by
  simp [rbeginArray, rendArray, endArray, beginArray, Ptr.add]

/-- [iterator.range]/17 `template<class T, size_t N> constexpr size_t
size(const T (&array)[N]) noexcept;` *Returns:* `N`. -/
def sizeArray (_a : CArray T N) : Nat := N

/-- [iterator.range]/19 `template<class T, ptrdiff_t N> constexpr ptrdiff_t
ssize(const T (&array)[N]) noexcept;` *Returns:* `N`, as a value of the signed
type `ptrdiff_t`. -/
def ssizeArray (_a : CArray T N) : Int := N

/-- [iterator.range]/19 The array form of `ssize` deduces the bound as a
`ptrdiff_t` non-type argument, so it is viable only when `N` is representable
in `ptrdiff_t` ([temp.deduct.type]). -/
def ssizeArrayViable (E : TypeEnv) (_a : CArray T N) : Prop :=
  E.impl.representable E.ptrdiffT (N : Int)

/-- [iterator.range]/21 `template<class T, size_t N> constexpr bool
empty(const T (&array)[N]) noexcept;` *Returns:* `false`. -/
def emptyArray (_a : CArray T N) : Bool := false

/-- [iterator.range]/23 `template<class T, size_t N> constexpr T*
data(T (&array)[N]) noexcept;` *Returns:* `array`. -/
def dataArray (a : CArray T N) : Ptr := beginArray a

/-- [iterator.range]/4, /5, /10, /11, /17, /21, /23 The array overloads as
calls: each is declared `noexcept`, with the stated return type. -/
def arrayOverload : RangeAccessFn → Option (Call (CArray T N))
  | .begin => some (noexceptCall beginArray)
  | .end_ => some (noexceptCall endArray)
  | .rbegin => some (noexceptCall rbeginArray)
  | .rend => some (noexceptCall rendArray)
  | .size => some (noexceptCall sizeArray)
  | .ssize => some (noexceptCall ssizeArray)
  | .empty => some (noexceptCall emptyArray)
  | .data => some (noexceptCall dataArray)
  | .cbegin => some (noexceptCall cbeginArray)
  | .cend => some (noexceptCall cendArray)
  | .crbegin => some (noexceptCall crbeginArray)
  | .crend => none

/-- [iterator.range] Every array overload is non-throwing; `cbegin`, `cend`
and `crbegin` inherit this through `noexcept(noexcept(std::begin(c)))` etc. -/
theorem arrayOverload_noexcept (fn : RangeAccessFn) (f : Call (CArray T N))
    (h : arrayOverload fn = some f) : f.isNoexcept = true := by
  cases fn <;> simp [arrayOverload, noexceptCall] at h <;> subst h <;> rfl

/-- [iterator.range]/17, /19 `ssize(array)` and `size(array)` are the same
number. -/
theorem ssizeArray_eq_size (a : CArray T N) : ssizeArray a = (sizeArray a : Int) := rfl

/-- [iterator.range]/21 `empty(array)` agrees with `size(array) == 0`: an
array bound is never zero ([dcl.array]). -/
theorem emptyArray_iff (a : CArray T N) : emptyArray a = (sizeArray a == 0) := by
  have := a.bound_pos
  simp [emptyArray, sizeArray]; omega

/-- [iterator.range]/23 `data(array)` equals `begin(array)` and points to the
first element. -/
theorem dataArray_spec (a : CArray T N) :
    dataArray a = beginArray a ∧ a.deref (dataArray a) = some (a.elems[0]'a.bound_pos) := by
  refine ⟨rfl, ?_⟩
  simpa [Ptr.add, dataArray] using deref_beginArray_add a 0 a.bound_pos

/-- [iterator.range]/17 `size(array)` is the length of
`[begin(array), end(array))`. -/
theorem sizeArray_eq_distance (a : CArray T N) :
    sizeArray a = (endArray a).idx - (beginArray a).idx := by
  simp [sizeArray, endArray, beginArray, Ptr.add]

end Arrays

/-! ## `initializer_list` -/

/-- [iterator.range]/12 Minimal model of `initializer_list<E>`
([support.initlist]): a view of a backing array of `const E` identified by
`obj`; `begin()` and `end()` return `const E*`. -/
structure InitializerList (E : Type) where
  obj : Nat
  elems : List E

namespace InitializerList
variable {E : Type}

/-- [support.initlist.access] `il.begin()`: pointer to the first element. -/
def begin (il : InitializerList E) : Ptr := ⟨il.obj, 0, true⟩
/-- [support.initlist.access] `il.end()`: `begin() + size()`. -/
def end_ (il : InitializerList E) : Ptr := ⟨il.obj, il.elems.length, true⟩
/-- [support.initlist.access] `il.size()`. -/
def size (il : InitializerList E) : Nat := il.elems.length

/-- [support.initlist] The members of `initializer_list<E>` relevant here:
`begin`, `end` and `size` are `const noexcept` members; there is no
`rbegin`, `rend`, `crend`, `empty` or `data` member. -/
def classModel : ClassModel (InitializerList E) where
  member
    | .begin, _ => some (noexceptCall begin)
    | .end_, _ => some (noexceptCall end_)
    | .size, _ => some (noexceptCall size)
    | _, _ => none

end InitializerList

/-- [iterator.range]/12 `template<class E> constexpr reverse_iterator<const E*>
rbegin(initializer_list<E> il) noexcept;` *Returns:*
`reverse_iterator<const E*>(il.end())`. -/
def rbeginIL {E : Type} (il : InitializerList E) : ReverseIterator Ptr := ⟨il.end_⟩

/-- [iterator.range]/13 `template<class E> constexpr reverse_iterator<const E*>
rend(initializer_list<E> il) noexcept;` *Returns:*
`reverse_iterator<const E*>(il.begin())`. -/
def rendIL {E : Type} (il : InitializerList E) : ReverseIterator Ptr := ⟨il.begin⟩

/-- [iterator.range]/12–13 The generic `rbegin`/`rend` overloads are not viable
for an `initializer_list` (it has no such members), so the dedicated overloads
are the ones selected. -/
theorem generic_rbegin_rend_IL {E : Type} (arg : Arg) :
    rbegin (InitializerList.classModel (E := E)) arg = none ∧
    rend (InitializerList.classModel (E := E)) arg = none := by
  obtain ⟨c, cat⟩ := arg
  cases c <;> cases cat <;>
    simp [rbegin, rend, resolve, bothForms, ParamForm.bind, InitializerList.classModel]

/-- [iterator.range]/12–13 The reverse iterators produce pointers to const and
span `il.size()` positions. -/
theorem rbeginIL_spec {E : Type} (il : InitializerList E) :
    (rbeginIL il).current.toConst = true ∧ (rendIL il).current.toConst = true ∧
    (rbeginIL il).current.idx - (rendIL il).current.idx = il.size := by
  simp [rbeginIL, rendIL, InitializerList.end_, InitializerList.begin, InitializerList.size]

/-- [iterator.range]/2, /16 The generic overloads applied to an
`initializer_list` forward to its members and are non-throwing. -/
theorem IL_begin_size {E : Type} (arg : Arg) :
    ((begin (InitializerList.classModel (E := E)) arg).map (·.isNoexcept)) = some true ∧
    ((size (InitializerList.classModel (E := E)) arg).map (·.isNoexcept)) = some true := by
  obtain ⟨c, cat⟩ := arg
  cases c <;> cases cat <;>
    simp [begin, size, resolve, bothForms, constForm, ParamForm.bind,
      InitializerList.classModel, noexceptCall]

/-! ## Checks -/

section Checks

/-- `int a[3] = {10, 20, 30};` -/
private def a3 : CArray Nat 3 := ⟨7, #v[10, 20, 30], false, by decide⟩

#guard beginArray a3 = ⟨7, 0, false⟩
#guard endArray a3 = ⟨7, 3, false⟩
#guard (cbeginArray a3).toConst
#guard a3.deref (beginArray a3) = some 10
#guard a3.deref ((beginArray a3).add 2) = some 30
#guard a3.deref (endArray a3) = none
#guard a3.rangeElems (beginArray a3) (endArray a3) = [10, 20, 30]
#guard reverseElems a3 (rbeginArray a3) (rendArray a3) = [30, 20, 10]
#guard reverseElems a3 (crbeginArray a3) (rendArray a3.asConst) = [30, 20, 10]
#guard (rbeginArray a3).deref a3 = some 30
#guard (rendArray a3).deref a3 = none
#guard sizeArray a3 = 3
#guard ssizeArray a3 = 3
#guard emptyArray a3 = false
#guard dataArray a3 = beginArray a3

/-- A vector-like class over `List Nat`: non-const `begin()` returns a
mutable position (`Nat`), const `begin()` a const position (`Int`);
`size()` is `noexcept`, `rbegin()` exists only for const objects, there is no
`data()`. -/
private def vecModel : ClassModel (List Nat) where
  member
    | .begin, .nonConst => some ⟨Nat, fun _ => 0, true⟩
    | .begin, .const => some ⟨Int, fun _ => 0, true⟩
    | .end_, .nonConst => some ⟨Nat, fun c => c.length, false⟩
    | .end_, .const => some ⟨Int, fun c => c.length, false⟩
    | .rbegin, .const => some ⟨Int, fun c => c.length, true⟩
    | .size, _ => some ⟨Nat, fun c => c.length, true⟩
    | .empty, _ => some ⟨Bool, fun c => c.isEmpty, true⟩
    | _, _ => none

example : begin vecModel Arg.lvalue = some ⟨Nat, fun _ => 0, true⟩ := rfl
example : begin vecModel Arg.constLvalue = some ⟨Int, fun _ => 0, true⟩ := rfl
example : begin vecModel ⟨false, .prvalue⟩ = some ⟨Int, fun _ => 0, true⟩ := rfl
example : cbegin vecModel Arg.lvalue = some ⟨Int, fun _ => 0, true⟩ := rfl
example : end_ vecModel Arg.lvalue = some ⟨Nat, fun c => c.length, false⟩ := rfl
#guard (end_ vecModel Arg.lvalue).map (·.isNoexcept) = some false
#guard (rbegin vecModel Arg.lvalue).map (·.isNoexcept) = some true
#guard (crbegin vecModel Arg.lvalue).isSome
#guard (rend vecModel Arg.lvalue).isNone
#guard (crend vecModel Arg.lvalue).isNone
#guard (data vecModel Arg.lvalue).isNone
#guard (empty vecModel ⟨false, .xvalue⟩).map (·.isNoexcept) = some true
example : (size vecModel Arg.lvalue).map (fun f => f.R) = some Nat := rfl

/-- An LP64 implementation. -/
private def lp64 : Implementation where
  charBit := 8
  charBit_ge := by decide
  width
    | .bool | .char | .signedChar | .unsignedChar | .char8T => 8
    | .short | .unsignedShort | .char16T => 16
    | .int | .unsignedInt | .char32T | .wcharT => 32
    | _ => 64
  charIsSigned := true
  wcharIsSigned := true
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> rfl

/-- LP64 type environment: `ptrdiff_t` is `long`. -/
private def env64 : TypeEnv where
  impl := lp64
  ptrdiffT := .long
  ptrdiff_signed := rfl
  rank
    | .signedChar | .unsignedChar => 1
    | .short | .unsignedShort => 2
    | .int | .unsignedInt => 3
    | .long | .unsignedLong => 4
    | .longLong | .unsignedLongLong => 5
    | _ => 0
  makeSigned t :=
    if t.isSignedInteger then some t
    else if t.isUnsignedInteger then some t.toSigned else none
  makeSigned_signed := by intro t h; simp [h]
  makeSigned_unsigned := by
    intro t h
    cases t <;> simp_all [Fundamental.isSignedInteger, Fundamental.isUnsignedInteger,
      Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.toSigned]
  makeSigned_bool := by decide

#guard env64.commonType .long .long = .long
#guard env64.commonType .long .int = .long
#guard env64.commonType .long .short = .long
#guard env64.commonType .long .longLong = .longLong
#guard env64.commonType .short .signedChar = .int

example : size vecModel Arg.lvalue = some ⟨Nat, fun c => c.length, true⟩ := rfl

/-- `ssize(v)` for the vector-like class, whose `size()` returns
`unsigned long`. -/
private def vecSsize : SsizeOutcome (List Nat) :=
  ssizeOf env64 .unsignedLong ⟨Nat, fun c => c.length, true⟩ (fun n => (n : Int))

#guard (match vecSsize with
  | .ok r => r.ty == .long && r.isNoexcept && r.value [1, 2, 3] == 3
  | _ => false)

#guard (match ssize env64 vecModel Arg.lvalue .unsignedInt (fun _ _ _ => 5) with
  | .ok r => r.ty == .long && r.value [] == 5
  | _ => false)

#guard (match ssize env64 vecModel Arg.lvalue .bool (fun _ _ _ => 1) with
  | .illFormed => true
  | _ => false)

#guard (match ssize env64 (InitializerList.classModel (E := Nat)) Arg.lvalue
    .unsignedLong (fun _ _ _ => 2) with
  | .ok r => r.isNoexcept && r.value ⟨0, [4, 5]⟩ == 2
  | _ => false)

end Checks

end CppStd.Iterators.Part05

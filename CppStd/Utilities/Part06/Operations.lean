import CppStd.Utilities.Part06.RefWrap

/-!
# [arithmetic.operations], [comparisons], [range.cmp]

The arithmetic and comparison function objects. A function object class is
modelled by its call operator, a function of the operator expression it
evaluates; the operators of the language are supplied through Lean's operator
classes (for the primary templates, on one type `T`; for the transparent
`<void>` specializations, heterogeneously).
-/

namespace CppStd.Utilities.Part06

open ReferenceWrapper (ThreeWay)

/-! ## [arithmetic.operations.general] -/

/-- [arithmetic.operations.general]/1: the basic function object classes the
library provides for the arithmetic operators of the language
([expr.mul], [expr.add], and unary minus). -/
inductive ArithmeticOp where
  | plus | minus | multiplies | divides | modulus | negate
  deriving Repr, DecidableEq

namespace ArithmeticOp

/-- [arithmetic.operations.general]/1: all the arithmetic function object
class templates, in the order of the synopsis. -/
def all : List ArithmeticOp := [plus, minus, multiplies, divides, modulus, negate]

/-- [arithmetic.operations.plus]–[arithmetic.operations.negate]: the operator
token of the expression each call operator returns. -/
def token : ArithmeticOp → String
  | plus => "+" | minus => "-" | multiplies => "*" | divides => "/" | modulus => "%"
  | negate => "-"

/-- [arithmetic.operations.general]: The number of parameters of the call operator: `negate` is unary, the
others binary. -/
def arity : ArithmeticOp → Nat
  | negate => 1
  | _ => 2

/-- [arithmetic.operations.general]: The name of the class template. -/
def className : ArithmeticOp → String
  | plus => "plus" | minus => "minus" | multiplies => "multiplies" | divides => "divides"
  | modulus => "modulus" | negate => "negate"

/-- [arithmetic.operations.general]/1: every arithmetic operation is listed. -/
theorem mem_all (op : ArithmeticOp) : op ∈ all := by cases op <;> simp [all]

end ArithmeticOp

/-- [arithmetic.operations.plus]: The specializations of a function object class template: the primary
template `C<T>` (with the default argument `T = void` selecting the
specialization) and the explicit specialization `C<void>`. -/
inductive Specialization where
  | primary
  | void
  deriving Repr, DecidableEq

/-- [arithmetic.operations.plus] … [comparisons.less.equal]: exactly the
`<void>` specializations declare the member type `is_transparent` (whose
type is unspecified), and their call operators are templates accepting
operands of different types. -/
def Specialization.hasIsTransparent : Specialization → Bool
  | .primary => false
  | .void => true

/-- The integer operations `/` and `%` of [expr.mul]/4 on mathematical
integers: the quotient is truncated towards zero and
`(a/b)*b + a%b == a`. Used to instantiate `divides` and `modulus` in
examples. -/
structure CppInt where
  val : Int
  deriving DecidableEq, Repr

/-- [expr.mul], [expr.add], [expr.unary.op]: built-in `+` on integers. -/
instance : Add CppInt := ⟨fun a b => ⟨a.val + b.val⟩⟩
/-- [expr.mul], [expr.add], [expr.unary.op]: built-in `-` on integers. -/
instance : Sub CppInt := ⟨fun a b => ⟨a.val - b.val⟩⟩
/-- [expr.mul], [expr.add], [expr.unary.op]: built-in `*` on integers. -/
instance : Mul CppInt := ⟨fun a b => ⟨a.val * b.val⟩⟩
/-- [expr.mul], [expr.add], [expr.unary.op]: built-in `/` on integers. -/
instance : Div CppInt := ⟨fun a b => ⟨a.val.tdiv b.val⟩⟩
/-- [expr.mul], [expr.add], [expr.unary.op]: built-in `%` on integers. -/
instance : Mod CppInt := ⟨fun a b => ⟨a.val.tmod b.val⟩⟩
/-- [expr.mul], [expr.add], [expr.unary.op]: built-in `unary -` on integers. -/
instance : Neg CppInt := ⟨fun a => ⟨-a.val⟩⟩

/-! ## [arithmetic.operations.plus] -/

/-- [arithmetic.operations.plus]/1: `plus<T>::operator()(const T& x,
const T& y)` returns `x + y`. -/
def plus {T : Type} [Add T] (x y : T) : T := x + y

/-- [arithmetic.operations.plus]/2: `plus<void>::operator()(T&& t, U&& u)`
returns `std::forward<T>(t) + std::forward<U>(u)`; its return type is the
`decltype` of that expression. -/
def plusVoid {T U R : Type} [HAdd T U R] (t : T) (u : U) : R := t + u

/-- [arithmetic.operations.plus]/1–2: on operands of one type, `plus<>` and
`plus<T>` agree. -/
theorem plusVoid_eq_plus {T : Type} [Add T] (x y : T) : plusVoid x y = plus x y := rfl

/-! ## [arithmetic.operations.minus] -/

/-- [arithmetic.operations.minus]/1: `minus<T>::operator()(const T& x,
const T& y)` returns `x - y`. -/
def minus {T : Type} [Sub T] (x y : T) : T := x - y

/-- [arithmetic.operations.minus]/2: `minus<void>::operator()(T&& t, U&& u)`
returns `std::forward<T>(t) - std::forward<U>(u)`. -/
def minusVoid {T U R : Type} [HSub T U R] (t : T) (u : U) : R := t - u

/-- [arithmetic.operations.minus]/1–2: `minus<>` and `minus<T>` agree. -/
theorem minusVoid_eq_minus {T : Type} [Sub T] (x y : T) : minusVoid x y = minus x y := rfl

/-! ## [arithmetic.operations.multiplies] -/

/-- [arithmetic.operations.multiplies]/1: `multiplies<T>::operator()(const T&
x, const T& y)` returns `x * y`. -/
def multiplies {T : Type} [Mul T] (x y : T) : T := x * y

/-- [arithmetic.operations.multiplies]/2:
`multiplies<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) * std::forward<U>(u)`. -/
def multipliesVoid {T U R : Type} [HMul T U R] (t : T) (u : U) : R := t * u

/-- [arithmetic.operations.multiplies]/1–2: `multiplies<>` and
`multiplies<T>` agree. -/
theorem multipliesVoid_eq_multiplies {T : Type} [Mul T] (x y : T) :
    multipliesVoid x y = multiplies x y := rfl

/-! ## [arithmetic.operations.divides] -/

/-- [arithmetic.operations.divides]/1: `divides<T>::operator()(const T& x,
const T& y)` returns `x / y`. -/
def divides {T : Type} [Div T] (x y : T) : T := x / y

/-- [arithmetic.operations.divides]/2: `divides<void>::operator()(T&& t,
U&& u)` returns `std::forward<T>(t) / std::forward<U>(u)`. -/
def dividesVoid {T U R : Type} [HDiv T U R] (t : T) (u : U) : R := t / u

/-- [arithmetic.operations.divides]/1–2: `divides<>` and `divides<T>`
agree. -/
theorem dividesVoid_eq_divides {T : Type} [Div T] (x y : T) :
    dividesVoid x y = divides x y := rfl

/-! ## [arithmetic.operations.modulus] -/

/-- [arithmetic.operations.modulus]/1: `modulus<T>::operator()(const T& x,
const T& y)` returns `x % y`. -/
def modulus {T : Type} [Mod T] (x y : T) : T := x % y

/-- [arithmetic.operations.modulus]/2: `modulus<void>::operator()(T&& t,
U&& u)` returns `std::forward<T>(t) % std::forward<U>(u)`. -/
def modulusVoid {T U R : Type} [HMod T U R] (t : T) (u : U) : R := t % u

/-- [arithmetic.operations.modulus]/1–2: `modulus<>` and `modulus<T>`
agree. -/
theorem modulusVoid_eq_modulus {T : Type} [Mod T] (x y : T) :
    modulusVoid x y = modulus x y := rfl

/-! ## [arithmetic.operations.negate] -/

/-- [arithmetic.operations.negate]/1: `negate<T>::operator()(const T& x)`
returns `-x`. -/
def negate {T : Type} [Neg T] (x : T) : T := -x

/-- [arithmetic.operations.negate]/2: `negate<void>::operator()(T&& t)`
returns `-std::forward<T>(t)`; `neg` is the unary minus expression on `T`,
whose type `R` may differ from `T` (e.g. after integral promotion). -/
def negateVoid {T R : Type} (neg : T → R) (t : T) : R := neg t

/-- [arithmetic.operations.negate]/1–2: `negate<>` and `negate<T>` agree
when unary minus on `T` yields a `T`. -/
theorem negateVoid_eq_negate {T : Type} [Neg T] (x : T) : negateVoid (- ·) x = negate x := rfl

/-- [arithmetic.operations.plus] … [arithmetic.operations.negate]: the call
operator of the primary template for each arithmetic operation on a type
with the built-in operators; `negate` ignores the second operand. -/
def ArithmeticOp.apply {T : Type} [Add T] [Sub T] [Mul T] [Div T] [Mod T] [Neg T] :
    ArithmeticOp → T → T → T
  | .plus, x, y => Utilities.Part06.plus x y
  | .minus, x, y => Utilities.Part06.minus x y
  | .multiplies, x, y => Utilities.Part06.multiplies x y
  | .divides, x, y => Utilities.Part06.divides x y
  | .modulus, x, y => Utilities.Part06.modulus x y
  | .negate, x, _ => Utilities.Part06.negate x

#guard plus (2 : Int) 3 = 5
#guard minus (2 : Int) 3 = -1
#guard multiplies (2 : Int) 3 = 6
#guard divides (⟨-7⟩ : CppInt) ⟨2⟩ = ⟨-3⟩
#guard modulus (⟨-7⟩ : CppInt) ⟨2⟩ = ⟨-1⟩
#guard negate (5 : Int) = -5
#guard ArithmeticOp.all.map (·.apply (⟨7⟩ : CppInt) ⟨2⟩) = [⟨9⟩, ⟨5⟩, ⟨14⟩, ⟨3⟩, ⟨1⟩, ⟨-7⟩]
-- [functional.syn]/1–2 examples with the function objects
#guard transformBinary plus [1, 2, 3] [10, 20, 30] = ([11, 22, 33] : List Int)
#guard transformUnary negate [1, -2, 3] = ([-1, 2, -3] : List Int)
#guard (ArithmeticOp.all.filter (·.arity = 1)) = [.negate]

/-- [arithmetic.operations.divides]/1, [arithmetic.operations.modulus]/1 with
[expr.mul]/4: for the built-in integer operators,
`multiplies(divides(a, b), b) + modulus(a, b) == a`. -/
theorem divides_modulus (a b : CppInt) :
    plus (multiplies (divides a b) b) (modulus a b) = a := by
  cases a with | mk a => cases b with | mk b =>
  show CppInt.mk (a.tdiv b * b + a.tmod b) = ⟨a⟩
  congr 1
  rw [Int.mul_comm]; exact Int.mul_tdiv_add_tmod a b

/-! ## [comparisons.general] -/

/-- [comparisons.general]/1: the basic function object classes the library
provides for the comparison operators of the language
([expr.rel], [expr.eq]). -/
inductive ComparisonOp where
  | equal_to | not_equal_to | greater | less | greater_equal | less_equal
  deriving Repr, DecidableEq

namespace ComparisonOp

/-- [comparisons.general]/1: all comparison function object class templates,
in the order of the synopsis. -/
def all : List ComparisonOp := [equal_to, not_equal_to, greater, less, greater_equal, less_equal]

/-- [comparisons.equal.to]–[comparisons.less.equal]: the operator token of
the expression each call operator returns. -/
def token : ComparisonOp → String
  | equal_to => "==" | not_equal_to => "!=" | greater => ">" | less => "<"
  | greater_equal => ">=" | less_equal => "<="

/-- [comparisons.general]/2: the templates whose pointer specializations are
required to be consistent with the strict total order over pointers. -/
def isRelational : ComparisonOp → Bool
  | equal_to | not_equal_to => false
  | _ => true

/-- [comparisons.general]/1: every comparison operation is listed. -/
theorem mem_all (op : ComparisonOp) : op ∈ all := by cases op <;> simp [all]

end ComparisonOp

/-- [defns.order.ptr], [comparisons.general]/2: the implementation-defined
strict total order over pointers of a type `P`, together with the built-in
relational operator `<` ([expr.rel]), whose result is unspecified (`none`)
for some pairs of pointers. The total order is consistent with the ordering
imposed by the built-in operators. -/
structure PointerOrder (P : Type) where
  /-- `a` precedes `b` in the implementation-defined strict total order -/
  lt : P → P → Bool
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  total : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true
  /-- built-in `a < b`, where its result is specified -/
  builtinLt : P → P → Option Bool
  consistent : ∀ a b r, builtinLt a b = some r → lt a b = r

namespace PointerOrder

variable {P : Type} (ord : PointerOrder P)

/-- [defns.order.ptr]: a strict total order is asymmetric. -/
theorem asymm (a b : P) (h : ord.lt a b = true) : ord.lt b a = false := by
  cases hb : ord.lt b a with
  | false => rfl
  | true => have := ord.trans a b a h hb; rw [ord.irrefl] at this; cases this

/-- [comparisons.general]/2: `less<P>()(a, b)` for a pointer type `P`. -/
def less (a b : P) : Bool := ord.lt a b

/-- [comparisons.general]/2: `greater<P>()(a, b)` for a pointer type `P`. -/
def greater (a b : P) : Bool := ord.lt b a

/-- [comparisons.general]/2: `less_equal<P>()(a, b)` for a pointer type. -/
def lessEqual (a b : P) : Bool := !ord.lt b a

/-- [comparisons.general]/2: `greater_equal<P>()(a, b)` for a pointer
type. -/
def greaterEqual (a b : P) : Bool := !ord.lt a b

/-- [comparisons.general]/2 (note): if `a < b` is well-defined for pointers
`a` and `b` of type `P`, then `(a < b) == less<P>()(a, b)`. -/
theorem less_eq_builtin (a b : P) (r : Bool) (h : ord.builtinLt a b = some r) :
    ord.less a b = r := ord.consistent a b r h

/-- [comparisons.general]/2 (note): `(a > b) == greater<P>()(a, b)`, the
built-in `a > b` being `b < a` ([expr.rel]). -/
theorem greater_eq_builtin (a b : P) (r : Bool) (h : ord.builtinLt b a = some r) :
    ord.greater a b = r := ord.consistent b a r h

/-- [comparisons.general]/2 (note, "and so forth"): `(a >= b) ==
greater_equal<P>()(a, b)`, the built-in `a >= b` being `!(a < b)`. -/
theorem greaterEqual_eq_builtin (a b : P) (r : Bool) (h : ord.builtinLt a b = some r) :
    ord.greaterEqual a b = !r := by
  simp [greaterEqual, ord.consistent a b r h]

/-- [comparisons.general]/2: `less<P>` is irreflexive. -/
theorem less_irrefl (a : P) : ord.less a a = false := ord.irrefl a

/-- [comparisons.general]/2: `less<P>` is transitive. -/
theorem less_trans (a b c : P) (h₁ : ord.less a b = true) (h₂ : ord.less b c = true) :
    ord.less a c = true := ord.trans a b c h₁ h₂

/-- [comparisons.general]/2: for distinct pointers exactly one of
`less<P>()(a, b)` and `greater<P>()(a, b)` holds. -/
theorem less_xor_greater (a b : P) (h : a ≠ b) : ord.less a b = !ord.greater a b := by
  simp only [less, greater]
  rcases ord.total a b h with h' | h'
  · simp [h', ord.asymm a b h']
  · simp [h', ord.asymm b a h']

/-- [comparisons.general]/2: `less_equal<P>` is `less<P>` or equality. -/
theorem lessEqual_iff (a b : P) :
    ord.lessEqual a b = true ↔ ord.less a b = true ∨ a = b := by
  simp only [lessEqual, less]
  constructor
  · intro h
    by_cases hab : a = b
    · exact Or.inr hab
    · rcases ord.total a b hab with h' | h'
      · exact Or.inl h'
      · simp [h'] at h
  · rintro (h | rfl)
    · simp [ord.asymm a b h]
    · simp [ord.irrefl]

/-- [comparisons.general]/2: `greater_equal<P>()(a, b)` is
`less_equal<P>()(b, a)`. -/
theorem greaterEqual_eq_lessEqual (a b : P) : ord.greaterEqual a b = ord.lessEqual b a := rfl

end PointerOrder

/-- [comparisons.general]: The order of addresses within a flat address space, with the built-in
`<` specified only for pointers into the same array (`a / 8 = b / 8`): an
example `PointerOrder`. -/
def flatPointerOrder : PointerOrder Nat where
  lt a b := decide (a < b)
  irrefl a := by simp
  trans a b c h₁ h₂ := by simp only [decide_eq_true_eq] at *; omega
  total a b h := by simp only [decide_eq_true_eq]; omega
  builtinLt a b := if a / 8 = b / 8 then some (decide (a < b)) else none
  consistent a b r h := by
    split at h
    · exact Option.some.inj h
    · cases h

#guard flatPointerOrder.builtinLt 3 100 = none
#guard flatPointerOrder.less 3 100
#guard flatPointerOrder.greater 100 3
#guard flatPointerOrder.lessEqual 3 3
#guard flatPointerOrder.greaterEqual 100 3

/-- How a comparison expression on operands of types `T` and `U` is
resolved ([over.match.oper]): either it results in a call to a built-in
operator comparing pointers of type `P`, after converting both operands by
the given conversion sequences, or it is some other expression with value
`op t u` of type `R`. -/
inductive CmpDispatch (T U P R : Type) where
  | builtinPointer (convT : T → P) (convU : U → P)
  | other (op : T → U → R)

/-- [comparisons.general]/2, second sentence: the call operator of
`less<void>`, `greater<void>`, `less_equal<void>` and `greater_equal<void>`
yields a result consistent with the implementation-defined strict total
order over pointers if it calls a built-in operator comparing pointers;
otherwise it returns the operator expression (/2 of each class's
subclause). `ptr` is the corresponding pointer specialization. -/
def relationalVoid {T U P : Type} (ptr : P → P → Bool) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  match d with
  | .builtinPointer convT convU => ptr (convT t) (convU u)
  | .other op => op t u

/-! ## [comparisons.equal.to] -/

/-- [comparisons.equal.to]/1: `equal_to<T>::operator()(const T& x,
const T& y)` returns `x == y`. -/
def equalTo {T : Type} [BEq T] (x y : T) : Bool := x == y

/-- [comparisons.equal.to]/2: `equal_to<void>::operator()(T&& t, U&& u)`
returns `std::forward<T>(t) == std::forward<U>(u)`, where `eq` is that
expression. -/
def equalToVoid {T U R : Type} (eq : T → U → R) (t : T) (u : U) : R := eq t u

/-! ## [comparisons.not.equal.to] -/

/-- [comparisons.not.equal.to]/1: `not_equal_to<T>::operator()(const T& x,
const T& y)` returns `x != y`. -/
def notEqualTo {T : Type} [BEq T] (x y : T) : Bool := x != y

/-- [comparisons.not.equal.to]/2: `not_equal_to<void>::operator()(T&& t,
U&& u)` returns `std::forward<T>(t) != std::forward<U>(u)`. -/
def notEqualToVoid {T U R : Type} (ne : T → U → R) (t : T) (u : U) : R := ne t u

/-- [comparisons.equal.to]/1, [comparisons.not.equal.to]/1: for a type whose
`!=` is the rewritten `!(x == y)` ([over.match.oper]), `not_equal_to` is the
negation of `equal_to`. -/
theorem notEqualTo_eq_not_equalTo {T : Type} [BEq T] (x y : T) :
    notEqualTo x y = !equalTo x y := rfl

/-! ## [comparisons.greater] -/

/-- [comparisons.greater]/1: `greater<T>::operator()(const T& x, const T& y)`
returns `x > y`. (For pointer types see `PointerOrder.greater`.) -/
def greater {T : Type} [LT T] [DecidableRel (α := T) (· < ·)] (x y : T) : Bool :=
  decide (x > y)

/-- [comparisons.greater]/2 with [comparisons.general]/2:
`greater<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) > std::forward<U>(u)`. -/
def greaterVoid {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  relationalVoid ord.greater d t u

/-! ## [comparisons.less] -/

/-- [comparisons.less]/1: `less<T>::operator()(const T& x, const T& y)`
returns `x < y`. (For pointer types see `PointerOrder.less`.) -/
def less {T : Type} [LT T] [DecidableRel (α := T) (· < ·)] (x y : T) : Bool :=
  decide (x < y)

/-- [comparisons.less]/2 with [comparisons.general]/2:
`less<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) < std::forward<U>(u)`. -/
def lessVoid {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  relationalVoid ord.less d t u

/-! ## [comparisons.greater.equal] -/

/-- [comparisons.greater.equal]/1: `greater_equal<T>::operator()(const T& x,
const T& y)` returns `x >= y`. (For pointer types see
`PointerOrder.greaterEqual`.) -/
def greaterEqual {T : Type} [LE T] [DecidableRel (α := T) (· ≤ ·)] (x y : T) : Bool :=
  decide (x ≥ y)

/-- [comparisons.greater.equal]/2 with [comparisons.general]/2:
`greater_equal<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) >= std::forward<U>(u)`. -/
def greaterEqualVoid {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  relationalVoid ord.greaterEqual d t u

/-! ## [comparisons.less.equal] -/

/-- [comparisons.less.equal]/1: `less_equal<T>::operator()(const T& x,
const T& y)` returns `x <= y`. (For pointer types see
`PointerOrder.lessEqual`.) -/
def lessEqual {T : Type} [LE T] [DecidableRel (α := T) (· ≤ ·)] (x y : T) : Bool :=
  decide (x ≤ y)

/-- [comparisons.less.equal]/2 with [comparisons.general]/2:
`less_equal<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) <= std::forward<U>(u)`. -/
def lessEqualVoid {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  relationalVoid ord.lessEqual d t u

/-- [comparisons.greater]/1, [comparisons.less]/1: `greater(x, y)` is
`less(y, x)`. -/
theorem greater_eq_less_swap {T : Type} [LT T] [DecidableRel (α := T) (· < ·)] (x y : T) :
    greater x y = less y x := rfl

/-- [comparisons.greater.equal]/1, [comparisons.less.equal]/1:
`greater_equal(x, y)` is `less_equal(y, x)`. -/
theorem greaterEqual_eq_lessEqual_swap {T : Type} [LE T] [DecidableRel (α := T) (· ≤ ·)]
    (x y : T) : greaterEqual x y = lessEqual y x := rfl

/-- [comparisons.less]/2, [comparisons.general]/2: when `less<>` compares
pointers whose built-in comparison is specified, it returns that result. -/
theorem lessVoid_builtin {P : Type} (ord : PointerOrder P) (a b : P) (r : Bool)
    (h : ord.builtinLt a b = some r) :
    lessVoid ord (.builtinPointer id id) a b = r := ord.consistent a b r h

/-- [comparisons.equal.to] … [comparisons.less.equal]: the call operator of
the primary template for each comparison on a type with the built-in
operators. -/
def ComparisonOp.apply {T : Type} [BEq T] [LT T] [LE T] [DecidableRel (α := T) (· < ·)]
    [DecidableRel (α := T) (· ≤ ·)] : ComparisonOp → T → T → Bool
  | .equal_to => equalTo
  | .not_equal_to => notEqualTo
  | .greater => Utilities.Part06.greater
  | .less => Utilities.Part06.less
  | .greater_equal => greaterEqual
  | .less_equal => lessEqual

#guard ComparisonOp.all.map (·.apply (1 : Int) 2) = [false, true, false, true, false, true]
#guard ComparisonOp.all.map (·.apply (2 : Int) 2) = [true, false, false, false, true, true]
#guard lessVoid flatPointerOrder (.builtinPointer id id) 3 100
#guard lessVoid flatPointerOrder (.other fun (a : Int) (b : Nat) => a < b) (-1) 0
#guard greaterEqualVoid flatPointerOrder (.builtinPointer id id) 100 3
#guard equalToVoid (fun (a : Int) (b : Nat) => a == b) 2 2

/-! ## [comparisons.three.way] -/

/-- [concepts.equality]: a conversion `conv` is equality-preserving with
respect to an equality `eqv` on its inputs: equal inputs give equal
outputs. -/
def EqualityPreserving {T P : Type} (eqv : T → T → Prop) (conv : T → P) : Prop :=
  ∀ a b, eqv a b → conv a = conv b

/-- [comparisons.three.way]/2, [range.cmp]/2,9: *Preconditions* shared by
the concept-constrained comparisons. If the expression results in a call to
a built-in operator comparing pointers of type `P`, the conversion sequences
from both `T` and `U` to `P` are equality-preserving; otherwise `T` and `U`
model the relevant concept (`models`: the semantic requirements of
`three_way_comparable_with`, `equality_comparable_with` or
`totally_ordered_with`). -/
def CmpDispatch.Preconditions {T U P R : Type} (d : CmpDispatch T U P R)
    (eqT : T → T → Prop) (eqU : U → U → Prop) (models : Prop) : Prop :=
  match d with
  | .builtinPointer convT convU => EqualityPreserving eqT convT ∧ EqualityPreserving eqU convU
  | .other _ => models

/-- [comparisons.three.way]/3: `compare_three_way::operator()(T&& t, U&& u)`.

* /1 *Constraints*: `T` and `U` satisfy `three_way_comparable_with`
  (`satisfied`); otherwise the call operator is not a candidate (`none`).
* /3 *Effects*: if `t <=> u` results in a call to a built-in operator `<=>`
  comparing pointers of type `P`: returns `strong_ordering::less` if (the
  converted value of) `t` precedes `u` in the implementation-defined strict
  total order over pointers, `strong_ordering::greater` if `u` precedes `t`,
  and otherwise `strong_ordering::equal`. Otherwise, equivalent to
  `return std::forward<T>(t) <=> std::forward<U>(u);`. -/
def compareThreeWay {T U P : Type} (ord : PointerOrder P) (satisfied : Bool)
    (d : CmpDispatch T U P ThreeWay) (t : T) (u : U) : Option ThreeWay :=
  if satisfied then
    some <|
      match d with
      | .builtinPointer convT convU =>
        if ord.lt (convT t) (convU u) then .strong .lt
        else if ord.lt (convU u) (convT t) then .strong .gt
        else .strong .eq
      | .other op => op t u
  else none

/-- [comparisons.three.way]/3: on pointers, `compare_three_way` returns
`strong_ordering::equal` exactly for equal pointers. -/
theorem compareThreeWay_pointer_eq_iff {P : Type} (ord : PointerOrder P) (a b : P) :
    compareThreeWay ord true (.builtinPointer id id) a b = some (.strong .eq) ↔ a = b := by
  simp only [compareThreeWay, ite_true, id]
  constructor
  · intro h
    by_cases hab : a = b
    · exact hab
    · rcases ord.total a b hab with h' | h'
      · simp [h'] at h
      · simp [h', ord.asymm b a h'] at h
  · rintro rfl; simp [ord.irrefl]

/-- [comparisons.three.way]/3: on pointers, `compare_three_way` returns
`strong_ordering::less` exactly when `less<P>` holds. -/
theorem compareThreeWay_pointer_lt_iff {P : Type} (ord : PointerOrder P) (a b : P) :
    compareThreeWay ord true (.builtinPointer id id) a b = some (.strong .lt)
      ↔ ord.less a b = true := by
  simp only [compareThreeWay, ite_true, id, PointerOrder.less]
  by_cases h : ord.lt a b = true <;> by_cases h' : ord.lt b a = true <;> simp [h, h']

/-- [comparisons.three.way]/3: swapping pointer operands swaps the
ordering. -/
theorem compareThreeWay_pointer_swap {P : Type} (ord : PointerOrder P) (a b : P) :
    compareThreeWay ord true (.builtinPointer id id) b a =
      (compareThreeWay ord true (.builtinPointer id id) a b).map fun
        | .strong o => .strong o.swap
        | r => r := by
  simp only [compareThreeWay, ite_true, id]
  by_cases h : ord.lt a b = true
  · simp [h, ord.asymm a b h, Ordering.swap]
  · by_cases h' : ord.lt b a = true <;> simp [h, h', Ordering.swap]

#guard compareThreeWay flatPointerOrder true (.builtinPointer id id) 3 100 = some (.strong .lt)
#guard compareThreeWay flatPointerOrder true (.builtinPointer id id) 100 3 = some (.strong .gt)
#guard compareThreeWay flatPointerOrder true (.builtinPointer id id) 7 7 = some (.strong .eq)
#guard compareThreeWay flatPointerOrder true
  (.other fun (a b : Int) => ThreeWay.strong (compare a b)) 1 2 = some (.strong .lt)
#guard compareThreeWay flatPointerOrder false
  (.other fun (a b : Int) => ThreeWay.strong (compare a b)) 1 2 = none

/-! ## [range.cmp] -/

namespace Ranges

/-- [range.cmp]: how the comparison expressions used by the
concept-constrained comparisons resolve for operand types `T` and `U`:
`t == u`, `t < u`, and `u < t` (used by `ranges::greater` and
`ranges::less_equal`, which call `ranges::less` with swapped operands). -/
structure Dispatch (T U P : Type) where
  eq : CmpDispatch T U P Bool
  lt : CmpDispatch T U P Bool
  ltSwapped : CmpDispatch U T P Bool

/-- [range.cmp]/1,4,6,8,11,13: *Constraints*: the call operator is a
candidate only if `T` and `U` satisfy the concept (`equality_comparable_with`
for `equal_to` and `not_equal_to`, `totally_ordered_with` for the others). -/
def constrained {α : Type} (satisfied : Bool) (value : α) : Option α :=
  if satisfied then some value else none

/-- [range.cmp]/3: *Effects* of `ranges::equal_to::operator()(T&& t, U&& u)`:
if `t == u` results in a call to a built-in operator `==` comparing
pointers, returns `false` if either (the converted value of) `t` precedes
`u` or `u` precedes `t` in the implementation-defined strict total order
over pointers and otherwise `true`; otherwise equivalent to
`return std::forward<T>(t) == std::forward<U>(u);`. -/
def equalTo {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  match d with
  | .builtinPointer convT convU =>
    if ord.lt (convT t) (convU u) || ord.lt (convU u) (convT t) then false else true
  | .other op => op t u

/-- [range.cmp]/5: `ranges::not_equal_to::operator()` is equivalent to
`return !ranges::equal_to{}(std::forward<T>(t), std::forward<U>(u));`. -/
def notEqualTo {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  !equalTo ord d t u

/-- [range.cmp]/10: *Effects* of `ranges::less::operator()(T&& t, U&& u)`:
if `t < u` results in a call to a built-in operator `<` comparing pointers,
returns `true` if (the converted value of) `t` precedes `u` in the
implementation-defined strict total order over pointers and otherwise
`false`; otherwise equivalent to
`return std::forward<T>(t) < std::forward<U>(u);`. -/
def less {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : Bool :=
  match d with
  | .builtinPointer convT convU => ord.lt (convT t) (convU u)
  | .other op => op t u

/-- [range.cmp]/7: `ranges::greater::operator()` is equivalent to
`return ranges::less{}(std::forward<U>(u), std::forward<T>(t));`. -/
def greater {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P) (t : T) (u : U) : Bool :=
  less ord d.ltSwapped u t

/-- [range.cmp]/12: `ranges::greater_equal::operator()` is equivalent to
`return !ranges::less{}(std::forward<T>(t), std::forward<U>(u));`. -/
def greaterEqual {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P) (t : T) (u : U) :
    Bool :=
  !less ord d.lt t u

/-- [range.cmp]/14: `ranges::less_equal::operator()` is equivalent to
`return !ranges::less{}(std::forward<U>(u), std::forward<T>(t));`. -/
def lessEqual {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P) (t : T) (u : U) :
    Bool :=
  !less ord d.ltSwapped u t

/-- [range.cmp]: The six concept-constrained comparison function objects with their
*Constraints* (/1, /4, /6, /8, /11, /13): `eqSatisfied` is
`equality_comparable_with<T, U>` and `ordSatisfied` is
`totally_ordered_with<T, U>`. -/
def call {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P)
    (eqSatisfied ordSatisfied : Bool) (op : ComparisonOp) (t : T) (u : U) : Option Bool :=
  match op with
  | .equal_to => constrained eqSatisfied (equalTo ord d.eq t u)
  | .not_equal_to => constrained eqSatisfied (notEqualTo ord d.eq t u)
  | .greater => constrained ordSatisfied (greater ord d t u)
  | .less => constrained ordSatisfied (less ord d.lt t u)
  | .greater_equal => constrained ordSatisfied (greaterEqual ord d t u)
  | .less_equal => constrained ordSatisfied (lessEqual ord d t u)

/-- [range.cmp]/2: *Preconditions* of `ranges::equal_to`: if `t == u` calls
a built-in operator `==` comparing pointers of type `P`, the conversion
sequences from both `T` and `U` to `P` are equality-preserving; otherwise
`T` and `U` model `equality_comparable_with`. -/
def EqualToPreconditions {T U P : Type} (d : CmpDispatch T U P Bool)
    (eqT : T → T → Prop) (eqU : U → U → Prop) (modelsEqualityComparableWith : Prop) : Prop :=
  d.Preconditions eqT eqU modelsEqualityComparableWith

/-- [range.cmp]: Exactly one of three conditions is `true`. -/
def exactlyOne (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

/-- [range.cmp]/9, last sentence: for any expressions `ET` and `EU` such
that `decltype((ET))` is `T` and `decltype((EU))` is `U`, exactly one of
`ranges::less{}(ET, EU)`, `ranges::less{}(EU, ET)`, or
`ranges::equal_to{}(ET, EU)` is `true`. -/
def Trichotomy {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P) : Prop :=
  ∀ (t : T) (u : U),
    exactlyOne (less ord d.lt t u) (less ord d.ltSwapped u t) (equalTo ord d.eq t u) = true

/-- [range.cmp]/9: *Preconditions* of `ranges::less`: if `t < u` calls a
built-in operator `<` comparing pointers of type `P`, the conversion
sequences from both `T` and `U` to `P` are equality-preserving; otherwise
`T` and `U` model `totally_ordered_with`. In addition the trichotomy
condition holds. -/
def LessPreconditions {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P)
    (eqT : T → T → Prop) (eqU : U → U → Prop) (modelsTotallyOrderedWith : Prop) : Prop :=
  d.lt.Preconditions eqT eqU modelsTotallyOrderedWith ∧ Trichotomy ord d

/-- [range.cmp]: The dispatch for two operands that are already pointers of type `P`:
every comparison is the built-in pointer comparison. -/
def pointerDispatch (P : Type) : Dispatch P P P where
  eq := .builtinPointer id id
  lt := .builtinPointer id id
  ltSwapped := .builtinPointer id id

/-- [range.cmp]/3: on pointers, `ranges::equal_to` holds exactly for equal
pointers, even where the built-in comparison is unspecified. -/
theorem equalTo_pointer_iff {P : Type} (ord : PointerOrder P) (a b : P) :
    equalTo ord (pointerDispatch P).eq a b = true ↔ a = b := by
  simp only [equalTo, pointerDispatch, id]
  constructor
  · intro h
    by_cases hab : a = b
    · exact hab
    · rcases ord.total a b hab with h' | h' <;> simp [h'] at h
  · rintro rfl; simp [ord.irrefl]

/-- [range.cmp]/9: for pointers the trichotomy precondition always holds:
it follows from the strict total order over pointers. -/
theorem trichotomy_pointer {P : Type} (ord : PointerOrder P) :
    Trichotomy ord (pointerDispatch P) := by
  intro a b
  simp only [less, equalTo, pointerDispatch, id]
  by_cases hab : a = b
  · subst hab; simp [ord.irrefl, exactlyOne]
  · rcases ord.total a b hab with h | h
    · simp [h, ord.asymm a b h, exactlyOne]
    · simp [h, ord.asymm b a h, exactlyOne]

/-- [range.cmp]/9: for pointers and identity conversions the preconditions
of `ranges::less` hold. -/
theorem lessPreconditions_pointer {P : Type} (ord : PointerOrder P) (models : Prop) :
    LessPreconditions ord (pointerDispatch P) Eq Eq models :=
  ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, trichotomy_pointer ord⟩

/-- [range.cmp]/5: `not_equal_to` and `equal_to` never agree. -/
theorem notEqualTo_ne_equalTo {T U P : Type} (ord : PointerOrder P) (d : CmpDispatch T U P Bool)
    (t : T) (u : U) : notEqualTo ord d t u ≠ equalTo ord d t u := by
  simp only [notEqualTo]; cases equalTo ord d t u <;> simp

/-- [range.cmp]/12,14: `greater_equal(t, u)` is the negation of `less(t, u)`
and `less_equal(t, u)` is the negation of `greater(t, u)`. -/
theorem lessEqual_eq_not_greater {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P)
    (t : T) (u : U) : lessEqual ord d t u = !greater ord d t u := rfl

/-- [range.cmp]/9,14: under the trichotomy precondition, `less_equal(t, u)`
holds iff `less(t, u)` or `equal_to(t, u)`. -/
theorem lessEqual_iff {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P)
    (h : Trichotomy ord d) (t : T) (u : U) :
    lessEqual ord d t u = (less ord d.lt t u || equalTo ord d.eq t u) := by
  have := h t u
  simp only [lessEqual]
  revert this
  cases less ord d.lt t u <;> cases less ord d.ltSwapped u t <;> cases equalTo ord d.eq t u <;>
    simp [exactlyOne]

/-- [range.cmp]/9,12: under the trichotomy precondition,
`greater_equal(t, u)` holds iff `greater(t, u)` or `equal_to(t, u)`. -/
theorem greaterEqual_iff {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P)
    (h : Trichotomy ord d) (t : T) (u : U) :
    greaterEqual ord d t u = (greater ord d t u || equalTo ord d.eq t u) := by
  have := h t u
  simp only [greaterEqual, greater]
  revert this
  cases less ord d.lt t u <;> cases less ord d.ltSwapped u t <;> cases equalTo ord d.eq t u <;>
    simp [exactlyOne]

/-- [range.cmp]/9: under the trichotomy precondition `less` and `greater`
are never both `true`. -/
theorem not_less_and_greater {T U P : Type} (ord : PointerOrder P) (d : Dispatch T U P)
    (h : Trichotomy ord d) (t : T) (u : U) :
    (less ord d.lt t u && greater ord d t u) = false := by
  have := h t u
  simp only [greater]
  revert this
  cases less ord d.lt t u <;> cases less ord d.ltSwapped u t <;> cases equalTo ord d.eq t u <;>
    simp [exactlyOne]

/-- [range.cmp]: The dispatch for `int` and `long` operands: ordinary operator
expressions. -/
def intDispatch : Dispatch Int Int Nat where
  eq := .other (· == ·)
  lt := .other (· < ·)
  ltSwapped := .other (· < ·)

#guard ComparisonOp.all.map (call flatPointerOrder intDispatch true true · 1 2)
  = [some false, some true, some false, some true, some false, some true]
#guard ComparisonOp.all.map (call flatPointerOrder intDispatch true true · 2 2)
  = [some true, some false, some false, some false, some true, some true]
-- pointers into different arrays: built-in `<` is unspecified, ranges::less is not
#guard ComparisonOp.all.map (call flatPointerOrder (pointerDispatch Nat) true true · 3 100)
  = [some false, some true, some false, some true, some false, some true]
-- equality_comparable_with but not totally_ordered_with
#guard ComparisonOp.all.map (call flatPointerOrder intDispatch true false · 1 2)
  = [some false, some true, none, none, none, none]

end Ranges

end CppStd.Utilities.Part06

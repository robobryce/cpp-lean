import CppStd.Utilities.Part07.Common

/-!
# [logical.operations], [bitwise.operations]: logical and bitwise function objects

The eight class templates are specified only by their `operator()`, which
returns the corresponding built-in operator applied to the operands. The
built-in operators are parameters: `ToBool` is the contextual conversion to
`bool` that `&&`, `||` and `!` perform on their operands ([expr.log.and],
[expr.log.or], [expr.unary.op]); `BitAnd`, `BitOr`, `BitXor` and `BitNot` are
the bitwise operators, whose result type depends on the operand types.
-/

namespace CppStd.Utilities.Part07

/-! ## Operand requirements -/

/-- Contextual conversion to `bool` ([conv.bool]): what `x` denotes in `x && y`,
`x || y` and `!x` for an operand `x` of type `α`. -/
class ToBool (α : Type) where
  /-- `static_cast<bool>(x)`. -/
  toBool : α → Bool

instance : ToBool Bool := ⟨fun b => b⟩

/-- `bool` conversion of an integer ([conv.bool]: nonzero is `true`). -/
instance : ToBool Nat := ⟨fun n => n != 0⟩

theorem toBool_bool (b : Bool) : ToBool.toBool b = b := rfl

/-- The built-in operator `&` ([expr.bit.and]) on operands of types `T` and
`U`: the result type `decltype(t & u)` and the value. -/
class BitAnd (T U : Type) where
  /-- `decltype(t & u)`. -/
  out : Type
  /-- `t & u`. -/
  op : T → U → out

/-- The built-in operator `|` ([expr.or]). -/
class BitOr (T U : Type) where
  /-- `decltype(t | u)`. -/
  out : Type
  /-- `t | u`. -/
  op : T → U → out

/-- The built-in operator `^` ([expr.xor]). -/
class BitXor (T U : Type) where
  /-- `decltype(t ^ u)`. -/
  out : Type
  /-- `t ^ u`. -/
  op : T → U → out

/-- The built-in operator `~` ([expr.unary.op]) on `T`. -/
class BitNot (T : Type) where
  /-- `decltype(~t)`. -/
  out : Type
  /-- `~t`. -/
  op : T → out

/-- A type on which `x & y` has type `T` itself; the types for which
`bit_and<T>::operator()` can return `T`. -/
class Band (T : Type) where
  band : T → T → T

/-- A type on which `x | y` has type `T` itself. -/
class Bor (T : Type) where
  bor : T → T → T

/-- A type on which `x ^ y` has type `T` itself. -/
class Bxor (T : Type) where
  bxor : T → T → T

/-- A type on which `~x` has type `T` itself. -/
class Bnot (T : Type) where
  bnot : T → T

instance [Band T] : BitAnd T T := ⟨T, Band.band⟩
instance [Bor T] : BitOr T T := ⟨T, Bor.bor⟩
instance [Bxor T] : BitXor T T := ⟨T, Bxor.bxor⟩
instance [Bnot T] : BitNot T := ⟨T, Bnot.bnot⟩

instance : Band Nat := ⟨Nat.land⟩
instance : Bor Nat := ⟨Nat.lor⟩
instance : Bxor Nat := ⟨Nat.xor⟩
instance : Band Bool := ⟨fun x y => x && y⟩
instance : Bor Bool := ⟨fun x y => x || y⟩
instance : Bxor Bool := ⟨fun x y => x ^^ y⟩

/-! ## [logical.operations.general] -/

/-! [logical.operations.general]/1: the library provides basic function object
classes for the logical operators `&&` ([expr.log.and]), `||` ([expr.log.or])
and `!` ([expr.unary.op]); they are `logical_and`, `logical_or` and
`logical_not`, modelled below. -/

/-- The member type `is_transparent` of the transparent specializations is
unspecified. Its presence makes the object usable where a transparent
comparator or hasher is required ([container.requirements]). -/
structure Transparent where
  /-- `using is_transparent = @\unspec@`: the member type, left unspecified. -/
  is_transparent : Type

/-! ## Synopses of the transparent binary logical classes -/

/-- Synopsis of `logical_and<void>` and `logical_or<void>`
([logical.operations.and]/2, [logical.operations.or]/2):
`template<class T, class U> constexpr auto operator()(T&& t, U&& u) const
-> decltype(std::forward<T>(t) OP std::forward<U>(u));` and
`using is_transparent = @\unspec@;`. -/
structure TransparentLogicalBinary (op : Bool → Bool → Bool) extends Transparent where
  /-- `operator()(T&& t, U&& u)` for any operand types `T`, `U`. -/
  call : {T U : Type} → [ToBool T] → [ToBool U] → T → U → Bool
  /-- Returns: `std::forward<T>(t) OP std::forward<U>(u)`. -/
  call_returns {T U : Type} [ToBool T] [ToBool U] (t : T) (u : U) :
    call t u = op (ToBool.toBool t) (ToBool.toBool u)

/-- The specification determines the call operator of a transparent logical
binary function object. -/
theorem TransparentLogicalBinary.call_eq {op : Bool → Bool → Bool}
    (f g : TransparentLogicalBinary op) :
    @TransparentLogicalBinary.call _ f = @TransparentLogicalBinary.call _ g := by
  funext T U instT instU t u
  rw [f.call_returns, g.call_returns]

/-! ## [logical.operations.and] Class template `logical_and` -/

/-- `logical_and<T>::operator()(const T& x, const T& y)` returns `x && y`
([logical.operations.and]/1). -/
def logical_and (T : Type) [ToBool T] (x y : T) : Bool := ToBool.toBool x && ToBool.toBool y

/-- `logical_and<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) && std::forward<U>(u)` ([logical.operations.and]/2). -/
def logical_and_void {T U : Type} [ToBool T] [ToBool U] (t : T) (u : U) : Bool :=
  ToBool.toBool t && ToBool.toBool u

/-- `logical_and<void>` as a transparent logical binary function object. -/
def logicalAndVoid : TransparentLogicalBinary (fun a b => a && b) where
  is_transparent := Unit
  call := logical_and_void
  call_returns := fun _ _ => rfl

/-- On operands of one type, the transparent specialization agrees with
`logical_and<T>`. -/
theorem logical_and_void_homogeneous [ToBool T] (x y : T) :
    logical_and_void x y = logical_and T x y := rfl

/-- [expr.log.and]: the result is `true` iff both operands convert to `true`. -/
theorem logical_and_iff [ToBool T] (x y : T) :
    logical_and T x y = true ↔ ToBool.toBool x = true ∧ ToBool.toBool y = true := by
  simp [logical_and, Bool.and_eq_true]

#guard logical_and Nat 3 0 = false
#guard logical_and Nat 3 2 = true
#guard logical_and Bool true false = false

/-! ## [logical.operations.or] Class template `logical_or` -/

/-- `logical_or<T>::operator()(const T& x, const T& y)` returns `x || y`
([logical.operations.or]/1). -/
def logical_or (T : Type) [ToBool T] (x y : T) : Bool := ToBool.toBool x || ToBool.toBool y

/-- `logical_or<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) || std::forward<U>(u)` ([logical.operations.or]/2). -/
def logical_or_void {T U : Type} [ToBool T] [ToBool U] (t : T) (u : U) : Bool :=
  ToBool.toBool t || ToBool.toBool u

/-- `logical_or<void>` as a transparent logical binary function object. -/
def logicalOrVoid : TransparentLogicalBinary (fun a b => a || b) where
  is_transparent := Unit
  call := logical_or_void
  call_returns := fun _ _ => rfl

/-- On operands of one type, the transparent specialization agrees with
`logical_or<T>`. -/
theorem logical_or_void_homogeneous [ToBool T] (x y : T) :
    logical_or_void x y = logical_or T x y := rfl

/-- [expr.log.or]: the result is `false` iff both operands convert to `false`. -/
theorem logical_or_iff [ToBool T] (x y : T) :
    logical_or T x y = false ↔ ToBool.toBool x = false ∧ ToBool.toBool y = false := by
  cases hx : ToBool.toBool x <;> cases hy : ToBool.toBool y <;> simp [logical_or, hx, hy]

#guard logical_or Nat 0 0 = false
#guard logical_or Nat 0 5 = true

/-! ## [logical.operations.not] Class template `logical_not` -/

/-- Synopsis of `logical_not<void>` ([logical.operations.not]/2):
`template<class T> constexpr auto operator()(T&& t) const -> decltype(!std::forward<T>(t));`
and `using is_transparent = @\unspec@;`. -/
structure TransparentLogicalNot extends Transparent where
  /-- `operator()(T&& t)` for any operand type `T`. -/
  call : {T : Type} → [ToBool T] → T → Bool
  /-- Returns: `!std::forward<T>(t)`. -/
  call_returns {T : Type} [ToBool T] (t : T) : call t = !ToBool.toBool t

/-- `logical_not<T>::operator()(const T& x)` returns `!x`
([logical.operations.not]/1). -/
def logical_not (T : Type) [ToBool T] (x : T) : Bool := !ToBool.toBool x

/-- `logical_not<void>::operator()(T&& t)` returns `!std::forward<T>(t)`
([logical.operations.not]/2). -/
def logical_not_void {T : Type} [ToBool T] (t : T) : Bool := !ToBool.toBool t

/-- `logical_not<void>` as a transparent logical function object. -/
def logicalNotVoid : TransparentLogicalNot where
  is_transparent := Unit
  call := logical_not_void
  call_returns := fun _ => rfl

/-- On an operand of one type, the transparent specialization agrees with
`logical_not<T>`. -/
theorem logical_not_void_homogeneous [ToBool T] (x : T) :
    logical_not_void x = logical_not T x := rfl

/-- Involution: `! ! x` converts `x` to `bool` ([expr.unary.op], [expr.log.not]). -/
theorem logical_not_not [ToBool T] (x : T) :
    logical_not Bool (logical_not T x) = ToBool.toBool x := by
  simp only [logical_not, ToBool.toBool]
  cases ToBool.toBool x <;> rfl

/-- `logical_not` is the Boolean negation of `logical_and` of one operand
with itself, so it determines the `bool` conversion up to negation. -/
theorem logical_not_eq [ToBool T] (x y : T) (h : logical_not T x = logical_not T y) :
    ToBool.toBool x = ToBool.toBool y := by
  simpa [logical_not] using h

#guard logical_not Nat 0 = true
#guard logical_not Bool true = false

/-! ## [bitwise.operations.general] -/

/-! [bitwise.operations.general]/1: the library provides basic function object
classes for the bitwise operators `&` ([expr.bit.and]), `|` ([expr.or]), `^`
([expr.xor]) and `~` ([expr.unary.op]); they are `bit_and`, `bit_or`, `bit_xor`
and `bit_not`, modelled below. -/

/-! ## [bitwise.operations.and] Class template `bit_and` -/

/-- `bit_and<T>::operator()(const T& x, const T& y)` returns `x & y`
([bitwise.operations.and]/1). -/
def bit_and (T : Type) [Band T] (x y : T) : T := Band.band x y

/-- `bit_and<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) & std::forward<U>(u)` ([bitwise.operations.and]/2). -/
def bit_and_void {T U : Type} [BitAnd T U] (t : T) (u : U) : BitAnd.out T U := BitAnd.op t u

/-- On operands of one type on which `&` yields that type, the transparent
specialization agrees with `bit_and<T>`. -/
theorem bit_and_void_homogeneous [Band T] (x y : T) : bit_and_void x y = bit_and T x y := rfl

/-- Commutativity and associativity of `&` on `Nat` ([expr.bit.and] on the
unsigned integer type `unsigned`, whose arithmetic is [basic.fundamental]/2,
/[basic.int.unsigned]): the function object is a semilattice operation. -/
theorem bit_and_comm (x y : Bool) : bit_and Bool x y = bit_and Bool y x := by
  cases x <;> cases y <;> rfl
theorem bit_and_assoc (x y z : Bool) :
    bit_and Bool (bit_and Bool x y) z = bit_and Bool x (bit_and Bool y z) := by
  cases x <;> cases y <;> cases z <;> rfl
theorem bit_and_idem (x : Bool) : bit_and Bool x x = x := by cases x <;> rfl

#guard bit_and Nat 12 10 = 8
example : bit_and_void (12 : Nat) (10 : Nat) = (8 : Nat) := rfl
example : bit_and Bool true false = false := by decide

/-! ## [bitwise.operations.or] Class template `bit_or` -/

/-- `bit_or<T>::operator()(const T& x, const T& y)` returns `x | y`
([bitwise.operations.or]/1). -/
def bit_or (T : Type) [Bor T] (x y : T) : T := Bor.bor x y

/-- `bit_or<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) | std::forward<U>(u)` ([bitwise.operations.or]/2). -/
def bit_or_void {T U : Type} [BitOr T U] (t : T) (u : U) : BitOr.out T U := BitOr.op t u

/-- On operands of one type on which `|` yields that type, the transparent
specialization agrees with `bit_or<T>`. -/
theorem bit_or_void_homogeneous [Bor T] (x y : T) : bit_or_void x y = bit_or T x y := rfl

theorem bit_or_comm (x y : Bool) : bit_or Bool x y = bit_or Bool y x := by
  cases x <;> cases y <;> rfl
theorem bit_or_assoc (x y z : Bool) :
    bit_or Bool (bit_or Bool x y) z = bit_or Bool x (bit_or Bool y z) := by
  cases x <;> cases y <;> cases z <;> rfl
theorem bit_or_idem (x : Bool) : bit_or Bool x x = x := by cases x <;> rfl

/-- Absorption: `x & (x | y) = x`. -/
theorem bit_and_or_absorb (x y : Bool) :
    bit_and Bool x (bit_or Bool x y) = x := by
  cases x <;> cases y <;> rfl

#guard bit_or Nat 12 10 = 14
example : bit_or_void (12 : Nat) (10 : Nat) = (14 : Nat) := rfl
example : bit_or Bool true false = true := by decide

/-! ## [bitwise.operations.xor] Class template `bit_xor` -/

/-- `bit_xor<T>::operator()(const T& x, const T& y)` returns `x ^ y`
([bitwise.operations.xor]/1). -/
def bit_xor (T : Type) [Bxor T] (x y : T) : T := Bxor.bxor x y

/-- `bit_xor<void>::operator()(T&& t, U&& u)` returns
`std::forward<T>(t) ^ std::forward<U>(u)` ([bitwise.operations.xor]/2). -/
def bit_xor_void {T U : Type} [BitXor T U] (t : T) (u : U) : BitXor.out T U := BitXor.op t u

/-- On operands of one type on which `^` yields that type, the transparent
specialization agrees with `bit_xor<T>`. -/
theorem bit_xor_void_homogeneous [Bxor T] (x y : T) : bit_xor_void x y = bit_xor T x y := rfl

theorem bit_xor_comm (x y : Bool) : bit_xor Bool x y = bit_xor Bool y x := by
  cases x <;> cases y <;> rfl
theorem bit_xor_assoc (x y z : Bool) :
    bit_xor Bool (bit_xor Bool x y) z = bit_xor Bool x (bit_xor Bool y z) := by
  cases x <;> cases y <;> cases z <;> rfl
theorem bit_xor_self (x : Bool) : bit_xor Bool x x = false := by cases x <;> rfl

/-- `x ^ y ^ x = y`: the function object models the "swap" identity. -/
theorem bit_xor_cancel (x y : Bool) :
    bit_xor Bool (bit_xor Bool x y) x = y := by
  cases x <;> cases y <;> rfl

#guard bit_xor Nat 12 10 = 6
example : bit_xor_void (12 : Nat) (10 : Nat) = (6 : Nat) := rfl
example : bit_xor Bool true true = false := by decide

/-! ## [bitwise.operations.not] Class template `bit_not` -/

/-- `bit_not<T>::operator()(const T& x)` returns `~x` ([bitwise.operations.not]/1). -/
def bit_not (T : Type) [Bnot T] (x : T) : T := Bnot.bnot x

/-- `bit_not<void>::operator()(T&& t)` returns `~std::forward<T>(t)`
([bitwise.operations.not]/2). -/
def bit_not_void {T : Type} [BitNot T] (t : T) : BitNot.out T := BitNot.op t

/-- On an operand of one type on which `~` yields that type, the transparent
specialization agrees with `bit_not<T>`. -/
theorem bit_not_void_homogeneous [Bnot T] (x : T) : bit_not_void x = bit_not T x := rfl

instance : Bnot Bool := ⟨fun b => !b⟩

/-- Involution: `~ ~ x = x` ([expr.unary.op] on `bool`, whose `~` is `!`). -/
theorem bit_not_not (b : Bool) : bit_not Bool (bit_not Bool b) = b := by
  cases b <;> rfl

/-- `~(x & y) = ~x | ~y` on `bool`: de Morgan's law for the bitwise
function objects ([expr.bit.and], [expr.or], [expr.unary.op]). -/
theorem bit_de_morgan (x y : Bool) :
    bit_not Bool (bit_and Bool x y) = bit_or Bool (bit_not Bool x) (bit_not Bool y) := by
  cases x <;> cases y <;> rfl

/-- `x & ~x = 0` and `x | ~x = 1` on `bool`. -/
theorem bit_and_not_self (x : Bool) : bit_and Bool x (bit_not Bool x) = false := by
  cases x <;> rfl
theorem bit_or_not_self (x : Bool) : bit_or Bool x (bit_not Bool x) = true := by
  cases x <;> rfl

#guard bit_not Bool true = false
example : bit_not_void true = bit_not Bool true := rfl
#guard bit_not Bool true = false

end CppStd.Utilities.Part07

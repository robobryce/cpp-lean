import CppStd.Diagnostics.Part01.Errno
import CppStd.Diagnostics.Part01.Exceptions

/-!
# [syserr] System error support: categories, `error_code`, `error_condition`

`int` values are modeled by `Int`; `strong_ordering` by `Ordering`.
`error_category` objects are passed by reference and compared by address
([syserr.errcat.overview]/1 note), so a category reference is modeled by the
address of the object and the object itself by the behavior of its virtual
functions.
-/

namespace CppStd.Diagnostics.Part01

/-! ## [syserr.errcat] Class `error_category` -/

/-- [syserr.errcat.overview]/1: the address of an `error_category` object.
The class is neither copyable nor assignable, so an object is identified by
its address; `const error_category&` and the exposition-only member
`const error_category* cat_` are both modeled by this address. -/
abbrev CatAddr := Nat

/-- [syserr.errcondition.overview]: the exposition-only state of an
`error_condition`: `int val_` and `const error_category* cat_`.
The derived equality is `operator==` of [syserr.compare]/3. -/
structure ErrorCondition where
  /-- `val_` -/
  val : Int
  /-- `cat_` -/
  cat : CatAddr
  deriving DecidableEq, Repr, Inhabited

/-- [syserr.errcode.overview]: the exposition-only state of an
`error_code`: `int val_` and `const error_category* cat_`.
The derived equality is `operator==` of [syserr.compare]/1. -/
structure ErrorCode where
  /-- `val_` -/
  val : Int
  /-- `cat_` -/
  cat : CatAddr
  deriving DecidableEq, Repr, Inhabited

/-- [syserr.errcat.overview]/1, [syserr.errcat.virtuals],
[syserr.errcat.derived]: an object of a class derived from
`error_category`, given by the behavior of its five virtual functions
(the final overriders). `name` and `message` are pure virtual. -/
structure ErrorCategory where
  /-- [syserr.errcat.virtuals]/1, [syserr.errcat.derived]/1: `name()`,
  a string naming the error category. -/
  name : CppString
  /-- `name()` returns `const char*`: the string is an NTBS. -/
  name_ntbs : IsNtbs name
  /-- [syserr.errcat.derived]/2: `default_error_condition(ev)`, an
  `error_condition` that corresponds to `ev`. -/
  defaultErrorCondition : Int → ErrorCondition
  /-- [syserr.errcat.derived]/3: `equivalent(int code, const
  error_condition& condition)`: whether, for this category, `code` is
  considered equivalent to `condition`. -/
  equivalentCond : Int → ErrorCondition → Bool
  /-- [syserr.errcat.derived]/4: `equivalent(const error_code& code, int
  condition)`. -/
  equivalentCode : ErrorCode → Int → Bool
  /-- [syserr.errcat.virtuals]/5: `message(ev)`, a string describing the
  error condition denoted by `ev`. -/
  message : Int → CppString

/-- [syserr.errcat.virtuals]/2: `error_category::default_error_condition`
(the base-class implementation), called on the object at address `self`:
returns `error_condition(ev, *this)`. -/
def ErrorCategory.baseDefaultErrorCondition (self : CatAddr) (ev : Int) : ErrorCondition :=
  ⟨ev, self⟩

/-- [syserr.errcat.virtuals]/3: `error_category::equivalent(int code, const
error_condition& condition)`: returns
`default_error_condition(code) == condition`; the call to
`default_error_condition` is a virtual call, hence the parameter `c`. -/
def ErrorCategory.baseEquivalentCond (c : ErrorCategory) (code : Int)
    (condition : ErrorCondition) : Bool :=
  c.defaultErrorCondition code == condition

/-- [syserr.errcat.virtuals]/4: `error_category::equivalent(const
error_code& code, int condition)` called on the object at address `self`:
returns `*this == code.category() && code.value() == condition`. -/
def ErrorCategory.baseEquivalentCode (self : CatAddr) (code : ErrorCode) (condition : Int) :
    Bool :=
  self == code.cat && code.val == condition

/-- [syserr.errcat.objects]/2,4: "the object's `equivalent` virtual
functions shall behave as specified for the class `error_category`", for
the object `c` at address `self`. -/
structure ErrorCategory.EquivalentAsBase (c : ErrorCategory) (addr : CatAddr) : Prop where
  /-- [syserr.errcat.virtuals]/3 -/
  cond : ∀ code k, c.equivalentCond code k = c.baseEquivalentCond code k
  /-- [syserr.errcat.virtuals]/4 -/
  code : ∀ ec k, c.equivalentCode ec k = ErrorCategory.baseEquivalentCode addr ec k

/-- [syserr.errcat.objects]/2: "the object's `default_error_condition` ...
shall behave as specified for the class `error_category`". -/
def ErrorCategory.DefaultConditionAsBase (c : ErrorCategory) (addr : CatAddr) : Prop :=
  ∀ ev, c.defaultErrorCondition ev = ErrorCategory.baseDefaultErrorCondition addr ev

/-- [syserr.errcat.overview]/1: the class a program derives from
`error_category` without overriding the three non-pure virtual functions,
instantiated at address `self`: it must supply `name` and `message`. -/
def ErrorCategory.derivedDefault (self : CatAddr) (name : CppString) (h : IsNtbs name)
    (message : Int → CppString) : ErrorCategory where
  name := name
  name_ntbs := h
  defaultErrorCondition := baseDefaultErrorCondition self
  equivalentCond code k := baseDefaultErrorCondition self code == k
  equivalentCode := baseEquivalentCode self
  message := message

/-- A class that overrides nothing but the pure virtuals behaves as
specified for the base class. -/
theorem ErrorCategory.derivedDefault_asBase (self : CatAddr) (name : CppString)
    (h : IsNtbs name) (message : Int → CppString) :
    (derivedDefault self name h message).EquivalentAsBase self ∧
      (derivedDefault self name h message).DefaultConditionAsBase self :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- [syserr.errcat.nonvirtuals]/1: `operator==`: returns `this == &rhs`. -/
def CatAddr.eq (self rhs : CatAddr) : Bool := self == rhs

/-- [syserr.errcat.nonvirtuals]/2: `operator<=>`: returns
`compare_three_way()(this, &rhs)`, the total order on pointers
([comparisons.three.way]), here the order of addresses. -/
def CatAddr.cmp (self rhs : CatAddr) : Ordering := compare self rhs

/-- [syserr.errcat.nonvirtuals]: `==` agrees with `<=>`. -/
theorem CatAddr.cmp_eq_iff (a b : CatAddr) : a.cmp b = .eq ↔ a.eq b = true := by
  simp [CatAddr.cmp, CatAddr.eq]

/-- [syserr.errcat.overview]/1 note: two `error_category` objects are equal
iff they have the same address. -/
theorem CatAddr.eq_iff (a b : CatAddr) : a.eq b = true ↔ a = b := by simp [CatAddr.eq]

/-! ## [syserr.errcat.objects] Error category objects -/

/-- The category objects of a program execution, together with the
choices [syserr] leaves to the implementation and to POSIX. -/
structure SysErrEnv where
  /-- [errno.general]: the values of the `<cerrno>` macros. -/
  posix : PosixErrno
  /-- The `error_category` object at each address used as a category
  reference (standard and program-defined, [syserr.errcat.overview]/1). -/
  objects : CatAddr → ErrorCategory
  /-- [syserr.errcat.objects]/1: `generic_category()`; all calls return
  references to the same object, so the result is one fixed address. -/
  genericAddr : CatAddr
  /-- [syserr.errcat.objects]/3: `system_category()`; all calls return
  references to the same object. -/
  systemAddr : CatAddr
  /-- [syserr.errcat.objects]/2: `name` returns a pointer to the string
  `"generic"`. -/
  generic_name : (objects genericAddr).name = lit "generic"
  /-- [syserr.errcat.objects]/2: `default_error_condition` behaves as
  specified for class `error_category`. -/
  generic_default : (objects genericAddr).DefaultConditionAsBase genericAddr
  /-- [syserr.errcat.objects]/2: `equivalent` behaves as specified for
  class `error_category`. -/
  generic_equivalent : (objects genericAddr).EquivalentAsBase genericAddr
  /-- [syserr.errcat.objects]/4: `name` returns a pointer to the string
  `"system"`. -/
  system_name : (objects systemAddr).name = lit "system"
  /-- [syserr.errcat.objects]/4: `equivalent` behaves as specified for
  class `error_category`. -/
  system_equivalent : (objects systemAddr).EquivalentAsBase systemAddr
  /-- [syserr.errcat.objects]/4: the POSIX `errno` value `pxv` to which a
  system error value corresponds, if any. What constitutes correspondence
  for any given operating system is unspecified. -/
  posixCorrespondence : Int → Option Int
  /-- [syserr.errcat.objects]/4: `system_category().default_error_condition`:
  if `ev` is 0, `error_condition(0, generic_category())`; otherwise if `ev`
  corresponds to a POSIX `errno` value `pxv`,
  `error_condition(pxv, generic_category())`; otherwise
  `error_condition(ev, system_category())`. -/
  system_default : ∀ ev, (objects systemAddr).defaultErrorCondition ev =
    if ev = 0 then ⟨0, genericAddr⟩
    else match posixCorrespondence ev with
      | some pxv => ⟨pxv, genericAddr⟩
      | none => ⟨ev, systemAddr⟩

/-- [syserr.errcat.objects]/1: the object `generic_category()` refers to. -/
def SysErrEnv.generic (E : SysErrEnv) : ErrorCategory := E.objects E.genericAddr

/-- [syserr.errcat.objects]/3: the object `system_category()` refers to. -/
def SysErrEnv.system (E : SysErrEnv) : ErrorCategory := E.objects E.systemAddr

/-- [syserr.errcat.objects]/2,4: `generic_category()` and
`system_category()` are distinct objects (their names differ), so they
compare unequal ([syserr.errcat.nonvirtuals]/1). -/
theorem SysErrEnv.generic_ne_system (E : SysErrEnv) : E.genericAddr ≠ E.systemAddr := by
  intro h
  have h1 := E.generic_name
  rw [h, E.system_name] at h1
  exact absurd h1 (by decide)

/-- [syserr.errcat.objects]/4: a zero system value maps to the generic
"no error" condition. -/
theorem SysErrEnv.system_default_zero (E : SysErrEnv) :
    E.system.defaultErrorCondition 0 = ⟨0, E.genericAddr⟩ := by
  simp [SysErrEnv.system, E.system_default]

/-- [syserr.errcat.objects]/4: a nonzero system value with a POSIX
correspondent maps into the generic category. -/
theorem SysErrEnv.system_default_posix (E : SysErrEnv) {ev pxv : Int} (h0 : ev ≠ 0)
    (h : E.posixCorrespondence ev = some pxv) :
    E.system.defaultErrorCondition ev = ⟨pxv, E.genericAddr⟩ := by
  simp [SysErrEnv.system, E.system_default, h0, h]

/-- [syserr.errcat.objects]/4: a nonzero system value without POSIX
correspondent stays in the system category. -/
theorem SysErrEnv.system_default_other (E : SysErrEnv) {ev : Int} (h0 : ev ≠ 0)
    (h : E.posixCorrespondence ev = none) :
    E.system.defaultErrorCondition ev = ⟨ev, E.systemAddr⟩ := by
  simp [SysErrEnv.system, E.system_default, h0, h]

/-! ## [system.error.syn]/2: `is_error_code_enum`, `is_error_condition_enum` -/

/-- [system.error.syn]/2, [syserr.errcode.constructors]/3: a type `E` for
which `is_error_code_enum<E>` is specialized to derive from `true_type`
(the primary template is `false_type`, hence no instance by default), and so
is eligible for the `error_code` implicit conversion. The conversion calls
`make_error_code(e)`, which the type must provide. -/
class IsErrorCodeEnum (T : Type) where
  /-- `make_error_code(e)` found by argument-dependent lookup. -/
  makeErrorCode : SysErrEnv → T → ErrorCode

/-- [system.error.syn]/2, [syserr.errcondition.constructors]/3: a type for
which `is_error_condition_enum<E>` derives from `true_type`, with its
`make_error_condition`. -/
class IsErrorConditionEnum (T : Type) where
  /-- `make_error_condition(e)` found by argument-dependent lookup. -/
  makeErrorCondition : SysErrEnv → T → ErrorCondition

/-! ## [syserr.errcode] Class `error_code` -/

/-- [syserr.errcode.constructors]/1: `error_code()`: initializes `val_`
with 0 and `cat_` with `&system_category()`. -/
def ErrorCode.default (E : SysErrEnv) : ErrorCode := ⟨0, E.systemAddr⟩

/-- [syserr.errcode.constructors]/2: `error_code(int val, const
error_category& cat)`. -/
def ErrorCode.mk' (val : Int) (cat : CatAddr) : ErrorCode := ⟨val, cat⟩

/-- [syserr.errcode.modifiers]/1: `assign(val, cat)`.
*Postconditions*: `val_ == val` and `cat_ == &cat`. -/
def ErrorCode.assign (_self : ErrorCode) (val : Int) (cat : CatAddr) : ErrorCode := ⟨val, cat⟩

/-- [syserr.errcode.modifiers]/1: the postcondition of `assign`. -/
theorem ErrorCode.assign_ensures (self : ErrorCode) (val : Int) (cat : CatAddr) :
    (self.assign val cat).val = val ∧ (self.assign val cat).cat = cat := ⟨rfl, rfl⟩

/-- [syserr.errcode.modifiers]/2-4: `operator=(ErrorCodeEnum e)`.
*Constraints*: `is_error_code_enum_v<ErrorCodeEnum>` (the instance).
*Effects*: `error_code ec = make_error_code(e); assign(ec.value(),
ec.category());`. *Returns*: `*this` (the new state). -/
def ErrorCode.assignEnum {T : Type} [IsErrorCodeEnum T] (E : SysErrEnv) (self : ErrorCode)
    (e : T) : ErrorCode :=
  let ec := IsErrorCodeEnum.makeErrorCode E e
  self.assign ec.val ec.cat

/-- [syserr.errcode.constructors]/3-4: `error_code(ErrorCodeEnum e)`.
*Constraints*: `is_error_code_enum_v<ErrorCodeEnum>`. *Effects*: equivalent
to `error_code ec = make_error_code(e); assign(ec.value(), ec.category());`
(applied to the object under construction). -/
def ErrorCode.ofEnum {T : Type} [IsErrorCodeEnum T] (E : SysErrEnv) (e : T) : ErrorCode :=
  (ErrorCode.default E).assignEnum E e

/-- [syserr.errcode.constructors]/4: the converting constructor yields
exactly what `make_error_code` returns. -/
theorem ErrorCode.ofEnum_eq {T : Type} [IsErrorCodeEnum T] (E : SysErrEnv) (e : T) :
    ErrorCode.ofEnum E e = IsErrorCodeEnum.makeErrorCode E e := rfl

/-- [syserr.errcode.modifiers]/5: `clear()`. *Postconditions*:
`value() == 0` and `category() == system_category()`. -/
def ErrorCode.clear (E : SysErrEnv) (_self : ErrorCode) : ErrorCode := ⟨0, E.systemAddr⟩

/-- [syserr.errcode.observers]/1: `value()` returns `val_`. -/
def ErrorCode.value (self : ErrorCode) : Int := self.val

/-- [syserr.errcode.observers]/2: `category()` returns `*cat_` (as a
reference, i.e. the address). -/
def ErrorCode.category (self : ErrorCode) : CatAddr := self.cat

/-- [syserr.errcode.modifiers]/5: the postcondition of `clear`. -/
theorem ErrorCode.clear_ensures (E : SysErrEnv) (self : ErrorCode) :
    (self.clear E).value = 0 ∧ (self.clear E).category.eq E.systemAddr = true := by
  simp [clear, value, category, CatAddr.eq]

/-- [syserr.errcode.modifiers]/5, [syserr.errcode.constructors]/1: `clear`
restores the default-constructed state. -/
theorem ErrorCode.clear_eq_default (E : SysErrEnv) (self : ErrorCode) :
    self.clear E = ErrorCode.default E := rfl

/-- [syserr.errcode.observers]/3: `default_error_condition()` returns
`category().default_error_condition(value())`. -/
def ErrorCode.defaultErrorCondition (E : SysErrEnv) (self : ErrorCode) : ErrorCondition :=
  (E.objects self.category).defaultErrorCondition self.value

/-- [syserr.errcode.observers]/4: `message()` returns
`category().message(value())`. -/
def ErrorCode.message (E : SysErrEnv) (self : ErrorCode) : CppString :=
  (E.objects self.category).message self.value

/-- [syserr.errcode.observers]/5: `explicit operator bool()` returns
`value() != 0`. -/
def ErrorCode.toBool (self : ErrorCode) : Bool := self.value != 0

/-- A default-constructed or cleared `error_code` converts to `false`. -/
theorem ErrorCode.default_toBool (E : SysErrEnv) : (ErrorCode.default E).toBool = false := rfl

/-- [syserr.errcode.nonmembers]/1: `make_error_code(errc e)` returns
`error_code(static_cast<int>(e), generic_category())`. (`errc` is *not* an
error code enum: [system.error.syn] specializes only
`is_error_condition_enum<errc>`.) -/
def makeErrorCode (E : SysErrEnv) (e : Errc) : ErrorCode := ⟨e.toInt E.posix, E.genericAddr⟩

/-- [syserr.errcode.nonmembers]/2: `os << ec`: equivalent to
`os << ec.category().name() << ':' << ec.value()`; the characters inserted
when the stream has default formatting state (`width() == 0`, decimal). -/
def ErrorCode.streamInsert (E : SysErrEnv) (ec : ErrorCode) : CppString :=
  (E.objects ec.category).name ++ lit ":" ++ decimal ec.value

/-- [syserr.errcode.nonmembers]/2: e.g. a generic code prints as
`generic:<value>`. -/
theorem ErrorCode.streamInsert_generic (E : SysErrEnv) (v : Int) :
    ErrorCode.streamInsert E ⟨v, E.genericAddr⟩ = lit "generic:" ++ decimal v := by
  simp [streamInsert, category, value, E.generic_name, lit]

/-! ## [syserr.errcondition] Class `error_condition` -/

/-- [syserr.errcondition.constructors]/1: `error_condition()`: initializes
`val_` with 0 and `cat_` with `&generic_category()`. -/
def ErrorCondition.default (E : SysErrEnv) : ErrorCondition := ⟨0, E.genericAddr⟩

/-- [syserr.errcondition.constructors]/2: `error_condition(int val, const
error_category& cat)`. -/
def ErrorCondition.mk' (val : Int) (cat : CatAddr) : ErrorCondition := ⟨val, cat⟩

/-- [syserr.errcat.virtuals]/2: the base `default_error_condition` is this
constructor applied to `(ev, *this)`. -/
theorem ErrorCategory.baseDefaultErrorCondition_eq (self : CatAddr) (ev : Int) :
    ErrorCategory.baseDefaultErrorCondition self ev = ErrorCondition.mk' ev self := rfl

/-- [syserr.errcondition.modifiers]/1: `assign(val, cat)`.
*Postconditions*: `val_ == val` and `cat_ == &cat`. -/
def ErrorCondition.assign (_self : ErrorCondition) (val : Int) (cat : CatAddr) :
    ErrorCondition := ⟨val, cat⟩

/-- [syserr.errcondition.modifiers]/1: the postcondition of `assign`. -/
theorem ErrorCondition.assign_ensures (self : ErrorCondition) (val : Int) (cat : CatAddr) :
    (self.assign val cat).val = val ∧ (self.assign val cat).cat = cat := ⟨rfl, rfl⟩

/-- [syserr.errcondition.modifiers]/2-4: `operator=(ErrorConditionEnum e)`.
*Constraints*: `is_error_condition_enum_v<ErrorConditionEnum>`.
*Effects*: `error_condition ec = make_error_condition(e);
assign(ec.value(), ec.category());`. *Returns*: `*this`. -/
def ErrorCondition.assignEnum {T : Type} [IsErrorConditionEnum T] (E : SysErrEnv)
    (self : ErrorCondition) (e : T) : ErrorCondition :=
  let ec := IsErrorConditionEnum.makeErrorCondition E e
  self.assign ec.val ec.cat

/-- [syserr.errcondition.constructors]/3-4:
`error_condition(ErrorConditionEnum e)`. -/
def ErrorCondition.ofEnum {T : Type} [IsErrorConditionEnum T] (E : SysErrEnv) (e : T) :
    ErrorCondition :=
  (ErrorCondition.default E).assignEnum E e

/-- [syserr.errcondition.modifiers]/5: `clear()`. *Postconditions*:
`value() == 0` and `category() == generic_category()`. -/
def ErrorCondition.clear (E : SysErrEnv) (_self : ErrorCondition) : ErrorCondition :=
  ⟨0, E.genericAddr⟩

/-- [syserr.errcondition.observers]/1: `value()` returns `val_`. -/
def ErrorCondition.value (self : ErrorCondition) : Int := self.val

/-- [syserr.errcondition.observers]/2: `category()` returns `*cat_`. -/
def ErrorCondition.category (self : ErrorCondition) : CatAddr := self.cat

/-- [syserr.errcondition.modifiers]/5: the postcondition of `clear`. -/
theorem ErrorCondition.clear_ensures (E : SysErrEnv) (self : ErrorCondition) :
    (self.clear E).value = 0 ∧ (self.clear E).category.eq E.genericAddr = true := by
  simp [clear, value, category, CatAddr.eq]

/-- [syserr.errcondition.observers]/3: `message()` returns
`category().message(value())`. -/
def ErrorCondition.message (E : SysErrEnv) (self : ErrorCondition) : CppString :=
  (E.objects self.category).message self.value

/-- [syserr.errcondition.observers]/4: `explicit operator bool()` returns
`value() != 0`. -/
def ErrorCondition.toBool (self : ErrorCondition) : Bool := self.value != 0

/-- [syserr.errcondition.nonmembers]/1: `make_error_condition(errc e)`
returns `error_condition(static_cast<int>(e), generic_category())`. -/
def makeErrorCondition (E : SysErrEnv) (e : Errc) : ErrorCondition :=
  ⟨e.toInt E.posix, E.genericAddr⟩

/-- [system.error.syn]: `template<> struct is_error_condition_enum<errc> :
true_type {}`. -/
instance : IsErrorConditionEnum Errc := ⟨makeErrorCondition⟩

/-- [syserr.errcondition.constructors]/4: `error_condition(errc)` is the
generic condition with the enumerator's value. -/
theorem ErrorCondition.ofEnum_errc (E : SysErrEnv) (e : Errc) :
    ErrorCondition.ofEnum E e = ⟨e.toInt E.posix, E.genericAddr⟩ := rfl

/-! ## [syserr.compare] Comparison operator functions -/

/-- [syserr.compare]/1: `operator==(error_code, error_code)`: returns
`lhs.category() == rhs.category() && lhs.value() == rhs.value()`. -/
def ErrorCode.eq (lhs rhs : ErrorCode) : Bool :=
  lhs.category.eq rhs.category && lhs.value == rhs.value

/-- [syserr.compare]/3: `operator==(error_condition, error_condition)`. -/
def ErrorCondition.eq (lhs rhs : ErrorCondition) : Bool :=
  lhs.category.eq rhs.category && lhs.value == rhs.value

/-- [syserr.compare]/1: `==` on `error_code` is equality of the abstract
state. -/
theorem ErrorCode.eq_iff (a b : ErrorCode) : a.eq b = true ↔ a = b := by
  cases a; cases b
  simp [ErrorCode.eq, ErrorCode.category, ErrorCode.value, CatAddr.eq, and_comm]

/-- [syserr.compare]/3: `==` on `error_condition` is equality of the
abstract state. -/
theorem ErrorCondition.eq_iff (a b : ErrorCondition) : a.eq b = true ↔ a = b := by
  cases a; cases b
  simp [ErrorCondition.eq, ErrorCondition.category, ErrorCondition.value, CatAddr.eq, and_comm]

/-- [syserr.compare]/2: `operator==(error_code lhs, error_condition rhs)`:
returns `lhs.category().equivalent(lhs.value(), rhs) ||
rhs.category().equivalent(lhs, rhs.value())`. -/
def ErrorCode.eqCondition (E : SysErrEnv) (lhs : ErrorCode) (rhs : ErrorCondition) : Bool :=
  (E.objects lhs.category).equivalentCond lhs.value rhs ||
    (E.objects rhs.category).equivalentCode lhs rhs.value

/-- [syserr.compare]/4-5: the common body of both `operator<=>`:
`if (auto c = lhs.category() <=> rhs.category(); c != 0) return c;
return lhs.value() <=> rhs.value();`. -/
def cmpCatVal (c₁ : CatAddr) (v₁ : Int) (c₂ : CatAddr) (v₂ : Int) : Ordering :=
  (c₁.cmp c₂).then (compare v₁ v₂)

/-- [syserr.compare]/4: `operator<=>(error_code, error_code)`. -/
def ErrorCode.cmp (lhs rhs : ErrorCode) : Ordering :=
  cmpCatVal lhs.category lhs.value rhs.category rhs.value

/-- [syserr.compare]/5: `operator<=>(error_condition, error_condition)`. -/
def ErrorCondition.cmp (lhs rhs : ErrorCondition) : Ordering :=
  cmpCatVal lhs.category lhs.value rhs.category rhs.value

/-- [syserr.compare]/4-5: `<=>` yields `less` iff the category addresses
are ordered, or are equal and the values are ordered (lexicographic). -/
theorem cmpCatVal_lt_iff (c₁ c₂ : CatAddr) (v₁ v₂ : Int) :
    cmpCatVal c₁ v₁ c₂ v₂ = .lt ↔ c₁ < c₂ ∨ (c₁ = c₂ ∧ v₁ < v₂) := by
  simp [cmpCatVal, CatAddr.cmp, Ordering.then_eq_lt, Nat.compare_eq_lt, Int.compare_eq_lt]

/-- [syserr.compare]/4-5: `<=>` yields `equal` iff both members are equal. -/
theorem cmpCatVal_eq_iff (c₁ c₂ : CatAddr) (v₁ v₂ : Int) :
    cmpCatVal c₁ v₁ c₂ v₂ = .eq ↔ c₁ = c₂ ∧ v₁ = v₂ := by
  simp [cmpCatVal, CatAddr.cmp, Ordering.then_eq_eq]

/-- [syserr.compare]/4-5: swapping the operands of `<=>` reverses the
result. -/
theorem cmpCatVal_swap (c₁ c₂ : CatAddr) (v₁ v₂ : Int) :
    (cmpCatVal c₁ v₁ c₂ v₂).swap = cmpCatVal c₂ v₂ c₁ v₁ := by
  simp [cmpCatVal, CatAddr.cmp, Ordering.swap_then, Nat.compare_swap, Int.compare_swap]

/-- [syserr.compare]/1,4: for `error_code`, `<=>` is consistent with `==`
(a `strong_ordering`: equal means indistinguishable state). -/
theorem ErrorCode.cmp_eq_iff (a b : ErrorCode) : a.cmp b = .eq ↔ a = b := by
  cases a; cases b
  simp [ErrorCode.cmp, cmpCatVal_eq_iff, ErrorCode.category, ErrorCode.value, and_comm]

/-- [syserr.compare]/3,5: for `error_condition`, `<=>` is consistent with
`==`. -/
theorem ErrorCondition.cmp_eq_iff (a b : ErrorCondition) : a.cmp b = .eq ↔ a = b := by
  cases a; cases b
  simp [ErrorCondition.cmp, cmpCatVal_eq_iff, ErrorCondition.category, ErrorCondition.value,
    and_comm]

/-- [syserr.compare]/4: antisymmetry of `<=>` on `error_code`. -/
theorem ErrorCode.cmp_swap (a b : ErrorCode) : (a.cmp b).swap = b.cmp a :=
  cmpCatVal_swap ..

/-- [syserr.compare]/5: antisymmetry of `<=>` on `error_condition`. -/
theorem ErrorCondition.cmp_swap (a b : ErrorCondition) : (a.cmp b).swap = b.cmp a :=
  cmpCatVal_swap ..

/-- [syserr.compare]/4: `<` derived from `<=>` on `error_code` is
transitive; with `cmp_eq_iff` and `cmp_swap` it is a strict total order. -/
theorem ErrorCode.cmp_lt_trans {a b c : ErrorCode} (h₁ : a.cmp b = .lt) (h₂ : b.cmp c = .lt) :
    a.cmp c = .lt := by
  simp only [ErrorCode.cmp, cmpCatVal_lt_iff, ErrorCode.category, ErrorCode.value, CatAddr] at *
  omega

/-- [syserr.compare]/5: `<` derived from `<=>` on `error_condition` is
transitive. -/
theorem ErrorCondition.cmp_lt_trans {a b c : ErrorCondition} (h₁ : a.cmp b = .lt)
    (h₂ : b.cmp c = .lt) : a.cmp c = .lt := by
  simp only [ErrorCondition.cmp, cmpCatVal_lt_iff, ErrorCondition.category,
    ErrorCondition.value, CatAddr] at *
  omega

/-- [syserr.compare]/2 with [syserr.errcat.virtuals]/3: if the category of
`ec` uses the base-class `equivalent`, then `ec` compares equal to its own
default error condition. -/
theorem ErrorCode.eqCondition_default (E : SysErrEnv) (ec : ErrorCode)
    (h : (E.objects ec.category).EquivalentAsBase ec.category) :
    ec.eqCondition E (ec.defaultErrorCondition E) = true := by
  simp [eqCondition, h.cond, ErrorCategory.baseEquivalentCond, defaultErrorCondition]

/-- [syserr.compare]/2 with [syserr.errcat.virtuals]/4: if the category of
the condition uses the base-class `equivalent`, a code with the same
category and value compares equal to the condition. -/
theorem ErrorCode.eqCondition_same (E : SysErrEnv) (v : Int) (cat : CatAddr)
    (h : (E.objects cat).EquivalentAsBase cat) :
    ErrorCode.eqCondition E ⟨v, cat⟩ ⟨v, cat⟩ = true := by
  simp [eqCondition, h.code, ErrorCategory.baseEquivalentCode, ErrorCode.category,
    ErrorCondition.category, ErrorCode.value, ErrorCondition.value]

/-- [syserr.compare]/2, [syserr.errcat.objects]/2: `make_error_code(e) ==
make_error_condition(e)` for every `errc` enumerator. -/
theorem makeErrorCode_eq_makeErrorCondition (E : SysErrEnv) (e : Errc) :
    (makeErrorCode E e).eqCondition E (makeErrorCondition E e) = true :=
  ErrorCode.eqCondition_same E _ _ E.generic_equivalent

/-- [syserr.compare]/2, [syserr.errcat.objects]/4: a system error code
whose value corresponds to the POSIX value `pxv` compares equal to the
generic condition `pxv` (the portable test `ec == errc::...`). -/
theorem ErrorCode.system_eqCondition_posix (E : SysErrEnv) {ev pxv : Int} (h0 : ev ≠ 0)
    (h : E.posixCorrespondence ev = some pxv) :
    ErrorCode.eqCondition E ⟨ev, E.systemAddr⟩ ⟨pxv, E.genericAddr⟩ = true := by
  have hd := E.system_default_posix h0 h
  simp only [SysErrEnv.system] at hd
  simp [eqCondition, ErrorCode.category, ErrorCode.value, E.system_equivalent.cond,
    ErrorCategory.baseEquivalentCond, hd]

/-- [syserr.compare]/2, [syserr.errcat.objects]/2: a generic code and a
generic condition compare equal exactly when their values are equal. -/
theorem ErrorCode.generic_eqCondition_iff (E : SysErrEnv) (v w : Int) :
    ErrorCode.eqCondition E ⟨v, E.genericAddr⟩ ⟨w, E.genericAddr⟩ = true ↔ v = w := by
  simp [eqCondition, ErrorCode.category, ErrorCode.value, ErrorCondition.category,
    ErrorCondition.value, E.generic_equivalent.cond, E.generic_equivalent.code,
    ErrorCategory.baseEquivalentCond, ErrorCategory.baseEquivalentCode,
    E.generic_default _, ErrorCategory.baseDefaultErrorCondition]

/-! ## [syserr.hash] System error hash support -/

/-- [syserr.hash]/1: the specializations `hash<error_code>` and
`hash<error_condition>` are enabled ([unord.hash]); `sizeWidth` is the
width of `size_t`. -/
structure SysErrHash (sizeWidth : Nat) where
  /-- `hash<error_code>` -/
  errorCode : EnabledHash ErrorCode ErrorCode.eq sizeWidth
  /-- `hash<error_condition>` -/
  errorCondition : EnabledHash ErrorCondition ErrorCondition.eq sizeWidth

/-- [syserr.hash]/1: the requirement is satisfiable: hashing the value and
the category address. -/
def SysErrHash.reference (sizeWidth : Nat) : SysErrHash sizeWidth where
  errorCode :=
    { hash := fun k => (k.val.toNat + 31 * k.cat) % 2 ^ sizeWidth
      hash_lt := fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
      hash_eq := fun a b h => by rw [(ErrorCode.eq_iff a b).mp h] }
  errorCondition :=
    { hash := fun k => (k.val.toNat + 31 * k.cat) % 2 ^ sizeWidth
      hash_lt := fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
      hash_eq := fun a b h => by rw [(ErrorCondition.eq_iff a b).mp h] }

/-! ## [syserr.syserr] Class `system_error` -/

/-- [syserr.syserr.overview]/1: the abstract state of a `system_error`
exception object: the associated error code and the `what()` string. -/
structure SystemError where
  /-- [syserr.syserr.members]/7: `code()`. -/
  code : ErrorCode
  /-- [syserr.syserr.members]/8: `what()`. -/
  what : CppString
  /-- [syserr.syserr.members]/8: `what()` returns an NTBS. -/
  what_ntbs : IsNtbs what

/-- [syserr.syserr.overview]: `class system_error : public
runtime_error`. -/
def SystemError.base : ExceptionClass := .std .runtimeError

/-- [syserr.syserr.overview]: a `system_error` is a runtime error and a
`std::exception`. -/
theorem SystemError.base_derivesFrom_exception :
    SystemError.base.derivesFrom .exception = true := by decide

/-- [syserr.syserr.overview]: the six constructors of `system_error`. -/
inductive SystemErrorArgs where
  /-- `system_error(error_code ec, const string& what_arg)` -/
  | ecString (ec : ErrorCode) (whatArg : CppString)
  /-- `system_error(error_code ec, const char* what_arg)`; `whatArg` is
  the NTBS pointed to. -/
  | ecCStr (ec : ErrorCode) (whatArg : CppString)
  /-- `system_error(error_code ec)` -/
  | ecOnly (ec : ErrorCode)
  /-- `system_error(int ev, const error_category& ecat, const string&
  what_arg)` -/
  | evString (ev : Int) (ecat : CatAddr) (whatArg : CppString)
  /-- `system_error(int ev, const error_category& ecat, const char*
  what_arg)` -/
  | evCStr (ev : Int) (ecat : CatAddr) (whatArg : CppString)
  /-- `system_error(int ev, const error_category& ecat)` -/
  | evOnly (ev : Int) (ecat : CatAddr)

/-- [syserr.syserr.members]/7: the value `code()` returns: `ec` or
`error_code(ev, ecat)`, from the constructor, as appropriate. -/
def SystemErrorArgs.code : SystemErrorArgs → ErrorCode
  | .ecString ec _ | .ecCStr ec _ | .ecOnly ec => ec
  | .evString ev ecat _ | .evCStr ev ecat _ | .evOnly ev ecat => ErrorCode.mk' ev ecat

/-- [syserr.syserr.members]/1,2,4,5: the string searched for in `what()`:
`what_arg.c_str()` for the `string` overloads, `what_arg` for the
`const char*` overloads (in both cases the characters up to the first null
character), none for the others. -/
def SystemErrorArgs.whatArg : SystemErrorArgs → Option CppString
  | .ecString _ s | .evString _ _ s => some (cStr s)
  | .ecCStr _ s | .evCStr _ _ s => some (cStr s)
  | .ecOnly _ | .evOnly _ _ => none

/-- [syserr.syserr.members]/1-6: the *Postconditions* of the constructor
called with `args`: `code() == ec` (resp. `error_code(ev, ecat)`) and,
when there is a `what_arg`,
`string_view(what()).find(what_arg) != string_view::npos`. -/
def SystemErrorArgs.Ensures (args : SystemErrorArgs) (obj : SystemError) : Prop :=
  obj.code.eq args.code = true ∧ ∀ w, args.whatArg = some w → find obj.what w ≠ none

/-- [syserr.syserr.members]: an implementation of the constructors of
`system_error`. -/
structure SystemErrorImpl where
  /-- The constructors. -/
  construct : SysErrEnv → SystemErrorArgs → SystemError
  /-- [syserr.syserr.members]/1-6 -/
  ensures : ∀ (E : SysErrEnv) (args : SystemErrorArgs), args.Ensures (construct E args)

/-- [syserr.syserr.members]/7: `code()` returns the constructor's `ec`
or `error_code(ev, ecat)`. -/
theorem SystemErrorImpl.code_eq (I : SystemErrorImpl) (E : SysErrEnv) (args : SystemErrorArgs) :
    (I.construct E args).code = args.code :=
  (ErrorCode.eq_iff _ _).mp (I.ensures E args).1

/-- [syserr.syserr.members]/1,2,4,5: `what()` contains the `what_arg`
string as a contiguous subsequence. -/
theorem SystemErrorImpl.what_contains (I : SystemErrorImpl) (E : SysErrEnv)
    (args : SystemErrorArgs) {w : CppString} (h : args.whatArg = some w) :
    w <:+: (I.construct E args).what :=
  (find_ne_npos_iff _ _).mp ((I.ensures E args).2 w h)

/-- Concatenation of NTBS contents is an NTBS content. -/
theorem IsNtbs.append {a b : CppString} (ha : IsNtbs a) (hb : IsNtbs b) : IsNtbs (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

/-- [syserr.syserr.members]/8 note: the returned NTBS might be the contents
of `what_arg + ": " + code.message()`; this is that implementation (with
just the message when there is no `what_arg`). -/
def SystemErrorImpl.reference : SystemErrorImpl where
  construct E args :=
    { code := args.code
      what := match args.whatArg with
        | some w => cStr w ++ (lit ": " ++ cStr (args.code.message E))
        | none => cStr (args.code.message E)
      what_ntbs := by
        cases args.whatArg with
        | none => exact cStr_isNtbs _
        | some w =>
          exact (cStr_isNtbs w).append (IsNtbs.append (by decide) (cStr_isNtbs _)) }
  ensures E args := by
    refine ⟨(ErrorCode.eq_iff _ _).mpr rfl, fun w hw => ?_⟩
    rw [find_ne_npos_iff]
    have hn : IsNtbs w := by
      cases args <;> simp [SystemErrorArgs.whatArg] at hw <;> (rw [← hw]; exact cStr_isNtbs _)
    simp only [hw, cStr_of_isNtbs hn]
    exact ⟨[], lit ": " ++ cStr (ErrorCode.message E args.code), by simp⟩

end CppStd.Diagnostics.Part01

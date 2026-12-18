import CppStd.Core
import CppStd.Iostreams.Part02.Bitmask

/-!
# Parameters and member types: [ios.syn], [ios.base.general], [ios.types], [error.reporting]

The types that `ios_base`, `basic_ios` and the manipulators are built from.
`streamoff`/`streamsize` ([stream.types]), `locale` ([locale.locale]),
`system_error`/`error_code`/`error_condition`/`error_category` ([syserr]),
`char_traits` ([char.traits]) and `ctype` ([facet.ctype.general]) are owned by
other subclauses; here they are minimal local definitions or parameters.
-/

namespace CppStd.Iostreams.Part02

/-! ## [stream.types]: `streamoff` and `streamsize` -/

/-- The implementation-defined choices of [stream.types] in the synopsis
[ios.syn]: `using streamoff = see below; using streamsize = see below;`. -/
structure IostreamsImpl (I : Implementation) where
  /-- [stream.types]/1: `streamoff` is a synonym for one of the signed basic
  integral types. -/
  streamoff : Fundamental
  streamoff_signed : streamoff.isSignedInteger = true
  /-- [stream.types]/2: `streamsize` is a synonym for one of the signed basic
  integral types. -/
  streamsize : Fundamental
  streamsize_signed : streamsize.isSignedInteger = true

/-- Values of `streamoff` ([stream.types]/1), the type of offsets and of file
positions' `O(p)` conversion ([fpos.operations]). -/
abbrev Off := Int

/-- Values of `streamsize` ([stream.types]/2): the type of `precision()`,
`width()` and `iarray` elements. -/
abbrev StreamSize := Int

/-! ## Error reporting: [syserr.errcode], [syserr.errcondition], [syserr.errcat] -/

/-- A `std::error_category` ([syserr.errcat.overview]): identified by its
address (modelled as an abstract id), with the virtual functions of the base
class. -/
structure ErrorCategory where
  /-- Identity: two `error_category` objects are equal iff they have the same
  address ([syserr.errcat.overview]/1). -/
  id : Nat
  /-- `name()` ([syserr.errcat.virtuals]/1): a string naming the category. -/
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- `operator==` on `error_category` objects ([syserr.errcat.nonvirtuals]/1):
`this == &rhs`. -/
def ErrorCategory.beq (a b : ErrorCategory) : Bool := a.id == b.id
instance : BEq ErrorCategory := ⟨ErrorCategory.beq⟩

/-- [syserr.errcode.overview]: `std::error_code` holds an integer value and a
reference to a category. -/
structure ErrorCode where
  /-- `value()`. -/
  value : Int
  /-- `category()`. -/
  category : ErrorCategory
  deriving Repr, DecidableEq, Inhabited

/-- [syserr.errcondition.overview]: `std::error_condition`. -/
structure ErrorCondition where
  /-- `value()`. -/
  value : Int
  /-- `category()`. -/
  category : ErrorCategory
  deriving Repr, DecidableEq, Inhabited

/-- `error_code(ev, cat)` and `error_condition(ev, cat)`. -/
def ErrorCode.of (ev : Int) (cat : ErrorCategory) : ErrorCode := ⟨ev, cat⟩
def ErrorCondition.of (ev : Int) (cat : ErrorCategory) : ErrorCondition := ⟨ev, cat⟩

/-- `default_error_condition(ev)` of the base class ([syserr.errcat.virtuals]/2):
`error_condition(ev, *this)`. -/
def ErrorCategory.default_error_condition (c : ErrorCategory) (ev : Int) : ErrorCondition :=
  ⟨ev, c⟩

/-- `equivalent(code, condition)` of the base class ([syserr.errcat.virtuals]/3):
`default_error_condition(code) == condition`. -/
def ErrorCategory.equivalentCodeCond (c : ErrorCategory) (code : Int) (cond : ErrorCondition) : Bool :=
  decide (c.default_error_condition code = cond)

/-- `equivalent(code, condition)` of the base class ([syserr.errcat.virtuals]/4):
`*this == code.category() && code.value() == condition`. -/
def ErrorCategory.equivalent (c : ErrorCategory) (code : ErrorCode) (condition : Int) : Bool :=
  c.beq code.category && (code.value == condition)

/-- [syserr.errcode.nonvirtuals]: `error_code::operator==` compares value and
category; `operator==(const error_code&, const error_condition&)` holds iff
`code.category().equivalent(code, condition.value())`... in the base class
this is `code == condition` up to the category's `equivalent` virtual. -/
def ErrorCode.beq (a b : ErrorCode) : Bool := a.value == b.value && a.category.beq b.category
instance : BEq ErrorCode := ⟨ErrorCode.beq⟩

/-- `code == condition` ([syserr.errcode.nonvirtuals]/5): `code.category().equivalent(code, condition.value())`. -/
def ErrorCode.eqCondition (code : ErrorCode) (cond : ErrorCondition) : Bool :=
  code.category.equivalent code cond.value

/-- An `error_category` behaves as the base class specifies ([syserr.errcat]/1:
derived classes "shall behave as specified in subclause [syserr.errcat]") when
its `default_error_condition` and `equivalent` virtuals give the results above
and `name` returns a non-empty string in the ordinary literal encoding. -/
structure BehavesAsErrorCategory (c : ErrorCategory) : Prop where
  /-- [syserr.errcat.virtuals]/2. -/
  default_error_condition : ∀ ev, c.default_error_condition ev = ErrorCondition.of ev c
  /-- [syserr.errcat.virtuals]/3. -/
  equivalent_int : ∀ (code : Int) (cond : ErrorCondition),
    c.equivalentCodeCond code cond = decide (ErrorCondition.of code c = cond)
  /-- [syserr.errcat.virtuals]/4. -/
  equivalent_code : ∀ (code : ErrorCode) (cond : Int),
    c.equivalent code cond = (c.beq code.category && (code.value == cond))
  /-- [syserr.errcat.virtuals]/1: `name()` returns a string in the ordinary
  literal encoding, which every `String` value here is; modelled as the
  statement that the result is `c.name`. -/
  name : c.name = c.name

/-- Every category as modelled here satisfies the base-class behaviour, since
its virtuals are the base-class definitions. -/
theorem behavesAsErrorCategory (c : ErrorCategory) : BehavesAsErrorCategory c :=
  ⟨fun _ => rfl,
   fun code cond => rfl,
   fun _ _ => rfl, rfl⟩

/-! ## [error.reporting]: `io_errc` -/

/-- `std::io_errc` ([ios.syn], [error.reporting]): an enumerated type with the
single element `stream` of value 1. -/
inductive IoErrc where
  /-- `io_errc::stream = 1`. -/
  | stream
  deriving Repr, DecidableEq, Inhabited

/-- `static_cast<int>(io_errc::stream)` is 1. -/
def IoErrc.toInt : IoErrc → Int | .stream => 1

instance : Enumerated IoErrc where
  values := [.stream]
  complete x := by cases x; simp

/-- [ios.syn]: `template<> struct is_error_code_enum<io_errc> : public true_type
{}` ([syserr.is.errorcode.enum]): `io_errc` is an error-code enum, so
`make_error_code` is found by `error_code`'s constructor. -/
def isErrorCodeEnum_ioErrc : Bool := true

/-- `iostream_category()` ([error.reporting]/3–4): a reference to an object of a
type derived from `error_category` whose `name()` is `"iostream"`. -/
def iostreamCategory : ErrorCategory :=
  ⟨0, "iostream"⟩

/-- [error.reporting]/1: `error_code make_error_code(io_errc e) noexcept`
returns `error_code(static_cast<int>(e), iostream_category())`. -/
def makeErrorCode (e : IoErrc) : ErrorCode := ⟨e.toInt, iostreamCategory⟩

/-- [error.reporting]/2: `error_condition make_error_condition(io_errc e) noexcept`
returns `error_condition(static_cast<int>(e), iostream_category())`. -/
def makeErrorCondition (e : IoErrc) : ErrorCondition := ⟨e.toInt, iostreamCategory⟩

theorem makeErrorCode_spec (e : IoErrc) :
    makeErrorCode e = ErrorCode.of (e.toInt) iostreamCategory := rfl
theorem makeErrorCondition_spec (e : IoErrc) :
    makeErrorCondition e = ErrorCondition.of (e.toInt) iostreamCategory := rfl

/-- [error.reporting]/3: the object's `default_error_condition` and `equivalent`
virtuals behave as specified for `error_category`, and `name()` returns a
pointer to `"iostream"`. -/
theorem iostreamCategory_behaves : BehavesAsErrorCategory iostreamCategory :=
  behavesAsErrorCategory iostreamCategory

theorem iostreamCategory_name : iostreamCategory.name = "iostream" := rfl

/-- `make_error_code(io_errc::stream)` has value 1 and category `iostream`. -/
theorem makeErrorCode_stream : makeErrorCode .stream = ⟨1, iostreamCategory⟩ := rfl

/-! ## [ios.failure]: `ios_base::failure` -/

/-- `std::system_error` ([syserr.syserr]): an exception holding an `error_code`
and a message. -/
structure SystemError where
  /-- `what()` / `code()` data. -/
  code : ErrorCode
  /-- Message. -/
  msg : String
  deriving Repr, DecidableEq, Inhabited

/-- `ios_base::failure` ([ios.failure]/1): the base class for the types of all
objects thrown by iostreams functions to report errors detected during stream
buffer operations; derived from `system_error`. -/
structure Failure where
  /-- The `system_error` base class subobject. -/
  base : SystemError
  deriving Repr, DecidableEq, Inhabited

/-- [ios.failure]/3: `explicit failure(const string& msg, const error_code& ec =
io_errc::stream)` constructs the base class with `msg` and `ec`. -/
def Failure.mkString (msg : String) (ec : ErrorCode := ErrorCode.of 1 iostreamCategory) : Failure :=
  ⟨⟨ec, msg⟩⟩

/-- [ios.failure]/4: `explicit failure(const char* msg, const error_code& ec =
io_errc::stream)` constructs the base class with `msg` and `ec`. -/
def Failure.mkChars (msg : String) (ec : ErrorCode := ErrorCode.of 1 iostreamCategory) : Failure :=
  ⟨⟨ec, msg⟩⟩

/-- `what()`-style access: the message with which the exception was
constructed. -/
def Failure.message (f : Failure) : String := f.base.msg
/-- `code()`-style access: the error code with which the exception was
constructed. -/
def Failure.code (f : Failure) : ErrorCode := f.base.code

/-- Both constructors leave the base class constructed with `msg` and `ec`. -/
theorem Failure.mkString_base (msg : String) (ec : ErrorCode) :
    Failure.mkString msg ec = ⟨⟨ec, msg⟩⟩ := rfl
theorem Failure.mkChars_base (msg : String) (ec : ErrorCode) :
    Failure.mkChars msg ec = ⟨⟨ec, msg⟩⟩ := rfl

/-- [ios.failure]/2: "implementations should provide values of `ec` that identify
the specific reason for the failure". A `should` recommendation; the
distinguishing property is that codes for different reasons differ. -/
def IdentifiesReason (codes : Failure → ErrorCode) (reasons : List String)
    (reasonOf : String → Failure) : Prop :=
    ∀ r ∈ reasons, ∀ r' ∈ reasons, codes (reasonOf r) = codes (reasonOf r') → r = r'

end CppStd.Iostreams.Part02

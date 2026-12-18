import CppStd.Meta.Part03.Model
import CppStd.Meta.Part03.Operators

/-!
# [meta.syn]/2–3 and [meta.reflection.exception]

The generic exception contract that every function of namespace `std::meta`
obeys, the implementation-defined behavior for implementation-specific
constructs, and the class `std::meta::exception`.
-/

namespace CppStd.Meta.Part03

/-- [meta.reflection.exception]/1: reflection functions throw exceptions of
type `meta::exception` to signal an error. Abstract state of
`std::meta::exception`: the exposition-only members
`what_`, `u8what_`, `from_` and `where_`. Copy and move constructors and
assignment operators are defaulted ([class.copy.ctor], [class.copy.assign]):
a copy has the same state. -/
structure Exception where
  /-- `what_`: the message in the ordinary literal encoding, if representable. -/
  what_ : Option String := none
  /-- `u8what_`: the message in UTF-8. -/
  u8what_ : String := ""
  /-- `from_`: the function that threw. -/
  from_ : Reflection := .implSpecific 0
  /-- `where_`: the call site. -/
  where_ : SourceLocation := {}
  deriving Repr, BEq, Inhabited

/-! ## [meta.syn]/2: the exception contract -/

/-- The outcome of a call to a function of namespace `std::meta`: a value, or
a thrown `meta::exception` raised at the source location of the call. -/
inductive Result (α : Type) where
  | ok (a : α)
  /-- A `meta::exception` is thrown; the call originated at `loc`. -/
  | throws (loc : SourceLocation)
  deriving Repr, BEq, Inhabited

/-- Whether `r` is a reflection of an implementation-specific construct
([meta.syn]/3, [basic.fundamental]). -/
def Reflection.isImplSpecific : Reflection → Bool
  | .implSpecific _ => true
  | _ => false

/-- [meta.syn]/2: when a function or function template specialization `F`
specified in this header throws a `meta::exception` `E`, `E.from()` is a
reflection representing `F` and `E.where()` is the call site. This turns
the "throws" outcome of a query into the exception object thrown. `none`
when no exception is thrown. -/
def Result.exception? (F : Reflection) : Result α → Option Exception
  | .ok _ => none
  | .throws w => some { what_ := none, u8what_ := "", from_ := F, where_ := w }

/-- Every query in this formalization is an `Option`-valued function (`none`
= throws). This is the exception contract of [meta.syn]/2 for it. -/
def Result.ofOption (_F : Reflection) (loc : SourceLocation) : Option α → Result α
  | some a => .ok a
  | none => .throws loc

/-- The exception thrown by `F` called at `loc`, if the query indicates a
throw. -/
def Result.exceptionOfOption (F : Reflection) (loc : SourceLocation)
    (q : Option α) : Option Exception :=
  (Result.ofOption F loc q).exception? F

theorem Result.exceptionOfOption_throws (F : Reflection) (loc : SourceLocation) (α : Type) :
    Result.exceptionOfOption F loc (none : Option α) =
      some { what_ := none, u8what_ := "", from_ := F, where_ := loc } := by
  simp only [Result.exceptionOfOption, Result.ofOption, Result.exception?]

theorem Result.exceptionOfOption_ok (F : Reflection) (loc : SourceLocation) (a : α) :
    Result.exceptionOfOption F loc (some a) = none := rfl

/-- [meta.syn]/2: the exception, if any, reports `F` and the call site. -/
theorem Result.exception_from_where (F : Reflection) (loc : SourceLocation)
    (q : Option α) (E : Exception) (hE : E ∈ Result.exceptionOfOption F loc q) :
    E.from_ = F ∧ E.where_ = loc := by
  cases q with
  | some a =>
      simp only [Result.exceptionOfOption, Result.ofOption, Result.exception?] at hE
      exact absurd hE (by simp)
  | none =>
      simp only [Result.exceptionOfOption, Result.ofOption, Result.exception?,
        Option.mem_some] at hE
      subst E; exact ⟨rfl, rfl⟩

/-! ## [meta.syn]/3: implementation-specific constructs -/

/-- [meta.syn]/3: the behavior of any function in namespace `std::meta` is
implementation-defined when a reflection of a construct not otherwise
specified is provided as an argument. A query is thus an ordinary function on
the specified constructs together with an implementation-chosen behavior on
implementation-specific ones. -/
def withImplSpecific (implSpecific : Reflection → Option α) (f : Reflection → Option α) :
    Reflection → Option α :=
  fun r => if r.isImplSpecific then implSpecific r else f r

/-- The behavior class of the query at an argument: implementation-defined
for implementation-specific constructs, defined otherwise. -/
def BehaviorClass.ofQuery (_implSpecific : Reflection → Option α)
    (_f : Reflection → Option α) (r : Reflection) : BehaviorClass :=
  if r.isImplSpecific then .implementationDefined else .defined

theorem BehaviorClass.ofQuery_implSpecific (_implSpecific : Reflection → Option α)
    (_f : Reflection → Option α) (r : Reflection) (h : r.isImplSpecific = true) :
    BehaviorClass.ofQuery implSpecific f r = .implementationDefined := by
  simp [BehaviorClass.ofQuery, h]

theorem BehaviorClass.ofQuery_specified (_implSpecific : Reflection → Option α)
    (_f : Reflection → Option α) (r : Reflection) (h : r.isImplSpecific = false) :
    BehaviorClass.ofQuery implSpecific f r = .defined := by
  simp [BehaviorClass.ofQuery, h]

/-- [meta.syn]/3: on a specified construct, the implementation-chosen
behavior plays no role. -/
theorem withImplSpecific_specified (implSpecific : Reflection → Option α)
    (f : Reflection → Option α) (r : Reflection) (h : r.isImplSpecific = false) :
    withImplSpecific implSpecific f r = f r := by
  simp [withImplSpecific, h]

/-! ## Implementation choices ([meta.syn]/3, [meta.reflection.names]) -/

/-- The implementation-defined values that this clause fixes only by
recommendation. -/
structure MetaImpl where
  /-- [meta.reflection.names]/5: `display_string_of` and `u8display_string_of`. -/
  displayStringOf : Reflection → StringView
  /-- [meta.reflection.names]/6: `source_location_of` for entities. -/
  sourceLocationOf : Reflection → SourceLocation
  /-- [meta.reflection.queries]: `has_parent` for entities with neither C nor
  C++ language linkage. -/
  hasParentOtherLinkage : Reflection → Bool
  deriving Inhabited

/-! ## [meta.reflection.exception] Class `exception` -/

/-- `exception(u8string_view what, info fn, source_location loc = ...)`:
initializes `u8what_` with `what`, `from_` with `fn`, `where_` with
`loc`; `what_` is `what` transcoded fn UTF-8 to the ordinary literal
encoding if representable in it, and value-initialized otherwise. -/
def Exception.mkUtf8 (E : Encoding) (what : List Char) (fn : Reflection)
    (loc : SourceLocation) : Exception where
  what_ := (E.toOrdinary what).map String.ofList
  u8what_ := String.ofList what
  from_ := fn
  where_ := loc

/-- `exception(string_view what, info fn, source_location loc = ...)`,
which is constant when `what` designates a sequence of characters that can
be encoded in UTF-8: initializes `what_` with `what`, `u8what_` with `what`
transcoded to UTF-8, `from_` with `fn` and `where_` with `loc`. -/
def Exception.mkOrdinary (E : Encoding) (what : List Char) (fn : Reflection)
    (loc : SourceLocation) : Exception where
  what_ := some (String.ofList what)
  u8what_ := String.ofList ((E.toUtf8 what).getD [])
  from_ := fn
  where_ := loc

/-- The constructor is a constant expression when `what` is encodable in
UTF-8; then `u8what_` is the transcoded message. -/
theorem Exception.mkOrdinary_u8what (E : Encoding) (what : List Char) (u8 : List Char)
    (h : E.toUtf8 what = some u8) (fn : Reflection) (loc : SourceLocation) :
    (Exception.mkOrdinary E what fn loc).u8what_ = String.ofList u8 := by
  simp only [Exception.mkOrdinary, h, Option.getD_some]

/-- If `what` is not encodable in UTF-8 the message in UTF-8 is empty: the
constructor's Constant When condition fails. -/
theorem Exception.mkOrdinary_notEncodable (E : Encoding) (what : List Char)
    (h : E.toUtf8 what = none) (fn : Reflection) (loc : SourceLocation) :
    (Exception.mkOrdinary E what fn loc).u8what_ = "" := by
  simp only [Exception.mkOrdinary, h, Option.getD_none]

/-- `what()` returns `what_->c_str()` and is constant exactly when
`what_.has_value()`. -/
def Exception.what (e : Exception) : Option String := e.what_

/-- `u8what()` returns `u8what_`. -/
def Exception.u8what (e : Exception) : StringView := ⟨e.u8what_.toList, '\x00'⟩

/-- `fn()` returns `from_`. -/
def Exception.from (e : Exception) : Reflection := e.from_

/-- `loc()` returns `where_`. -/
def Exception.where (e : Exception) : SourceLocation := e.where_

/-- The `what()` of the UTF-8 constructor is defined iff the message is
representable in the ordinary literal encoding. -/
theorem Exception.mkUtf8_what_eq_some_iff (E : Encoding) (what : List Char)
    (fn : Reflection) (loc : SourceLocation) :
    (Exception.mkUtf8 E what fn loc).what_ ≠ none ↔ E.toOrdinary what ≠ none := by
  simp only [Exception.mkUtf8, ne_eq, Option.map_eq_none_iff]

theorem Exception.mkUtf8_what (E : Encoding) (what : List Char) (w : List Char)
    (h : E.toOrdinary what = some w) (fn : Reflection) (loc : SourceLocation) :
    (Exception.mkUtf8 E what fn loc).what_ = some (String.ofList w) := by
  simp only [Exception.mkUtf8, h, Option.map_some]

/-- Both constructors store `fn` and `loc` and the message in UTF-8. -/
theorem Exception.mkUtf8_from_where (E : Encoding) (what : List Char) (fn : Reflection)
    (loc : SourceLocation) :
    (Exception.mkUtf8 E what fn loc).from_ = fn ∧
      (Exception.mkUtf8 E what fn loc).where_ = loc := ⟨rfl, rfl⟩

theorem Exception.mkOrdinary_from_where (E : Encoding) (what : List Char)
    (fn : Reflection) (loc : SourceLocation) :
    (Exception.mkOrdinary E what fn loc).from_ = fn ∧
      (Exception.mkOrdinary E what fn loc).where_ = loc := ⟨rfl, rfl⟩

theorem Exception.mkOrdinary_what_hasValue (E : Encoding) (what : List Char)
    (fn : Reflection) (loc : SourceLocation) :
    (Exception.mkOrdinary E what fn loc).what_.isSome = true := by
  simp only [Exception.mkOrdinary, Option.isSome_some]

/-- `u8what()` of a UTF-8-constructed exception is the message. -/
theorem Exception.mkUtf8_u8what (E : Encoding) (what : List Char) (fn : Reflection)
    (loc : SourceLocation) :
    (Exception.mkUtf8 E what fn loc).u8what = ⟨what, '\x00'⟩ := by
  simp only [Exception.u8what, Exception.mkUtf8, String.toList_ofList]


/-- [meta.syn]/5 applies to `u8what()`: the view is null-terminated. -/
theorem Exception.u8what_nullTerminated (e : Exception) : (e.u8what).NullTerminated := rfl

/-- A defaulted copy keeps the state ([class.copy.ctor]): the projections of
a copied exception are those of the original. -/
theorem Exception.copy_proj (e e' : Exception) (h : e' = e) :
    e'.what = e.what ∧ e'.u8what = e.u8what ∧ e'.from = e.from ∧ e'.where = e.where := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- [meta.reflection.exception]/3: for the UTF-8 constructor, `what()` is
constant when the message is representable in the ordinary literal encoding. -/
theorem Exception.what_constantCondition (E : Encoding) (what : List Char)
    (fn : Reflection) (loc : SourceLocation) :
    (Exception.mkUtf8 E what fn loc).what.isSome = (E.toOrdinary what).isSome := by
  simp only [Exception.what, Exception.mkUtf8, Option.isSome_map]

end CppStd.Meta.Part03

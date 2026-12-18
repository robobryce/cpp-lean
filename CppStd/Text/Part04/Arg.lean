import CppStd.Text.Part04.Common
import CppStd.Text.Part04.Error
import CppStd.Text.Part04.ParseCtx
import CppStd.Text.Part04.Formatter

/-!
# [format.arguments] Arguments: [format.arg], [format.arg.store], [format.args]
-/
namespace CppStd.Text.Part04

/-! ## [format.arg] Class template `basic_format_arg` -/

/-- The formatting function stored in a `handle`: parses the format spec with
the formatter for `TD`, then formats the object. -/
structure HandleFormat (PC FC : Type) where
  /-- `format_(parse_ctx, format_ctx, ptr)`: returns the parse context
  advanced past the spec and the format context advanced past the output. -/
  format : PC → FC → Nat → PC × FC

/-- [format.arg]/8 `basic_format_arg<Context>::handle`: `ptr_` and `format_`. -/
structure Handle (PC FC : Type) where
  /-- `ptr_`: the address of the object. -/
  ptr : Nat
  /-- `format_`. -/
  format_ : HandleFormat PC FC

/-- The alternatives of `value_` ([format.arg]/1). -/
inductive FormatArgValue (PC FC : Type) where
  | monostate
  | bool (b : Bool)
  | char (c : Char)
  | int (v : Int)
  | uint (v : Nat)
  | longlong (v : Int)
  | ulonglong (v : Nat)
  | float (v : Float)
  | double (v : Float)
  | longdouble (v : Float)
  | cstring (s : Chars)
  | stringView (s : Chars)
  | cvoidptr (p : Nat)
  | handle (h : Handle PC FC)

/-- The `ArgKind` of a stored value. -/
def FormatArgValue.kind (v : FormatArgValue PC FC) : ArgKind :=
  match v with
  | .monostate => .monostate
  | .bool _ => .bool
  | .char _ => .char
  | .int _ => .int
  | .uint _ => .uint
  | .longlong _ => .longlong
  | .ulonglong _ => .ulonglong
  | .float _ => .float
  | .double _ => .double
  | .longdouble _ => .longdouble
  | .cstring _ => .cstring
  | .stringView _ => .stringView
  | .cvoidptr _ => .cvoidptr
  | .handle _ => .handle

/-- [format.arg]/1: provides access to a formatting argument for user-defined
formatters. -/
structure BasicFormatArg (PC FC : Type) where
  /-- `value_`. -/
  value : FormatArgValue PC FC

/-- [format.arg]/3: the behavior of a program that adds specializations of
`basic_format_arg` is undefined. -/
def BasicFormatArg.addsSpecialization (_T : CppType) : BehaviorClass :=
  BehaviorClass.undefined

/-- [format.arg]/4: the default constructor. -/
def BasicFormatArg.default : BasicFormatArg PC FC := { value := .monostate }

/-- [format.arg]/5 `operator bool`. -/
def BasicFormatArg.toBool (a : BasicFormatArg PC FC) : Bool :=
  match a.value with
  | .monostate => false
  | _ => true

theorem BasicFormatArg.default_not (pc : BasicFormatArg PC FC)
    (h : pc.value = .monostate) : pc.toBool = false := by
  simp [BasicFormatArg.toBool, h]

theorem BasicFormatArg.toBool_false_iff (a : BasicFormatArg PC FC) :
    a.toBool = false ↔ a.value = .monostate := by
  unfold BasicFormatArg.toBool
  cases hv : a.value <;> simp

theorem BasicFormatArg.default_toBool : (BasicFormatArg.default : BasicFormatArg PC FC).toBool = false := by
  rw [BasicFormatArg.toBool_false_iff]; rfl

/-- [format.arg]/6 `visit`: applies the visitor to `value_`. -/
def BasicFormatArg.visit {R : Type} (a : BasicFormatArg PC FC) (vis : FormatArgValue PC FC → R) : R :=
  vis a.value

/-- [format.arg]/7 `visit<R>`: the same, with an explicit result type. -/
def BasicFormatArg.visitR (R : Type) (a : BasicFormatArg PC FC) (vis : FormatArgValue PC FC → R) : R :=
  vis a.value

theorem BasicFormatArg.visit_eq_visitR (R : Type) (a : BasicFormatArg PC FC)
    (vis : FormatArgValue PC FC → R) : a.visit vis = a.visitR R vis := rfl

/-! ### Construction from a value -/

/-- The width of a fundamental type under the implementation. -/
def widthOf (I : Implementation) (TD : CppType) : Nat :=
  match TD with
  | .fundamental f => I.width f
  | _ => 0

/-- Whether `TD` is a specialization of `basic_string` or `basic_string_view`
whose `value_type` is `charT` (a class type standing for such a
specialization). -/
def isStringOf (TD : CppType) : Bool :=
  match TD with
  | .class_ _ => true
  | _ => false

/-- `TD` is a signed integer type. -/
def isSignedIntOf (TD : CppType) : Bool :=
  match TD with
  | .fundamental f => f.isSignedInteger
  | _ => false

/-- `TD` is an unsigned integer type. -/
def isUnsignedIntOf (TD : CppType) : Bool :=
  match TD with
  | .fundamental f => f.isUnsignedInteger
  | _ => false

/-- `TD` is `charT*` or `const charT*`. -/
def isCharPtrOf (charT : CharT) (TD : CppType) : Bool :=
  match TD with
  | .pointer (.mk _ (.fundamental f)) => f = charT.toFundamental
  | _ => false

/-- `TD` is `void*`, `const void*` or `nullptr_t`. -/
def isVoidPtrOf (TD : CppType) : Bool :=
  match TD with
  | .pointer (.mk _ (.fundamental .void)) => true
  | .fundamental .nullptrT => true
  | _ => false

/-- [format.arg]/6 `effects`: the alternative of `value_` selected for a
value of type `TD = remove_const_t<T>`, in the order of the bullets. -/
def BasicFormatArg.selectKind (I : Implementation) (charT : CharT) (TD : CppType) : Option ArgKind :=
  match TD with
  | .fundamental .bool => some .bool
  | .fundamental .char => some .char
  | .fundamental .wcharT =>
    if charT = .wchar then some .char
    else if I.width .wcharT ≤ I.width .int then
      (if I.isSigned .wcharT then some .int else some .uint)
    else if I.width .wcharT ≤ I.width .longLong then
      (if I.isSigned .wcharT then some .longlong else some .ulonglong)
    else none
  | .fundamental f =>
    if f.isSignedInteger ∧ I.width f ≤ I.width .int then some .int
    else if f.isUnsignedInteger ∧ I.width f ≤ I.width .unsignedInt then some .uint
    else if f.isSignedInteger ∧ I.width f ≤ I.width .longLong then some .longlong
    else if f.isUnsignedInteger ∧ I.width f ≤ I.width .unsignedLongLong then some .ulonglong
    else if f = .float then some .float
    else if f = .double then some .double
    else if f.isFloatingPoint then some .longdouble
    else none
  | .pointer (.mk _ (.fundamental f)) =>
    if f = charT.toFundamental then some .cstring
    else if f = .void then some .cvoidptr
    else none
  | _ => if isStringOf TD then some .stringView else none

/-- [format.arg]/6 `expects`: a `charT*` argument points to an NTCTS. -/
def PointsToNTCTS (p : List Char) : Prop := 0 ∉ p.map Char.toNat

/-- [format.arg]/6 `effects`: the value stored for `v` of type `TD`. -/
def BasicFormatArg.makeValue (I : Implementation) (charT : CharT) (TD : CppType)
    (v : FormatArgValue PC FC) : FormatArgValue PC FC :=
  match BasicFormatArg.selectKind I charT TD with
  | some .bool => match v with | .bool b => .bool b | _ => .monostate
  | some .char => match v with | .char c => .char c | _ => .monostate
  | some .int => match v with | .int n => .int n | _ => .monostate
  | some .uint => match v with | .uint n => .uint n | _ => .monostate
  | some .longlong => match v with | .longlong n => .longlong n | _ => .monostate
  | some .ulonglong => match v with | .ulonglong n => .ulonglong n | _ => .monostate
  | some .float => match v with | .float x => .float x | _ => .monostate
  | some .double => match v with | .double x => .double x | _ => .monostate
  | some .longdouble => match v with | .longdouble x => .longdouble x | _ => .monostate
  | some .stringView => match v with | .stringView s => .stringView s | _ => .monostate
  | some .cstring => match v with | .cstring s => .cstring s | _ => .monostate
  | some .cvoidptr => match v with | .cvoidptr p => .cvoidptr p | _ => .monostate
  | _ => match v with | .handle h => .handle h | _ => .monostate

/-- [format.arg]/6: the converting constructor. -/
def BasicFormatArg.ofValue (I : Implementation) (charT : CharT) (TD : CppType)
    (v : FormatArgValue PC FC) : BasicFormatArg PC FC :=
  { value := makeValue I charT TD v }

theorem BasicFormatArg.ofValue_bool (I : Implementation) (charT : CharT) (b : Bool) :
    (BasicFormatArg.ofValue I charT (.fundamental .bool) (.bool b) : BasicFormatArg PC FC).value =
      .bool b := by
  simp [BasicFormatArg.ofValue, BasicFormatArg.makeValue, BasicFormatArg.selectKind]

theorem BasicFormatArg.ofValue_handle (I : Implementation) (charT : CharT)
    (h : Handle PC FC) :
    (BasicFormatArg.ofValue I charT (.array (.mk {} (.fundamental .int)) (some 3)) (.handle h) : BasicFormatArg PC FC).value =
      .handle h := by
  simp [BasicFormatArg.ofValue, BasicFormatArg.makeValue, BasicFormatArg.selectKind, isStringOf]

/-! ## [format.arg]/8 `handle` -/

/-- `handle(T& val)`: `ptr_` is `addressof(val)` and `format_` formats the
object through the formatter for `TD`. -/
def Handle.ofValue (ptr : Nat) (format : HandleFormat PC FC) : Handle PC FC := { ptr, format_ := format }

/-- [format.arg]/10: `format(parse_ctx, format_ctx)` is
`format_(parse_ctx, format_ctx, ptr_)`. -/
def Handle.format (h : Handle PC FC) (parse_ctx : PC) (format_ctx : FC) : PC × FC :=
  h.format_.format parse_ctx format_ctx h.ptr

theorem Handle.format_eq (h : Handle PC FC) (parse_ctx : PC) (format_ctx : FC) :
    h.format parse_ctx format_ctx = h.format_.format parse_ctx format_ctx h.ptr := rfl

/-! ## [format.arg.store] Class template `format-arg-store` -/

/-- [format.arg.store]/1: stores formatting arguments. -/
structure FormatArgStore (PC FC : Type) where
  /-- `args`. -/
  args : List (BasicFormatArg PC FC)

/-- [format.arg.store]/2 `make_format_args`: the `formatter_type` of each
`Args` meets the `BasicFormatter` requirements. -/
def MakeFormatArgsRequires (F : Type) : Prop := Nonempty F

/-- [format.arg.store]/3 `returns`: `args` is `{basic_format_arg<Context>(fmt_args)...}`. -/
def makeFormatArgs (I : Implementation) (charT : CharT) (TDs : List CppType)
    (vs : List (FormatArgValue PC FC)) : FormatArgStore PC FC :=
  { args := (TDs.zip vs).map (fun (TD, v) => BasicFormatArg.ofValue I charT TD v) }

theorem makeFormatArgs_nil (I : Implementation) (charT : CharT) :
    (makeFormatArgs I charT [] [] : FormatArgStore PC FC).args = [] := rfl

/-- [format.arg.store]/4: `make_wformat_args` is `make_format_args<wformat_context>`. -/
def makeWFormatArgs (I : Implementation) (TDs : List CppType) (vs : List (FormatArgValue PC FC)) :=
  makeFormatArgs I .wchar TDs vs

theorem makeWFormatArgs_eq (I : Implementation) (TDs : List CppType) (vs : List (FormatArgValue PC FC)) :
    (makeWFormatArgs I TDs vs : FormatArgStore PC FC) = makeFormatArgs I .wchar TDs vs := rfl

/-! ## [format.args] Class template `basic_format_args` -/

/-- [format.args]/1: provides access to formatting arguments. -/
structure BasicFormatArgs (PC FC : Type) where
  /-- `size_`. -/
  size_ : Nat
  /-- `data_`. -/
  data_ : List (BasicFormatArg PC FC)

/-- [format.args]/3: the constructor from a store. -/
def BasicFormatArgs.ofStore (store : FormatArgStore PC FC) : BasicFormatArgs PC FC :=
  { size_ := store.args.length, data_ := store.args }

theorem BasicFormatArgs.ofStore_size (store : FormatArgStore PC FC) :
    (BasicFormatArgs.ofStore store).size_ = store.args.length := rfl

/-- [format.args]/4: `get(i)` returns `data_[i]`, or a default-constructed
argument if `i >= size_`. -/
def BasicFormatArgs.get (fa : BasicFormatArgs PC FC) (i : Nat) : BasicFormatArg PC FC :=
  if i < fa.size_ then fa.data_.getD i BasicFormatArg.default else BasicFormatArg.default

theorem BasicFormatArgs.get_default (fa : BasicFormatArgs PC FC) (i : Nat) (h : fa.size_ ≤ i) :
    fa.get i = BasicFormatArg.default := by
  rw [BasicFormatArgs.get, ite_eq_right (by omega)]

theorem BasicFormatArgs.get_lt (fa : BasicFormatArgs PC FC) (i : Nat) (h : i < fa.size_) :
    fa.get i = fa.data_.getD i BasicFormatArg.default := by
  rw [BasicFormatArgs.get, ite_eq_left h]

/-- [format.args]/2 (recommended): an optimized representation stores the
indices of the type alternatives separately from the values. -/
structure BasicFormatArgs.Packed (PC FC : Type) where
  /-- The type alternatives (indices), one per argument. -/
  kinds : List ArgKind
  /-- The argument values, in order. -/
  values : List (FormatArgValue PC FC)

/-- A packed representation is well-formed when there are as many indices as
values and each value's alternative is the recorded index. -/
def BasicFormatArgs.Packed.WF (p : BasicFormatArgs.Packed PC FC) : Prop :=
  p.kinds.length = p.values.length ∧
    ∀ e ∈ p.kinds.zip p.values, e.2.kind = e.1

/-- Pack a list of arguments. -/
def BasicFormatArgs.pack (args : List (BasicFormatArg PC FC)) : BasicFormatArgs.Packed PC FC :=
  { kinds := args.map (fun a => a.value.kind), values := args.map (fun a => a.value) }

/-- Recover the arguments from a packed representation. -/
def BasicFormatArgs.unpack (p : BasicFormatArgs.Packed PC FC) : List (BasicFormatArg PC FC) :=
  p.values.map (fun v => { value := v })

theorem BasicFormatArgs.pack_wf (args : List (BasicFormatArg PC FC)) :
    (BasicFormatArgs.pack args).WF := by
  induction args with
  | nil => simp [BasicFormatArgs.pack, BasicFormatArgs.Packed.WF]
  | cons a as ih =>
    refine ⟨by simp [BasicFormatArgs.pack], ?_⟩
    intro e he
    simp [BasicFormatArgs.pack] at he
    rcases he with rfl | he
    · rfl
    · exact ih.2 e he

/-- Packing is lossless. -/
theorem BasicFormatArgs.unpack_pack (args : List (BasicFormatArg PC FC)) :
    BasicFormatArgs.unpack (BasicFormatArgs.pack args) = args := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    cases a
    rw [BasicFormatArgs.unpack, BasicFormatArgs.pack, List.map_map] at ih
    simp only [BasicFormatArgs.unpack, BasicFormatArgs.pack, List.map_cons]
    rw [List.map_map, ih]

/-- [format.args]/2 (recommended): an implementation optimizes the
representation of `basic_format_args` for a small number of arguments; the
packed representation above is such an optimization, and it is lossless. -/
def BasicFormatArgs.recommendation (PC FC : Type) : Prop :=
  ∀ store : FormatArgStore PC FC,
    (BasicFormatArgs.pack store.args).WF ∧ BasicFormatArgs.unpack (BasicFormatArgs.pack store.args) = store.args

theorem BasicFormatArgs.recommendation_holds (PC FC : Type) : BasicFormatArgs.recommendation PC FC :=
  fun _store => ⟨BasicFormatArgs.pack_wf _, BasicFormatArgs.unpack_pack _⟩


/-- [format.arg]/11: `arg.visit(vis)` applies `vis` to `value_`. -/
theorem BasicFormatArg.visit_eq (a : BasicFormatArg PC FC) (vis : FormatArgValue PC FC → R) :
    a.visit vis = vis a.value := by cases a; rfl

/-- [format.arg]/12: `arg.visit<R>(vis)`. -/
theorem BasicFormatArg.visitR_eq (R : Type) (a : BasicFormatArg PC FC) (vis : FormatArgValue PC FC → R) :
    a.visitR R vis = vis a.value := by cases a; rfl

/-! ### `handle`: constructor and `format` -/

/-- [format.arg]/15: `TD` is `remove_const_t<T>`; `TQ` is `const TD` if
`const TD` satisfies `formattable-with<Context>` and `TD` otherwise. -/
def Handle.TQ (constFormattable : Bool) : CV := if constFormattable then CV.c else CV.none

theorem Handle.TQ_const {constFormattable : Bool} (h : constFormattable = true) :
    Handle.TQ constFormattable = CV.c := by simp [Handle.TQ, h]

theorem Handle.TQ_nonconst {constFormattable : Bool} (h : constFormattable = false) :
    Handle.TQ constFormattable = CV.none := by simp [Handle.TQ, h]

/-- [format.arg]/16 `mandates`: `TQ` satisfies `formattable-with<Context>`. -/
def Handle.Mandates (formattableWith : CV → QualType → Prop) (T : QualType)
    (constFormattable : Bool) : Prop :=
  formattableWith (Handle.TQ constFormattable) (T.removeCV)

/-- [format.arg]/17 `effects`: `ptr_` is `addressof(val)` and `format_` is the
lambda that parses with `formatter<TD>` and formats `*const_cast<TQ*>(ptr)`,
advancing both contexts. -/
def HandleFormat.ofFormatter (parse : F → PC → PC × F) (format : F → TD → FC → FC)
    (deref : Nat → TD) (f : F) : HandleFormat PC FC where
  format pc fc ptr :=
    let (pc', f') := parse f pc
    (pc', format f' (deref ptr) fc)

/-- The lambda parses first and then formats with the parsed formatter. -/
theorem HandleFormat.ofFormatter_eq (parse : F → PC → PC × F) (format : F → TD → FC → FC)
    (deref : Nat → TD) (f : F) (pc : PC) (fc : FC) (ptr : Nat) :
    (HandleFormat.ofFormatter parse format deref f).format pc fc ptr =
      let (pc', f') := parse f pc
      (pc', format f' (deref ptr) fc) := rfl

/-- [format.arg]/18 `format`: equivalent to calling `format_`. -/
theorem Handle.format_ofFormatter (parse : F → PC → PC × F) (format : F → TD → FC → FC)
    (deref : Nat → TD) (f : F) (ptr : Nat) (pc : PC) (fc : FC) :
    ({ ptr := ptr, format_ := HandleFormat.ofFormatter parse format deref f } : Handle PC FC).format pc fc =
      let (pc', f') := parse f pc
      (pc', format f' (deref ptr) fc) := rfl

/-! ### The constructor's `handle` alternative -/

/-- Whether `T` is a pointer to member. -/
def CppType.isMemberPointer : CppType → Bool
  | .memberPointer _ _ => true
  | _ => false

/-- A value of type `T` is stored as a `handle` when none of the scalar
alternatives applies. -/
def constructsHandle (I : Implementation) (charT : CharT) (TD : CppType) : Prop :=
  BasicFormatArg.selectKind I charT TD = none

/-- A pointer to member never matches a scalar alternative, so it is stored
via `handle`. -/
theorem constructsHandle_memberPointer (I : Implementation) (charT : CharT) (T : CppType)
    (h : T.isMemberPointer = true) : constructsHandle I charT T := by
  cases T with
  | memberPointer _ _ => rfl
  | _ => exact Bool.noConfusion h

/-- [format.arg]/9 note: constructing a `basic_format_arg` from a pointer to
member is ill-formed unless the user provides an enabled specialization of
`formatter` for that type: the `handle` alternative is only usable when the
type is formattable. -/
def constructsViaHandle (enabled : CppType → Bool) (T : CppType) : Bool :=
  T.isMemberPointer && enabled T

theorem constructsViaHandle_needsFormatter (enabled : CppType → Bool) (T : CppType)
    (h : enabled T = false) : constructsViaHandle enabled T = false := by
  simp [constructsViaHandle, h]

theorem constructsViaHandle_memberPointer (enabled : CppType → Bool) (T : CppType)
    (h : T.isMemberPointer = true) (he : enabled T = true) : constructsViaHandle enabled T = true := by
  simp [constructsViaHandle, h, he]

end CppStd.Text.Part04

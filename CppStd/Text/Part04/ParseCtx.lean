import CppStd.Text.Part04.Common
import CppStd.Text.Part04.Error

/-!
# [format.parse.ctx] Class template `basic_format_parse_context`
-/
namespace CppStd.Text.Part04

/-! ## Argument kinds and indexing state -/

/-- The alternatives of `basic_format_arg<Context>::value_`
([format.arg]/1); `basic_format_parse_context::check_dynamic_spec` constrains
the type of the argument it names to be among a list of these. -/
inductive ArgKind where
  | monostate
  | bool
  | char
  | int
  | uint
  | longlong
  | ulonglong
  | float
  | double
  | longdouble
  | cstring
  | stringView
  | cvoidptr
  | handle
  deriving Repr, DecidableEq, Inhabited

/-- [format.parse.ctx]/2: the argument indexing state. -/
inductive Indexing where
  | unknown
  | automatic
  | manual
  deriving Repr, DecidableEq, Inhabited

/-! ## The class -/

/-- [format.parse.ctx]/1: the parsing state, consisting of the format string
range being parsed and the argument counter for automatic indexing. -/
structure BasicFormatParseContext where
  /-- The format string. -/
  string : Chars
  /-- `begin_`. -/
  begin_ : Nat
  /-- `end_`. -/
  end_ : Nat
  /-- `begin_ <= end_`. -/
  begin_le : begin_ ≤ end_
  /-- `end_` is within the string. -/
  end_le : end_ ≤ string.length
  /-- `indexing_`. -/
  indexing_ : Indexing
  /-- `next_arg_id_`. -/
  next_arg_id_ : Nat
  /-- `num_args_`. -/
  num_args_ : Nat
  deriving Repr

/-- Iterators are positions into the format string. -/
abbrev ParseCtxIterator := Nat

/-- The parse context as a `ParseCtxIface`. -/
def parseCtxIface : ParseCtxIface BasicFormatParseContext where
  begin pc := pc.begin_
  end_ pc := pc.end_
  string pc := pc.string
  begin_le pc := pc.begin_le
  end_le pc := pc.end_le

/-- Whether an `Except` is an error. -/
def threw {α : Type} (e : Except FormatError α) : Bool :=
  match e with
  | .error _ => true
  | .ok _ => false

/-- [format.parse.ctx]/3: a program that declares an explicit or partial
specialization of `basic_format_parse_context` is ill-formed, no diagnostic
required. -/
def parseContextSpecializations : List String :=
  ["basic_format_parse_context<char>", "basic_format_parse_context<wchar_t>"]

/-- [format.parse.ctx]/3: the constructor. It is `explicit`, takes the format
string, and the copy constructor and copy assignment of the context are
deleted, so the only way to obtain a context is this constructor. -/
def BasicFormatParseContext.ofFmt (fmt : Chars) : BasicFormatParseContext :=
  { string := fmt, begin_ := 0, end_ := fmt.length, begin_le := Nat.zero_le _,
    end_le := Nat.le_refl _, indexing_ := .unknown, next_arg_id_ := 0, num_args_ := 0 }

theorem BasicFormatParseContext.mk_begin (fmt : Chars) :
    (BasicFormatParseContext.ofFmt fmt).begin_ = 0 := rfl

theorem BasicFormatParseContext.mk_end (fmt : Chars) :
    (BasicFormatParseContext.ofFmt fmt).end_ = fmt.length := rfl

/-- [format.parse.ctx]/4: the note. Any call to `next_arg_id`, `check_arg_id`
or `check_dynamic_spec` on such an instance is not a core constant
expression, since `num_args_` is `0`: the calls named below are never core
constant expressions when the counter reaches `num_args_`. -/
def NotCoreConstantExpr (call : Prop) : Prop := ¬ call

/-- [format.parse.ctx]/7 `advance_to`: `end()` is reachable from `it`. -/
def BasicFormatParseContext.reachable (pc : BasicFormatParseContext) (it : Nat) : Prop :=
  it ≤ pc.end_

/-- `advance_to(pc, it)`: sets `begin_` to `it`. -/
def BasicFormatParseContext.advanceTo (pc : BasicFormatParseContext) (it : Nat)
    (h : it ≤ pc.end_) : BasicFormatParseContext := { pc with begin_ := it, begin_le := h }

theorem BasicFormatParseContext.advanceTo_begin (pc : BasicFormatParseContext) (it : Nat)
    (h : it ≤ pc.end_) : (pc.advanceTo it h).begin_ = it := rfl

/-- [format.parse.ctx]/8: `next_arg_id()`. -/
def BasicFormatParseContext.nextArgId (pc : BasicFormatParseContext) :
    Except FormatError (Nat × BasicFormatParseContext) :=
  if pc.indexing_ = .manual then
    .error (format_error "mixing automatic and manual argument indexing")
  else
    .ok (pc.next_arg_id_, { pc with indexing_ := .automatic, next_arg_id_ := pc.next_arg_id_ + 1 })

theorem BasicFormatParseContext.nextArgId_manual (pc : BasicFormatParseContext)
    (h : pc.indexing_ = .manual) :
    pc.nextArgId = .error (format_error "mixing automatic and manual argument indexing") := by
  simp [BasicFormatParseContext.nextArgId, h]

/-- [format.parse.ctx]/8: when the call succeeds the state switches to
automatic indexing and the returned id is the previous counter. -/
theorem BasicFormatParseContext.nextArgId_ok (pc : BasicFormatParseContext)
    (h : pc.indexing_ ≠ .manual) :
    pc.nextArgId = .ok (pc.next_arg_id_, { pc with indexing_ := .automatic, next_arg_id_ := pc.next_arg_id_ + 1 }) := by
  simp [BasicFormatParseContext.nextArgId, h]

/-- [format.parse.ctx]/8 `throws`: `format_error` is thrown iff indexing is
manual. -/
theorem BasicFormatParseContext.nextArgId_throws_iff (pc : BasicFormatParseContext) :
    (threw pc.nextArgId) = true ↔ pc.indexing_ = .manual := by
  cases hc : pc.indexing_ <;> simp [BasicFormatParseContext.nextArgId, threw, hc]

/-- [format.parse.ctx]/9: `check_arg_id(id)`. -/
def BasicFormatParseContext.checkArgId (pc : BasicFormatParseContext) (_id : Nat) :
    Except FormatError BasicFormatParseContext :=
  if pc.indexing_ = .automatic then
    .error (format_error "mixing automatic and manual argument indexing")
  else if pc.indexing_ = .unknown then .ok { pc with indexing_ := .manual }
  else .ok pc

/-- [format.parse.ctx]/9 `throws`: `format_error` iff indexing is automatic. -/
theorem BasicFormatParseContext.checkArgId_throws_iff (pc : BasicFormatParseContext) (id : Nat) :
    threw (pc.checkArgId id) = true ↔ pc.indexing_ = .automatic := by
  cases hc : pc.indexing_ <;> simp [BasicFormatParseContext.checkArgId, threw, hc]

/-- After a successful `check_arg_id` the indexing state is manual. -/
theorem BasicFormatParseContext.checkArgId_manual (pc : BasicFormatParseContext) (id : Nat)
    (h : pc.indexing_ ≠ .automatic) :
    threw (pc.checkArgId id) = false ∧
      ((pc.checkArgId id).toOption.getD pc).indexing_ = .manual := by
  cases hc : pc.indexing_ with
  | unknown =>
    simp [BasicFormatParseContext.checkArgId, threw, hc, Except.toOption, Option.getD_some]
  | automatic => exact absurd hc h
  | manual =>
    simp [BasicFormatParseContext.checkArgId, threw, hc, Except.toOption, Option.getD_some]

/-- Mixing automatic and manual indexing: after `next_arg_id` succeeded
the indexing is automatic, so `check_arg_id` throws. -/
theorem BasicFormatParseContext.noMixing_afterNext (pc : BasicFormatParseContext) (id : Nat)
    (h : pc.indexing_ ≠ .manual) :
    threw ((pc.nextArgId.toOption.getD (0, pc)).2.checkArgId id) = true := by
  rw [pc.nextArgId_ok h]
  simp [Except.toOption, Option.getD_some, BasicFormatParseContext.checkArgId, threw]

/-- Mixing automatic and manual indexing: after `check_arg_id` succeeded
the indexing is manual, so `next_arg_id` throws. -/
theorem BasicFormatParseContext.noMixing_afterCheck (pc : BasicFormatParseContext) (id : Nat)
    (h : pc.indexing_ ≠ .automatic) :
    threw ((pc.checkArgId id).toOption.getD pc).nextArgId = true := by
  have hm := pc.checkArgId_manual id h
  cases hr : pc.checkArgId id with
  | error e => rw [hr] at hm; simp [threw] at hm
  | ok pc' =>
    rw [hr] at hm
    simp only [Except.toOption, Option.getD_some] at hm ⊢
    simp [BasicFormatParseContext.nextArgId, hm.2, threw]

/-- [format.parse.ctx]/8 `remarks`: a call where `next_arg_id_ >= num_args_`
is not a core constant expression; equivalently, a call that is a core
constant expression returns an id below `num_args_`. -/
def BasicFormatParseContext.nextArgIdConstExprRule (IsCoreConst : Prop → Prop)
    (pc : BasicFormatParseContext) : Prop :=
  IsCoreConst ((threw pc.nextArgId) = false) → pc.next_arg_id_ < pc.num_args_

/-- [format.parse.ctx]/9 `remarks`: `check_arg_id(id)` is a core constant
expression only if `id < num_args_`. -/
def BasicFormatParseContext.checkArgIdConstExprRule (IsCoreConst : Prop → Prop)
    (pc : BasicFormatParseContext) (id : Nat) : Prop :=
  IsCoreConst (threw (pc.checkArgId id) = false) → id < pc.num_args_

/-- [format.parse.ctx]/10: `check_dynamic_spec<Ts...>(id)`: checks `id` against
the number of arguments; the type constraint is a constant-expression
requirement on the corresponding argument's kind. -/
def BasicFormatParseContext.checkDynamicSpec (pc : BasicFormatParseContext) (_Ts : List ArgKind)
    (_id : Nat) : BasicFormatParseContext := pc

/-- The condition under which a `check_dynamic_spec` call is a core constant
expression: the argument exists and has one of the types `Ts`. -/
def BasicFormatParseContext.dynamicSpecOk (pc : BasicFormatParseContext)
    (argKinds : Nat → ArgKind) (Ts : List ArgKind) (id : Nat) : Prop :=
  id < pc.num_args_ ∧ argKinds id ∈ Ts

/-- [format.parse.ctx]/10 `mandates`: `sizeof...(Ts) >= 1`, the types are
unique and each is one of the listed types. -/
def DynamicSpecTypes (Ts : List ArgKind) : Prop :=
  Ts ≠ [] ∧ Ts.Nodup ∧ ∀ t ∈ Ts, t ∈
    [.bool, .char, .int, .uint, .longlong, .ulonglong, .float, .double, .longdouble,
      .cstring, .stringView, .cvoidptr]

theorem DynamicSpecTypes_integral : DynamicSpecTypes [.int, .uint, .longlong, .ulonglong] := by
  refine ⟨by decide, by decide, ?_⟩
  intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp

theorem DynamicSpecTypes_string : DynamicSpecTypes [.cstring, .stringView] := by
  refine ⟨by decide, by decide, ?_⟩
  intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp

/-- [format.parse.ctx]/10 `remarks`: a call is a core constant expression only
if `id < num_args_` and the kind of the corresponding argument is one of the
`Ts`. -/
def BasicFormatParseContext.checkDynamicSpecConstExprRule (IsCoreConst : Prop → Prop)
    (pc : BasicFormatParseContext) (argKinds : Nat → ArgKind) (Ts : List ArgKind) (id : Nat) :
    Prop :=
  IsCoreConst (pc.checkDynamicSpec Ts id = pc) → pc.dynamicSpecOk argKinds Ts id

/-- [format.parse.ctx]/11: `check_dynamic_spec_integral(id)`. -/
def BasicFormatParseContext.checkDynamicSpecIntegral (pc : BasicFormatParseContext)
    (id : Nat) : BasicFormatParseContext :=
  pc.checkDynamicSpec [.int, .uint, .longlong, .ulonglong] id

/-- [format.parse.ctx]/12: `check_dynamic_spec_string(id)`. -/
def BasicFormatParseContext.checkDynamicSpecString (pc : BasicFormatParseContext)
    (id : Nat) : BasicFormatParseContext :=
  pc.checkDynamicSpec [.cstring, .stringView] id

theorem BasicFormatParseContext.checkDynamicSpecIntegral_eq (pc : BasicFormatParseContext)
    (id : Nat) : pc.checkDynamicSpecIntegral id =
      pc.checkDynamicSpec [.int, .uint, .longlong, .ulonglong] id := rfl

theorem BasicFormatParseContext.checkDynamicSpecIntegral_ok (pc : BasicFormatParseContext)
    (argKinds : Nat → ArgKind) (id : Nat) :
    pc.dynamicSpecOk argKinds [.int, .uint, .longlong, .ulonglong] id ↔
      id < pc.num_args_ ∧ argKinds id ∈ ([.int, .uint, .longlong, .ulonglong] : List ArgKind) := Iff.rfl

theorem BasicFormatParseContext.checkDynamicSpecString_ok (pc : BasicFormatParseContext)
    (argKinds : Nat → ArgKind) (id : Nat) :
    pc.dynamicSpecOk argKinds [.cstring, .stringView] id ↔
      id < pc.num_args_ ∧ argKinds id ∈ ([.cstring, .stringView] : List ArgKind) := Iff.rfl

theorem BasicFormatParseContext.checkDynamicSpecString_eq (pc : BasicFormatParseContext)
    (id : Nat) : pc.checkDynamicSpecString id =
      pc.checkDynamicSpec [.cstring, .stringView] id := rfl

/-- [format.parse.ctx]/4 note: on an instance made by the constructor the
counters are zero, so `next_arg_id` is never a core constant expression and
`check_arg_id id` is one only for no `id`. -/
theorem BasicFormatParseContext.ofFmt_num_args (fmt : Chars) :
    (BasicFormatParseContext.ofFmt fmt).num_args_ = 0 := rfl


/-- [format.parse.ctx]/5 `begin()`: returns `begin_`. -/
def BasicFormatParseContext.begin (pc : BasicFormatParseContext) : ParseCtxIterator := pc.begin_

/-- [format.parse.ctx]/6 `end()`: returns `end_`. -/
def BasicFormatParseContext.end (pc : BasicFormatParseContext) : ParseCtxIterator := pc.end_

theorem BasicFormatParseContext.begin_eq (pc : BasicFormatParseContext) : pc.begin = pc.begin_ := rfl
theorem BasicFormatParseContext.end_eq (pc : BasicFormatParseContext) : pc.end = pc.end_ := rfl

theorem BasicFormatParseContext.ofFmt_begin (fmt : Chars) :
    (BasicFormatParseContext.ofFmt fmt).begin = 0 := rfl

theorem BasicFormatParseContext.ofFmt_end (fmt : Chars) :
    (BasicFormatParseContext.ofFmt fmt).end = fmt.length := rfl

/-- `begin()` is at or before `end()`. -/
theorem BasicFormatParseContext.begin_le_end (pc : BasicFormatParseContext) : pc.begin ≤ pc.end :=
  pc.begin_le

/-- `advance_to` makes `begin()` the given iterator and keeps `end()`. -/
theorem BasicFormatParseContext.advanceTo_end (pc : BasicFormatParseContext) (it : Nat)
    (h : it ≤ pc.end_) : (pc.advanceTo it h).end = pc.end := rfl

/-- The three "core constant expression" remarks of [format.parse.ctx]: a call
to `next_arg_id`, `check_arg_id`, or `check_dynamic_spec` is a core constant
expression only under the stated conditions on the counters. -/
structure CoreConstRules (IsCoreConst : Prop → Prop) : Type where
  /-- [format.parse.ctx]/10 remarks. -/
  nextArgId : ∀ pc : BasicFormatParseContext,
    IsCoreConst (threw pc.nextArgId = false) → pc.next_arg_id_ < pc.num_args_
  /-- [format.parse.ctx]/13 remarks. -/
  checkArgId : ∀ (pc : BasicFormatParseContext) (id : Nat),
    IsCoreConst (threw (pc.checkArgId id) = false) → id < pc.num_args_
  /-- [format.parse.ctx]/15 remarks. -/
  checkDynamicSpec : ∀ (pc : BasicFormatParseContext) (argKinds : Nat → ArgKind)
    (Ts : List ArgKind) (id : Nat),
    IsCoreConst (pc.checkDynamicSpec Ts id = pc) → pc.dynamicSpecOk argKinds Ts id

/-- [format.parse.ctx]/4 note: any call to `next_arg_id`, `check_arg_id` or
`check_dynamic_spec` on an instance initialized by the constructor (which
sets `num_args_` to `0`) is not a core constant expression. -/
theorem BasicFormatParseContext.ofFmt_notCoreConst (IsCoreConst : Prop → Prop)
    (rules : CoreConstRules IsCoreConst) (fmt : Chars) (id : Nat) (argKinds : Nat → ArgKind)
    (Ts : List ArgKind) :
    ¬ IsCoreConst (threw (BasicFormatParseContext.ofFmt fmt).nextArgId = false) ∧
      ¬ IsCoreConst (threw ((BasicFormatParseContext.ofFmt fmt).checkArgId id) = false) ∧
      ¬ IsCoreConst ((BasicFormatParseContext.ofFmt fmt).checkDynamicSpec Ts id =
        BasicFormatParseContext.ofFmt fmt) := by
  have h0 : (BasicFormatParseContext.ofFmt fmt).num_args_ = 0 := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := rules.nextArgId _ h
    rw [h0] at this
    omega
  · have := rules.checkArgId _ id h
    rw [h0] at this
    omega
  · have := rules.checkDynamicSpec _ argKinds Ts id h
    unfold BasicFormatParseContext.dynamicSpecOk at this
    rw [h0] at this
    omega

/-- The `next_arg_id` call on a fresh context throws (indexing is `unknown`,
so the call succeeds and returns `0`)... it returns `0` and switches to
automatic indexing. -/
theorem BasicFormatParseContext.ofFmt_nextArgId (fmt : Chars) :
    (BasicFormatParseContext.ofFmt fmt).nextArgId = .ok (0, { BasicFormatParseContext.ofFmt fmt with indexing_ := .automatic, next_arg_id_ := 1 }) := by
  simp only [BasicFormatParseContext.ofFmt, BasicFormatParseContext.nextArgId]
  rfl

end CppStd.Text.Part04

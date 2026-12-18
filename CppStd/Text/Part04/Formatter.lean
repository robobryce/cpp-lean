import CppStd.Text.Part04.Common

/-!
# [formatter.requirements], [format.formatter.locking], [format.formattable],
# [format.formatter.spec]

A formatter is modelled by its two expressions: `parse`, which maps a
formatter and a parse context to an iterator and the modified formatter (or
throws), and `format`, which maps a formatter, an argument and a format
context to an output iterator, writing into `fc.out()`.
-/

namespace CppStd.Text.Part04

/-! ## [formatter.requirements] Formatter requirements -/

/-- The named requirements of [formatter.requirements]/1 other than the
expressions: `DefaultConstructible`, `CopyConstructible`,
`CopyAssignable` (together `semiregular`) and `Destructible`, which every
modelled type satisfies since values have no destructor. -/
structure Semiregular (F : Type) where
  /-- `F{}`. -/
  default : F
  /-- Copy construction. -/
  copy : F → F
  /-- Copy assignment `a = b`: the assigned object. -/
  assign : F → F → F

/-- [formatter.requirements]/1: `Swappable`. -/
structure Swappable (F : Type) where
  /-- `swap(a, b)`. -/
  swap : F → F → F × F

/-- An iterator of `pc` that is the end of the range or points at an
unmatched `}`: a position at which `parse` may stop without throwing. -/
def ParseCtxIface.atBoundary (P : ParseCtxIface PC) (pc : PC) (it : Nat) : Prop :=
  it = P.end_ pc ∨ P.deref pc it = '}'

/-- The result of a call to `parse` ([formatter.requirements], Table
[formatter.basic]): either an iterator and the modified formatter, or a
thrown `format_error`. -/
abbrev ParseResult (F : Type) := Except FormatError (Nat × F)

/-- [formatter.requirements]/1, Table [formatter.basic]: the expressions
`g.parse(pc)` and `f.format(u, fc)` and their semantics. -/
structure BasicFormatter (F T PC FC Out Arg Locale : Type) (O : OutIter Out)
    (P : ParseCtxIface PC) [DecidableEq Locale] [DecidableEq Arg]
    (C : FormatCtxIface FC Out Arg Locale O) where
  /-- The named requirements of /1. -/
  semiregular : Semiregular F
  swappable : Swappable F
  /-- `g.parse(pc)`: parses the `format-spec` for `T` in
  `[pc.begin(), pc.end())`, stores the parsed specifiers in `*this` and
  returns an iterator past the end of the parsed range. -/
  parse : F → PC → ParseResult F
  /-- `f.format(u, fc)`: formats `u` according to the specifiers stored in
  `*this`, writing the output to `fc.out()`; the result is the iterator
  past the end of the output range. -/
  format : F → T → FC → Out
  /-- `parse` consumes a prefix of the range and stops at the first
  unmatched character: the returned iterator lies in `[begin, end]`. -/
  parse_range : ∀ f pc r, parse f pc = .ok r → P.begin pc ≤ r.1 ∧ r.1 ≤ P.end_ pc
  /-- `parse` throws `format_error` unless the whole range is parsed or
  the unmatched character is `}`. -/
  parse_ok_boundary : ∀ f pc it f', parse f pc = .ok (it, f') → P.atBoundary pc it
  /-- When `parse` throws, it stopped at an unmatched character that is
  neither the end of the range nor `}`. -/
  parse_throws_at : ∀ f pc e, parse f pc = .error e →
    ∃ it, P.begin pc ≤ it ∧ it ≤ P.end_ pc ∧ it ≠ P.end_ pc ∧ P.deref pc it ≠ '}'
  /-- The output shall only depend on `u`, `fc.locale()`, `fc.arg(n)` for
  every `n`, and the range `[pc.begin(), pc.end())` of the last call to
  `parse` (held in the formatter value). -/
  format_depends : ∀ f t fc fc', C.sameObs fc fc' →
    O.written (C.out fc) (format f t fc) = O.written (C.out fc') (format f t fc')

/-- [formatter.requirements]/2, Table [formatter]: a type `F` meets the
`Formatter` requirements if it meets the `BasicFormatter` requirements and
`f.format(t, fc)` is valid for every `t` of a type convertible to (possibly
const) `T` with the same semantics, and `f.format(u, fc)` does not modify
`u`. -/
structure Formatter (F T PC FC Out Arg Locale : Type) (O : OutIter Out)
    (P : ParseCtxIface PC) [DecidableEq Locale] [DecidableEq Arg]
    (C : FormatCtxIface FC Out Arg Locale O) where
  /-- The `BasicFormatter` requirements. -/
  basic : BasicFormatter F T PC FC Out Arg Locale O P C
  /-- `f.format(t, fc)` for `t` of a type convertible to (possibly const)
  `T`: valid for every such type, with the semantics of `format` applied to
  the converted value. -/
  formatConv : {T' : Type} → (T' → T) → F → T' → FC → Out
  formatConv_apply : ∀ {T'} (conv : T' → T) f t fc,
    formatConv conv f t fc = basic.format f (conv t) fc
  /-- `f.format(u, fc)` with `u` an lvalue of `T`: the argument is passed by
  reference and is not modified, so the expression has the semantics of
  `format` on the value of `u`. -/
  format_lvalue : F → T → FC → Out
  format_lvalue_nomodify : ∀ f u fc, format_lvalue f u fc = basic.format f u fc

/-- The dependence law of Table [formatter] for a converted argument. -/
theorem Formatter.formatConv_depends [DecidableEq Locale] [DecidableEq Arg]
    (O : OutIter Out) (P : ParseCtxIface PC) (C : FormatCtxIface FC Out Arg Locale O)
    (h : Formatter F T PC FC Out Arg Locale O P C)
    {T' : Type} (conv : T' → T) (f : F) (t : T') (fc fc' : FC)
    (o : C.sameObs fc fc') :
    O.written (C.out fc) (h.formatConv conv f t fc) =
      O.written (C.out fc') (h.formatConv conv f t fc') := by
  rw [h.formatConv_apply, h.formatConv_apply]
  exact h.basic.format_depends f (conv t) fc fc' o

/-- [formatter.requirements]/3: the variables of Tables [formatter.basic]
and [formatter]: `f` is a (possibly const) `F`, `g` an lvalue of `F`, `u`
an lvalue of `T`, `t` a value convertible to (possibly const) `T`, `pc` an
lvalue of `basic_format_parse_context<charT>` and `fc` an lvalue of
`basic_format_context<Out, charT>`. -/
structure FormatterEnv where
  /-- `F`: the formatter type. -/
  F : Type
  /-- `T`: the formatting argument type. -/
  T : Type
  /-- `charT`. -/
  charT : Type
  /-- `Out`: the output iterator type. -/
  Out : Type
  /-- `f`, a possibly const `F`. -/
  f : F
  /-- `t`, a value of a type convertible to (possibly const) `T`. -/
  t : T
  /-- `u`, an lvalue of `T`. -/
  u : T

/-- [formatter.requirements]/3: `pc.begin()` points to the beginning of the
`format-spec` of the replacement field being formatted in the format
string; if the `format-spec` is not present or empty then either
`pc.begin() == pc.end()` or `*pc.begin() == '}'`. -/
def pointsAtFormatSpec (P : ParseCtxIface PC) (pc : PC) : Prop :=
  P.range pc = [] → P.specEmpty pc

/-- Every parse context of this model is positioned at a format-spec: the
implication of /3 holds unconditionally because the range of a parse
context is exactly the format-spec it points at. -/
theorem pointsAtFormatSpec_all (P : ParseCtxIface PC) (pc : PC) : pointsAtFormatSpec P pc := by
  intro h
  unfold ParseCtxIface.specEmpty
  by_cases hb : P.begin pc = P.end_ pc
  · left; simp [ParseCtxIface.atEnd, hb]
  · exfalso
    have hlt : P.begin pc < P.end_ pc := Nat.lt_of_le_of_ne (P.begin_le pc) hb
    have hl : (List.extract (P.string pc) (P.begin pc) (P.end_ pc)).length =
        P.end_ pc - P.begin pc := by
      unfold List.extract
      rw [List.length_take, List.length_drop]
      have hend := P.end_le pc
      have hle : P.end_ pc - P.begin pc ≤ (P.string pc).length - P.begin pc := by omega
      rw [Nat.min_eq_left hle]
    unfold ParseCtxIface.range at h
    have h0 : (List.extract (P.string pc) (P.begin pc) (P.end_ pc)).length = 0 := by
      rw [h]; rfl
    rw [hl] at h0
    omega

/-! ## [format.formatter.locking] Formatter locking -/

/-- A type as seen by the variable template: its cv-qualification and
whether it is program-defined ([namespace.std]). -/
structure TypeDesc where
  /-- Top-level cv-qualification. -/
  cv : CV
  /-- Whether the type is program-defined. -/
  programDefined : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [format.formatter.locking]/1: the primary template
`template<class T> constexpr bool enable_nonlocking_formatter_optimization =
false`. -/
def enableNonlockingPrimary (_T : TypeDesc) : Bool := false

/-- [format.formatter.locking]/1, Remarks: pursuant to [namespace.std],
users may specialize `enable_nonlocking_formatter_optimization` for
cv-unqualified program-defined types. -/
def maySpecializeNonlocking (T : TypeDesc) : Prop :=
  T.cv = CV.none ∧ T.programDefined = true

/-- The type of a specialization of the variable template: `const bool`. -/
inductive VarType where
  /-- `const bool`. -/
  | constBool
  /-- Anything else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A candidate user specialization of the variable template. -/
structure NonlockingSpecialization where
  /-- The specialized type. -/
  T : TypeDesc
  /-- The value of the specialization. -/
  value : Bool
  /-- Whether the initializer is usable in constant expressions
  ([expr.const.init]). -/
  constExpr : Bool
  /-- The declared type of the specialization. -/
  type : VarType
  deriving Repr, DecidableEq, Inhabited

/-- [format.formatter.locking]/1: such specializations shall be usable in
constant expressions and have type `const bool`. -/
def NonlockingSpecialization.Valid (s : NonlockingSpecialization) : Prop :=
  maySpecializeNonlocking s.T ∧ s.constExpr = true ∧ s.type = VarType.constBool

/-- A specialization that fails either requirement: ill-formed. -/
theorem NonlockingSpecialization.invalid_iff (s : NonlockingSpecialization) :
    ¬ s.Valid ↔ ¬ maySpecializeNonlocking s.T ∨ s.constExpr = false ∨ s.type ≠ VarType.constBool := by
  unfold NonlockingSpecialization.Valid
  by_cases h1 : maySpecializeNonlocking s.T
  · cases h2 : s.constExpr with
    | false => simp [h1]
    | true =>
      cases h3 : s.type with
      | constBool => simp [h1]
      | other => simp [h1]
  · simp [h1]

/-! ## [format.formattable] Concept `formattable` -/

/-- `remove_reference_t<T>` is const-qualified ([format.formattable]/2). -/
def isConstQualified (cv : CV) : Bool := cv.const

/-- [format.formattable]/1: the exposition-only concept
`formattable-with<T, Context>`: `semiregular<Formatter>` and the two
expressions `f.parse(pc)` (returning `decltype(pc)::iterator`) and
`cf.format(t, fc)` (returning `typename Context::iterator`) are valid.
`Formatter` is `Context::formatter_type<remove_const_t<T>>`. -/
structure FormattableWith (T PC Iter FC Out : Type) where
  /-- `Context::formatter_type<remove_const_t<T>>`. -/
  Formatter : Type
  /-- `semiregular<Formatter>`. -/
  semiregular : Semiregular Formatter
  /-- `f.parse(pc)`, returning `typename decltype(pc)::iterator` (a
  `format_error` may escape). -/
  parse : Formatter → PC → Except FormatError Iter
  /-- `cf.format(t, fc)` on a const formatter, returning
  `typename Context::iterator`. -/
  format : Formatter → T → FC → Out

/-- [format.formattable]/2: a type `T` and a character type model
`formattable` if the concept `formattable<T, charT>` holds and
`formatter<remove_cvref_t<T>, charT>` meets the `BasicFormatter` requirements
and, if `remove_reference_t<T>` is const-qualified, the `Formatter`
requirements. -/
structure ModelsFormattable (T PC FC Out Arg Locale Fmt : Type) (cv : CV)
    (O : OutIter Out) (P : ParseCtxIface PC) [DecidableEq Locale] [DecidableEq Arg]
    (C : FormatCtxIface FC Out Arg Locale O) where
  /-- The concept `formattable<T, charT>` holds; its `Formatter` is
  `Context::formatter_type<remove_const_t<T>>`. -/
  concept : FormattableWith T PC Nat FC Out
  concept_Formatter : concept.Formatter = Fmt
  /-- `formatter<remove_cvref_t<T>, charT>` meets the `BasicFormatter`
  requirements. -/
  basic : BasicFormatter Fmt T PC FC Out Arg Locale O P C
  /-- If `remove_reference_t<T>` is const-qualified, it meets the `Formatter`
  requirements. -/
  formatter : isConstQualified cv = true → Formatter Fmt T PC FC Out Arg Locale O P C

/-- A `BasicFormatter` gives the expressions of `formattable-with`: the
semantic requirements imply the syntactic ones. -/
def BasicFormatter.toFormattableWith [DecidableEq Locale] [DecidableEq Arg]
    (O : OutIter Out) (P : ParseCtxIface PC) (C : FormatCtxIface FC Out Arg Locale O)
    (h : BasicFormatter F T PC FC Out Arg Locale O P C) :
    FormattableWith T PC Nat FC Out where
  Formatter := F
  semiregular := h.semiregular
  parse f pc := (h.parse f pc).map Prod.fst
  format := h.format

/-- The `FormattableWith` built from a `BasicFormatter` recovers its
expressions. -/
theorem BasicFormatter.toFormattableWith_parse [DecidableEq Locale] [DecidableEq Arg]
    (O : OutIter Out) (P : ParseCtxIface PC) (C : FormatCtxIface FC Out Arg Locale O)
    (h : BasicFormatter F T PC FC Out Arg Locale O P C)
    (f : F) (pc : PC) (r : Nat × F) (hr : h.parse f pc = .ok r) :
    (BasicFormatter.toFormattableWith O P C h).parse f pc = .ok r.1 := by
  show ((h.parse f pc).map Prod.fst) = Except.ok r.1
  rw [hr]
  rfl

/-- A `Formatter` whose type is `semiregular` models `formattable`
whatever the const-qualification of `T`. -/
def Formatter.toModelsFormattable [DecidableEq Locale] [DecidableEq Arg]
    (O : OutIter Out) (P : ParseCtxIface PC) (C : FormatCtxIface FC Out Arg Locale O)
    (h : Formatter F T PC FC Out Arg Locale O P C) (cv : CV) :
    ModelsFormattable T PC FC Out Arg Locale F cv O P C where
  concept := BasicFormatter.toFormattableWith O P C h.basic
  concept_Formatter := rfl
  basic := h.basic
  formatter _ := h

/-- [format.formattable]/1: `formattable<T, charT>` is
`formattable-with<remove_reference_t<T>, basic_format_context<fmt-iter-for<charT>, charT>>`
where `fmt-iter-for<charT>` is an unspecified type modeling
`output_iterator<const charT&>`. -/
abbrev Formattable (T PC FC FmtIterFor : Type) :=
  FormattableWith T PC Nat FC FmtIterFor

/-! ## [format.formatter.spec] Formatter specializations -/

/-- The character types `charT` ([format.formatter.spec]/2). -/
inductive CharT where
  /-- `char`. -/
  | char
  /-- `wchar_t`. -/
  | wchar
  deriving Repr, DecidableEq, Inhabited

/-- The character container type of a formatter, as a fundamental type. -/
def CharT.toFundamental : CharT → Fundamental
  | .char => .char
  | .wchar => .wcharT

/-- Whether the formatter's `format` is declared `constexpr` and whether
it provides `set_debug_format()` ([format.formatter.spec]/2). -/
structure FormatterFlags where
  /-- debug-enabled: provides `set_debug_format()`. -/
  debugEnabled : Bool := false
  /-- constexpr-enabled: `format` is `constexpr`. -/
  constexprEnabled : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [format.formatter.spec]/2: each specialization is enabled or disabled. -/
inductive SpecKind where
  /-- enabled. -/
  | enabled
  /-- disabled. -/
  | disabled
  deriving Repr, DecidableEq, Inhabited

/-- The argument types for which the library provides `formatter`
specializations ([format.formatter.spec]/2, /4). -/
inductive TypePattern where
  /-- `char`, `wchar_t`. -/
  | charType (t : CharT)
  /-- `charT*` or `const charT*`. -/
  | charPtr (t : CharT) (const_ : Bool)
  /-- `charT[N]`. -/
  | charArray (t : CharT)
  /-- `basic_string<charT, traits, Allocator>`. -/
  | basicString (t : CharT)
  /-- `basic_string_view<charT, traits>`. -/
  | basicStringView (t : CharT)
  /-- a signed or unsigned integer type, or `bool`. -/
  | integerOrBool
  /-- a cv-unqualified floating-point type. -/
  | floatingPoint
  /-- `nullptr_t`. -/
  | nullptrT
  /-- `void*`, `const void*`. -/
  | voidPtr (const_ : Bool)
  /-- A user-defined type (identified). -/
  | user (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A `formatter<T, charT>` specialization. -/
structure FormatterSpec where
  /-- `T`. -/
  T : TypePattern
  /-- `charT`. -/
  charT : CharT
  /-- enabled or disabled. -/
  kind : SpecKind
  /-- debug/constexpr-enabled flags. -/
  flags : FormatterFlags
  /-- provided by the library (`false`) or by the user (`true`). -/
  userProvided : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [format.formatter.spec]/2: the enabled specializations each header
declaring `formatter` provides: character, string, integer/`bool`,
floating-point, `nullptr_t` and `void*` specializations. -/
def librarySpecializations : List FormatterSpec :=
  let mk (T : CharT → TypePattern) (flags : FormatterFlags) : List FormatterSpec :=
    [CharT.char, CharT.wchar].map fun c =>
      { T := T c, charT := c, kind := .enabled, flags := flags, userProvided := false }
  let single (T : TypePattern) (c : CharT) (flags : FormatterFlags) : List FormatterSpec :=
    [{ T := T, charT := c, kind := .enabled, flags := flags, userProvided := false }]
  let strFlags : FormatterFlags := { debugEnabled := true, constexprEnabled := true }
  single (.charType .char) .char strFlags ++ single (.charType .char) .wchar strFlags ++
  single (.charType .wchar) .wchar strFlags ++
  mk (fun c => .charPtr c false) strFlags ++
  mk (fun c => .charPtr c true) strFlags ++
  mk (fun c => .charArray c) strFlags ++
  mk (fun c => .basicString c) strFlags ++
  mk (fun c => .basicStringView c) strFlags ++
  mk (fun _ => .integerOrBool) { constexprEnabled := true } ++
  mk (fun _ => .floatingPoint) {} ++
  mk (fun _ => .nullptrT) { constexprEnabled := true } ++
  mk (fun _ => .voidPtr false) {} ++ mk (fun _ => .voidPtr true) {}

/-- [format.formatter.spec]/4: the disabled string specializations of
`<format>`: `char` strings with `wchar_t`. -/
def disabledSpecializations : List FormatterSpec :=
  let mk (T : TypePattern) : FormatterSpec :=
    { T := T, charT := .wchar, kind := .disabled, flags := {}, userProvided := false }
  [mk (.charPtr .char false), mk (.charPtr .char true), mk (.charArray .char),
    mk (.basicString .char), mk (.basicStringView .char)]

/-- [format.formatter.spec]/5–/7: the specializations known for a type. -/
def lookupSpec (library user : List FormatterSpec) (T : TypePattern) (c : CharT) : Option FormatterSpec :=
  ((user.filter fun s => s.T == T && s.charT == c).head?).orElse
    (fun _ => (library.filter fun s => s.T == T && s.charT == c).head?)

/-- The five type traits of [format.formatter.spec]/7 for a
`formatter<T, charT>` specialization. -/
structure TypeTraits where
  /-- `is_default_constructible_v<F>`. -/
  isDefaultConstructible : Bool
  /-- `is_copy_constructible_v<F>`. -/
  isCopyConstructible : Bool
  /-- `is_move_constructible_v<F>`. -/
  isMoveConstructible : Bool
  /-- `is_copy_assignable_v<F>`. -/
  isCopyAssignable : Bool
  /-- `is_move_assignable_v<F>`. -/
  isMoveAssignable : Bool
  deriving Repr, DecidableEq, Inhabited

/-- All five traits are `false`. -/
def TypeTraits.allFalse (t : TypeTraits) : Prop :=
  t.isDefaultConstructible = false ∧ t.isCopyConstructible = false ∧ t.isMoveConstructible = false ∧
    t.isCopyAssignable = false ∧ t.isMoveAssignable = false

/-- All five traits are `true`. -/
def TypeTraits.allTrue (t : TypeTraits) : Prop :=
  t.isDefaultConstructible = true ∧ t.isCopyConstructible = true ∧ t.isMoveConstructible = true ∧
    t.isCopyAssignable = true ∧ t.isMoveAssignable = true

/-- [format.formatter.spec]/6, /8: an enabled specialization is usable: it
meets the `BasicFormatter` requirements (and the `Formatter` requirements
unless noted otherwise), so all five traits are `true`. -/
def EnabledTraits (t : TypeTraits) : Prop := t.allTrue

/-- The traits of an enabled specialization: a usable formatter type. -/
def enabledTraits : TypeTraits :=
  { isDefaultConstructible := true, isCopyConstructible := true,
    isMoveConstructible := true, isCopyAssignable := true, isMoveAssignable := true }

/-- The traits of a disabled specialization. -/
def disabledTraits : TypeTraits :=
  { isDefaultConstructible := false, isCopyConstructible := false,
    isMoveConstructible := false, isCopyAssignable := false, isMoveAssignable := false }

/-- [format.formatter.spec]/5–/8: the primary template and the
specializations. A `formatter<T, charT>` with no library or user
specialization is disabled (/5); a disabled specialization has all five
traits `false` (/7); an enabled one meets `BasicFormatter` (/8). -/
structure FormatterRepository where
  /-- Specializations provided by the library ([format.formatter.spec]/2). -/
  library : List FormatterSpec := librarySpecializations
  /-- Specializations provided by the program. -/
  user : List FormatterSpec := []
  /-- The traits of the primary template `formatter<T, charT>`: disabled. -/
  primaryTraits : TypeTraits := disabledTraits
  /-- The traits of a user or library specialization with kind `k`. -/
  specTraits : SpecKind → TypeTraits := fun k => if k = SpecKind.enabled then enabledTraits else disabledTraits

/-- The specialization state of `formatter<T, charT>` in a repository:
`none` if disabled with no specialization at all, else the kind. -/
def FormatterRepository.kindOf (R : FormatterRepository) (T : TypePattern) (c : CharT) : SpecKind :=
  match lookupSpec R.library R.user T c with
  | some s => s.kind
  | none => .disabled

/-- The traits of `formatter<T, charT>`: those of the specialization if
there is one, otherwise those of the disabled primary template. -/
def FormatterRepository.traitsOf (R : FormatterRepository) (T : TypePattern) (c : CharT) : TypeTraits :=
  match lookupSpec R.library R.user T c with
  | some s => R.specTraits s.kind
  | none => R.primaryTraits

/-- [format.formatter.spec]/5: for any `T` and `charT` for which neither
the library nor the user provides a specialization, `formatter<T, charT>`
is disabled. -/
theorem FormatterRepository.kindOf_none (R : FormatterRepository) {T : TypePattern} {c : CharT}
    (h : lookupSpec R.library R.user T c = none) : R.kindOf T c = SpecKind.disabled := by
  simp only [FormatterRepository.kindOf, h]

/-- [format.formatter.spec]/7: if `F` is a disabled specialization of
`formatter`, all five traits are `false`. -/
theorem FormatterRepository.traitsOf_disabled (R : FormatterRepository) {T : TypePattern} {c : CharT}
    (h : R.kindOf T c = SpecKind.disabled)
    (hR : R.specTraits = (fun k => if k = SpecKind.enabled then enabledTraits else disabledTraits)
      ∧ R.primaryTraits = disabledTraits) : (R.traitsOf T c).allFalse := by
  obtain ⟨hR1, hR2⟩ := hR
  unfold FormatterRepository.traitsOf
  cases hl : lookupSpec R.library R.user T c with
  | none =>
    rw [FormatterRepository.kindOf, hl] at h
    rw [hR2]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some s =>
    have h' : s.kind = SpecKind.disabled := by simpa [FormatterRepository.kindOf, hl] using h
    simp only [hR1]
    rw [h']
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [format.formatter.spec]/8: an enabled specialization meets the
`BasicFormatter` requirements; in the model its traits are all `true`
(a default-constructible, copyable formatter). -/
theorem FormatterRepository.traitsOf_enabled (R : FormatterRepository) {T : TypePattern} {c : CharT}
    (h : R.kindOf T c = SpecKind.enabled)
    (hR : R.specTraits = (fun k => if k = SpecKind.enabled then enabledTraits else disabledTraits)) :
    (R.traitsOf T c).allTrue := by
  have hR1 := hR
  unfold FormatterRepository.traitsOf
  cases hl : lookupSpec R.library R.user T c with
  | none => rw [FormatterRepository.kindOf, hl] at h; exact absurd h (by simp)
  | some s =>
    have h' : s.kind = SpecKind.enabled := by simpa [FormatterRepository.kindOf, hl] using h
    simp only [hR1]
    rw [h']
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The repository whose specializations are exactly the library ones. -/
def defaultRepository : FormatterRepository :=
  { library := librarySpecializations, user := [], primaryTraits := disabledTraits,
    specTraits := fun k => if k = SpecKind.enabled then enabledTraits else disabledTraits }

theorem defaultRepository_specTraits : defaultRepository.specTraits =
    (fun k => if k = SpecKind.enabled then enabledTraits else disabledTraits) := rfl

theorem defaultRepository_primaryTraits : defaultRepository.primaryTraits = disabledTraits := rfl

/-- [format.formatter.spec]/3: unless specified otherwise, for each `T`
for which a `formatter` specialization is provided by the library, the
header provides `enable_nonlocking_formatter_optimization<T> = true`. -/
def enableNonlockingFor (R : FormatterRepository) (T : TypePattern) (c : CharT) : Bool :=
  match R.library.filter fun s => s.T == T && s.charT == c && s.kind == SpecKind.enabled with
  | [] => enableNonlockingPrimary default
  | _ => true

/-- [format.formatter.spec]/3, note: specializations such as
`formatter<wchar_t, char>` that would require multibyte/wide conversion are
disabled — they are not among the library's specializations. -/
example : lookupSpec librarySpecializations [] (.charType .wchar) .char = none := by decide

/-- [format.formatter.spec]/4: `formatter<const char*, wchar_t>` is
disabled. -/
example : (lookupSpec librarySpecializations [] (.charPtr .char true) .wchar).isNone = true := by
  decide

/-- [format.formatter.spec]/8, example: `formatter<const char*, char>` is
enabled (library-provided) and its traits are all `true`; `formatter<const
wchar_t*, char>` (`L"foo"`) is disabled. -/
example : ({} : FormatterRepository).kindOf (.charPtr .char true) .char = SpecKind.enabled ∧
  ({} : FormatterRepository).kindOf (.charPtr .wchar true) .char = SpecKind.disabled := by
  constructor
  · decide
  · exact FormatterRepository.kindOf_none _ (by decide)

end CppStd.Text.Part04

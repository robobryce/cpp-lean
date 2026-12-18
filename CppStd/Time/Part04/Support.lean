import CppStd.Core
import CppStd.Time.Part04.Cal

/-!
# Supporting vocabulary for the calendar classes of this unit

- [over.ics.rank]: the implicit-conversion-sequence constraint shared by all
  `operator+` / `operator-` overloads taking `const months&`.
- [cpp17.equalitycomparable], [cpp17.lessthancomparable]: the Cpp17 concepts
  the calendar classes claim to meet, and generic lexicographic orders.
- [basic.types] trivially-copyable and standard-layout class types.
- [format], [ostream.inserters.character]: the environment of the `operator<<`
  specifications, which all delegate to `format(os.getloc(), …)`.
-/

namespace CppStd.Time.Part04

/-! ## The `months` overloads' constraint ([over.ics.rank]) -/

/-- An implicit conversion sequence of a caller's argument, ranked as
[over.ics.rank] prescribes: `0` is an identity match, larger ranks are worse. -/
structure ICS where
  /-- Rank of the conversion to `const months&`. -/
  toMonths : Nat
  /-- Rank of the conversion to `const years&`; relevant only if the argument
  is convertible to `years`. -/
  toYears : Nat
  /-- Whether the argument is convertible to `years` ([over.ics.rank] speaks
  of "convertible to years"). -/
  convertibleToYears : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The Constraints clause shared by every `operator+` / `operator-` taking
`const months&` ([time.cal.ymdlast.members]/2, /6, [time.cal.ymdlast.nonmembers]/1,
/time/cal.ymwd.members], [time.cal.ymwdlast.*]): if the argument supplied by the
caller for the `months` parameter is convertible to `years`, its implicit
conversion sequence to `years` is worse than its implicit conversion sequence
to `months`. -/
def monthsOverloadConstraint (a : ICS) : Prop :=
  a.convertibleToYears = true → a.toMonths < a.toYears

namespace ICS

/-- An argument of type `months` is not convertible to `years` (the
converting constructor of `duration` requires `ratio_divide<months::period,
years::period>::den == 1` for an integral representation, which is `12`), so the
constraint holds. -/
theorem constraint_of_months (a : ICS) (h : a.convertibleToYears = false) :
    monthsOverloadConstraint a := by
  simp [monthsOverloadConstraint, h]

/-- An argument of type `years` has an identity conversion to `years` and a
user-defined conversion to `months`, so its sequence to `years` is better,
not worse: the `months` overload is not viable for it ([over.match]
selects the `years` overload). -/
theorem constraint_fails_of_years (a : ICS) (h : a.convertibleToYears = true)
    (h2 : a.toYears < a.toMonths) : ¬ monthsOverloadConstraint a := by
  simp [monthsOverloadConstraint, h]
  omega

end ICS

/-! ## Cpp17 concepts ([cpp17.equalitycomparable], [cpp17.lessthancomparable]) -/

/-- [cpp17.equalitycomparable]: `a == b` is an equivalence relation
(reflexive, symmetric, transitive) — modelled on a `Bool`-valued `==`. -/
def EqualityComparable {α : Type} (eq : α → α → Bool) : Prop :=
  (∀ a, eq a a = true) ∧ (∀ a b, eq a b = eq b a) ∧ (∀ a b c, eq a b = true → eq b c = true → eq a c = true)

/-- [cpp17.lessthancomparable]: `<` is a strict weak ordering: irreflexive,
transitive, and incomparability is transitive (`a` incomparable to `b` iff
neither `a < b` nor `b < a`). -/
def LessThanComparable {α : Type} (lt : α → α → Bool) : Prop :=
  (∀ a, lt a a = false) ∧ (∀ a b c, lt a b = true → lt b c = true → lt a c = true) ∧
    (∀ a b c, (lt a b = false ∧ lt b a = false) → (lt b c = false ∧ lt c b = false) →
      (lt a c = false ∧ lt c a = false))

/-- A `Bool` equality that is exactly Leibniz equality models
`Cpp17EqualityComparable`. -/
theorem equalityComparable_of_eq {α : Type} [DecidableEq α] (eq : α → α → Bool)
    (h : ∀ a b, eq a b = true ↔ a = b) : EqualityComparable eq := by
  refine ⟨fun a => (h a a).mpr rfl, fun a b => ?_, fun a b c hab hbc => (h a c).mpr (Eq.trans ((h a b).mp hab) ((h b c).mp hbc))⟩
  cases h1 : eq a b <;> cases h2 : eq b a
  · rfl
  · have : eq a b = true := (h a b).mpr ((h b a).mp h2).symm
    rw [this] at h1; exact absurd h1 (by simp)
  · have : eq b a = true := (h b a).mpr ((h a b).mp h1).symm
    rw [this] at h2; exact absurd h2 (by simp)
  · rfl

/-- A lexicographic order: compare `f a` with `f b`; if equal, compare `g a`
with `g b`. The result is a `strong_ordering` value (`-1`, `0`, `1`). -/
def lexCompare {α : Type} (f g : α → Int) (a b : α) : Int :=
  if compareInt (f a) (f b) ≠ 0 then compareInt (f a) (f b) else compareInt (g a) (g b)

theorem lexCompare_eq_iff {α : Type} (f g : α → Int) (a b : α) :
    lexCompare f g a b = 0 ↔ f a = f b ∧ g a = g b := by
  unfold lexCompare
  by_cases h : compareInt (f a) (f b) ≠ 0
  · rw [if_pos h]
    have hf : f a ≠ f b := fun hf => h (compareInt_eq_iff.mpr hf)
    constructor
    · intro h0; omega
    · intro h0; exact absurd h0.1 hf
  · rw [if_neg h]
    have hf : f a = f b := compareInt_eq_iff.mp (by omega)
    rw [compareInt_eq_iff]
    constructor
    · intro h0; exact ⟨hf, h0⟩
    · intro h0; exact h0.2

theorem lexCompare_lt {α : Type} (f g : α → Int) (a b : α) :
    lexCompare f g a b < 0 ↔ f a < f b ∨ (f a = f b ∧ g a < g b) := by
  unfold lexCompare
  by_cases h : compareInt (f a) (f b) ≠ 0
  · rw [if_pos h]
    constructor
    · intro h0; left; exact compareInt_lt_zero.mp h0
    · rintro (h0 | ⟨h1, h2⟩)
      · have : compareInt (f a) (f b) < 0 := compareInt_lt_zero.mpr h0
        omega
      · have : compareInt (f a) (f b) = 0 := compareInt_eq_iff.mpr h1
        omega
  · rw [if_neg h]
    have hf : f a = f b := compareInt_eq_iff.mp (by omega)
    constructor
    · intro h0; right; exact ⟨hf, compareInt_lt_zero.mp h0⟩
    · rintro (h0 | ⟨h1, h2⟩)
      · omega
      · rw [compareInt_lt_zero]; omega

/-- The `operator<` derived from a lexicographic `operator<=>` is a strict
weak ordering, so the type meets `Cpp17LessThanComparable`. -/
theorem lessThanComparable_lex {α : Type} (f g : α → Int) :
    LessThanComparable (fun a b => decide (lexCompare f g a b < 0)) := by
  have hlt : ∀ a b : α, (decide (lexCompare f g a b < 0) = true) ↔ f a < f b ∨ (f a = f b ∧ g a < g b) := by
    intro a b; rw [decide_eq_true_eq]; exact lexCompare_lt f g a b
  have hltf : ∀ a b : α, (decide (lexCompare f g a b < 0) = false) ↔ ¬ (f a < f b) ∧ ¬ (f a = f b ∧ g a < g b) := by
    intro a b
    constructor
    · intro h; refine ⟨fun hlt1 => ?_, fun hlt2 => ?_⟩
      · have := (hlt a b).mpr (Or.inl hlt1); rw [h] at this; exact absurd this (by simp)
      · have := (hlt a b).mpr (Or.inr hlt2); rw [h] at this; exact absurd this (by simp)
    · rintro ⟨h1, h2⟩
      cases hd : decide (lexCompare f g a b < 0) with
      | true => exact absurd ((hlt a b).mp hd) (by rintro (h | h); exact h1 h; exact h2 h)
      | false => rfl
  refine ⟨fun a => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · show decide (lexCompare f g a a < 0) = false
    refine (hltf a a).mpr ⟨by omega, fun h => by omega⟩
  · intro hab hbc
    rw [hlt a b] at hab; rw [hlt b c] at hbc; rw [hlt a c]
    rcases hab with h | h <;> rcases hbc with h' | h'
    · left; omega
    · left; omega
    · left; rw [h.1]; exact h'
    · right; exact ⟨h.1.trans h'.1, by omega⟩
  · intro hab hbc
    have hab1 := (hltf a b).mp hab.1
    have hab2 := (hltf b a).mp hab.2
    have hbc1 := (hltf b c).mp hbc.1
    have hbc2 := (hltf c b).mp hbc.2
    have hfab : f a = f b := by omega
    have hgab : g a = g b := by
      by_cases h1 : g a < g b
      · exact absurd ⟨hfab, h1⟩ hab1.2
      · by_cases h2 : g b < g a
        · exact absurd ⟨hfab.symm, h2⟩ hab2.2
        · omega
    have hfbc : f b = f c := by omega
    have hgbc : g b = g c := by
      by_cases h1 : g b < g c
      · exact absurd ⟨hfbc, h1⟩ hbc1.2
      · by_cases h2 : g c < g b
        · exact absurd ⟨hfbc.symm, h2⟩ hbc2.2
        · omega
    show decide (lexCompare f g a c < 0) = false ∧ decide (lexCompare f g c a < 0) = false
    refine ⟨(hltf a c).mpr ⟨by omega, fun h => hab2.2 ⟨by omega, by omega⟩⟩, (hltf c a).mpr ⟨by omega, fun h => hbc2.2 ⟨by omega, by omega⟩⟩⟩

/-- The resolution of a field-based time point ([time.cal.ymdlast.overview]/1). -/
inductive Resolution where
  /-- resolution of `days` -/
  | days
  /-- resolution of `months` -/
  | months
  deriving Repr, DecidableEq, Inhabited


/-! ## Trivially copyable and standard-layout class types ([basic.types]) -/

/-- A description of a type sufficient to decide whether it is a trivially
copyable class type ([class.copy.ctor]/6, [class.copy.ctor]/8, [class.dtor]/5)
and a standard-layout class type ([basic.types]/10–11): whether it has
virtual functions or virtual base classes, whether its non-static data members
have differing access, and the descriptions of those members. -/
inductive TypeDesc where
  /-- A scalar type ([basic.types.general]/9), or an empty class. -/
  | scalar
  /-- A class with non-static data members `members`; `userProvided` says
  whether it has a user-provided copy/move constructor or destructor; `virtual`
  whether it has virtual functions or virtual base classes; `mixedAccess`
  whether its non-static data members have differing access. -/
  | class_ (members : List TypeDesc) (userProvided : Bool) (virtual : Bool) (mixedAccess : Bool)
  /-- An array type of the given element type. -/
  | array (elem : TypeDesc)
  deriving Repr

/-- The class type is trivially copyable ([basic.types]/9): every
copy/move constructor and destructor is trivial, i.e. not user-provided, the
class has no virtual functions/bases, and all members are of trivially
copyable type. -/
def TypeDesc.triviallyCopyable : TypeDesc → Bool
  | .scalar => true
  | .class_ ms up v _ => !up && !v && ms.all triviallyCopyable
  | .array e => e.triviallyCopyable

/-- The class type is standard-layout ([basic.types]/10): no virtual functions
and no virtual base classes, all non-static data members have the same access,
and all members are of standard-layout type. -/
def TypeDesc.standardLayout : TypeDesc → Bool
  | .scalar => true
  | .class_ ms _ v mixed => !v && !mixed && ms.all standardLayout
  | .array e => e.standardLayout

theorem TypeDesc.triviallyCopyable_of_scalar : TypeDesc.scalar.triviallyCopyable = true := by
  simp [triviallyCopyable]
theorem TypeDesc.standardLayout_of_scalar : TypeDesc.scalar.standardLayout = true := by
  simp [standardLayout]

/-- A class all of whose members are trivially copyable and standard-layout,
with no user-provided copy operations, no virtual functions and uniform
member access, is both trivially copyable and standard-layout. -/
theorem TypeDesc.class_prop {ms : List TypeDesc}
    (h : ms.all (fun m => m.triviallyCopyable && m.standardLayout)) :
    (TypeDesc.class_ ms false false false).triviallyCopyable = true ∧
      (TypeDesc.class_ ms false false false).standardLayout = true := by
  have h' : ∀ m ∈ ms, m.triviallyCopyable = true ∧ m.standardLayout = true := by
    intro m hm
    rw [List.all_eq_true] at h
    exact (Bool.and_eq_true _ _).mp (h m hm)
  constructor
  · simp only [triviallyCopyable, Bool.and_eq_true]
    rw [List.all_eq_true]
    exact ⟨⟨rfl, rfl⟩, fun m hm => (h' m hm).1⟩
  · simp only [standardLayout, Bool.and_eq_true]
    rw [List.all_eq_true]
    exact ⟨⟨rfl, rfl⟩, fun m hm => (h' m hm).2⟩

/-! ### Member type descriptions of the calendar classes ([time.cal.*.overview]) -/

/-- The `year` member type ([time.cal.year.overview]/2): a class with one
integral member and no user-provided copy operations. -/
abbrev Year.typeDesc : TypeDesc := .class_ [.scalar] false false false
/-- The `month` member type ([time.cal.month.overview]/2). -/
abbrev Month.typeDesc : TypeDesc := .class_ [.scalar] false false false
/-- The `day` member type ([time.cal.day.overview]/2). -/
abbrev Day.typeDesc : TypeDesc := .class_ [.scalar] false false false
/-- The `weekday` member type ([time.cal.wd.overview]/2). -/
abbrev Weekday.typeDesc : TypeDesc := .class_ [.scalar] false false false
/-- `month_day_last` ([time.cal.mdlast.overview]/2). -/
abbrev MonthDayLast.typeDesc : TypeDesc := .class_ [Month.typeDesc] false false false
/-- `weekday_indexed` ([time.cal.wdidx.overview]/3). -/
abbrev WeekdayIndexed.typeDesc : TypeDesc := .class_ [Weekday.typeDesc, .scalar] false false false
/-- `weekday_last` ([time.cal.wdlast.overview]/2). -/
abbrev WeekdayLast.typeDesc : TypeDesc := .class_ [Weekday.typeDesc] false false false

theorem TypeDesc.scalar_props : TypeDesc.scalar.triviallyCopyable = true ∧ TypeDesc.scalar.standardLayout = true :=
  ⟨TypeDesc.triviallyCopyable_of_scalar, TypeDesc.standardLayout_of_scalar⟩

/-- A class whose members are all scalar-like, with no user-provided copy
operations, no virtual functions and uniform access, is trivially copyable
and standard-layout. -/
theorem class_prop_scalar (ms : List TypeDesc) (h : ∀ m ∈ ms, m.triviallyCopyable = true ∧ m.standardLayout = true) :
    (TypeDesc.class_ ms false false false).triviallyCopyable = true ∧
      (TypeDesc.class_ ms false false false).standardLayout = true :=
  TypeDesc.class_prop (by
    simp only [List.all_eq_true]
    intro m hm
    have := h m hm
    simp [this])

/-- [time.cal.ymdlast.overview]/2: the members of `year_month_day_last` are
`year` and `month_day_last` (whose member is `month`, a class with an
integral member); it has no user-provided copy operations and no virtual
functions. -/
abbrev YearMonthDayLast.typeDesc : TypeDesc :=
  .class_ [Year.typeDesc, MonthDayLast.typeDesc] false false false

theorem year_typeDesc_props : Year.typeDesc.triviallyCopyable = true ∧ Year.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by intro m hm; simp at hm; subst hm; exact TypeDesc.scalar_props)

theorem month_typeDesc_props : Month.typeDesc.triviallyCopyable = true ∧ Month.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by intro m hm; simp at hm; subst hm; exact TypeDesc.scalar_props)

theorem monthDayLast_typeDesc_props :
    MonthDayLast.typeDesc.triviallyCopyable = true ∧ MonthDayLast.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by intro m hm; simp at hm; subst hm; exact month_typeDesc_props)

theorem weekday_typeDesc_props : Weekday.typeDesc.triviallyCopyable = true ∧ Weekday.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by intro m hm; simp at hm; subst hm; exact TypeDesc.scalar_props)

/-- `weekday_indexed` ([time.cal.wdidx.overview]/3) is trivially copyable and
standard-layout. -/
theorem weekdayIndexed_typeDesc_props :
    WeekdayIndexed.typeDesc.triviallyCopyable = true ∧ WeekdayIndexed.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by
    intro m hm
    simp only [WeekdayIndexed.typeDesc, List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact weekday_typeDesc_props
    · exact TypeDesc.scalar_props
    · cases hm)

/-- `weekday_last` ([time.cal.wdlast.overview]/2) is trivially copyable and
standard-layout. -/
theorem weekdayLast_typeDesc_props :
    WeekdayLast.typeDesc.triviallyCopyable = true ∧ WeekdayLast.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by intro m hm; simp at hm; subst hm; exact weekday_typeDesc_props)

/-- [time.cal.ymdlast.overview]/2: `year_month_day_last` is a trivially copyable and standard-layout
class type. -/
theorem yearMonthDayLast_typeDesc_props :
    YearMonthDayLast.typeDesc.triviallyCopyable = true ∧ YearMonthDayLast.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by
    intro m hm
    simp only [YearMonthDayLast.typeDesc, List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact year_typeDesc_props
    · exact monthDayLast_typeDesc_props
    · cases hm)


/-! ## Streaming ([format], [ostream.inserters.character]) -/

/-- A `std::chrono` formatter's environment ([time.format]): the `{:L}`
forms are locale-dependent, so the formatting of each calendar type is a
parameter. `format` takes the locale `os.getloc()`. -/
structure FormatEnv where
  /-- `L`-dependent formatting of a `year` (`%Y`). -/
  year : Year → String
  /-- `{:L}` formatting of a `month` (`%b`). -/
  month : Month → String
  /-- `{:L}` formatting of a `month_day_last`. -/
  monthDayLast : MonthDayLast → String
  /-- `{:L}` formatting of a `weekday_indexed`. -/
  weekdayIndexed : WeekdayIndexed → String
  /-- `{:L}` formatting of a `weekday_last`. -/
  weekdayLast : WeekdayLast → String
  /-- `{:L%T}` formatting of a `hh_mm_ss`: applied to the `%T` text
  (`hh:mm:ss.sss`) produced by `Hms.toString`. -/
  hms : String → String
  deriving Inhabited

/-- A `basic_ostream<charT, traits>` restricted to what the `operator<<`
specifications use ([ostream]): the locale returned by `getloc()`, the
characters inserted so far and the failure state set when an insertion fails
([ostream.inserters.character]). `charT` is `char`: widening
(`STATICALLY-WIDEN<charT>`) is the identity. -/
structure Ostream where
  /-- `os.getloc()`. -/
  loc : FormatEnv
  /-- Output produced so far. -/
  out : String := ""
  /-- `failbit` ([iostate.flags]). -/
  failbit : Bool := false
  deriving Inhabited

/-- `os << s` for a `const charT*` ([ostream.inserters.character]): inserts
`s` and sets `failbit` if no character was inserted, which cannot happen
for the non-empty strings produced by `format`. -/
def Ostream.insertStr (os : Ostream) (s : String) : Ostream :=
  { os with out := os.out ++ s, failbit := os.failbit || s.isEmpty }

/-- Skip the characters of a replacement field's format-specifier, up to and
including the closing `}`. -/
def skipField : List Char → List Char
  | c :: rest => if c = '}' then rest else skipField rest
  | [] => []

theorem skipField_le : ∀ xs : List Char, (skipField xs).length ≤ xs.length := by
  intro xs
  induction xs with
  | nil => simp [skipField]
  | cons c rest ih => simp only [skipField, List.length_cons]; split <;> omega

/-- The replacement-field substitution of [format]/1: each `{…}` field of
the format string (`{{` and `}}` are literal braces) is replaced by the
next argument. -/
def formatFieldsAux : List Char → List String → List Char
  | [], _ => []
  | '{' :: '{' :: rest, args => '{' :: formatFieldsAux rest args
  | '}' :: '}' :: rest, args => '}' :: formatFieldsAux rest args
  | '{' :: rest, [] => formatFieldsAux (skipField rest) []
  | '{' :: rest, a :: args' => a.toList ++ formatFieldsAux (skipField rest) args'
  | c :: rest, args => c :: formatFieldsAux rest args
termination_by xs args => xs.length + args.length
decreasing_by
  all_goals (
    have h := skipField_le rest <;>
    simp only [List.length_cons, List.length_append, List.length_nil] <;>
    omega)

/-- `format(loc, fmt, args)` for the format strings of this unit: the
arguments' formatted strings (produced with the locale `loc`) substituted for
the replacement fields of `fmt`. -/
def formatFields (fmt : String) (args : List String) : String :=
  String.ofList (formatFieldsAux fmt.toList args)

theorem formatFields_two (a b : String) : formatFields "{}/{:L}" [a, b] = a ++ "/" ++ b := by
  simp [formatFields, formatFieldsAux, skipField, String.append_assoc]

theorem formatFields_three (a b c : String) : formatFields "{}/{:L}/{:L}" [a, b, c] =
    a ++ "/" ++ b ++ "/" ++ c := by
  simp [formatFields, formatFieldsAux, skipField, String.append_assoc]

theorem formatFields_one (a : String) : formatFields "{:L%T}" [a] = a := by
  simp [formatFields, formatFieldsAux, skipField]

/-- `os << format(os.getloc(), fmt, args)`: the common Effects of every
`operator<<` of this unit. `fmt` is the (widened) format string and `args`
the arguments formatted with `os.getloc()`. -/
def Ostream.insertFormat (os : Ostream) (fmt : String) (args : List String) : Ostream :=
  os.insertStr (formatFields fmt args)

theorem Ostream.insertFormat_one (os : Ostream) (a : String) :
    os.insertFormat "{:L%T}" [a] = os.insertStr a := by
  simp [insertFormat, formatFields_one]

theorem Ostream.insertFormat_two (os : Ostream) (a b : String) :
    os.insertFormat "{}/{:L}" [a, b] = os.insertStr (a ++ "/" ++ b) := by
  simp [insertFormat, formatFields_two]

theorem Ostream.insertFormat_three (os : Ostream) (a b c : String) :
    os.insertFormat "{}/{:L}/{:L}" [a, b, c] = os.insertStr (a ++ "/" ++ b ++ "/" ++ c) := by
  simp [insertFormat, formatFields_three]

end CppStd.Time.Part04

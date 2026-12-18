/-
  Unit time-06 of the C++ working draft, [time] clause:
  [time.parse] "Parsing" (with Table [time.parse.spec]),
  [time.hash] "Hash support", and [ctime.syn] "Header `<ctime>` synopsis".

  Helper modules:
  * `CppStd.Time.Part06.Stream` — abstract `basic_istream` model, the sentry,
    and the transition law of unformatted input functions;
  * `CppStd.Time.Part06.Format` — format strings, flags, Table
    [time.parse.spec], "Equivalent to" expansion, and the format-string
    parser;
  * `CppStd.Time.Part06.Parse` — the `from_stream` parsing algorithm, the
    `parse` manipulators, and the failbit rules;
  * `CppStd.Time.Part06.Hash` — [time.hash];
  * `CppStd.Time.Part06.Ctime` — [ctime.syn].
-/
import CppStd.Core
import CppStd.Time.Part06.Stream
import CppStd.Time.Part06.Format
import CppStd.Time.Part06.Parse
import CppStd.Time.Part06.Hash
import CppStd.Time.Part06.Ctime

namespace CppStd.Time.Part06

/-! ## [time.parse]/1: argument-dependent lookup -/

/-- How the `from_stream` call of a `parse` overload names the function. -/
inductive Lookup where
  /-- `from_stream(...)` — unqualified, so that argument-dependent lookup
  ([basic.lookup.argdep]) finds overloads in the namespaces of the
  arguments (`std::chrono` for `tp`). -/
  | unqualified
  /-- `std::chrono::from_stream(...)` — qualified lookup; no ADL. -/
  | qualified
  deriving Repr, DecidableEq

/-- [time.parse]/1: "Each `parse` overload specified in this subclause calls
`from_stream` unqualified, so as to enable argument-dependent lookup." -/
def parseOverloadLookup : Lookup := Lookup.unqualified

/-- Argument-dependent lookup is enabled exactly for unqualified calls. -/
def adlEnabled (l : Lookup) : Bool :=
  match l with
  | Lookup.unqualified => true
  | Lookup.qualified => false

theorem parseOverloadLookup_adl : adlEnabled parseOverloadLookup = true := rfl

/-- The overloads of `from_stream` visible to a call: those declared in the
namespace of an argument's type (via ADL) are considered for unqualified
calls only. -/
def visibleOverloads (declaredInArgNamespace : List String) (l : Lookup) : List String :=
  match l with
  | Lookup.unqualified => declaredInArgNamespace
  | Lookup.qualified => []

/-- With an unqualified call, a `from_stream` declared alongside the
`Parsable` type is found even without a `using` declaration. -/
theorem parseOverloadLookup_finds_argumentNamespace (declared : List String) :
    visibleOverloads declared parseOverloadLookup = declared := rfl

/-- A qualified call does not see the overloads declared in the argument's
namespace. -/
theorem qualifiedLookup_hides_argumentNamespace (declared : List String) (h : declared ≠ []) :
    visibleOverloads declared Lookup.qualified ≠ declared := by
  simp [visibleOverloads]; exact h

/-! ## [time.parse]/2: recommendation -/

/-- Implementation choices for the manipulator type of `parse`. -/
structure ManipulatorDesign where
  /-- The manipulator type is immovable: a `parse(...)` result can only be
  the right operand of `>>`; it cannot be stored. -/
  immovable : Bool
  /-- Stream extraction into an lvalue of the manipulator type is
  prevented (no `operator>>` accepting a non-const lvalue manipulator). -/
  noLvalueExtraction : Bool
  deriving Repr

/-- The lifetime facts a manipulator use depends on: whether the
manipulator value is stored beyond the full expression holding the format
string, and whether the format string object is still alive when the
manipulator is used. -/
structure Use where
  /-- The manipulator is kept beyond the full expression of `parse(...)`. -/
  stored : Bool
  /-- The format string object is still alive when the manipulator is used. -/
  formatAlive : Bool
  deriving Repr

/-- The design recommended by [time.parse]/2: an immovable manipulator type
and no stream extraction into an lvalue of that type, which together make
it "difficult to accidentally store or use a manipulator that may contain a
dangling reference to a format string". -/
def RecommendedDesign (d : ManipulatorDesign) : Prop :=
  d.immovable = true ∧ d.noLvalueExtraction = true

theorem RecommendedDesign_immovable {d : ManipulatorDesign} (h : RecommendedDesign d) :
    d.immovable = true := h.1

/-- A stored manipulator holding `F` = `fmt.c_str()` refers into the string
`fmt`; using it after `fmt` died reads a dangling reference. -/
def DanglingFormatReference (u : Use) : Prop := u.stored = true ∧ u.formatAlive = false

/-- The typing rule that makes the recommendation effective: a value of an
immovable type cannot be used to initialize an object that outlives the
full expression, so a `Use` with `stored = true` is only well-formed for a
movable manipulator type. -/
def Use.wellFormedUnder (d : ManipulatorDesign) (u : Use) : Prop :=
  u.stored = true → d.immovable = false

/-- An immovable manipulator is never stored, hence never dangles. -/
theorem noDangle_of_recommended {d : ManipulatorDesign} {u : Use}
    (h : RecommendedDesign d) (hw : u.wellFormedUnder d) : ¬DanglingFormatReference u := by
  intro ⟨hs, _⟩
  have := hw hs
  rw [h.1] at this
  exact absurd this (by simp)

/-- With a movable design a stored manipulator whose format string died
can be used: the recommendation has content. -/
theorem movable_can_dangle :
    ∃ (d : ManipulatorDesign) (u : Use),
      ¬RecommendedDesign d ∧ u.wellFormedUnder d ∧ DanglingFormatReference u := by
  refine ⟨{ immovable := false, noLvalueExtraction := false },
    { stored := true, formatAlive := false }, ?_, ?_, ⟨rfl, rfl⟩⟩
  · intro h; exact absurd h.1 (by decide)
  · intro _; rfl

/-- The paragraph is a recommendation ([recommended]): a design conforms
to it when no well-formed use of its manipulators dangles. -/
def recommendedRequirement : Requirement where
  holds := ∀ d : ManipulatorDesign, RecommendedDesign d →
    ∀ u : Use, u.wellFormedUnder d → ¬DanglingFormatReference u
  onViolation := Conformance.wellFormed

/-- The recommendation's content holds for a design following it. -/
theorem recommendedRequirement_holds : recommendedRequirement.holds := by
  intro d hd u hw
  exact noDangle_of_recommended hd hw

/-- Not following the recommendation is not a conformance violation: a
program using a movable manipulator type is well-formed. -/
theorem recommendation_not_required (d : ManipulatorDesign) (h : d.immovable = false) :
    ¬RecommendedDesign d := by
  intro hd
  have h' := RecommendedDesign_immovable hd
  rw [h] at h'
  exact absurd h' (by simp)

/-- The design the recommendation asks for. -/
def recommendedDesign : ManipulatorDesign := { immovable := true, noLvalueExtraction := true }

theorem recommendedDesign_recommended : RecommendedDesign recommendedDesign := ⟨rfl, rfl⟩

/-! ## [time.parse]/3, /6, /9, /12: the `parse` overloads -/

/-- The two kinds of format string parameter: `const charT* fmt` or
`const basic_string<charT, traits, Alloc>& fmt`. -/
inductive FormatKind where
  /-- `const charT* fmt`. -/
  | cstring
  /-- `const basic_string<charT, traits, Alloc>& fmt`. -/
  | basicString
  deriving Repr, DecidableEq

/-- A `parse` overload: the kind of the format string parameter and the
output objects it binds. -/
structure ParseOverload where
  /-- The format string parameter's kind. -/
  kind : FormatKind
  /-- Which of `abbrev`/`offset` are bound. -/
  outputs : Outputs
  deriving Repr, DecidableEq

/-- Both kinds of format string parameter. -/
def FormatKind.all : List FormatKind := [.cstring, .basicString]

/-- The four parameter lists `parse` is specified with. -/
def Outputs.all : List Outputs := [.none, .abbrev, .offset, .abbrevOffset]

/-- The eight `parse` overloads of the synopsis ([time.parse]/3, /6, /9,
/12): for each of the four parameter lists, a `const charT*` and a
`basic_string` version. -/
def parseOverloads : List ParseOverload :=
  FormatKind.all.flatMap (fun k => Outputs.all.map (fun o => { kind := k, outputs := o }))

theorem parseOverloads_length : parseOverloads.length = 8 := by decide

/-- Every combination of format kind and bound outputs is an overload. -/
theorem parseOverloads_complete (k : FormatKind) (o : Outputs) :
    { kind := k, outputs := o } ∈ parseOverloads := by
  cases k <;> cases o <;> decide

/-- The format source of an overload applied to a format string. -/
def ParseOverload.formatSource (o : ParseOverload) (cs : List Char) : FormatSource :=
  match o.kind with
  | .cstring => .cstring cs
  | .basicString => .basicString cs

/-- [time.parse]/4, /7, /10, /13: "Let `F` be `fmt` for the first overload
and `fmt.c_str()` for the second overload." -/
def overload_F (o : ParseOverload) (cs : List Char) : List Char := FormatSource.F (o.formatSource cs)

/-- The template arguments the first overload fixes ([time.parse]/4, /7,
/10, /13): `traits` is `char_traits<charT>` and `Alloc` is
`allocator<charT>` for the `const charT*` overloads. -/
structure OverloadTraits where
  /-- The `traits` template argument. -/
  traits : String
  /-- The `Alloc` template argument. -/
  alloc : String
  deriving Repr, DecidableEq

/-- The `traits` and `Alloc` of the `const charT*` overloads. -/
def defaultOverloadTraits : OverloadTraits :=
  { traits := "char_traits<charT>", alloc := "allocator<charT>" }

/-- [time.parse]/4, /7, /10, /13: for the first overload `traits` is
`char_traits<charT>` and `Alloc` is `allocator<charT>`; for the second they
are the template parameters of the `basic_string`. -/
def traitsOf (o : ParseOverload) : Option OverloadTraits :=
  match o.kind with
  | .cstring => some defaultOverloadTraits
  | .basicString => none

theorem traitsOf_cstring : traitsOf { kind := FormatKind.cstring, outputs := Outputs.none } =
    some defaultOverloadTraits := rfl

theorem traitsOf_basicString : traitsOf { kind := FormatKind.basicString, outputs := Outputs.none } =
    none := rfl

/-! ## Constraints ([time.parse]/4, /7, /10, /13) -/

/-- The parseable types of [time.parse] — the types with a `from_stream`
overload ([time.duration.io], [time.clock.system], [time.cal.day],
[time.cal.month], [time.cal.year], [time.cal.wd], [time.cal.md],
[time.cal.ym], [time.cal.ymd]): a `duration` of any representation and
period, a `time_point` of any clock, and the calendar types. -/
def IsParsable : Target → Bool
  | .duration _ | .timePoint | .day | .month | .year | .weekday | .monthDay | .yearMonth
    | .yearMonthDay => true

/-- The shapes of the trailing output arguments of the `from_stream`
overloads: none, `abbrev` alone, or both; a null `abbrev` argument
(`parse(fmt, tp, offset)`) selects the both-arguments overload. -/
def fromStreamShapes : List (Arg × Arg) :=
  [(.omitted, .omitted), (.address, .omitted), (.address, .address)]

/-- Whether `from_stream(is, F, tp, args)` is well-formed for `tp` of type
`T`: `T` is parseable and an overload with these output arguments exists. -/
def HasFromStreamOverload (T : Target) (args : Arg × Arg) : Prop :=
  IsParsable T = true ∧ args ∈ fromStreamShapes

/-- The arguments a `parse` overload passes ([time.parse]/5, /8, /11, /14):
the `abbrev` and `offset` arguments of the underlying call. -/
def Outputs.callArgs : Outputs → Arg × Arg
  | .none => (.omitted, .omitted)
  | .abbrev => (.address, .omitted)
  | .offset => (.nullPtr, .address)
  | .abbrevOffset => (.address, .address)

/-- The null pointer of `parse(fmt, tp, offset)` denotes "no abbreviation
object": the overload selected is the one with both arguments. -/
def Outputs.constraintArgs : Outputs → Arg × Arg
  | .offset => (.address, .address)
  | o => o.callArgs

theorem callArgs_none : Outputs.none.callArgs = (.omitted, .omitted) := rfl
theorem callArgs_abbrev : Outputs.abbrev.callArgs = (.address, .omitted) := rfl
theorem callArgs_offset : Outputs.offset.callArgs = (.nullPtr, .address) := rfl
theorem callArgs_abbrevOffset : Outputs.abbrevOffset.callArgs = (.address, .address) := rfl

/-- The constraint of a `parse` overload ([time.parse]/4, /7, /10, /13):
the expression `from_stream(declval<basic_istream<charT, traits>&>(), F, tp,
...)` is "well-formed when treated as an unevaluated operand". -/
def parseConstraint (T : Target) (o : Outputs) : Prop :=
  HasFromStreamOverload T o.constraintArgs

/-- Every `parse` overload is available for every parseable type: the
constraints hold for all targets and overloads. -/
theorem parseConstraint_holds (T : Target) (o : Outputs) : HasFromStreamOverload T o.constraintArgs := by
  have hp : IsParsable T = true := by cases T <;> rfl
  refine ⟨hp, ?_⟩
  simp only [Outputs.constraintArgs]
  cases o <;> decide

/-- The constraints are requirements on the program: a call whose
`from_stream` expression is not well-formed is ill-formed. -/
def parseConstraintRequirement (T : Target) (o : Outputs) : Requirement where
  holds := parseConstraint T o
  onViolation := Conformance.illFormed

theorem parseConstraintRequirement_holds (T : Target) (o : Outputs) :
    (parseConstraintRequirement T o).holds := parseConstraint_holds T o

theorem parseConstraint_iff (T : Target) (o : Outputs) :
    parseConstraint T o ↔ IsParsable T = true ∧ o.constraintArgs ∈ fromStreamShapes := Iff.rfl

/-- A type without a `from_stream` overload would make every `parse`
overload for it ill-formed; in the model every `Target` is parseable, so
this cannot happen for the types of [time.parse]. -/
theorem parseConstraint_violated_of_notParsable (T : Target) (h : IsParsable T = false) :
    ∀ o : Outputs, ¬parseConstraint T o := by
  intro o hc
  rcases hc with ⟨h1, _⟩
  rw [h] at h1
  exact absurd h1 (by simp)

/-! ## Returns ([time.parse]/5, /8, /11, /14) -/

/-- The manipulator `parse(fmt, tp, ...)` produced by an overload for a
format string `fmt`. -/
def ParseOverload.manipulator (o : ParseOverload) (T : Target) (cs : List Char) : Manipulator :=
  { fmt := overload_F o cs, target := T, outputs := o.outputs }

/-- [time.parse]/5, /8, /11, /14: "A manipulator such that the expression
`is >> parse(fmt, tp, ...)` has type `I`, has value `is`, and calls
`from_stream(is, F, tp, ...)`. -/
structure ReturnsIs (o : ParseOverload) (T : Target) (cs : List Char) (L : Locale)
    (impl : ParseImpl) : Prop where
  /-- The expression has type `I` and value `is`: the stream it denotes
  is the one `from_stream` leaves. -/
  value : ∀ s : Stream, ((o.manipulator T cs).apply L impl s).1 =
    fromStream L impl T (overload_F o cs) s
  /-- The call passes the overload's output arguments. -/
  args : (o.manipulator T cs).outputs.callArgs = o.outputs.callArgs

theorem returns_is (o : ParseOverload) (T : Target) (cs : List Char) (L : Locale) (impl : ParseImpl) :
    ReturnsIs o T cs L impl :=
  ⟨fun s => Manipulator.apply_returns_is _ L impl s, rfl⟩

/-- The abbreviation written by `is >> parse(fmt, tp, ...)` is `none`
when no abbreviation object is bound or when the parse failed
([time.parse]/5, /8, /11, /14). -/
theorem outputsAfterApply_abbrev_none (m : Manipulator) (L : Locale) (impl : ParseImpl) (s : Stream)
    (h : m.outputs = Outputs.none ∨ m.outputs = Outputs.offset ∨
      ((fromStreamObtain L impl m.target m.fmt s.withLocalState).1.state).failbit = true) :
    ((m.apply L impl s).2).1 = none := by
  simp only [Manipulator.apply]
  rcases h with h | h | h
  · simp only [Manipulator.outputsOf]; rw [h]; split <;> rfl
  · simp only [Manipulator.outputsOf]; rw [h]; split <;> rfl
  · simp [h]

/-- With `abbrev` bound and a `%Z` word parsed, the abbreviation object
receives it. -/
theorem outputsAfterApply_abbrev (L : Locale) (impl : ParseImpl) (T : Target) (cs : List Char)
    (w : String) (s : Stream)
    (h : (fromStreamObtain L impl T cs s.withLocalState).2.fields.tzAbbrev = some w)
    (hg : ((fromStreamObtain L impl T cs s.withLocalState).1.state).failbit = false)
    (m : Manipulator) (hm : m.target = T ∧ m.fmt = cs ∧ m.outputs = Outputs.abbrev) :
    ((m.apply L impl s).2).1 = some w := by
  obtain ⟨rfl, rfl, hm⟩ := hm
  simp only [Manipulator.apply, Manipulator.outputsOf]
  rw [hm, h]
  split <;> simp_all

/-- Nothing is written to the output objects when the parse fails
([time.parse]/17: the output objects are left untouched). -/
theorem outputsAfterApply_fail (m : Manipulator) (L : Locale) (impl : ParseImpl) (s : Stream)
    (h : ((fromStreamObtain L impl m.target m.fmt s.withLocalState).1.state).failbit = true) :
    (m.apply L impl s).2 = (none, none) := by
  simp only [Manipulator.apply, h, ite_true]

/-! ## [time.parse]/15: the format string -/

/-- [time.parse]/15: "Each overload takes a format string containing
ordinary characters and flags which have special meaning. Each flag begins
with a `%`. Some flags can be modified by `E` or `O`": the flags of a
parsed format string, after "Equivalent to" expansion. -/
def flagsOfFormat (fmt : List Char) : List Flag :=
  match parseFormat fmt with
  | none => []
  | some items => (expandItems items).filterMap (fun
      | .flag f => some f
      | _ => none)

/-- A flag not represented in Table [time.parse.spec] cannot be parsed:
`from_stream` fails on it ([time.parse]/15: the flags are those of the
table). -/
theorem parseFlagTable_not_in_table (L : Locale) (impl : ParseImpl) (T : Target) (f : Flag)
    (h : (lookupFlag f).isNone) (p : PState) (s : Stream) :
    parseFlagTable L impl T f p s = PResult.fail s := by
  cases hl : lookupFlag f with
  | none => simp only [parseFlagTable, hl]
  | some r => rw [hl] at h; simp at h

end CppStd.Time.Part06

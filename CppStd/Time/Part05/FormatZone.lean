import CppStd.Time.Part05.Format

/-!
# [time.format]/6: time zone information in the formatted output

"Unless explicitly requested, the result of formatting a chrono type does not
contain time zone abbreviation and time zone offset information": the output
is a function of the value with the zone information erased, unless a
conversion specifier `%Z` or `%z` appears (after the expansion of composite
specifiers and locale layouts). When the information is available, `%Z` and
`%z` format it; otherwise they throw `format_error` (the note).
-/

namespace CppStd.Time.Part05

namespace Format

/-- A conversion specifier requests zone information when it is `%Z` (the
abbreviation) or `%z` (the offset), with or without a modifier. -/
def ConversionSpec.RequestsZoneInfo (s : ConversionSpec) : Bool :=
  s.type == SpecType.Z || s.type == SpecType.z

theorem ConversionSpec.requestsZoneInfo_iff (s : ConversionSpec) :
    s.RequestsZoneInfo = true ↔ s.type = SpecType.Z ∨ s.type = SpecType.z := by
  simp only [ConversionSpec.RequestsZoneInfo, Bool.or_eq_true, beq_iff_eq]

/-- A list of `chrono-specs` requests zone information when one of its
conversion specifiers does; literal characters never do. -/
def RequestsZoneInfo : List ChronoSpec → Bool
  | [] => false
  | ChronoSpec.conversion s :: rest => s.RequestsZoneInfo || RequestsZoneInfo rest
  | ChronoSpec.literal _ :: rest => RequestsZoneInfo rest

/-- The value with its time zone abbreviation and offset erased: what a
chrono type that does not contain the information supplies. -/
def FormatInput.withoutZoneInfo (x : FormatInput) : FormatInput :=
  { x with zoneAbbrev := none, offset := none }

theorem FormatInput.withoutZoneInfo_seconds (s : Int) :
    (FormatInput.ofSeconds s).withoutZoneInfo = FormatInput.ofSeconds s := by
  simp [FormatInput.withoutZoneInfo, FormatInput.ofSeconds]

/-- A locale none of whose composite layouts (`%c`, `%x`, `%X`, `%r` and their
alternative representations) asks for zone information. -/
structure Locale.NoZoneLayouts (loc : Locale) : Prop where
  /-- `%c` and `%Ec`. -/
  dateTimeSpecs : ¬ (RequestsZoneInfo loc.dateTimeSpecs = true) ∧
    ∀ specs, loc.altLayouts SpecType.c = some specs → ¬ (RequestsZoneInfo specs = true)
  /-- `%x` and `%Ex`. -/
  dateSpecs : ¬ (RequestsZoneInfo loc.dateSpecs = true) ∧
    ∀ specs, loc.altLayouts SpecType.x = some specs → ¬ (RequestsZoneInfo specs = true)
  /-- `%X` and `%EX`. -/
  timeSpecs : ¬ (RequestsZoneInfo loc.timeSpecs = true) ∧
    ∀ specs, loc.altLayouts SpecType.X = some specs → ¬ (RequestsZoneInfo specs = true)
  /-- `%r`. -/
  time12Specs : ¬ (RequestsZoneInfo loc.time12Specs = true)

/-- [time.format]/6: the replacement of a conversion specifier that does not
request zone information does not depend on the zone abbreviation or offset
of the value: it is the same as for the value without that information. -/
theorem replace_zone_independent (loc : Locale) (x : FormatInput) (s : ConversionSpec)
    (h : s.RequestsZoneInfo = false) : replace loc x s = replace loc x.withoutZoneInfo s := by
  rcases s with ⟨m, ty⟩
  cases m <;> cases ty <;> simp [ConversionSpec.RequestsZoneInfo] at h <;> rfl

/-- [time.format]/6: the composite specifiers never expand to `%Z` or `%z` in
a locale without zone-dependent layouts. -/
theorem expand_not_requests {loc : Locale} (hl : loc.NoZoneLayouts) {s : ConversionSpec}
    {specs' : List ChronoSpec} (h : expand loc s = some specs') :
    RequestsZoneInfo specs' = false := by
  rcases s with ⟨m, ty⟩
  cases m <;> cases ty <;> simp_all only [expand, Option.some.injEq, reduceCtorEq]
  all_goals
    first
    | (rw [← h]; decide)
    | (rw [← h]; exact Bool.eq_false_iff.mpr (hl.1.1))
    | (rw [← h]; exact Bool.eq_false_iff.mpr (hl.2.1))
    | (rw [← h]; exact Bool.eq_false_iff.mpr (hl.3.1))
    | (rw [← h]; exact Bool.eq_false_iff.mpr (hl.4))
    | (cases hla : loc.altLayouts SpecType.c with
        | none => rw [hla] at h; simp only [Option.getD_none] at h; rw [← h]; exact Bool.eq_false_iff.mpr (hl.1.1)
        | some specs => rw [hla] at h; simp only [Option.getD_some] at h; rw [← h]; exact Bool.eq_false_iff.mpr (hl.1.2 specs hla))
    | (cases hla : loc.altLayouts SpecType.x with
        | none => rw [hla] at h; simp only [Option.getD_none] at h; rw [← h]; exact Bool.eq_false_iff.mpr (hl.2.1)
        | some specs => rw [hla] at h; simp only [Option.getD_some] at h; rw [← h]; exact Bool.eq_false_iff.mpr (hl.2.2 specs hla))
    | (cases hla : loc.altLayouts SpecType.X with
        | none => rw [hla] at h; simp only [Option.getD_none] at h; rw [← h]; exact Bool.eq_false_iff.mpr (hl.3.1)
        | some specs => rw [hla] at h; simp only [Option.getD_some] at h; rw [← h]; exact Bool.eq_false_iff.mpr (hl.3.2 specs hla))

/-- `RequestsZoneInfo` of a concatenation. -/
theorem requestsZoneInfo_append (l₁ l₂ : List ChronoSpec) :
    RequestsZoneInfo (l₁ ++ l₂) = (RequestsZoneInfo l₁ || RequestsZoneInfo l₂) := by
  induction l₁ with
  | nil => simp [RequestsZoneInfo]
  | cons s rest ih =>
      cases s with
      | literal c => simp [RequestsZoneInfo, ih]
      | conversion cs => simp [RequestsZoneInfo, ih, Bool.or_assoc]

/-- One step of `replaceAll` over a conversion specifier. -/
theorem replaceAll_conversion_step (fuel : Nat) (loc : Locale) (x : FormatInput)
    (s : ConversionSpec) (rest : List ChronoSpec) :
    replaceAll (fuel + 1) loc x (ChronoSpec.conversion s :: rest) =
      (match expand loc s with
       | some specs' => replaceAll fuel loc x (specs' ++ rest)
       | none => replace loc x s >>= fun r => (replaceAll fuel loc x rest).map (fun t => r ++ t)) := by
  rfl

/-- One step of `replaceAll` over a literal character. -/
theorem replaceAll_literal_step (fuel : Nat) (loc : Locale) (x : FormatInput) (c : Char)
    (rest : List ChronoSpec) :
    replaceAll (fuel + 1) loc x (ChronoSpec.literal c :: rest) =
      (replaceAll fuel loc x rest).map (fun t => String.ofList [c] ++ t) := by
  rfl

/-- [time.format]/6: "Unless explicitly requested, the result of formatting a
chrono type does not contain time zone abbreviation and time zone offset
information": formatting a value with a specification that does not request
`%Z` or `%z` gives the same result as formatting the value with the zone
information erased. -/
theorem replaceAll_zone_independent (fuel : Nat) (loc : Locale) (hl : loc.NoZoneLayouts)
    (x : FormatInput) (specs : List ChronoSpec) (h : RequestsZoneInfo specs = false) :
    replaceAll fuel loc x specs = replaceAll fuel loc x.withoutZoneInfo specs := by
  induction fuel generalizing specs with
  | zero => cases specs <;> rfl
  | succ fuel ih =>
      match specs with
      | [] => rfl
      | ChronoSpec.literal c :: rest =>
          rw [replaceAll_literal_step fuel loc x c rest, replaceAll_literal_step fuel loc x.withoutZoneInfo c rest,
            ih rest (by simpa only [RequestsZoneInfo] using h)]
      | ChronoSpec.conversion s :: rest =>
          have h' : s.RequestsZoneInfo = false := by
            cases hs : s.RequestsZoneInfo with
            | true => rw [RequestsZoneInfo, hs] at h; simp at h
            | false => rfl
          have hrest : RequestsZoneInfo rest = false := by
            cases hs : RequestsZoneInfo rest with
            | true => rw [RequestsZoneInfo, hs] at h; simp at h
            | false => rfl
          rcases he : expand loc s with _ | specs'
          · rw [replaceAll_conversion_step fuel loc x s rest, replaceAll_conversion_step fuel loc x.withoutZoneInfo s rest,
              he, replace_zone_independent loc x s h', ih rest hrest]
          · rw [replaceAll_expand fuel loc x s he rest,
              replaceAll_expand fuel loc x.withoutZoneInfo s he rest, ih (specs' ++ rest) (by
              rw [requestsZoneInfo_append, expand_not_requests hl he, hrest]; rfl)]

/-- [time.format]/6: "If the information is available, the conversion specifiers
`%Z` and `%z` will format this information": the abbreviation and the ISO
8601 offset. -/
theorem replace_Z_available (loc : Locale) (x : FormatInput) (a : String)
    (h : x.zoneAbbrev = some a) : replace loc x ⟨.none, .Z⟩ = .ok a := by
  simp only [replace, h]

theorem replace_z_available (loc : Locale) (x : FormatInput) (o : Int)
    (h : x.offset = some o) : replace loc x ⟨.none, .z⟩ = .ok (offsetOf o) := by
  simp only [replace, h]

theorem replace_Ez_available (loc : Locale) (x : FormatInput) (o : Int)
    (h : x.offset = some o) : replace loc x ⟨.E, .z⟩ = .ok (offsetExtended o) := by
  simp only [replace, h]

/-- [time.format]/6 note: if the information is not available and `%Z` or
`%z` appears in the `chrono-format-spec`, an exception of type `format_error`
is thrown. -/
theorem replace_Z_unavailable (loc : Locale) (x : FormatInput) (h : x.zoneAbbrev = none) :
    replace loc x ⟨.none, .Z⟩ = .error "time zone abbreviation not available" := by
  simp only [replace, h]

theorem replace_z_unavailable (loc : Locale) (x : FormatInput) (h : x.offset = none) :
    replace loc x ⟨.none, .z⟩ = .error "time zone offset not available" := by
  simp only [replace, h]

/-- [time.format]/6: the body of the formatting operation (validation and the
replacement of the `chrono-specs`) does not depend on zone information unless
`%Z` or `%z` is requested. -/
theorem formatBody_zone_independent (loc : Locale) (hl : loc.NoZoneLayouts) (x : FormatInput)
    (spec : ChronoFormatSpec) (h : RequestsZoneInfo spec.specs = false) :
    formatBody loc x spec = formatBody loc x.withoutZoneInfo spec := by
  simp only [formatBody]
  cases hs : spec.specs with
  | nil => rfl
  | cons s rest =>
      rw [hs] at h
      dsimp only
      rw [replaceAll_zone_independent 64 loc hl x (s :: rest) h]

/-- [time.format]/6: "Unless explicitly requested, the result of formatting a
chrono type does not contain time zone abbreviation and time zone offset
information": the whole of `format` (validation, replacement, padding) is the
same as for the value with the zone information erased. -/
theorem format_zone_independent (loc : Locale) (hl : loc.NoZoneLayouts) (x : FormatInput)
    (spec : ChronoFormatSpec) (h : RequestsZoneInfo spec.specs = false) :
    format loc x spec = format loc x.withoutZoneInfo spec := by
  have hprec : precisionAllowed x.withoutZoneInfo = precisionAllowed x := rfl
  simp only [format, validate]
  split
  · rename_i he
    rw [hprec]
    simp only [he, ite_true]
    rfl
  · rename_i he
    rw [hprec]
    simp only [he]
    change Except.map (applyWidth spec.fillAlign spec.width) (formatBody loc x spec) =
      Except.map (applyWidth spec.fillAlign spec.width) (formatBody loc x.withoutZoneInfo spec)
    rw [formatBody_zone_independent loc hl x spec h]

/-- [time.format]/6 note: formatting a value without the abbreviation with
`%Z` throws `format_error`; with the abbreviation `a`, `%Z` formats `a`. -/
theorem format_Z_unavailable (loc : Locale) (x : FormatInput) :
    format loc { x with zoneAbbrev := none } { specs := [.conversion ⟨.none, .Z⟩] } =
      .error "time zone abbreviation not available" := by
  simp [format, validate, formatBody, replaceAll, replace, Bind.bind, Except.bind, Except.map, expand] <;> rfl

theorem format_Z_available (loc : Locale) (x : FormatInput) (a : String) :
    format loc { x with zoneAbbrev := some a } { specs := [.conversion ⟨.none, .Z⟩] } = .ok a := by
  simp [format, validate, formatBody, replaceAll, replace, Bind.bind, Except.bind, Except.map, expand] <;> rfl

/-- [time.format]/6 note: a value without the offset formatted with `%z` throws
`format_error`; with the offset `o`, `%z` formats it. -/
theorem format_z_unavailable (loc : Locale) (x : FormatInput) :
    format loc { x with offset := none } { specs := [.conversion ⟨.none, .z⟩] } =
      .error "time zone offset not available" := by
  simp [format, validate, formatBody, replaceAll, replace, Bind.bind, Except.bind, Except.map, expand] <;> rfl

theorem format_z_available (loc : Locale) (x : FormatInput) (o : Int) :
    format loc { x with offset := some o } { specs := [.conversion ⟨.none, .z⟩] } = .ok (offsetOf o) := by
  simp [format, validate, formatBody, replaceAll, replace, Bind.bind, Except.bind, Except.map, expand] <;> rfl

/-- [time.format]/6 note, stated for the value at hand: `format` with `%Z`
throws exactly when the value has no abbreviation. -/
theorem format_Z_error_iff (loc : Locale) (x : FormatInput) :
    format loc x { specs := [.conversion ⟨.none, .Z⟩] } = .error "time zone abbreviation not available" ↔
      x.zoneAbbrev = none := by
  cases h : x.zoneAbbrev with
  | none =>
      have hx : x = { x with zoneAbbrev := none } := by
        cases x with | mk s i d u f t za oa => have h' : za = none := h; rw [h']
      rw [hx, format_Z_unavailable loc x]
      simp
  | some a =>
      have hx : x = { x with zoneAbbrev := some a } := by
        cases x with | mk s i d u f t za oa => have h' : za = some a := h; rw [h']
      rw [hx, format_Z_available loc x a]
      simp

/-- [time.format]/6 note, stated for the value at hand: `format` with `%z`
throws exactly when the value has no offset. -/
theorem format_z_error_iff (loc : Locale) (x : FormatInput) :
    format loc x { specs := [.conversion ⟨.none, .z⟩] } = .error "time zone offset not available" ↔
      x.offset = none := by
  cases h : x.offset with
  | none =>
      have hx : x = { x with offset := none } := by
        cases x with | mk s i d u f t za oa => have h' : oa = none := h; rw [h']
      rw [hx, format_z_unavailable loc x]
      simp
  | some o =>
      have hx : x = { x with offset := some o } := by
        cases x with | mk s i d u f t za oa => have h' : oa = some o := h; rw [h']
      rw [hx, format_z_available loc x o]
      simp

/- [time.format]/6 note: a `local_time` has neither the abbreviation nor the
offset, so formatting one with `%Z` or `%z` throws. -/
#guard format Locale.c (FormatInput.ofSeconds 0) { specs := specs "%Z" } ==
  .error "time zone abbreviation not available"
#guard format Locale.c (FormatInput.ofSeconds 0) { specs := specs "%z" } ==
  .error "time zone offset not available"

/- [time.format]/6: a `sys_time` supplies `UTC` and `+0000`, so `%Z %z` formats
them when requested, and a `sys_time` formatted without `%Z` or `%z` gives the
same output as the value with the zone information erased. -/
#guard format Locale.c (sysInput 0) { specs := specs "%Z %z" } == .ok "UTC +0000"
#guard format Locale.c (sysInput 0) { specs := specs "%F %T" } ==
  format Locale.c (sysInput 0).withoutZoneInfo { specs := specs "%F %T" }

end Format

end CppStd.Time.Part05

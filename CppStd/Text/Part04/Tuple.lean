import CppStd.Text.Part04.Common
import CppStd.Text.Part04.Error
import CppStd.Text.Part04.Formatter
import CppStd.Text.Part04.Range

/-!
# [format.tuple] Tuple formatter
-/
namespace CppStd.Text.Part04

/-- The `tuple-type` option ([format.tuple]/2). -/
inductive TupleType where
  /-- none. -/
  | none
  /-- `m`. -/
  | m
  /-- `n`. -/
  | n
  deriving Repr, DecidableEq, Inhabited

/-- A parsed `tuple-format-spec`:
`opt(tuple-fill-and-align) opt(width) opt(tuple-type)`. -/
structure TupleFormatSpec where
  /-- `tuple-fill-and-align`, interpreted as `fill-and-align`. -/
  fillAlign : Option (Char × Align) := none
  /-- `width`. -/
  width : Option Width := none
  /-- `tuple-type`. -/
  type : TupleType := .none

/-- [format.tuple]/1: the library's `formatter` specialization for `pair` and
`tuple`: a tuple of underlying formatters, separator `", "`, brackets `(` `)`. -/
structure TupleFormatter (F : Type) where
  /-- `underlying_`: `tuple<formatter<remove_cvref_t<Ts>, charT>...>`. -/
  underlying : List F
  /-- `separator_`. -/
  separator : Chars := lit ", "
  /-- `opening-bracket_`. -/
  opening : Chars := lit "("
  /-- `closing-bracket_`. -/
  closing : Chars := lit ")"

/-- [format.tuple]/6 `set_separator`. -/
def TupleFormatter.setSeparator (tf : TupleFormatter F) (sep : Chars) : TupleFormatter F :=
  { tf with separator := sep }

/-- [format.tuple]/7 `set_brackets`. -/
def TupleFormatter.setBrackets (tf : TupleFormatter F) (o c : Chars) : TupleFormatter F :=
  { tf with opening := o, closing := c }

theorem TupleFormatter.setBrackets_eq (tf : TupleFormatter F) (o c : Chars) :
    (tf.setBrackets o c).opening = o ∧ (tf.setBrackets o c).closing = c := ⟨rfl, rfl⟩

/-- Table [formatter.tuple.type]: `m` requires `sizeof...(Ts) == 2` and is
equivalent to `set_separator(": "); set_brackets({}, {});` `n` requires
nothing and is equivalent to `set_brackets({}, {})`. -/
def TupleType.MRequires (numTypes : Nat) : Prop := numTypes = 2

/-- Table [formatter.tuple.type], `m`: with two types, the separator is `": "`
and the brackets are empty. -/
def TupleFormatter.m_two (tf : TupleFormatter F) : TupleFormatter F :=
  (tf.setSeparator (lit ": ")).setBrackets [] []

theorem TupleFormatter.m_two_eq (tf : TupleFormatter F) :
    (tf.m_two).separator = lit ": " ∧ (tf.m_two).opening = [] ∧ (tf.m_two).closing = [] :=
  ⟨rfl, rfl, rfl⟩

/-- Table [formatter.tuple.type], `n`: empty brackets. -/
theorem TupleFormatter.n_eq (tf : TupleFormatter F) :
    (tf.setBrackets [] []).opening = [] ∧ (tf.setBrackets [] []).closing = [] := ⟨rfl, rfl⟩

/-- [format.tuple]/8 `parse`: parses a `tuple-format-spec`, and for each
element formatter parses an empty `format-spec`, calling `set_debug_format()`
where valid. -/
def TupleFormatter.parse (tf : TupleFormatter F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : Option (F → F))
    (sp : TupleFormatSpec) : Except FormatError (TupleFormatter F) :=
  match tf.underlying.mapM (fun f => parseUnderlying f []) with
  | .error e => .error e
  | .ok us =>
    let us := us.map (fun u => match setDebug with | some d => d u | none => u)
    let tf := { tf with underlying := us }
    .ok (match sp.type with
      | .m => tf.m_two
      | .n => tf.setBrackets [] []
      | .none => tf)

/-- The underlying formatters each parsed an empty spec and had
`set_debug_format()` applied when valid. -/
theorem TupleFormatter.parse_underlying (tf : TupleFormatter F)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : Option (F → F))
    (sp : TupleFormatSpec) (us : List F)
    (h : tf.underlying.mapM (fun f => parseUnderlying f []) = .ok us) :
    ((tf.parse parseUnderlying setDebug sp).toOption.getD tf).underlying =
      us.map (fun u => match setDebug with | some d => d u | none => u) := by
  simp only [TupleFormatter.parse, h]
  cases hty : sp.type <;> rfl

/-- Writes each element via its formatter, with `separator_` before every
element but the first. -/
def TupleFormatter.formatElems (O : OutIter Out) (tf : TupleFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) :
    List F → List elem → Out → Except FormatError Out
  | _, [], o => .ok o
  | [], _, o => .ok o
  | f :: fs, e :: es, o =>
    (formatElem f o e).bind fun o =>
      if es.isEmpty then .ok o
      else (TupleFormatter.formatElems O tf formatElem fs es (OutIter.writeAll O o tf.separator))

/-- [format.tuple]/10 `format`: writes `opening-bracket_`, then for each index
`I` the separator (if `I ≠ 0`) and the element via `get<I>(underlying_)`, then
`closing-bracket_`. -/
def TupleFormatter.format (O : OutIter Out) (tf : TupleFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) : List elem → Out → Except FormatError Out
  | [], o => .ok (OutIter.writeAll O (OutIter.writeAll O o tf.opening) tf.closing)
  | elems, o =>
    (TupleFormatter.formatElems O tf formatElem tf.underlying elems o).map fun o =>
      OutIter.writeAll O (OutIter.writeAll O o tf.opening) tf.closing

/-- With a single element and a formatter that writes nothing, `formatElems`
writes nothing; with two, it writes the separator between them. -/
theorem TupleFormatter.formatElems_one (O : OutIter Out) (tf : TupleFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (f : F) (e : elem)
    (h : ∀ f o e, formatElem f o e = .ok o) (o : Out) :
    TupleFormatter.formatElems O tf formatElem [f] [e] o = .ok o := by
  simp [TupleFormatter.formatElems, h, Except.bind]

theorem TupleFormatter.formatElems_two (O : OutIter Out) (tf : TupleFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (f g : F) (e e' : elem)
    (h : ∀ f o e, formatElem f o e = .ok o) (o : Out) :
    TupleFormatter.formatElems O tf formatElem [f, g] [e, e'] o =
      .ok (OutIter.writeAll O o tf.separator) := by
  simp [TupleFormatter.formatElems, h, Except.bind]

/-- [format.tuple]/9: the type of `elems` is `const pair-or-tuple<Ts...>&` if
every `Ts` is `formattable<const Ts, charT>`, and `pair-or-tuple<Ts...>&`
otherwise. -/
def TupleFormatter.ElemsType (allConstFormattable : Bool) : CV :=
  if allConstFormattable then CV.c else CV.none

theorem TupleFormatter.ElemsType_const (h : allConstFormattable = true) :
    TupleFormatter.ElemsType allConstFormattable = CV.c := by
  simp [TupleFormatter.ElemsType, h]

theorem TupleFormatter.ElemsType_mutable (h : allConstFormattable = false) :
    TupleFormatter.ElemsType allConstFormattable = CV.none := by
  simp [TupleFormatter.ElemsType, h]

/-- [format.tuple]/1: `enable_nonlocking_formatter_optimization<pair-or-tuple<Ts...>>`
is the conjunction over the elements. -/
def TupleFormatter.enableNonlocking (enabled : List Bool) : Bool :=
  enabled.all id

theorem TupleFormatter.enableNonlocking_iff (enabled : List Bool) :
    TupleFormatter.enableNonlocking enabled = true ↔ ∀ b ∈ enabled, b = true := by
  simp [TupleFormatter.enableNonlocking, List.all_eq_true]


/-! ## Parsing a `tuple-format-spec`; remaining paragraphs -/

/-- Parse a `tuple-type`: `m` or `n`. -/
def parseTupleType : Chars → Option (TupleType × Nat)
  | 'm' :: _ => some (.m, 1)
  | 'n' :: _ => some (.n, 1)
  | _ => none

/-- Parse a `tuple-format-spec`: `opt(tuple-fill-and-align) opt(width) opt(tuple-type)`.
Returns the spec and the position just past it. -/
def parseTupleSpec (cs : Chars) : Option (TupleFormatSpec × Nat) :=
  let (fa, r1) := pstep cs parseRangeFillAlign none
  let (w, r2) := pstep r1 parseWidth none
  let (t, r3) := pstep r2 parseTupleType .none
  some ({ fillAlign := fa, width := w, type := t }, cs.length - r3.length)

/-- [format.tuple]/8: `parse` returns an iterator past the end of the
`tuple-format-spec`, which lies within the format string. -/
theorem parseTupleSpec_le (cs : Chars) (sp : TupleFormatSpec) (k : Nat)
    (h : parseTupleSpec cs = some (sp, k)) : k ≤ cs.length := by
  simp only [parseTupleSpec] at h
  rcases h with ⟨_, rfl⟩
  omega

theorem pstep_some (cs : Chars) (p : Chars → Option (α × Nat)) (d : α) (a : α) (k : Nat)
    (h : p cs = some (a, k)) : pstep cs p d = (a, cs.drop k) := by simp [pstep, h]

/-- [format.tuple]/2: the `tuple-fill` is any character other than `{`, `}`
or `:` (the same `range-fill` predicate). -/
theorem parseTupleSpec_fill (cs : Chars) (c : Char) (al : Align) (sp : TupleFormatSpec) (k : Nat)
    (h : parseTupleSpec cs = some (sp, k)) (hfa : sp.fillAlign = some (c, al)) :
    isRangeFillChar c = true := by
  simp only [parseTupleSpec] at h
  rcases h with ⟨rfl, _⟩
  cases hpf : parseRangeFillAlign cs with
  | none => rw [pstep_none cs _ _ hpf] at hfa; simp at hfa
  | some p =>
    obtain ⟨a, k1⟩ := p
    rw [pstep_some cs _ _ a k1 hpf] at hfa
    rcases hfa with ⟨rfl, rfl⟩
    cases cs with
    | nil => simp [parseRangeFillAlign] at hpf
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [parseRangeFillAlign] at hpf
        cases hx : Align.ofChar x <;> simp [hx] at hpf
      | cons y rest' =>
        simp only [parseRangeFillAlign] at hpf
        cases hy : Align.ofChar y with
        | none => rw [hy] at hpf; cases hx : Align.ofChar x <;> simp [hx] at hpf
        | some al' =>
          rw [hy] at hpf
          by_cases hfill : isRangeFillChar x = true
          · simp only [hfill, ite_true] at hpf
            rcases hpf with ⟨⟨rfl, rfl⟩, rfl⟩
            exact hfill
          · simp only [hfill, Bool.false_eq_true, ite_false] at hpf
            exact absurd hpf (by simp)

/-- [format.tuple]/1: the library provides a `formatter` specialization for
each of `pair` and `tuple` (both called `pair-or-tuple` below), whose
`enable_nonlocking_formatter_optimization` is the conjunction over the
element types. -/
def pairOrTupleFormatter (pairId tupleId : EntityId) (T : CppType) : Prop :=
  IsPairOrTuple2 pairId tupleId T

theorem pairOrTupleFormatter_pair (pairId tupleId : EntityId) : pairOrTupleFormatter pairId tupleId (.class_ pairId) := by
  simp [pairOrTupleFormatter, IsPairOrTuple2]

theorem pairOrTupleFormatter_tuple (pairId tupleId : EntityId) : pairOrTupleFormatter pairId tupleId (.class_ tupleId) := by
  simp [pairOrTupleFormatter, IsPairOrTuple2]

theorem pairOrTupleFormatter_other (pairId tupleId : EntityId) (f : Fundamental) :
    ¬ pairOrTupleFormatter pairId tupleId (.fundamental f) := by
  simp [pairOrTupleFormatter, IsPairOrTuple2]

/-- The conjunction over element types, by induction on the list. -/
theorem TupleFormatter.enableNonlocking_cons (b : Bool) (bs : List Bool) :
    TupleFormatter.enableNonlocking (b :: bs) = (b && TupleFormatter.enableNonlocking bs) := by
  simp [TupleFormatter.enableNonlocking, List.all_cons]

theorem TupleFormatter.enableNonlocking_append (as bs : List Bool) :
    TupleFormatter.enableNonlocking (as ++ bs) =
      (TupleFormatter.enableNonlocking as && TupleFormatter.enableNonlocking bs) := by
  simp [TupleFormatter.enableNonlocking, List.all_append]

/-- [format.tuple]/7: `parse` also yields the iterator past the
`tuple-format-spec` (if one was recognized). -/
def TupleFormatter.parseAt (tf : TupleFormatter F) (cs : Chars)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : Option (F → F))
    (sp : TupleFormatSpec) : Except FormatError (TupleFormatter F × Option Nat) :=
  (tf.parse parseUnderlying setDebug sp).map fun tf' => (tf', (parseTupleSpec cs).map Prod.snd)

theorem TupleFormatter.parseAt_le (tf : TupleFormatter F) (cs : Chars)
    (parseUnderlying : F → Chars → Except FormatError F) (setDebug : Option (F → F))
    (sp : TupleFormatSpec) (r : TupleFormatter F × Option Nat)
    (h : TupleFormatter.parseAt tf cs parseUnderlying setDebug sp = .ok r) :
    ∀ k ∈ r.2, k ≤ cs.length := by
  simp only [TupleFormatter.parseAt] at h
  cases hp : tf.parse parseUnderlying setDebug sp with
  | error e => rw [hp] at h; cases h
  | ok tf' =>
    rw [hp] at h
    simp only [Except.map] at h
    cases h
    intro k hk
    change k ∈ Option.map Prod.snd (parseTupleSpec cs) at hk
    rw [Option.mem_def] at hk
    obtain ⟨⟨sp', k'⟩, hp2, hk'⟩ := Option.map_eq_some_iff.1 hk
    subst hk'
    exact parseTupleSpec_le cs sp' k' hp2

/-- [format.tuple]/11: `format` returns an iterator past the end of the
output; when no element formatter fails, so does `format`. -/
theorem TupleFormatter.formatElems_ok (O : OutIter Out) :
    ∀ (fs : List F) (es : List elem) (tf : TupleFormatter F) (o : Out)
    (formatElem : F → Out → elem → Except FormatError Out),
    (∀ f o e, formatElem f o e = .ok o) →
    ∃ o', TupleFormatter.formatElems O tf formatElem fs es o = .ok o' := by
  intro fs
  induction fs with
  | nil => intro es tf o formatElem _; cases es <;> exact ⟨o, rfl⟩
  | cons f fs ih =>
    intro es tf o formatElem h
    cases es with
    | nil => exact ⟨o, rfl⟩
    | cons e es' =>
      rw [TupleFormatter.formatElems, h]
      by_cases he : es'.isEmpty = true
      · refine ⟨o, ?_⟩; simp [he, Except.bind]
      · obtain ⟨o', ho⟩ := ih es' tf (OutIter.writeAll O o tf.separator) formatElem h
        refine ⟨o', ?_⟩
        simp only [he, Bool.false_eq_true, reduceIte, ho, Except.bind]

theorem TupleFormatter.format_ok (O : OutIter Out) (tf : TupleFormatter F)
    (formatElem : F → Out → elem → Except FormatError Out) (elems : List elem) (o : Out)
    (h : ∀ f o e, formatElem f o e = .ok o) :
    ∃ o', TupleFormatter.format O tf formatElem elems o = .ok o' := by
  cases elems with
  | nil => exact ⟨_, rfl⟩
  | cons e es =>
    obtain ⟨o', ho⟩ := TupleFormatter.formatElems_ok O tf.underlying (e :: es) tf o formatElem h
    simp only [TupleFormatter.format, ho]
    exact ⟨_, rfl⟩

end CppStd.Text.Part04

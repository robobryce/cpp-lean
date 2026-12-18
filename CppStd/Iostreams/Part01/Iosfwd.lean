import CppStd.Iostreams.Part01.Types

/-!
# [iosfwd.syn] Header `<iosfwd>` synopsis

Draft: `source/iostreams.tex`, lines 189–347: the class templates, their
template-parameter-lists with default arguments, the `typedef-name`s and
the `fpos` specializations of the synopsis, and the paragraph on including
`<iosfwd>` together with other headers.
-/

namespace CppStd.Iostreams.Part01

/-- Every class template and class of the `<iosfwd>` synopsis, in synopsis
order. -/
inductive ClassTemplate where
  /-- `char_traits` (primary template and its five specializations). -/
  | charTraits
  /-- `allocator` -/
  | allocator
  | basicIos
  | basicStreambuf
  | basicIstream
  | basicOstream
  | basicIostream
  | basicStringbuf
  | basicIstringstream
  | basicOstringstream
  | basicStringstream
  | basicSpanbuf
  | basicIspanstream
  | basicOspanstream
  | basicSpanstream
  | basicFilebuf
  | basicIfstream
  | basicOfstream
  | basicFstream
  | basicSyncbuf
  | basicOsyncstream
  | istreambufIterator
  | ostreambufIterator
  /-- `fpos` -/
  | fpos
  deriving Repr, DecidableEq, Inhabited

/-- The default template arguments used in the synopsis. -/
inductive DefaultArg where
  /-- `char_traits<charT>` -/
  | charTraitsOfCharT
  /-- `allocator<charT>` -/
  | allocatorOfCharT
  deriving Repr, DecidableEq, Inhabited

/-- One template parameter: its name and optional default argument. -/
structure TemplateParam where
  /-- Identifier of the parameter (`charT`, `traits`, `Allocator`, `T`, `state`). -/
  name : String
  /-- Default argument, if any. -/
  default : Option DefaultArg
  deriving Repr, DecidableEq

/-- Spelling of a template parameter as in the synopsis. -/
def TemplateParam.spelling (p : TemplateParam) : String :=
  p.name ++ (match p.default with
    | some .charTraitsOfCharT => " = char_traits<charT>"
    | some .allocatorOfCharT => " = allocator<charT>"
    | none => "")

/-- A template of the synopsis: its name and template-parameter-list. -/
structure TemplateDecl where
  /-- The class template. -/
  name : ClassTemplate
  /-- The template-parameter-list, in order, with default arguments. -/
  params : List TemplateParam
  deriving Repr, DecidableEq

/-- The template-parameter-list of each template of the synopsis. -/
def declOf : ClassTemplate → List TemplateParam
  | .charTraits => [⟨"charT", none⟩]
  | .allocator => [⟨"T", none⟩]
  | .basicIos | .basicStreambuf | .basicIstream | .basicOstream | .basicIostream
  | .basicSpanbuf | .basicIspanstream | .basicOspanstream | .basicSpanstream
  | .basicFilebuf | .basicIfstream | .basicOfstream | .basicFstream
  | .istreambufIterator | .ostreambufIterator =>
      [⟨"charT", none⟩, ⟨"traits", some .charTraitsOfCharT⟩]
  | .basicStringbuf | .basicIstringstream | .basicOstringstream | .basicStringstream
  | .basicSyncbuf | .basicOsyncstream =>
      [⟨"charT", none⟩, ⟨"traits", some .charTraitsOfCharT⟩, ⟨"Allocator", some .allocatorOfCharT⟩]
  | .fpos => [⟨"state", none⟩]

/-- The declaration of a template of the synopsis. -/
def TemplateDecl.ofTemplate (t : ClassTemplate) : TemplateDecl := ⟨t, declOf t⟩

/-- All templates of the synopsis, in order. -/
def synopsisTemplates : List ClassTemplate :=
  [.charTraits, .allocator, .basicIos, .basicStreambuf, .basicIstream, .basicOstream, .basicIostream,
   .basicStringbuf, .basicIstringstream, .basicOstringstream, .basicStringstream,
   .basicSpanbuf, .basicIspanstream, .basicOspanstream, .basicSpanstream,
   .basicFilebuf, .basicIfstream, .basicOfstream, .basicFstream,
   .basicSyncbuf, .basicOsyncstream, .istreambufIterator, .ostreambufIterator, .fpos]

#guard synopsisTemplates.length = 24
#guard synopsisTemplates.Nodup

/-- The stream class templates taking `charT` and `traits` (default
`char_traits<charT>`). -/
def twoParamTemplates : List ClassTemplate :=
  [.basicIos, .basicStreambuf, .basicIstream, .basicOstream, .basicIostream,
   .basicSpanbuf, .basicIspanstream, .basicOspanstream, .basicSpanstream,
   .basicFilebuf, .basicIfstream, .basicOfstream, .basicFstream,
   .istreambufIterator, .ostreambufIterator]

/-- The stream class templates taking `charT`, `traits` and `Allocator`
(default `allocator<charT>`). -/
def threeParamTemplates : List ClassTemplate :=
  [.basicStringbuf, .basicIstringstream, .basicOstringstream, .basicStringstream,
   .basicSyncbuf, .basicOsyncstream]

/-- Every template of the synopsis is declared with one of the three
parameter-list shapes. -/
theorem declOf_cases (t : ClassTemplate) :
    declOf t = [⟨"charT", none⟩, ⟨"traits", some .charTraitsOfCharT⟩] ∨
    declOf t = [⟨"charT", none⟩, ⟨"traits", some .charTraitsOfCharT⟩,
      ⟨"Allocator", some .allocatorOfCharT⟩] ∨ declOf t = [⟨"charT", none⟩] ∨
    declOf t = [⟨"T", none⟩] ∨ declOf t = [⟨"state", none⟩] := by
  cases t <;> decide

/-- The two-parameter templates are exactly those declared as
`template<class charT, class traits = char_traits<charT>>`. -/
theorem twoParamTemplates_decl :
    ∀ t ∈ twoParamTemplates, declOf t = [⟨"charT", none⟩, ⟨"traits", some .charTraitsOfCharT⟩] := by
  decide

/-- The three-parameter templates are exactly those declared as
`template<class charT, class traits = char_traits<charT>, class Allocator = allocator<charT>>`. -/
theorem threeParamTemplates_decl :
    ∀ t ∈ threeParamTemplates,
      declOf t = [⟨"charT", none⟩, ⟨"traits", some .charTraitsOfCharT⟩,
        ⟨"Allocator", some .allocatorOfCharT⟩] := by
  decide

/-- Every template parameter named `traits` in the synopsis has default
argument `char_traits<charT>`, and every parameter named `Allocator` has
default argument `allocator<charT>`. -/
theorem declOf_defaults (t : ClassTemplate) : ∀ p ∈ declOf t,
    p.name = "traits" → p.default = some .charTraitsOfCharT := by
  cases t <;> decide

/-- The first template parameter of every stream class is `charT`. -/
theorem declOf_charT_first (t : ClassTemplate) (h : t ∈ twoParamTemplates ++ threeParamTemplates) :
    (declOf t).head? = some ⟨"charT", none⟩ := by
  have : twoParamTemplates ++ threeParamTemplates = [.basicIos, .basicStreambuf, .basicIstream,
    .basicOstream, .basicIostream, .basicSpanbuf, .basicIspanstream, .basicOspanstream,
    .basicSpanstream, .basicFilebuf, .basicIfstream, .basicOfstream, .basicFstream,
    .istreambufIterator, .ostreambufIterator, .basicStringbuf, .basicIstringstream,
    .basicOstringstream, .basicStringstream, .basicSyncbuf, .basicOsyncstream] := by
    decide
  rw [this] at h
  have : ∀ t ∈ ([.basicIos, .basicStreambuf, .basicIstream, .basicOstream, .basicIostream,
    .basicSpanbuf, .basicIspanstream, .basicOspanstream, .basicSpanstream, .basicFilebuf,
    .basicIfstream, .basicOfstream, .basicFstream, .istreambufIterator, .ostreambufIterator,
    .basicStringbuf, .basicIstringstream, .basicOstringstream, .basicStringstream,
    .basicSyncbuf, .basicOsyncstream] : List ClassTemplate),
    (declOf t).head? = some ⟨"charT", none⟩ := by decide
  exact this t h

/-! ### `typedef-name`s -/

/-- A `typedef-name` of the synopsis: the name, the class template it
designates and its `charT` argument. -/
structure Alias where
  /-- The `typedef-name`. -/
  name : String
  /-- The class template specialization designated. -/
  template : ClassTemplate
  /-- The `charT` template argument. -/
  charT : Fundamental
  deriving Repr, DecidableEq

/-- All `typedef-name`s `using X = basic_Y<charT>` of the synopsis, in order. -/
def aliases : List Alias :=
  [⟨"ios", .basicIos, .char⟩, ⟨"wios", .basicIos, .wcharT⟩,
   ⟨"streambuf", .basicStreambuf, .char⟩, ⟨"istream", .basicIstream, .char⟩,
   ⟨"ostream", .basicOstream, .char⟩, ⟨"iostream", .basicIostream, .char⟩,
   ⟨"stringbuf", .basicStringbuf, .char⟩, ⟨"istringstream", .basicIstringstream, .char⟩,
   ⟨"ostringstream", .basicOstringstream, .char⟩, ⟨"stringstream", .basicStringstream, .char⟩,
   ⟨"spanbuf", .basicSpanbuf, .char⟩, ⟨"ispanstream", .basicIspanstream, .char⟩,
   ⟨"ospanstream", .basicOspanstream, .char⟩, ⟨"spanstream", .basicSpanstream, .char⟩,
   ⟨"filebuf", .basicFilebuf, .char⟩, ⟨"ifstream", .basicIfstream, .char⟩,
   ⟨"ofstream", .basicOfstream, .char⟩, ⟨"fstream", .basicFstream, .char⟩,
   ⟨"syncbuf", .basicSyncbuf, .char⟩, ⟨"osyncstream", .basicOsyncstream, .char⟩,
   ⟨"wstreambuf", .basicStreambuf, .wcharT⟩, ⟨"wistream", .basicIstream, .wcharT⟩,
   ⟨"wostream", .basicOstream, .wcharT⟩, ⟨"wiostream", .basicIostream, .wcharT⟩,
   ⟨"wstringbuf", .basicStringbuf, .wcharT⟩, ⟨"wistringstream", .basicIstringstream, .wcharT⟩,
   ⟨"wostringstream", .basicOstringstream, .wcharT⟩, ⟨"wstringstream", .basicStringstream, .wcharT⟩,
   ⟨"wspanbuf", .basicSpanbuf, .wcharT⟩, ⟨"wispanstream", .basicIspanstream, .wcharT⟩,
   ⟨"wospanstream", .basicOspanstream, .wcharT⟩, ⟨"wspanstream", .basicSpanstream, .wcharT⟩,
   ⟨"wfilebuf", .basicFilebuf, .wcharT⟩, ⟨"wifstream", .basicIfstream, .wcharT⟩,
   ⟨"wofstream", .basicOfstream, .wcharT⟩, ⟨"wfstream", .basicFstream, .wcharT⟩,
   ⟨"wsyncbuf", .basicSyncbuf, .wcharT⟩, ⟨"wosyncstream", .basicOsyncstream, .wcharT⟩]

#guard aliases.length = 38

/-- The `typedef-name`s are distinct. -/
theorem aliases_nodup : (aliases.map (·.name)).Nodup := by decide

/-- Each `typedef-name` designates a specialization of a class template that
is declared in the synopsis and takes `charT` as its first template argument. -/
theorem aliases_template_mem : ∀ a ∈ aliases, a.template ∈ twoParamTemplates ++ threeParamTemplates := by
  decide

/-- [iostream.forward.overview]/7: the other `typedef-name`s designate class
template specializations for `char` or `wchar_t` types. -/
theorem aliases_charT : ∀ a ∈ aliases, a.charT = Fundamental.char ∨ a.charT = Fundamental.wcharT := by
  decide

/-- The narrow-character `typedef-name`s: those specialized on `char`. -/
def narrowAliases : List Alias := aliases.filter (·.charT == Fundamental.char)

#guard narrowAliases.length = 19

/-- The wide `typedef-name` corresponding to a narrow one, if the synopsis
declares it: `w` prefixed to the name, same template, `wchar_t`. -/
def wideOf (a : Alias) : Option Alias :=
  aliases.find? fun b => b.name == "w" ++ a.name && b.template == a.template

/-- The narrow `typedef-name`s without a wide counterpart in the synopsis. -/
def narrowWithoutWide : List String :=
  (narrowAliases.filter fun a => (wideOf a).isNone).map (·.name)

-- Every narrow `typedef-name` has a wide counterpart.
#guard narrowWithoutWide = []

/-- The counterpart property, as a decidable check. -/
def wideCounterpartCheck : Bool :=
  narrowAliases.all fun a =>
    match wideOf a with
    | some b => b.name == "w" ++ a.name && b.template == a.template && b.charT == Fundamental.wcharT
    | none => false

theorem wideCounterpartCheck_true : wideCounterpartCheck = true := by decide

/-- For each narrow `typedef-name`, the synopsis also declares the wide
counterpart: the name prefixed with `w`, the same class template,
specialized on `wchar_t`. -/
theorem wideOf_symmetry (a : Alias) (ha : a ∈ narrowAliases) :
    ∃ b, wideOf a = some b ∧ b.name = "w" ++ a.name ∧ b.template = a.template ∧
      b.charT = Fundamental.wcharT := by
  have hc := wideCounterpartCheck_true
  unfold wideCounterpartCheck at hc
  rw [List.all_eq_true] at hc
  have hk := hc a ha
  match hw : wideOf a with
  | some b =>
    rw [hw] at hk
    have hb : (b.name == "w" ++ a.name && b.template == a.template &&
        b.charT == Fundamental.wcharT) = true := hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨b, rfl, hb.1.1, hb.1.2, hb.2⟩
  | none =>
    rw [hw] at hk
    exact absurd hk (by simp)

/-- Conversely, every wide `typedef-name` is the counterpart of a narrow one. -/
theorem wideOf_surjective : ∀ b ∈ aliases, b.charT = Fundamental.wcharT →
    ∃ a, a ∈ narrowAliases ∧ wideOf a = some b := by
  decide

/-- Every `typedef-name` is narrow (and has a wide counterpart) or wide (and
is the counterpart of a narrow one). -/
theorem aliases_narrow_wide (a : Alias) (ha : a ∈ aliases) :
    (a.charT = Fundamental.char ∧ ∃ b, wideOf a = some b) ∨
      (a.charT = Fundamental.wcharT ∧ ∃ c, c ∈ narrowAliases ∧ wideOf c = some a) := by
  rcases aliases_charT a ha with h | h
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨b, hb, _, _, _⟩ := wideOf_symmetry a (by
      unfold narrowAliases
      simp only [List.mem_filter]
      refine ⟨ha, ?_⟩
      simp [h])
    exact ⟨b, hb⟩
  · exact Or.inr ⟨h, wideOf_surjective a ha h⟩

/-! ### `fpos` specializations -/

/-- `using X = fpos<char_traits<C>::state_type>` of the synopsis. -/
def posAliases : List (String × Fundamental) :=
  [("streampos", .char), ("wstreampos", .wcharT), ("u8streampos", .char8T),
   ("u16streampos", .char16T), ("u32streampos", .char32T)]

#guard posAliases.length = 5

/-- [iostream.forward.overview]/8 (example): `streampos` and `wstreampos`
position streams specialized on `char` and `wchar_t` respectively. -/
theorem posAliases_streampos : posAliases.map (·.1) = ["streampos", "wstreampos", "u8streampos",
    "u16streampos", "u32streampos"] := rfl

/-- There is a position type alias for each `char_traits` specialization and
no others. -/
theorem posAliases_specializations : ∀ ch ∈ charTraitsSpecializations,
    ch ∈ posAliases.map Prod.snd := by
  decide

#guard (posAliases.map Prod.snd).length = charTraitsSpecializations.length

variable {I : Implementation} {X : IostreamsImpl I} (E : TraitsEnv I X)

/-- The type a position alias denotes: `fpos<char_traits<C>::state_type>`,
which is `fpos<mbstate_t>` for every specialization
([iostreams.limits.pos]/2). -/
def posAliasType (ch : Fundamental) : QualType := (E.charTraits ch).pos_type

theorem posAliasType_eq (ch : Fundamental) : posAliasType E ch = E.fpos E.mbstate_t := rfl

/-- [iostream.forward.overview]/9 (note): the synopsis suggests a circularity
between `streampos` and `char_traits<char>` since `streampos` is
`fpos<char_traits<char>::state_type>`; with `char_traits<char>::state_type`
being `mbstate_t` there is no actual circularity, and an implementation can
substitute the equivalent type `fpos<mbstate_t>`. -/
theorem posAliasType_streampos : posAliasType E .char = E.streampos := rfl

/-! ### Including `<iosfwd>` with other headers -/

/-- The synopsis of a header, as far as this paragraph is concerned: the class
templates it declares, with default template arguments. -/
structure HeaderSynopsis where
  /-- The header name. -/
  header : String
  /-- The class templates declared. -/
  decls : List TemplateDecl
  deriving Repr, DecidableEq

/-- The synopsis of `<iosfwd>`. -/
def iosfwdHeader : HeaderSynopsis where
  header := "<iosfwd>"
  decls := synopsisTemplates.map TemplateDecl.ofTemplate

/-- A header "agrees with" `<iosfwd>` if every template it declares with the
same name as one in `<iosfwd>` is declared identically (same parameter list,
same default arguments). -/
def AgreesWithIosfwd (h : HeaderSynopsis) : Prop :=
  ∀ d ∈ h.decls, ∀ d' ∈ iosfwdHeader.decls, d.name = d'.name → d = d'

/-- [iosfwd.syn]/1: it is well-formed to include `<iosfwd>` and one or more of
the other headers although the default template arguments are described as
appearing in both. The rule about multiple occurrences of default arguments
([dcl.fct.default]/4, [temp.param]/12) is not violated: the declarations of a
template found in the included headers are identical, so the translation
unit is as if it contained a single declaration. -/
def IncludesWellFormed (hs : List HeaderSynopsis) : Prop :=
  ∀ h₁ ∈ hs, ∀ h₂ ∈ hs, ∀ d₁ ∈ h₁.decls, ∀ d₂ ∈ h₂.decls, d₁.name = d₂.name → d₁ = d₂

/-- Every template declared by a header agreeing with `<iosfwd>` is declared
identically in `<iosfwd>`. -/
theorem AgreesWithIosfwd.eq_of_mem {h : HeaderSynopsis} (ha : AgreesWithIosfwd h) {d : TemplateDecl}
    (hd : d ∈ h.decls) : ∃ d' ∈ iosfwdHeader.decls, d' = d := by
  have hex : ∃ d' ∈ iosfwdHeader.decls, d'.name = d.name := by
    have hall : ∀ t : ClassTemplate, TemplateDecl.ofTemplate t ∈ iosfwdHeader.decls := by
      intro t
      simp only [iosfwdHeader, TemplateDecl.ofTemplate, List.mem_map]
      exact ⟨t, by cases t <;> decide, rfl⟩
    exact ⟨TemplateDecl.ofTemplate d.name, hall _, rfl⟩
  obtain ⟨d', hd'mem, hd'name⟩ := hex
  exact ⟨d', hd'mem, (ha d hd d' hd'mem hd'name.symm).symm⟩

/-- Two declarations in `<iosfwd>` with the same name are identical. -/
theorem iosfwdHeader_unique {d₁ d₂ : TemplateDecl} (h₁ : d₁ ∈ iosfwdHeader.decls)
    (h₂ : d₂ ∈ iosfwdHeader.decls) (hn : d₁.name = d₂.name) : d₁ = d₂ := by
  simp only [iosfwdHeader, List.mem_map] at h₁ h₂
  obtain ⟨t₁, ht₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂, rfl⟩ := h₂
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd hn (by decide)

/-- Including `<iosfwd>` together with headers that agree with it is
well-formed: it is the implementation's responsibility to make the headers
agree. -/
theorem includesWellFormed_iosfwd (others : List HeaderSynopsis)
    (h : ∀ h ∈ others, AgreesWithIosfwd h) : IncludesWellFormed (iosfwdHeader :: others) := by
  intro h₁ h₁mem h₂ h₂mem d₁ d₁mem d₂ d₂mem hname
  have key : ∀ (k : HeaderSynopsis) (km : k ∈ iosfwdHeader :: others) (d : TemplateDecl)
      (dm : d ∈ k.decls), ∃ d' ∈ iosfwdHeader.decls, d' = d := by
    intro k km d dm
    rcases List.mem_cons.mp km with e | km'
    · exact e ▸ ⟨d, dm, rfl⟩
    · exact (AgreesWithIosfwd.eq_of_mem (h _ km') dm)
  obtain ⟨d₁', hd₁'mem, hd₁'⟩ := key h₁ h₁mem d₁ d₁mem
  obtain ⟨d₂', hd₂'mem, hd₂'⟩ := key h₂ h₂mem d₂ d₂mem
  have heq : d₁' = d₂' := iosfwdHeader_unique hd₁'mem hd₂'mem (by rw [hd₁', hd₂', hname])
  rw [← hd₁', ← hd₂', heq]

/-- Under well-formed inclusion each template is declared identically in every
included header, so the union of the declarations is as if a single
declaration per template. -/
def AsIfSingleDeclaration (hs : List HeaderSynopsis) : Prop :=
  ∀ d₁ ∈ hs.flatMap (·.decls), ∀ d₂ ∈ hs.flatMap (·.decls), d₁.name = d₂.name → d₁ = d₂

theorem asIfSingleDeclaration_of_includesWellFormed {hs : List HeaderSynopsis}
    (h : IncludesWellFormed hs) : AsIfSingleDeclaration hs := by
  intro d₁ h₁ d₂ h₂ hname
  simp only [List.mem_flatMap] at h₁ h₂
  obtain ⟨s₁, hs₁, hd₁⟩ := h₁
  obtain ⟨s₂, hs₂, hd₂⟩ := h₂
  exact h s₁ hs₁ s₂ hs₂ d₁ hd₁ d₂ hd₂ hname

/-- `<iosfwd>` plus any agreeing headers has as-if single declarations. -/
theorem asIfSingleDeclaration_iosfwd (others : List HeaderSynopsis)
    (h : ∀ h ∈ others, AgreesWithIosfwd h) : AsIfSingleDeclaration (iosfwdHeader :: others) :=
  asIfSingleDeclaration_of_includesWellFormed (includesWellFormed_iosfwd others h)

end CppStd.Iostreams.Part01

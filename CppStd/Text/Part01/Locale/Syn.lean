import CppStd.Core

/-!
# [localization.general], [locale.syn], [locale.category]: summaries, synopsis
and the category bitmask

Draft: `source/text.tex`, subclauses [text.general] (Table [text.summary]),
[localization.general], [locale.syn] and [locale.category]. The class
`locale` itself and the facets are in `CppStd.Text.Part01.Locale.Locale` and the
following files.
-/

namespace CppStd.Text.Part01

/-! ## [text.general], [localization.general]: summary tables -/

/-- One row of a library summary table: a subclause, its title and the
headers that define it. -/
structure SummaryRow where
  /-- Label of the summarized subclause. -/
  subclause : String
  /-- Title in the summary table. -/
  title : String
  /-- Headers named in the row (empty when the header is given by the
  enclosing row, as for [locale.categories]). -/
  headers : List String
  deriving Repr, DecidableEq, Inhabited

/-- [text.general], Table [text.summary]: the text processing library
summary. -/
def textLibrarySummary : List SummaryRow :=
  [{ subclause := "charconv", title := "Primitive numeric conversions", headers := ["<charconv>"] },
   { subclause := "localization", title := "Localization library", headers := ["<locale>", "<clocale>"] },
   { subclause := "text.encoding", title := "Text encodings identification", headers := ["<text_encoding>"] },
   { subclause := "format", title := "Formatting", headers := ["<format>"] },
   { subclause := "re", title := "Regular expressions library", headers := ["<regex>"] },
   { subclause := "text.c.strings", title := "Null-terminated sequence utilities",
     headers := ["<cctype>", "<cstdlib>", "<cuchar>", "<cwchar>", "<cwctype>"] }]

/-- [localization.general]/1: the cultural differences a locale encapsulates. -/
inductive CulturalConcern where
  /-- Internationalization support for character classification and string
  collation. -/
  | classificationAndCollation
  /-- Numeric, monetary, and date/time formatting and parsing. -/
  | formattingAndParsing
  /-- Message retrieval. -/
  | messageRetrieval
  deriving Repr, DecidableEq, Inhabited

/-- [localization.general]/2, Table [localization.summary]: the components
described by the localization subclauses. -/
def localizationSummary : List SummaryRow :=
  [{ subclause := "locales", title := "Locales", headers := ["<locale>"] },
   { subclause := "locale.categories", title := "Standard locale categories", headers := [] },
   { subclause := "c.locales", title := "C library locales", headers := ["<clocale>"] }]

/-! ## [locale.syn]: the header `<locale>` synopsis -/

/-- [locale.syn]/1: the kinds of entities declared in `<locale>`. -/
inductive SynopsisKind where
  /-- A non-template class. -/
  | cls
  /-- A class template. -/
  | template
  /-- An explicit specialization of a class template. -/
  | specialization
  /-- A function template. -/
  | functionTemplate
  deriving Repr, DecidableEq, Inhabited

/-- One line of the `<locale>` synopsis. -/
structure SynopsisEntry where
  /-- Name of the entity. -/
  name : String
  /-- Kind of entity. -/
  kind : SynopsisKind
  /-- Template parameter names, in order. -/
  params : List String
  /-- Subclause that specifies the entity. -/
  owner : String
  deriving Repr, DecidableEq, Inhabited

/-- [locale.syn]/1: the synopsis of `<locale>`, in order. The template
parameters named `InputIterator` and `OutputIterator` default to
`istreambuf_iterator<charT>` and `ostreambuf_iterator<charT>`. -/
def localeSynopsis : List SynopsisEntry :=
  [{ name := "locale", kind := .cls, params := [], owner := "locale" },
   { name := "use_facet", kind := .functionTemplate, params := ["Facet"], owner := "locale.global.templates" },
   { name := "has_facet", kind := .functionTemplate, params := ["Facet"], owner := "locale.global.templates" },
   { name := "isspace", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isprint", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "iscntrl", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isupper", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "islower", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isalpha", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isdigit", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "ispunct", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isxdigit", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isalnum", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isgraph", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "isblank", kind := .functionTemplate, params := ["charT"], owner := "classification" },
   { name := "toupper", kind := .functionTemplate, params := ["charT"], owner := "conversions.character" },
   { name := "tolower", kind := .functionTemplate, params := ["charT"], owner := "conversions.character" },
   { name := "ctype_base", kind := .cls, params := [], owner := "category.ctype.general" },
   { name := "ctype", kind := .template, params := ["charT"], owner := "locale.ctype" },
   { name := "ctype", kind := .specialization, params := ["char"], owner := "facet.ctype.special" },
   { name := "ctype_byname", kind := .template, params := ["charT"], owner := "locale.ctype.byname" },
   { name := "codecvt_base", kind := .cls, params := [], owner := "locale.codecvt.general" },
   { name := "codecvt", kind := .template, params := ["internT", "externT", "stateT"],
     owner := "locale.codecvt" },
   { name := "codecvt_byname", kind := .template, params := ["internT", "externT", "stateT"],
     owner := "locale.codecvt.byname" },
   { name := "num_get", kind := .template, params := ["charT", "InputIterator"], owner := "category.numeric" },
   { name := "num_put", kind := .template, params := ["charT", "OutputIterator"], owner := "category.numeric" },
   { name := "numpunct", kind := .template, params := ["charT"], owner := "category.numpunct" },
   { name := "numpunct_byname", kind := .template, params := ["charT"], owner := "category.numpunct" },
   { name := "collate", kind := .template, params := ["charT"], owner := "category.collate" },
   { name := "collate_byname", kind := .template, params := ["charT"], owner := "category.collate" },
   { name := "time_base", kind := .cls, params := [], owner := "category.time" },
   { name := "time_get", kind := .template, params := ["charT", "InputIterator"], owner := "category.time" },
   { name := "time_get_byname", kind := .template, params := ["charT", "InputIterator"],
     owner := "category.time" },
   { name := "time_put", kind := .template, params := ["charT", "OutputIterator"], owner := "category.time" },
   { name := "time_put_byname", kind := .template, params := ["charT", "OutputIterator"],
     owner := "category.time" },
   { name := "money_base", kind := .cls, params := [], owner := "category.monetary" },
   { name := "money_get", kind := .template, params := ["charT", "InputIterator"],
     owner := "category.monetary" },
   { name := "money_put", kind := .template, params := ["charT", "OutputIterator"],
     owner := "category.monetary" },
   { name := "moneypunct", kind := .template, params := ["charT", "Intl"], owner := "category.monetary" },
   { name := "moneypunct_byname", kind := .template, params := ["charT", "Intl"],
     owner := "category.monetary" },
   { name := "messages_base", kind := .cls, params := [], owner := "category.messages" },
   { name := "messages", kind := .template, params := ["charT"], owner := "category.messages" },
   { name := "messages_byname", kind := .template, params := ["charT"], owner := "category.messages" }]

/-- [locale.syn]/1: the twelve classification function templates of
[classification], in synopsis order. -/
def classificationFunctions : List String :=
  (localeSynopsis.filter fun e => e.owner == "classification").map (·.name)

/-- [locale.syn]/1: there are twelve classification functions and they are
exactly those specified in [classification]. -/
theorem classificationFunctions_length : classificationFunctions.length = 12 := by decide

/-- [locale.syn]/2: the header `<locale>` defines the class `locale`, the
facet templates and classes of [locale.categories] and the function
templates above. -/
theorem localeSynopsis_locale : (localeSynopsis.find? (·.name == "locale")).map (·.kind) = some SynopsisKind.cls := by
  decide

/-- [locale.syn]/2 (footnote): in this subclause the type name `tm` is an
incomplete type defined in `<ctime>` ([ctime.syn]); it is the `const tm*`
argument of the `time_put` members. It is an abstract parameter here. -/
structure Tm where
  /-- The fields of `tm` are specified in [ctime.syn], outside this unit. -/
  fields : List String
  deriving Repr, DecidableEq, Inhabited

/-! ## [locale.category]: the category bitmask -/

/-- The six single locale categories ([locale.category]/1). -/
inductive StdCategory where
  /-- `locale::collate` -/
  | collate
  /-- `locale::ctype` -/
  | ctype
  /-- `locale::monetary` -/
  | monetary
  /-- `locale::numeric` -/
  | numeric
  /-- `locale::time` -/
  | time
  /-- `locale::messages` -/
  | messages
  deriving Repr, DecidableEq, Inhabited

/-- [locale.category]/1: a `locale::category` value. `category` is a bitmask
type whose elements are the six single categories; a value is the set of the
elements that are set. The numeric values of the synopsis are for exposition
only and are given by `Category.toMask`. -/
structure Category where
  /-- `collate` is set. -/
  hasCollate : Bool := false
  /-- `ctype` is set. -/
  hasCtype : Bool := false
  /-- `monetary` is set. -/
  hasMonetary : Bool := false
  /-- `numeric` is set. -/
  hasNumeric : Bool := false
  /-- `time` is set. -/
  hasTime : Bool := false
  /-- `messages` is set. -/
  hasMessages : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Category

/-- [locale.category]/1: `locale::none`, which represents no category. -/
def none : Category := {}
/-- [locale.category]/1: `locale::collate`. -/
def collate : Category := { hasCollate := true }
/-- [locale.category]/1: `locale::ctype`. -/
def ctype : Category := { hasCtype := true }
/-- [locale.category]/1: `locale::monetary`. -/
def monetary : Category := { hasMonetary := true }
/-- [locale.category]/1: `locale::numeric`. -/
def numeric : Category := { hasNumeric := true }
/-- [locale.category]/1: `locale::time`. -/
def time : Category := { hasTime := true }
/-- [locale.category]/1: `locale::messages`. -/
def messages : Category := { hasMessages := true }
/-- [locale.category]/1: `locale::all`, the union of all categories. -/
def all : Category := { hasCollate := true, hasCtype := true, hasMonetary := true, hasNumeric := true, hasTime := true, hasMessages := true }

/-- The single category value of a standard category. -/
def single : StdCategory → Category
  | .collate => collate | .ctype => ctype | .monetary => monetary
  | .numeric => numeric | .time => time | .messages => messages

/-- Bitwise OR (`operator|`): the union of two category values. -/
def bor (a b : Category) : Category :=
  { hasCollate := a.hasCollate || b.hasCollate, hasCtype := a.hasCtype || b.hasCtype, hasMonetary := a.hasMonetary || b.hasMonetary,
    hasNumeric := a.hasNumeric || b.hasNumeric, hasTime := a.hasTime || b.hasTime, hasMessages := a.hasMessages || b.hasMessages }

/-- Bitwise AND (`operator&`): the intersection of two category values. -/
def band (a b : Category) : Category :=
  { hasCollate := a.hasCollate && b.hasCollate, hasCtype := a.hasCtype && b.hasCtype, hasMonetary := a.hasMonetary && b.hasMonetary,
    hasNumeric := a.hasNumeric && b.hasNumeric, hasTime := a.hasTime && b.hasTime, hasMessages := a.hasMessages && b.hasMessages }

/-- Equality comparison (`operator==`) of two category values. -/
def beq (a b : Category) : Bool :=
  a.hasCollate == b.hasCollate && a.hasCtype == b.hasCtype && a.hasMonetary == b.hasMonetary && a.hasNumeric == b.hasNumeric &&
    a.hasTime == b.hasTime && a.hasMessages == b.hasMessages

theorem beq_eq (a b : Category) : a.beq b = true ↔ a = b := by
  cases a with | mk a1 a2 a3 a4 a5 a6 => cases b with | mk b1 b2 b3 b4 b5 b6 =>
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;>
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- The exposition-only `int` value of a category ([locale.category]/1). -/
def toMask : Category → Nat
  | ⟨c1, c2, c3, c4, c5, c6⟩ =>
    (if c1 then 0x010 else 0) ||| (if c2 then 0x020 else 0) ||| (if c3 then 0x040 else 0) |||
      (if c4 then 0x080 else 0) ||| (if c5 then 0x100 else 0) ||| (if c6 then 0x200 else 0)

@[simp] theorem toMask_none : toMask none = 0 := rfl
@[simp] theorem toMask_all : toMask all = 0x3F0 := by decide

/-- [locale.category]/1: the single categories have the exposition values. -/
theorem toMask_single : ∀ s, toMask (single s) = match s with
  | .collate => 0x010 | .ctype => 0x020 | .monetary => 0x040 | .numeric => 0x080 | .time => 0x100 | .messages => 0x200 := by
  intro s; cases s <;> decide

/-- [locale.category]/1: the exposition values commute with union. -/
theorem toMask_bor (a b : Category) : toMask (a.bor b) = toMask a ||| toMask b := by
  cases a with | mk a1 a2 a3 a4 a5 a6 => cases b with | mk b1 b2 b3 b4 b5 b6 =>
    cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;>
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- [locale.category]/1: `(collate | ctype | monetary | numeric | time | messages | all) == all`
is `true`. -/
theorem toMask_or_all :
    (toMask collate ||| toMask ctype ||| toMask monetary ||| toMask numeric ||| toMask time |||
      toMask messages ||| toMask all) = toMask all := by decide


@[simp] theorem bor_self (a : Category) : a.bor a = a := by
  cases a; simp [bor]
@[simp] theorem bor_comm (a b : Category) : a.bor b = b.bor a := by
  cases a with | mk a1 a2 a3 a4 a5 a6 => cases b with | mk b1 b2 b3 b4 b5 b6 => simp [bor, Bool.or_comm]
theorem bor_assoc (a b c : Category) : (a.bor b).bor c = a.bor (b.bor c) := by
  cases a with | mk a1 a2 a3 a4 a5 a6 => cases b with | mk b1 b2 b3 b4 b5 b6 => cases c with | mk c1 c2 c3 c4 c5 c6 =>
    simp [bor, Bool.or_assoc]
@[simp] theorem bor_none (a : Category) : a.bor none = a := by cases a; simp [bor, none]

/-- The union of a list of category values (empty list: `none`). -/
def borAll : List Category → Category
  | [] => none
  | c :: cs => c.bor (borAll cs)

theorem borAll_cons (c : Category) (cs : List Category) : borAll (c :: cs) = c.bor (borAll cs) := rfl

/-- The list of the six standard categories, in the order of Table
[locale.category.facets]. -/
def stdCategories : List StdCategory :=
  [.collate, .ctype, .monetary, .numeric, .time, .messages]

/-- The list holds each standard category exactly once. -/
theorem stdCategories_mem (s : StdCategory) : s ∈ stdCategories := by
  cases s <;> decide

theorem stdCategories_nodup : stdCategories.Nodup := by decide

/-- [locale.category]/2: the single categories a category value contains. -/
def members (c : Category) : List StdCategory :=
  stdCategories.filter fun s => c.band (single s) = single s

/-- [locale.category]/2: every category value is the union of the single
categories it contains, i.e. every `category` value is a valid category
value (`none` included). -/
theorem eq_borAll_members (c : Category) : c = borAll (c.members.map single) := by
  cases c with | mk c1 c2 c3 c4 c5 c6 =>
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;> rfl

/-- [locale.category]/2: a valid category value: `none`, a single category, or
the union of single categories. By `eq_borAll_members` every value qualifies. -/
def Valid (c : Category) : Prop := ∃ cs : List StdCategory, c = borAll (cs.map single)

@[simp] theorem valid (c : Category) : Valid c := ⟨c.members, eq_borAll_members c⟩

/-- [locale.category]/2: `none` and each single category are valid. -/
theorem valid_none : Valid none := ⟨[], rfl⟩
theorem valid_single (s : StdCategory) : Valid (single s) := ⟨[s], by
  simp only [List.map_cons, List.map_nil, borAll]
  exact (bor_none _).symm⟩

/-- The union of a concatenation is the union of the unions. -/
theorem borAll_append (l₁ l₂ : List Category) : borAll (l₁ ++ l₂) = (borAll l₁).bor (borAll l₂) := by
  induction l₁ with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append, borAll_cons, borAll_cons, ih, bor_assoc]

/-- [locale.category]/2: the union `X | Y` of two valid values is valid. -/
theorem valid_bor {a b : Category} (ha : Valid a) (hb : Valid b) : Valid (a.bor b) := by
  obtain ⟨as, rfl⟩ := ha; obtain ⟨bs, rfl⟩ := hb
  exact ⟨as ++ bs, by rw [List.map_append, borAll_append]⟩

/-- [locale.category]/1: `all` is the union of the six single categories. -/
theorem all_eq_union : all = borAll [single .collate, single .ctype, single .monetary, single .numeric, single .time, single .messages] := rfl

/-- Whether a category value selects a given single category ([locale.category]/2,
[locale.category]/4). -/
def selects (c : Category) (s : StdCategory) : Bool := c.band (single s) = single s

@[simp] theorem selects_single (s s' : StdCategory) : (single s).selects s' = (s == s') := by
  cases s <;> cases s' <;> simp [selects, band, single] <;> decide

theorem selects_bor (a b : Category) (s : StdCategory) : (a.bor b).selects s = (a.selects s || b.selects s) := by
  cases a with | mk a1 a2 a3 a4 a5 a6 => cases b with | mk b1 b2 b3 b4 b5 b6 =>
  cases s <;> simp only [selects, band, bor, single, collate, ctype, monetary, numeric, time, messages,
    Bool.and_false, Bool.and_true]
  · cases a1 <;> cases b1 <;> decide
  · cases a2 <;> cases b2 <;> decide
  · cases a3 <;> cases b3 <;> decide
  · cases a4 <;> cases b4 <;> decide
  · cases a5 <;> cases b5 <;> decide
  · cases a6 <;> cases b6 <;> decide

/-- A category value selects exactly its members. -/
theorem selects_iff_mem (c : Category) (s : StdCategory) : c.selects s = true ↔ s ∈ c.members := by
  cases s <;> cases c with | mk c1 c2 c3 c4 c5 c6 =>
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;>
      simp [selects, band, single, members] <;> decide

end Category

/-! ## Facet types -/

/-- The character types the standard facet templates are instantiated for
in Tables [locale.category.facets] and [locale.spec] ([locale.category]/7:
`char` and `wchar_t`). -/
inductive CharKind where
  /-- `char`. -/
  | char
  /-- `wchar_t`. -/
  | wcharT
  deriving Repr, DecidableEq, Inhabited, Ord

/-- A facet interface: a class template specialization or class through
which a locale is indexed ([locale.general]/1). The standard ones are those of
Table [locale.category.facets] and Table [locale.spec]; `user` stands for a
user-defined facet class ([locale.general]/4). -/
inductive FacetType where
  /-- `collate<charT>` -/
  | collate (c : CharKind)
  /-- `collate_byname<charT>` -/
  | collateByname (c : CharKind)
  /-- `ctype<charT>` -/
  | ctype (c : CharKind)
  /-- `ctype_byname<charT>` -/
  | ctypeByname (c : CharKind)
  /-- `codecvt<internT, externT, stateT>` -/
  | codecvt (i e : CharKind)
  /-- `codecvt_byname<internT, externT, stateT>` -/
  | codecvtByname (i e : CharKind)
  /-- `numpunct<charT>` -/
  | numpunct (c : CharKind)
  /-- `numpunct_byname<charT>` -/
  | numpunctByname (c : CharKind)
  /-- `num_get<charT>` (the iterator parameter is not part of the index). -/
  | numGet (c : CharKind)
  /-- `num_put<charT>` -/
  | numPut (c : CharKind)
  /-- `moneypunct<charT, Intl>` -/
  | moneypunct (c : CharKind) (intl : Bool)
  /-- `moneypunct_byname<charT, Intl>` -/
  | moneypunctByname (c : CharKind) (intl : Bool)
  /-- `money_get<charT>` -/
  | moneyGet (c : CharKind)
  /-- `money_put<charT>` -/
  | moneyPut (c : CharKind)
  /-- `time_get<charT>` -/
  | timeGet (c : CharKind)
  /-- `time_get_byname<charT>` -/
  | timeGetByname (c : CharKind)
  /-- `time_put<charT>` -/
  | timePut (c : CharKind)
  /-- `time_put_byname<charT>` -/
  | timePutByname (c : CharKind)
  /-- `messages<charT>` -/
  | messages (c : CharKind)
  /-- `messages_byname<charT>` -/
  | messagesByname (c : CharKind)
  /-- A user-defined facet class, by name. -/
  | user (name : String)
  deriving Repr, DecidableEq, Inhabited, Ord

/-- Spelling of a facet type, as in Tables [locale.category.facets] and
[locale.spec]. -/
def CharKind.spelling : CharKind → String
  | .char => "char" | .wcharT => "wchar_t"

/-- Spelling of a facet type with `charT`-like parameters. -/
def FacetType.spelling : FacetType → String
  | .collate c => "collate<" ++ c.spelling ++ ">"
  | .collateByname c => "collate_byname<" ++ c.spelling ++ ">"
  | .ctype c => "ctype<" ++ c.spelling ++ ">"
  | .ctypeByname c => "ctype_byname<" ++ c.spelling ++ ">"
  | .codecvt i e => "codecvt<" ++ i.spelling ++ ", " ++ e.spelling ++ ", mbstate_t>"
  | .codecvtByname i e => "codecvt_byname<" ++ i.spelling ++ ", " ++ e.spelling ++ ", mbstate_t>"
  | .numpunct c => "numpunct<" ++ c.spelling ++ ">"
  | .numpunctByname c => "numpunct_byname<" ++ c.spelling ++ ">"
  | .numGet c => "num_get<" ++ c.spelling ++ ">"
  | .numPut c => "num_put<" ++ c.spelling ++ ">"
  | .moneypunct c intl => "moneypunct<" ++ c.spelling ++ (if intl then ", true>" else ">")
  | .moneypunctByname c intl => "moneypunct_byname<" ++ c.spelling ++ (if intl then ", true>" else ">")
  | .moneyGet c => "money_get<" ++ c.spelling ++ ">"
  | .moneyPut c => "money_put<" ++ c.spelling ++ ">"
  | .timeGet c => "time_get<" ++ c.spelling ++ ">"
  | .timeGetByname c => "time_get_byname<" ++ c.spelling ++ ">"
  | .timePut c => "time_put<" ++ c.spelling ++ ">"
  | .timePutByname c => "time_put_byname<" ++ c.spelling ++ ">"
  | .messages c => "messages<" ++ c.spelling ++ ">"
  | .messagesByname c => "messages_byname<" ++ c.spelling ++ ">"
  | .user n => n

/-- The single category a facet type belongs to ([locale.category]/2,
Table [locale.category.facets]); a user-defined facet belongs to none unless
it is derived from a standard facet, which is not recorded here. -/
def FacetType.stdCategory : FacetType → Option StdCategory
  | .collate _ | .collateByname _ => some .collate
  | .ctype _ | .ctypeByname _ | .codecvt _ _ | .codecvtByname _ _ => some .ctype
  | .moneypunct _ _ | .moneypunctByname _ _ | .moneyGet _ | .moneyPut _ => some .monetary
  | .numpunct _ | .numpunctByname _ | .numGet _ | .numPut _ => some .numeric
  | .timeGet _ | .timeGetByname _ | .timePut _ | .timePutByname _ => some .time
  | .messages _ | .messagesByname _ => some .messages
  | .user _ => none

/-- [locale.category]/2, Table [locale.category.facets]: the facets each
category includes, as spelled in the table. -/
def categoryFacets : List (StdCategory × List FacetType) :=
  [(.collate, [.collate .char, .collate .wcharT]),
   (.ctype, [.ctype .char, .ctype .wcharT, .codecvt .char .char, .codecvt .wcharT .char]),
   (.monetary, [.moneypunct .char false, .moneypunct .wcharT false, .moneypunct .char true,
                .moneypunct .wcharT true, .moneyGet .char, .moneyGet .wcharT, .moneyPut .char, .moneyPut .wcharT]),
   (.numeric, [.numpunct .char, .numpunct .wcharT, .numGet .char, .numGet .wcharT, .numPut .char, .numPut .wcharT]),
   (.time, [.timeGet .char, .timeGet .wcharT, .timePut .char, .timePut .wcharT]),
   (.messages, [.messages .char, .messages .wcharT])]

/-- The facets of Table [locale.category.facets] that belong to a category. -/
def tableFacets : StdCategory → List FacetType
  | .collate => [.collate .char, .collate .wcharT]
  | .ctype => [.ctype .char, .ctype .wcharT, .codecvt .char .char, .codecvt .wcharT .char]
  | .monetary => [.moneypunct .char false, .moneypunct .wcharT false, .moneypunct .char true,
                  .moneypunct .wcharT true, .moneyGet .char, .moneyGet .wcharT, .moneyPut .char, .moneyPut .wcharT]
  | .numeric => [.numpunct .char, .numpunct .wcharT, .numGet .char, .numGet .wcharT, .numPut .char, .numPut .wcharT]
  | .time => [.timeGet .char, .timeGet .wcharT, .timePut .char, .timePut .wcharT]
  | .messages => [.messages .char, .messages .wcharT]

/-- `tableFacets` lists exactly the facets of the row of category `s`. -/
theorem categoryFacets_row (s : StdCategory) : (s, tableFacets s) ∈ categoryFacets := by
  cases s <;> simp [categoryFacets, tableFacets]

/-- Every facet listed under a category belongs to that category. -/
theorem tableFacets_category (s : StdCategory) : ∀ f ∈ tableFacets s, f.stdCategory = some s := by
  cases s <;> decide

/-- [locale.category]/5, Table [locale.spec]: a specialization an
implementation is required to provide. `InputIterator`/`OutputIterator`
placeholders stand for any type meeting the corresponding requirements and
`International` for a `bool` argument. -/
inductive FacetSpec where
  /-- `collate_byname<charT>` -/
  | collateByname (c : CharKind)
  /-- `ctype_byname<charT>` -/
  | ctypeByname (c : CharKind)
  /-- `codecvt_byname<charT, char, mbstate_t>` -/
  | codecvtByname (c : CharKind)
  /-- `moneypunct_byname<C, International>` -/
  | moneypunctByname (c : CharKind)
  /-- `money_get<C, InputIterator>` -/
  | moneyGet (c : CharKind)
  /-- `money_put<C, OutputIterator>` -/
  | moneyPut (c : CharKind)
  /-- `numpunct_byname<charT>` -/
  | numpunctByname (c : CharKind)
  /-- `num_get<C, InputIterator>` -/
  | numGet (c : CharKind)
  /-- `num_put<C, OutputIterator>` -/
  | numPut (c : CharKind)
  /-- `time_get<charT, InputIterator>` -/
  | timeGet (c : CharKind)
  /-- `time_get_byname<charT, InputIterator>` -/
  | timeGetByname (c : CharKind)
  /-- `time_put<charT, OutputIterator>` -/
  | timePut (c : CharKind)
  /-- `time_put_byname<charT, OutputIterator>` -/
  | timePutByname (c : CharKind)
  /-- `messages_byname<charT>` -/
  | messagesByname (c : CharKind)
  deriving Repr, DecidableEq, Inhabited

/-- [locale.category]/5, Table [locale.spec]: the required specializations,
by category. -/
def requiredSpecializations : List (StdCategory × List FacetSpec) :=
  [(.collate, [.collateByname .char, .collateByname .wcharT]),
   (.ctype, [.ctypeByname .char, .ctypeByname .wcharT, .codecvtByname .char, .codecvtByname .wcharT]),
   (.monetary, [.moneypunctByname .char, .moneypunctByname .wcharT, .moneyGet .char, .moneyGet .wcharT,
                 .moneyPut .char, .moneyPut .wcharT]),
   (.numeric, [.numpunctByname .char, .numpunctByname .wcharT, .numGet .char, .numGet .wcharT,
                .numPut .char, .numPut .wcharT]),
   (.time, [.timeGet .char, .timeGetByname .char, .timeGet .wcharT, .timeGetByname .wcharT,
            .timePut .char, .timePutByname .char, .timePut .wcharT, .timePutByname .wcharT]),
   (.messages, [.messagesByname .char, .messagesByname .wcharT])]

/-- The specializations of Table [locale.spec] in a category. -/
def tableSpecs : StdCategory → List FacetSpec
  | .collate => [.collateByname .char, .collateByname .wcharT]
  | .ctype => [.ctypeByname .char, .ctypeByname .wcharT, .codecvtByname .char, .codecvtByname .wcharT]
  | .monetary => [.moneypunctByname .char, .moneypunctByname .wcharT, .moneyGet .char, .moneyGet .wcharT,
                  .moneyPut .char, .moneyPut .wcharT]
  | .numeric => [.numpunctByname .char, .numpunctByname .wcharT, .numGet .char, .numGet .wcharT,
                 .numPut .char, .numPut .wcharT]
  | .time => [.timeGet .char, .timeGetByname .char, .timeGet .wcharT, .timeGetByname .wcharT,
              .timePut .char, .timePutByname .char, .timePut .wcharT, .timePutByname .wcharT]
  | .messages => [.messagesByname .char, .messagesByname .wcharT]

/-- `tableSpecs` lists exactly the specializations of the row of category `s`. -/
theorem requiredSpecializations_row (s : StdCategory) : (s, tableSpecs s) ∈ requiredSpecializations := by
  cases s <;> simp [requiredSpecializations, tableSpecs]

/-- The facet template a required specialization specializes. -/
def FacetSpec.facetType : FacetSpec → FacetType
  | .collateByname c => .collateByname c
  | .ctypeByname c => .ctypeByname c
  | .codecvtByname c => .codecvtByname c .char
  | .moneypunctByname c => .moneypunctByname c false
  | .moneyGet c => .moneyGet c
  | .moneyPut c => .moneyPut c
  | .numpunctByname c => .numpunctByname c
  | .numGet c => .numGet c
  | .numPut c => .numPut c
  | .timeGet c => .timeGet c
  | .timeGetByname c => .timeGetByname c
  | .timePut c => .timePut c
  | .timePutByname c => .timePutByname c
  | .messagesByname c => .messagesByname c

/-- Every required specialization belongs to the category of its row, and
every row is about one category. -/
theorem tableSpecs_category (s : StdCategory) : ∀ f ∈ tableSpecs s, f.facetType.stdCategory = some s := by
  cases s <;> decide

/-- Every required specialization instantiates `char` and `wchar_t`, as the
table lists both. -/
def FacetSpec.charKind : FacetSpec → CharKind
  | .collateByname k | .ctypeByname k | .codecvtByname k | .moneypunctByname k | .moneyGet k
    | .moneyPut k | .numpunctByname k | .numGet k | .numPut k | .timeGet k | .timeGetByname k
    | .timePut k | .timePutByname k | .messagesByname k => k

theorem tableSpecs_charKinds (s : StdCategory) (c : CharKind) :
    ∃ f, f ∈ tableSpecs s ∧ f.charKind = c := by
  cases s <;> cases c <;> simp only [tableSpecs, FacetSpec.charKind] <;> decide


/-! ## [locale.category]/6–7: conventions for facet declarations -/

/-- [locale.category]/6: the provided members of `num_get<charT>` and
`num_put<charT>` call `use_facet<F>(l)` only for `F` being `numpunct<charT>`
and `ctype<charT>`, where `l` is the locale returned by `getloc()` on the
`ios_base&` argument. -/
def numericFacetUses (c : CharKind) : List FacetType := [.numpunct c, .ctype c]

/-- [locale.category]/6: the accesses of a numeric facet member to facets
of the imbued locale. -/
structure NumericFacetAccess where
  /-- The facet types whose facets are obtained with `use_facet`. -/
  used : List FacetType
  /-- Every facet used is one of the two permitted ones. -/
  used_subset : ∀ f ∈ used, ∃ c : CharKind, f ∈ numericFacetUses c
  deriving Repr

/-- [locale.category]/7: the conventions for template parameter names in
facet declarations of this Clause. -/
inductive FacetTemplateParameter where
  /-- `InputIterator`: the set of all specializations on types meeting the
  Cpp17InputIterator requirements ([iterator.requirements]). -/
  | inputIterator
  /-- `OutputIterator`: types meeting the Cpp17OutputIterator requirements. -/
  | outputIterator
  /-- `C`: `char`, `wchar_t` and the implementation-defined character
  container types that iostreams templates can be instantiated for. -/
  | characterContainer
  /-- `International`: all specializations on a `bool` parameter. -/
  | international
  deriving Repr, DecidableEq, Inhabited

/-- [locale.category]/7 (footnote: implementation-defined): the character
container types ([defns.character.container]) beyond `char` and `wchar_t`
that iostream components can be instantiated on. -/
structure CharacterContainerTypes where
  /-- The implementation-defined additional character container types. -/
  extra : List String
  deriving Repr, DecidableEq, Inhabited

/-- [locale.category]/7: the set of types denoted by a template parameter
named `C`: `char`, `wchar_t` and the implementation-defined character
container types. -/
def CharacterContainerTypes.denotedBy (χ : CharacterContainerTypes) : List String :=
  ["char", "wchar_t"] ++ χ.extra

/-- [locale.category]/7: the template parameter names of the facet templates
in this Clause and the sets they denote. -/
def facetParameterConventions : List (String × FacetTemplateParameter) :=
  [("InputIterator", .inputIterator), ("OutputIterator", .outputIterator),
   ("C", .characterContainer), ("International", .international)]

end CppStd.Text.Part01

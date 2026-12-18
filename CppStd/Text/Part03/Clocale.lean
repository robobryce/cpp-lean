import CppStd.Core

/-!
# [c.locales] C library locales

Draft: `source/text.tex`, subclauses [c.locales], [clocale.syn],
[clocale.data.races].

The header `<clocale>` is delegated to the C standard library
([clocale.syn]/1); its entities are parameters here, with the signatures the
synopsis gives them. The data-race rule ([clocale.data.races]/1) and its
table are formalized in full.
-/

namespace CppStd.Text.Part03

/-! ## [clocale.syn] Header `<clocale>` synopsis -/

/-- [clocale.syn]/1: the C standard library header `<locale.h>`, whose
contents and meaning `<clocale>` shares. Every entity is a parameter of the
implementation; the field types follow the synopsis. -/
structure LocaleH where
  /-- The C type `int` to which the `LC_*` macros expand. -/
  Category : Type
  /-- The C type `struct lconv`. -/
  Lconv : Type
  /-- The implementation's set of locale states; `setlocale` changes it and
  the functions of Table [setlocale.data.races] read it. -/
  LocaleState : Type
  /-- `char* setlocale(int category, const char* locale);` — `none` is a
  null pointer. -/
  setlocale : Category → Option (List Char) → LocaleState → LocaleState
  /-- `lconv* localeconv();` -/
  localeconv : LocaleState → Lconv
  /-- `LC_ALL` (macro, "see below" in the synopsis: defined by the C
  standard library). -/
  LC_ALL : Category
  /-- `LC_COLLATE`. -/
  LC_COLLATE : Category
  /-- `LC_CTYPE`. -/
  LC_CTYPE : Category
  /-- `LC_MONETARY`. -/
  LC_MONETARY : Category
  /-- `LC_NUMERIC`. -/
  LC_NUMERIC : Category
  /-- `LC_TIME`. -/
  LC_TIME : Category
  /-- `NULL`: see [support.types.nullptr]. -/
  null : Category → Prop

instance : Inhabited LocaleH where
  default :=
    { Category := Unit, Lconv := Unit, LocaleState := Unit, setlocale := fun _ _ s => s,
      localeconv := fun _ => (), LC_ALL := (), LC_COLLATE := (), LC_CTYPE := (),
      LC_MONETARY := (), LC_NUMERIC := (), LC_TIME := (), null := fun _ => True }

/-! ## [clocale.data.races] Data races -/

/-- The C library functions named in Table [setlocale.data.races], plus
`tcode{setlocale}` itself. -/
inductive CRaceFn where
  /-- `setlocale` -/
  | setlocale
  /-- Table [setlocale.data.races], row 1. -/
  | fprintf | isprint | iswdigit | localeconv | tolower
  /-- Row 2. -/
  | fscanf | ispunct | iswgraph | mblen | toupper
  /-- Row 3. -/
  | isalnum | isspace | iswlower | mbstowcs | towlower
  /-- Row 4. -/
  | isalpha | isupper | iswprint | mbtowc | towupper
  /-- Row 5. -/
  | isblank | iswalnum | iswpunct | strcoll | wcscoll
  /-- Row 6. -/
  | iscntrl | iswalpha | iswspace | wcstod | strerror
  /-- Row 7. -/
  | isdigit | iswblank | iswupper | wcstombs | strtod
  /-- Row 8. -/
  | isgraph | iswcntrl | iswxdigit | wcsxfrm | strxfrm
  /-- Row 9. -/
  | islower | iswctype | isxdigit | wctomb
  deriving Repr, DecidableEq, Inhabited

/-- Table [setlocale.data.races] "Potential `setlocale` data races": the 45
functions, in the table's row-major order. -/
def setlocaleDataRaces : List CRaceFn :=
  [ .fprintf,     .isprint,     .iswdigit,    .localeconv,  .tolower,
    .fscanf,      .ispunct,    .iswgraph,    .mblen,       .toupper,
    .isalnum,     .isspace,     .iswlower,    .mbstowcs,    .towlower,
    .isalpha,     .isupper,     .iswprint,    .mbtowc,      .towupper,
    .isblank,     .iswalnum,    .iswpunct,    .setlocale,   .wcscoll,
    .iscntrl,     .iswalpha,    .iswspace,    .strcoll,     .wcstod,
    .isdigit,     .iswblank,    .iswupper,    .strerror,    .wcstombs,
    .isgraph,     .iswcntrl,    .iswxdigit,   .strtod,      .wcsxfrm,
    .islower,     .iswctype,    .isxdigit,    .strxfrm,     .wctomb ]

/-- The table has 45 rows and no duplicates. -/
theorem setlocaleDataRaces_length : setlocaleDataRaces.length = 45 := by decide
theorem setlocaleDataRaces_nodup : setlocaleDataRaces.Nodup := by decide

/-- [clocale.data.races]/1: calls to `setlocale` *may introduce a data race*
([res.on.data.races]) with other calls to `setlocale` or with calls to the
functions listed in Table [setlocale.data.races]. -/
def mayIntroduceDataRace (f g : CRaceFn) : Prop :=
  (f = .setlocale ∧ (g = .setlocale ∨ g ∈ setlocaleDataRaces)) ∨
  (g = .setlocale ∧ (f = .setlocale ∨ f ∈ setlocaleDataRaces))

/-- The relation is symmetric. -/
theorem mayIntroduceDataRace_symm {f g : CRaceFn} (h : mayIntroduceDataRace f g) :
    mayIntroduceDataRace g f := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- `setlocale` races with every function of the table and with itself. -/
theorem setlocale_races_table (g : CRaceFn) (h : g ∈ setlocaleDataRaces) :
    mayIntroduceDataRace .setlocale g := Or.inl ⟨rfl, Or.inr h⟩

/-- If a pair may race, one of the two calls is `setlocale` and the other
is `setlocale` or listed in the table. -/
theorem mayIntroduceDataRace_of_mem {f g : CRaceFn}
    (h : mayIntroduceDataRace f g) :
    f = .setlocale ∨ f ∈ setlocaleDataRaces ∨ g = .setlocale ∨ g ∈ setlocaleDataRaces := by
  rcases h with ⟨hf, hg⟩ | ⟨hg, hf⟩
  · exact Or.inl hf
  · rcases hf with hf | hf
    · exact Or.inr (Or.inr (Or.inl hg))
    · exact Or.inr (Or.inl hf)

/-- A call of a C library function against the locale state. -/
inductive AccessKind where
  /-- May modify the locale state (`setlocale`). -/
  | writes
  /-- Reads the locale state (Table [setlocale.data.races]). -/
  | reads
  /-- Neither. -/
  | pure
  deriving Repr, DecidableEq

/-- How a function of this header uses the locale state. -/
def accessKind (f : CRaceFn) : AccessKind :=
  if f = .setlocale then .writes
  else if setlocaleDataRaces.contains f then .reads
  else .pure

theorem accessKind_setlocale : accessKind .setlocale = .writes := by decide

theorem accessKind_of_mem {f : CRaceFn} (h : f ∈ setlocaleDataRaces)
    (hne : f ≠ .setlocale) : accessKind f = .reads := by
  simp [accessKind, hne, h]

/-- [res.on.data.races] reading of [clocale.data.races]/1: a program is
synchronized when no two calls that may run concurrently may introduce a data
race. -/
structure SynchronizationRequirement (concurrent : CRaceFn → CRaceFn → Prop) where
  /-- No two calls that may run concurrently may race unsynchronized. -/
  no_race : ∀ f g, concurrent f g → mayIntroduceDataRace f g → False

/-- A program in which `setlocale` is never concurrent with any function that
reads or writes the locale state. -/
def noConcurrentSetlocale (concurrent : CRaceFn → CRaceFn → Prop) : Prop :=
  ∀ g, concurrent .setlocale g → accessKind g = .pure

/-- A program in which `setlocale` is never concurrent with a function listed
in Table [setlocale.data.races] (nor with itself) satisfies
[res.on.data.races]; concurrency is assumed symmetric. -/
theorem synchronizationRequirement_of_noConcurrentSetlocale
    {concurrent : CRaceFn → CRaceFn → Prop}
    (hsymm : ∀ f g, concurrent f g → concurrent g f)
    (h : noConcurrentSetlocale concurrent) :
    SynchronizationRequirement concurrent := by
  refine ⟨fun f g hc hr => ?_⟩
  unfold noConcurrentSetlocale at h
  rcases hr with ⟨hf, hg⟩ | ⟨hg, hf⟩
  · subst hf
    have h1 : accessKind g = .pure := h g hc
    rcases hg with hg | hg
    · subst hg; rw [accessKind_setlocale] at h1; cases h1
    · rw [accessKind_of_mem hg (fun e => by rw [e, accessKind_setlocale] at h1; cases h1)] at h1
      cases h1
  · subst hg
    have h1 : accessKind f = .pure := h f (hsymm _ _ hc)
    rcases hf with hf | hf
    · subst hf; rw [accessKind_setlocale] at h1; cases h1
    · rw [accessKind_of_mem hf (fun e => by rw [e, accessKind_setlocale] at h1; cases h1)] at h1
      cases h1

end CppStd.Text.Part03

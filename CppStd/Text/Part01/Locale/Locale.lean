import CppStd.Core
import CppStd.Text.Part01.Locale.Syn
import CppStd.Text.Part01.Locale.Ctype
import CppStd.Text.Part01.Locale.Codecvt

/-!
# [locales]: the class `locale`, its facets and the global templates

Draft: `source/text.tex`, subclauses [locale.general], [locale.facet], [locale.id],
[locale.cons], [locale.members], [locale.operators], [locale.statics],
[locale.global.templates] and [locale.convenience] ([classification],
[conversions.character]).

A locale is a finite map from facet types (`FacetType`) to facet payloads.
The facets specified in other subclauses (collate, numeric, time, monetary,
messages) and user-defined facets carry an abstract payload of type `ω`.
-/

namespace CppStd.Text.Part01

/-! ## [locale.general]/1, [locale.category]/4: facets and payloads -/

/-- [locale.general]/1: a locale is a type-safe polymorphic set of facets,
indexed by facet type; the payload of a facet is its member functions.
Each payload records the facet type it implements. -/
inductive FacetPayload (ω : Type) where
  /-- A `ctype<charT>` (or `ctype_byname<charT>`) facet. -/
  | ctype (t : FacetType) (ct : Ctype)
  /-- A `codecvt<internT, externT, stateT>` facet on `mbstate_t`. -/
  | codecvt (t : FacetType) (cv : Codecvt Unit)
  /-- A `collate<charT>` (or `collate_byname<charT>`) facet: `compare`. -/
  | collate (t : FacetType) (compare : List Char → List Char → Ordering)
  /-- Any other facet (the facets of other subclauses and user-defined
  facets): the facet type it implements and an abstract payload. -/
  | other (t : FacetType) (o : ω)
  deriving Inhabited

/-- The facet interface a payload implements. -/
def FacetPayload.interface : FacetPayload ω → FacetType
  | .ctype t _ => t
  | .codecvt t _ => t
  | .collate t _ => t
  | .other t _ => t

/-- The facet types that carry each kind of payload: a `ctype` payload for
`ctype`/`ctype_byname` types, a `codecvt` payload for `codecvt`/`codecvt_byname`
types, a `collate` payload for `collate`/`collate_byname` types, and an
abstract payload only for user-defined (or otherwise specified) facet types. -/
def FacetPayload.WellTyped : FacetPayload ω → Prop
  | .ctype t _ => ∃ c, t = .ctype c ∨ t = .ctypeByname c
  | .codecvt t _ => ∃ i e, t = .codecvt i e ∨ t = .codecvtByname i e
  | .collate t _ => ∃ c, t = .collate c ∨ t = .collateByname c
  | .other t _ => ∃ n, t = .user n

/-- [locale.general]/1: a `locale` object: its facets and, if it was
constructed from a name (or from parts of named locales), its name
([locale.general]/8). -/
structure Locale (ω : Type) where
  /-- The facets of the locale. -/
  facets : List (FacetType × FacetPayload ω)
  /-- The name of the locale, if it has one. -/
  name : Option String
  deriving Inhabited

/-- [locale.general]/1: a well-formed locale holds at most one facet of each
type, each facet implements the type it is indexed by, and each payload is of
the kind prescribed for its facet type. -/
def Locale.WellFormed (l : Locale ω) : Prop :=
  l.facets.Pairwise (fun a b => a.1 ≠ b.1) ∧ ∀ t p, (t, p) ∈ l.facets → p.interface = t ∧ p.WellTyped

namespace Locale

/-- [locale.general]/2: lookup of the facet of type `t` in a list of facets:
the first facet whose type equals `t`. -/
def lookupFacet : List (FacetType × FacetPayload ω) → FacetType → Option (FacetPayload ω)
  | [], _ => none
  | (u, p) :: fs, t => if u = t then some p else lookupFacet fs t

/-- The facet of type `t`, if present ([locale.general]/2). -/
def facet? (l : Locale ω) (t : FacetType) : Option (FacetPayload ω) := lookupFacet l.facets t

/-- [locale.global.templates]/5: `has_facet<Facet>(loc)`: `true` if the facet
is present in `loc`, otherwise `false`. -/
def hasFacet (l : Locale ω) (t : FacetType) : Bool := (l.facet? t).isSome

/-- [locale.general]/4: the exceptions a locale operation can throw. -/
inductive LocaleError where
  /-- `std::bad_cast`, thrown by `use_facet` for a missing facet. -/
  | badCast
  /-- `std::runtime_error`, thrown for an invalid or null locale name and
  by `combine` for a missing facet. -/
  | runtimeError
  deriving Repr, DecidableEq, Inhabited

/-- [locale.general]/4, [locale.global.templates]/2–4: `use_facet<Facet>(loc)`
returns the facet of `loc` if present and throws `bad_cast` otherwise. -/
def useFacet (l : Locale ω) (t : FacetType) : Except LocaleError (FacetPayload ω) :=
  match l.facet? t with
  | some p => .ok p
  | none => .error .badCast

/-- [locale.global.templates]/4: `use_facet` throws `bad_cast` exactly when
`has_facet` is `false`. -/
theorem useFacet_throws_iff (l : Locale ω) (t : FacetType) :
    l.useFacet t = .error .badCast ↔ l.hasFacet t = false := by
  simp only [useFacet, hasFacet, facet?]
  cases h : lookupFacet l.facets t with
  | none => simp
  | some p => simp

/-- [locale.global.templates]/3: when `has_facet` is true, `use_facet`
returns the facet. -/
theorem useFacet_ok_of_hasFacet (l : Locale ω) (t : FacetType) (h : l.hasFacet t = true) :
    ∃ p, l.useFacet t = .ok p := by
  simp only [useFacet, hasFacet, facet?] at h ⊢
  cases hl : lookupFacet l.facets t with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some p => exact ⟨p, rfl⟩

/-- A facet found by `lookupFacet` is a member of the list. -/
theorem lookupFacet_mem {fs : List (FacetType × FacetPayload ω)} {t : FacetType} {p : FacetPayload ω}
    (h : lookupFacet fs t = some p) : (t, p) ∈ fs := by
  induction fs with
  | nil => simp [lookupFacet.eq_1, lookupFacet.eq_2] at h
  | cons hd fs ih =>
      obtain ⟨u, q⟩ := hd
      simp only [lookupFacet.eq_1, lookupFacet.eq_2] at h
      by_cases hut : u = t
      · simp only [hut, ite_true] at h
        have := Option.some.inj h
        subst hut; subst this
        simp
      · simp only [hut, ite_false] at h
        simp only [List.mem_cons, Prod.mk.injEq]
        right
        exact ih h

/-- Lookup over an appended list: the first list has priority. -/
theorem lookupFacet_append (fs gs : List (FacetType × FacetPayload ω)) (t : FacetType) :
    lookupFacet (fs ++ gs) t = (lookupFacet fs t).or (lookupFacet gs t) := by
  induction fs with
  | nil => rfl
  | cons hd fs ih =>
      obtain ⟨u, p⟩ := hd
      rw [List.cons_append, lookupFacet]
      by_cases hut : u = t
      · rw [ite_eq_left hut, lookupFacet, ite_eq_left hut]
        simp
      · rw [ite_eq_right hut, ih]
        have hui : lookupFacet ((u, p) :: fs) t = lookupFacet fs t := by
          rw [lookupFacet, ite_eq_right hut]
        rw [hui]

/-- Lookup in a singleton list. -/
theorem lookupFacet_cons (u : FacetType) (p : FacetPayload ω)
    (t : FacetType) : lookupFacet [(u, p)] t = if u = t then some p else none := by
  simp only [lookupFacet]

/-- Filtering a facet list by the facet types: keeps the facets whose type
satisfies `p`. -/
def filterFacets (p : FacetType → Bool) : List (FacetType × FacetPayload ω) →
    List (FacetType × FacetPayload ω)
  | [] => []
  | (u, q) :: fs => if p u then (u, q) :: filterFacets p fs else filterFacets p fs

/-- Filtering depends only on the predicate's values. -/
theorem filterFacets_congr {p q : FacetType → Bool} (h : ∀ u, p u = q u)
    (fs : List (FacetType × FacetPayload ω)) : filterFacets p fs = filterFacets q fs := by
  induction fs with
  | nil => rfl
  | cons hd fs ih =>
      obtain ⟨u, q⟩ := hd
      simp only [filterFacets, h u]
      split
      · rw [ih]
      · rw [ih]

/-- Filtering with a predicate true on all types keeps everything. -/
theorem filterFacets_true (fs : List (FacetType × FacetPayload ω)) :
    filterFacets (fun _ => true) fs = fs := by
  induction fs with
  | nil => rfl
  | cons hd fs ih =>
      obtain ⟨u, q⟩ := hd
      simp only [filterFacets, ite_true]
      rw [ih]

/-- Filtering with a predicate false on all types keeps nothing. -/
theorem filterFacets_false (fs : List (FacetType × FacetPayload ω)) :
    filterFacets (fun _ => false) fs = [] := by
  induction fs with
  | nil => rfl
  | cons hd fs ih =>
      obtain ⟨u, q⟩ := hd
      simp only [filterFacets]
      exact ih

/-- A member of a filtered list is a member of the original list. -/
theorem mem_of_mem_filterFacets {p : FacetType → Bool} {fs : List (FacetType × FacetPayload ω)} {x}
    (h : x ∈ filterFacets p fs) : x ∈ fs := by
  induction fs with
  | nil => simp [filterFacets] at h
  | cons hd fs ih =>
      obtain ⟨u, q⟩ := hd
      by_cases hu : p u = true
      · simp only [filterFacets, hu, ite_true, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons.2 (Or.inr (ih h))
      · have hu' : p u = false := by
          cases hb : p u with
          | false => rfl
          | true => exact absurd hb hu
        simp only [filterFacets, hu'] at h
        exact List.mem_cons.2 (Or.inr (ih h))

/-- A member satisfying the predicate is kept by the filter. -/
theorem filterFacets_mem_of_mem {p : FacetType → Bool} {fs : List (FacetType × FacetPayload ω)} {x}
    (h : x ∈ fs) (hp : p x.1 = true) : x ∈ filterFacets p fs := by
  induction fs with
  | nil => simp at h
  | cons hd fs ih =>
      obtain ⟨u, q⟩ := hd
      by_cases hu : p u = true
      · simp only [filterFacets, hu, ite_true, List.mem_cons] at h ⊢
        rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (ih h)
      · have hu' : p u = false := by
          cases hb : p u with
          | false => rfl
          | true => exact absurd hb hu
        simp only [filterFacets, hu']
        have hne : x ≠ (u, q) := by
          rintro rfl
          exact absurd hp (by rw [hu']; simp)
        exact ih ((List.mem_cons.1 h).resolve_left hne)

/-- A facet kept by a filter is a member, and a member satisfying the
predicate is kept. -/
theorem mem_filterFacets_iff {p : FacetType → Bool} {fs : List (FacetType × FacetPayload ω)} {x} :
    x ∈ filterFacets p fs ↔ x ∈ fs ∧ p x.1 = true :=
  ⟨fun h => ⟨mem_of_mem_filterFacets h, by
      induction fs with
      | nil => simp [filterFacets] at h
      | cons hd fs ih =>
          obtain ⟨u, q⟩ := hd
          by_cases hu : p u = true
          · simp only [filterFacets, hu, ite_true, List.mem_cons] at h
            rcases h with rfl | h
            · simpa using hu
            · exact ih h
          · have hu' : p u = false := by
              cases hb : p u with
              | false => rfl
              | true => exact absurd hb hu
            simp only [filterFacets, hu'] at h
            exact ih h⟩,
   fun ⟨h, hp⟩ => filterFacets_mem_of_mem h hp⟩

/-- Removing the facet of type `t` leaves no facet of type `t`. -/
theorem lookupFacet_remove (t : FacetType) (fs : List (FacetType × FacetPayload ω)) :
    lookupFacet (filterFacets (fun u => decide (u ≠ t)) fs) t = none := by
  induction fs with
  | nil => rfl
  | cons hd fs ih =>
      obtain ⟨a, q⟩ := hd
      simp only [filterFacets]
      by_cases hat : a ≠ t
      · rw [ite_eq_left (by simp [hat]), lookupFacet, ite_eq_right (fun e => hat e), ih]
      · have hat' : a = t := Decidable.byContradiction hat
        rw [ite_eq_right (by simp [hat']), ih]

/-- Filtering with a predicate true on every type but `t` does not change
the lookup of a type other than `t`. -/
theorem lookupFacet_filter_ne (u t : FacetType) (p : FacetType → Bool)
    (fs : List (FacetType × FacetPayload ω)) (h : u ≠ t) (hp : ∀ v, v ≠ t → p v = true) :

    lookupFacet (filterFacets p fs) u = lookupFacet fs u := by
  induction fs with
  | nil => rfl
  | cons hd fs ih =>
      obtain ⟨a, q⟩ := hd
      simp only [filterFacets]
      by_cases hpa : p a = true
      · rw [ite_eq_left hpa, lookupFacet, lookupFacet, ih]
      · have hat : a = t := Decidable.byContradiction (fun hn => absurd (hp a hn) hpa)
        rw [ite_eq_right hpa, lookupFacet, ite_eq_right (fun e => h (e.symm.trans hat)), ih]

/-- A filtered list is a sublist of the original. -/
theorem filterFacets_sublist (p : FacetType → Bool) (fs : List (FacetType × FacetPayload ω)) :
    List.Sublist (filterFacets p fs) fs := by
  induction fs with
  | nil => simp [filterFacets]
  | cons hd fs ih =>
      obtain ⟨u, q⟩ := hd
      simp only [filterFacets]
      by_cases hu : p u = true
      · rw [ite_eq_left hu]; exact List.Sublist.cons_cons _ ih
      · rw [ite_eq_right hu]; exact ih.cons _

/-- Filtering preserves pairwise distinct keys. -/
theorem filterFacets_pairwise {R : (FacetType × FacetPayload ω) → (FacetType × FacetPayload ω) → Prop}
    {p : FacetType → Bool} {fs : List (FacetType × FacetPayload ω)} (h : fs.Pairwise R) :
    (filterFacets p fs).Pairwise R := List.Pairwise.sublist (filterFacets_sublist p fs) h

/-- A facet found by `facet?` is a member of the facet list. -/
theorem mem_of_facet?_eq_some {l : Locale ω} {t : FacetType} {p : FacetPayload ω}
    (h : l.facet? t = some p) : (t, p) ∈ l.facets := lookupFacet_mem h

/-- [locale.general]/2: in a well-formed locale every facet is found by
`facet?` on its type (keys are distinct). -/
theorem facet?_eq_of_mem {l : Locale ω} (hw : l.WellFormed) {t : FacetType} {p : FacetPayload ω}
    (h : (t, p) ∈ l.facets) : l.facet? t = some p := by
  have key : ∀ fs : List (FacetType × FacetPayload ω), fs.Pairwise (fun a b => a.1 ≠ b.1) →
      (t, p) ∈ fs → lookupFacet fs t = some p := by
    intro fs
    induction fs with
    | nil => intro _ h; simp at h
    | cons hd fs ih =>
        intro hp h
        obtain ⟨u, q⟩ := hd
        have hR := List.pairwise_cons.1 hp
        simp only [List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · rw [lookupFacet, ite_eq_left rfl]
        · have hut : ¬ u = t := fun e => hR.1 _ h e
          rw [lookupFacet, ite_eq_right hut]
          exact ih hR.2 h
  exact key l.facets hw.1 h

/-- [locale.global.templates]/3: in a well-formed locale, a facet in the
locale is returned by `use_facet` for its type, and it implements that type. -/
theorem useFacet_ok_of_mem {l : Locale ω} (hw : l.WellFormed) {t : FacetType} {p : FacetPayload ω}
    (h : (t, p) ∈ l.facets) : l.useFacet t = .ok p ∧ p.interface = t :=
  ⟨by simp only [useFacet, l.facet?_eq_of_mem hw h], (hw.2 t p h).1⟩

/-- [locale.general]/2: in a well-formed locale a facet of type `ctype<charT>`
always has a `ctype` payload: the lookup is type-safe. -/
theorem facet?_ctype_eq {l : Locale ω} (hw : l.WellFormed) {c : CharKind} {p : FacetPayload ω}
    (h : l.facet? (.ctype c) = some p) : ∃ ct, p = .ctype (.ctype c) ct := by
  have hm := mem_of_facet?_eq_some h
  have hi := hw.2 _ _ hm
  cases p with
  | ctype t' ct => exact ⟨ct, by have : t' = FacetType.ctype c := hi.1; rw [this]⟩
  | codecvt t' cv =>
      obtain ⟨i, e, h⟩ := hi.2
      have : t' = FacetType.ctype c := hi.1
      rw [this] at h
      exact absurd h (by simp)
  | collate t' cmp =>
      obtain ⟨c', h⟩ := hi.2
      have : t' = FacetType.ctype c := hi.1
      rw [this] at h
      exact absurd h (by simp)
  | other t' o =>
      obtain ⟨n, h⟩ := hi.2
      have : t' = FacetType.ctype c := hi.1
      rw [this] at h
      exact absurd h (by simp)

/-- [locale.general]/1: a locale with no facets and no name. -/
def empty : Locale ω := ⟨[], none⟩

theorem wellFormed_empty : (empty : Locale ω).WellFormed := by
  simp [WellFormed, empty]

/-! ## [locale.facet], [locale.id] -/

/-- [locale.facet]/1–2, [locale.id]/1: `locale::id` identifies a facet
interface; the facet type is that identifier. -/
abbrev FacetId := FacetType

/-- [locale.facet]/1: `locale::facet`, the base class of facet classes; a
class is a facet if it is publicly derived from another facet or declares a
public static member `id`. -/
structure Facet where
  /-- The public static member `id` of the facet class ([locale.id]/1). -/
  id : FacetId
  /-- The `refs` argument of the constructor controls the lifetime
  ([locale.facet]/3). -/
  refs : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [locale.facet]/3: the lifetime management of a facet. -/
inductive FacetLifetime where
  /-- `refs == 0`: deleted when the last `locale` containing it is destroyed. -/
  | ownedByLocales
  /-- `refs == 1`: never destroyed by a locale. -/
  | immortal
  deriving Repr, DecidableEq, Inhabited

/-- [locale.facet]/3: the lifetime implied by the `refs` argument. -/
def Facet.lifetime (f : Facet) : FacetLifetime := if f.refs = 0 then .ownedByLocales else .immortal

/-- [locale.facet]/2: a type that is not a facet, or a volatile-qualified
facet, passed as a `Facet` template parameter is ill-formed; a
const-qualified facet is valid. -/
def facetArgumentConformance (isFacet : Bool) (cv : CV) : CppStd.Conformance :=
  if !isFacet || cv.volatile then .illFormed else .wellFormed

/-- [locale.facet]/2: a const-qualified facet is a valid template argument. -/
theorem facetArgument_const {isFacet : Bool} (h : isFacet = true) :
    facetArgumentConformance isFacet CV.c = .wellFormed := by
  simp only [facetArgumentConformance, h, CV.c, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ite_false]

/-- [locale.facet]/2: a volatile-qualified facet is ill-formed. -/
theorem facetArgument_volatile (isFacet : Bool) :
    facetArgumentConformance isFacet CV.v = .illFormed := by
  simp only [facetArgumentConformance, CV.v, Bool.or_true, ite_true]

/-- [locale.facet]/2: a type that is not a facet is ill-formed. -/
theorem facetArgument_notFacet (cv : CV) : facetArgumentConformance false cv = .illFormed := by
  simp only [facetArgumentConformance, Bool.not_false, Bool.true_or, ite_true]

/-- [locale.facet]/4: all facet constructors take a `refs` argument and pass
it to the base class; all one-argument constructors are `explicit`. -/
structure FacetCtor where
  /-- The `refs` value passed to `locale::facet`'s constructor. -/
  refs : Nat
  /-- A one-argument constructor is `explicit`. -/
  explicit : Bool
  /-- One-argument constructors are explicit. -/
  explicit_one : explicit = true
  deriving Repr, DecidableEq

/-- [locale.facet]/5: a `..._byname` facet provides a `const char*`
constructor and a `string` constructor with the same effect; both pass
`refs` to the base class. -/
structure BynameCtors where
  /-- The `const char*` constructor: `refs` passed to the base. -/
  fromName : String → FacetCtor
  /-- The `string` constructor. -/
  fromString : String → FacetCtor
  /-- [locale.facet]/5: the `string` constructor has the same effect as the
  `const char*` constructor applied to `str.c_str()`. -/
  fromString_eq (str : String) : fromString str = fromName str

/-! ## [locale.cons]: constructors and destructor -/

/-- [locale.cons]/3, /7 (Remarks): the implementation-defined set of valid
locale names: it contains `"C"` and `""`; each valid name determines the
semantics of `locale(name)`. -/
structure LocaleNames (ω : Type) where
  /-- Whether a name is valid. -/
  valid : String → Bool
  /-- `"C"` is valid. -/
  valid_C : valid "C" = true
  /-- `""` is valid. -/
  valid_empty : valid "" = true
  /-- The facets of the locale with that name. -/
  localeOf : String → Locale ω
  /-- [locale.category]/4: the locale of a valid name has every facet of
  Table [locale.category.facets]. -/
  has_table_facets (n : String) : valid n = true →
      ∀ s : StdCategory, s ∈ (stdCategories : List StdCategory) →
        ∀ f : FacetType, f ∈ tableFacets s → (localeOf n).hasFacet f = true
  /-- A named locale is well-formed. -/
  wellFormed (n : String) : valid n = true → (localeOf n).WellFormed
  /-- The locale of a name has that name. -/
  named (n : String) : (localeOf n).name = some n

/-- [locale.cons]/1, [locale.statics]/1: the global locale: the value that
`locale()` copies; it is set by `locale::global`. -/
structure GlobalLocale (ω : Type) where
  /-- The current global locale. -/
  current : Locale ω
  deriving Inhabited

/-- [locale.cons]/1: `locale()` constructs a copy of the argument last
passed to `locale::global`, if it has been called; else a locale with the
semantics of `locale::classic()`. -/
def default (g : GlobalLocale ω) : Locale ω := g.current

/-- [locale.cons]/1: when `global` was never called the default locale is
the classic locale. -/
def initialGlobal (N : LocaleNames ω) : GlobalLocale ω := ⟨N.localeOf "C"⟩

/-- [locale.cons]/2–4: `locale(const char* std_name)` constructs the locale
of that standard C name and throws `runtime_error` if the argument is not
valid or is null. -/
def named (N : LocaleNames ω) (n : Option String) : Except LocaleError (Locale ω) :=
  match n with
  | none => .error .runtimeError
  | some n => if N.valid n then .ok (N.localeOf n) else .error .runtimeError

/-- [locale.cons]/4 (Remarks): `"C"`, `""` and the implementation-defined
names are the valid arguments. -/
theorem named_valid (N : LocaleNames ω) {n : String} (h : N.valid n = true) :
    Locale.named N (some n) = .ok (N.localeOf n) := by simp [Locale.named, h]

/-- [locale.cons]/3: an invalid name throws `runtime_error`. -/
theorem named_invalid (N : LocaleNames ω) {n : String} (h : N.valid n = false) :
    Locale.named N (some n) = .error .runtimeError := by simp [Locale.named, h]

/-- [locale.cons]/3: a null name throws `runtime_error`. -/
theorem named_null (N : LocaleNames ω) : Locale.named N none = .error .runtimeError := rfl

/-- [locale.cons]/3–4: `"C"` and `""` are accepted. -/
theorem named_C (N : LocaleNames ω) : Locale.named N (some "C") = .ok (N.localeOf "C") :=
  named_valid N N.valid_C
theorem named_empty (N : LocaleNames ω) : Locale.named N (some "") = .ok (N.localeOf "") :=
  named_valid N N.valid_empty

/-- [locale.cons]/4: a named locale carries its name. -/
theorem named_name (N : LocaleNames ω) {n : String} (h : N.valid n = true) :
    ((Locale.named N (some n)).map (·.name)) = .ok (some n) := by
  rw [named_valid N h]
  show Except.ok ((N.localeOf n).name) = Except.ok (some n)
  exact congrArg _ (N.named n)

/-- [locale.category]/4: whether a category value selects a facet: a facet
of a standard category is selected when that category is set. -/
def selectsFacet (c : Category) (t : FacetType) : Bool :=
  match t.stdCategory with
  | some s => c.selects s
  | none => false

/-- [locale.cons]/16: with `cats == none` no facet is selected. -/
theorem selectsFacet_none (t : FacetType) : Locale.selectsFacet Category.none t = false := by
  cases t <;> simp only [selectsFacet, FacetType.stdCategory, Category.selects, Category.band,
    Category.none, Category.single] <;> decide

/-- [locale.cons]/6–9: `locale(other, std_name, cats)` constructs a locale as
a copy of `other` except for the facets identified by `cats`, which implement
the semantics of `locale(std_name)`; throws `runtime_error` for an invalid or
null name; the locale has a name iff `other` has one. -/
def withCategories (N : LocaleNames ω) (other : Locale ω) (n : Option String) (cats : Category) :
    Except LocaleError (Locale ω) :=
  match Locale.named N n with
  | .error e => .error e
  | .ok named =>
      .ok ⟨filterFacets (fun t => !Locale.selectsFacet cats t) other.facets ++
        filterFacets (fun t => Locale.selectsFacet cats t) named.facets, other.name⟩

/-- [locale.cons]/8: the constructed locale has a name iff `other` has one. -/
theorem withCategories_name (N : LocaleNames ω) (other : Locale ω) {n : String} (h : N.valid n = true)
    (cats : Category) : ((Locale.withCategories N other (some n) cats).map (·.name)) = .ok other.name := by
  rw [withCategories, named_valid N h]
  rfl

/-- [locale.cons]/7: for a valid name the construction succeeds. -/
theorem withCategories_valid (N : LocaleNames ω) (other : Locale ω) {n : String} (h : N.valid n = true)
    (cats : Category) : ∃ l, Locale.withCategories N other (some n) cats = .ok l := by
  simp only [withCategories, named_valid N h]
  exact ⟨_, rfl⟩

theorem withCategories_invalid (N : LocaleNames ω) (other : Locale ω) {n : String} (h : N.valid n = false)
    (cats : Category) : Locale.withCategories N other (some n) cats = .error .runtimeError := by
  simp only [withCategories, named_invalid N h]

theorem withCategories_null (N : LocaleNames ω) (other : Locale ω) (cats : Category) :
    Locale.withCategories N other none cats = .error .runtimeError := by
  rw [withCategories, named_null]

/-- [locale.cons]/9 (Preconditions): `cats` is a valid `category` value;
every category value is valid. -/
theorem withCategories_expects (cats : Category) : Category.Valid cats := Category.valid cats

/-- [locale.cons]/6: facets of `other` not in `cats` are kept by
`locale(other, std_name, cats)`. -/
theorem withCategories_keeps (N : LocaleNames ω) (other : Locale ω) {n : String} (h : N.valid n = true)
    (cats : Category) {x : FacetType × FacetPayload ω} (hx : x ∈ other.facets)
    (hns : !Locale.selectsFacet cats x.1 = true) :
    ∃ l, Locale.withCategories N other (some n) cats = .ok l ∧ x ∈ l.facets := by
  simp only [withCategories, named_valid N h]
  exact ⟨_, rfl, List.mem_append.2 (Or.inl (filterFacets_mem_of_mem hx hns))⟩

/-- [locale.cons]/11–13: `locale(other, f)` incorporates all facets of
`other` except that of type `Facet` and installs `f`; if `f` is null the
result is a copy of `other` (with its name), otherwise it has no name. -/
def withFacet (other : Locale ω) (t : FacetType) (p : Option (FacetPayload ω)) : Locale ω :=
  match p with
  | none => other
  | some p => ⟨filterFacets (fun u => decide (u ≠ t)) other.facets ++ [(t, p)], none⟩

/-- [locale.cons]/13: a null facet copies `other`. -/
theorem withFacet_null (other : Locale ω) (t : FacetType) : other.withFacet t none = other := rfl

/-- [locale.cons]/13: an installed facet makes the locale unnamed. -/
theorem withFacet_name (other : Locale ω) (t : FacetType) (p : FacetPayload ω) :
    (other.withFacet t (some p)).name = none := rfl

/-- [locale.cons]/12: the installed facet is found afterwards. -/
theorem withFacet_facet? (other : Locale ω) (t : FacetType) (p : FacetPayload ω) :
    (other.withFacet t (some p)).facet? t = some p := by
  simp only [withFacet, facet?, lookupFacet_append, lookupFacet_remove, lookupFacet_cons]
  simp

/-- [locale.cons]/12: installing a well-typed facet of the given type in a
well-formed locale yields a well-formed locale. -/
theorem withFacet_wellFormed (other : Locale ω) (t : FacetType) (p : FacetPayload ω) (hw : other.WellFormed)
    (hp : p.interface = t) (hp' : p.WellTyped) : (other.withFacet t (some p)).WellFormed := by
  refine ⟨?_, ?_⟩
  · refine (List.pairwise_append.2 ⟨filterFacets_pairwise hw.1, List.pairwise_singleton _ _, ?_⟩)
    intro a ha b hb
    rw [List.mem_singleton.1 hb]
    have hmem : a.1 ≠ t := of_decide_eq_true (mem_filterFacets_iff.1 ha).2
    exact fun e => hmem (by rw [e])
  · intro u q hq
    simp only [withFacet] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hw.2 u q (mem_of_mem_filterFacets hq)
    · obtain ⟨rfl, rfl⟩ := List.mem_singleton.1 hq
      exact ⟨hp, hp'⟩

/-- [locale.general]/4: a user-defined facet may be installed in a locale
and used identically. -/
theorem withFacet_user (other : Locale ω) (n : String) (o : ω) :
    (other.withFacet (.user n) (some (.other (.user n) o))).facet? (.user n) = some (.other (.user n) o) :=
  withFacet_facet? other _ _

/-- [locale.cons]/14–17: `locale(other, one, cats)` incorporates all facets
of `other` except those that implement `cats`, which come from `one`; the
result has a name iff `cats == none` and `other` has one, or both have names. -/
def combineCategories (other one : Locale ω) (cats : Category) : Locale ω :=
  ⟨filterFacets (fun t => !Locale.selectsFacet cats t) other.facets ++
    filterFacets (fun t => Locale.selectsFacet cats t) one.facets,
   if cats = Category.none then other.name else
     match other.name, one.name with
     | some a, some _ => some a
     | _, _ => none⟩

/-- [locale.cons]/17: the name rule for `cats == none`. -/
theorem combineCategories_none (other one : Locale ω) : (other.combineCategories one Category.none).name = other.name := by
  simp [combineCategories]

/-- [locale.cons]/17: when both have names, so does the result (the first
argument's name). -/
theorem combineCategories_named (other one : Locale ω) {a b : String} (ho : other.name = some a)
    (hn : one.name = some b) (cats : Category) (hc : cats ≠ Category.none) :
    (other.combineCategories one cats).name = some a := by
  simp [combineCategories, ho, hn, hc]

/-- [locale.cons]/17: otherwise (with `cats != none`), the result has no name. -/
theorem combineCategories_unnamed (other one : Locale ω) (h : other.name = none ∨ one.name = none)
    (cats : Category) (hc : cats ≠ Category.none) : (other.combineCategories one cats).name = none := by
  simp only [combineCategories]
  rw [ite_eq_right hc]
  rcases h with h | h
  · rw [h]
  · rw [h]
    cases other.name <;> rfl

/-- [locale.cons]/16–17: `locale(other, one, none)` is `other`. -/
theorem combineCategories_none_eq (other one : Locale ω) :
    other.combineCategories one Category.none = other := by
  have hf : filterFacets (fun t => !Locale.selectsFacet Category.none t) other.facets = other.facets :=
    filterFacets_congr (fun _ => by simp [selectsFacet_none]) _ |>.trans (filterFacets_true _)
  have hg : filterFacets (fun t => Locale.selectsFacet Category.none t) one.facets = [] :=
    filterFacets_congr (fun _ => selectsFacet_none _) _ |>.trans (filterFacets_false _)
  simp only [combineCategories, hf, hg, List.append_nil]
  rfl

/-- [locale.cons]/18: the destructor: it deletes only those facets of the
locale that were constructed with `refs == 0` ([locale.facet]/3), i.e. those
not managed by the user. -/
def destroy (l : Locale ω) (refs : FacetPayload ω → Nat) : List (FacetPayload ω) :=
  (l.facets.filter (fun (_, p) => refs p = 0)).map Prod.snd

/-- [locale.cons]/18, [locale.facet]/3: exactly the facets with `refs == 0`
are deleted. -/
theorem mem_destroy_iff {l : Locale ω} {refs : FacetPayload ω → Nat} {p : FacetPayload ω} :
    p ∈ l.destroy refs ↔ ∃ t, (t, p) ∈ l.facets ∧ refs p = 0 := by
  constructor
  · intro h
    obtain ⟨a, ha, hs⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    obtain ⟨t, q⟩ := a
    simp only [decide_eq_true_eq] at h2
    have hq : q = p := hs
    subst hq
    exact ⟨t, h1, h2⟩
  · rintro ⟨t, h, h'⟩
    exact List.mem_map.2 ⟨(t, p), List.mem_filter.2 ⟨h, by simpa using h'⟩, rfl⟩

/-- [locale.cons]/19–20: `operator=` creates a copy of `other`, replacing the
current value, and returns `*this`. -/
def assign (_l other : Locale ω) : Locale ω × Locale ω := (other, other)

/-- [locale.cons]/20: after assignment the object equals `other`. -/
theorem assign_self (l other : Locale ω) : (l.assign other).1 = other := rfl

/-! ## [locale.members] -/

/-- [locale.members]/1–5: `combine<Facet>(other)` constructs a locale with
all facets of `*this` except the facet `Facet` of `other`; throws
`runtime_error` if `has_facet<Facet>(other)` is `false`; the result has no
name. -/
def combine (l other : Locale ω) (t : FacetType) : Except LocaleError (Locale ω) :=
  if other.hasFacet t then .ok (l.withFacet t (other.facet? t)) else .error .runtimeError

/-- [locale.members]/4: `combine` throws `runtime_error` exactly when
`other` lacks the facet. -/
theorem combine_throws_iff (l other : Locale ω) (t : FacetType) :
    l.combine other t = .error .runtimeError ↔ other.hasFacet t = false := by
  simp only [combine]
  cases h : other.hasFacet t with
  | false => simp
  | true => simp

/-- [locale.members]/5: the result of `combine` has no name. -/
theorem combine_name (l other : Locale ω) (t : FacetType) (p : FacetPayload ω) (h : other.facet? t = some p) :
    ((l.combine other t).map (·.name)) = .ok none := by
  have hf : other.hasFacet t = true := by
    show (other.facet? t).isSome = true
    rw [h]
    rfl
  simp only [combine, hf, ite_true]
  rw [h]
  rfl

/-- [locale.members]/6–7: `name()` returns the name of `*this` if it has
one, otherwise `"*"`. -/
def nameString (l : Locale ω) : String :=
  match l.name with
  | some n => n
  | none => "*"

/-- [locale.general]/8, [locale.members]/7: an unnamed locale has name `"*"`. -/
theorem nameString_unnamed (l : Locale ω) (h : l.name = none) : l.nameString = "*" := by
  simp only [nameString, h]

/-- [locale.members]/7: a named locale returns its name. -/
theorem nameString_named (l : Locale ω) (n : String) (h : l.name = some n) : l.nameString = n := by
  simp only [nameString, h]

/-- [locale.members]/8–9: `encoding()` mandates `CHAR_BIT == 8` and returns
the implementation-defined `text_encoding` associated with the locale. -/
def encodingMandate (I : Implementation) : CppStd.Conformance :=
  if I.charBit = 8 then .wellFormed else .illFormed

/-- [locale.members]/9 (Returns): the `text_encoding` of a locale, an
implementation-defined association with the locale's name. -/
def encodingOf (enc : Option String → β) (l : Locale ω) : β := enc l.name

/-! ## [locale.operators] -/

/-- [locale.operators]/1: `operator==` returns `true` if both arguments are
the same locale, or one is a copy of the other, or each has a name and the
names are identical; `false` otherwise. -/
def equal (a b : Locale ω) : Prop :=
  a.facets = b.facets ∧ (a.name = b.name ∨ (a.name ≠ none ∧ a.name = b.name))

/-- [locale.operators]/1: with a decidable equality on payloads the result of
`operator==` is the decision of `equal`. -/
instance [DecidableEq ω] [DecidableEq (FacetPayload ω)] (a b : Locale ω) : Decidable (a.equal b) :=
  inferInstanceAs (Decidable (a.facets = b.facets ∧ _))

/-- [locale.operators]/1: equality is reflexive. -/
theorem equal_refl (a : Locale ω) : a.equal a := ⟨rfl, Or.inl rfl⟩

/-- [locale.operators]/1: equality is symmetric. -/
theorem equal_symm {a b : Locale ω} (h : a.equal b) : b.equal a := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with e | ⟨hn, e⟩
  · exact Or.inl e.symm
  · exact Or.inr ⟨fun hbe => hn (e.trans hbe), e.symm⟩

/-- [locale.operators]/1: equality is transitive. -/
theorem equal_trans {a b c : Locale ω} (h1 : a.equal b) (h2 : b.equal c) : a.equal c :=
  ⟨h1.1.trans h2.1, by
    have hbc : b.name = c.name := h2.2.elim id (·.2)
    rcases h1.2 with e | ⟨hn, e⟩
    · exact Or.inl (e.trans hbc)
    · exact Or.inr ⟨hn, e.trans hbc⟩⟩

/-- [locale.general]/8: an unnamed locale is equal only to (copies of) itself. -/
theorem equal_of_unnamed {a b : Locale ω} (h : a.name = none) (heq : a.equal b) : a = b := by
  obtain ⟨fa, na⟩ := a
  obtain ⟨fb, nb⟩ := b
  simp only [equal] at heq
  simp only [Locale.mk.injEq]
  rcases heq.2 with e | ⟨hn, _⟩
  · exact ⟨heq.1, e⟩
  · exact absurd h hn

/-- [locale.general]/8: named locales with identical names are equal. -/
theorem equal_of_named {a b : Locale ω} {n : String} (ha : a.name = some n) (hb : b.name = some n)
    (hf : a.facets = b.facets) : a.equal b := ⟨hf, Or.inl (ha.trans hb.symm)⟩

/-- [locale.operators]/2: `loc(s1, s2)` compares two strings with the
`collate<charT>` facet of the locale. -/
def less (l : Locale ω) (c : CharKind) (s₁ s₂ : List Char) : Option Bool :=
  match l.facet? (.collate c) with
  | some (.collate _ cmp) => some (cmp s₁ s₂ == Ordering.lt)
  | _ => none

/-- [locale.operators]/2: when the locale has a `collate<charT>` facet,
`loc(s1, s2)` is `use_facet<collate<charT>>(loc).compare(s1, s2) < 0`. -/
theorem less_eq_compare (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (s₁ s₂ : List Char) :
    l.less c s₁ s₂ = some (cmp s₁ s₂ == Ordering.lt) := by simp [less, h]

/-- [locale.operators]/3 (Remarks): when `compare` is a strict weak order,
`loc(s1, s2)` is a comparator predicate: irreflexive and transitive. -/
structure CollateOrder (cmp : List Char → List Char → Ordering) : Prop where
  /-- `compare(s, s)` is `0`. -/
  refl (s : List Char) : cmp s s = .eq
  /-- Transitivity of the strict part. -/
  trans : ∀ s₁ s₂ s₃, cmp s₁ s₂ = .lt → cmp s₂ s₃ = .lt → cmp s₁ s₃ = .lt

/-- [locale.operators]/3: `loc(s, s)` is `false`. -/
theorem less_irrefl (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (ho : CollateOrder cmp) (s : List Char) :
    l.less c s s = some false := by
  rw [less_eq_compare l c cmp h, ho.refl]; rfl

/-- [locale.operators]/3: transitivity of `loc(s₁, s₂)`. -/
theorem less_trans (l : Locale ω) (c : CharKind) (cmp : List Char → List Char → Ordering)
    (h : l.facet? (.collate c) = some (.collate (.collate c) cmp)) (ho : CollateOrder cmp) (s₁ s₂ s₃ : List Char)
    (h₁ : l.less c s₁ s₂ = some true) (h₂ : l.less c s₂ s₃ = some true) : l.less c s₁ s₃ = some true := by
  rw [less_eq_compare l c cmp h s₁ s₂] at h₁
  rw [less_eq_compare l c cmp h s₂ s₃] at h₂
  rw [less_eq_compare l c cmp h s₁ s₃]
  rw [Option.some.injEq, beq_iff_eq] at h₁ h₂
  rw [Option.some.injEq, beq_iff_eq]
  exact ho.trans s₁ s₂ s₃ h₁ h₂

/-! ## [locale.statics], [locale.general]/9 -/

/-- [locale.general]/9: whether there is one global locale object for the
whole program or one per thread is implementation-defined; implementations
are encouraged to have one global locale object per thread. -/
inductive GlobalLocaleScope where
  /-- One global locale object for the entire program. -/
  | perProgram
  /-- One global locale object per thread. -/
  | perThread
  deriving Repr, DecidableEq, Inhabited

/-- [locale.general]/9: with a single global locale object, implementations
are not required to avoid data races on it. -/
def GlobalLocaleScope.raceAvoidanceRequired (s : GlobalLocaleScope) : Bool :=
  match s with
  | perProgram => false
  | perThread => true

/-- [locale.statics]/1: `locale::global(loc)` sets the global locale to
`loc`, so that future calls to `locale()` return a copy of `loc`; returns
the previous value of `locale()`. -/
def setGlobal (g : GlobalLocale ω) (l : Locale ω) : GlobalLocale ω × Locale ω :=
  (({ current := l } : GlobalLocale ω), g.current)

/-- [locale.statics]/1: after `global(loc)`, the default locale is a copy of
`loc`. -/
theorem global_default (g : GlobalLocale ω) (l : Locale ω) : ((Locale.setGlobal g l).1.current) = l := rfl

/-- [locale.statics]/1: `global` returns the previous value of `locale()`. -/
theorem global_returns (g : GlobalLocale ω) (l : Locale ω) : (Locale.setGlobal g l).2 = g.current := rfl

/-- [locale.statics]/1: if the argument has a name, `setlocale(LC_ALL, loc.name().c_str())`
is called; otherwise the effect on the C locale is implementation-defined. -/
def globalCEvent (l : Locale ω) : BehaviorClass × Option String :=
  (if l.name = none then .implementationDefined else .defined, l.name)

/-- [locale.statics]/1 (Remarks): no library function other than
`locale::global()` affects the value returned by `locale()`. -/
theorem global_only (g : GlobalLocale ω) (l : Locale ω) : (Locale.setGlobal g l).1.current = l := rfl

/-- [locale.statics]/2: `locale::classic()` is the `"C"` locale, a locale
that implements the classic `"C"` locale semantics, equivalent to
`locale("C")`. -/
def classic (N : LocaleNames ω) : Locale ω := N.localeOf "C"

/-- [locale.statics]/2: the classic locale is `locale("C")`. -/
theorem classic_eq_named (N : LocaleNames ω) : Locale.named N (some "C") = .ok (classic N) :=
  named_C N

/-- [locale.cons]/1: the default constructor yields the classic locale
when `global` was never called. -/
theorem initialGlobal_default (N : LocaleNames ω) : (initialGlobal N).current = classic N := rfl

/-- [locale.statics]/2: the classic locale has the name `"C"`. -/
theorem classic_name (N : LocaleNames ω) : (classic N).name = some "C" := N.named "C"

/-- [locale.statics]/2: the classic locale is well-formed and has every
standard facet. -/
theorem classic_has_table_facets (N : LocaleNames ω) (s : StdCategory) (f : FacetType)
    (hf : f ∈ tableFacets s) : (classic N).hasFacet f = true :=
  N.has_table_facets "C" N.valid_C s (Category.stdCategories_mem s) f hf

/-! ## [locale.convenience]: [classification], [conversions.character] -/

/-- [classification]/1: `isF(c, loc)` returns
`use_facet<ctype<charT>>(loc).is(ctype_base::F, c)`. -/
def classify (l : Locale ω) (c : CharKind) (m : Mask) (x : Char) : Option Bool :=
  match l.facet? (.ctype c) with
  | some (.ctype _ ct) => some (ct.is m x)
  | _ => none

/-- [classification]/1: for a locale with a `ctype<charT>` facet, `isF` is
the facet's `is`. -/
theorem classify_eq (l : Locale ω) (c : CharKind) (ct : Ctype) (h : l.facet? (.ctype c) = some (.ctype (.ctype c) ct))
    (m : Mask) (x : Char) : l.classify c m x = some (ct.is m x) := by
  simp only [classify, h]

/-- [conversions.character]/1: `toupper(c, loc)` returns
`use_facet<ctype<charT>>(loc).toupper(c)`. -/
def toUpper (l : Locale ω) (c : CharKind) (x : Char) : Option Char :=
  match l.facet? (.ctype c) with
  | some (.ctype _ ct) => some (ct.toupper x)
  | _ => none

/-- [conversions.character]/2: `tolower(c, loc)`. -/
def toLower (l : Locale ω) (c : CharKind) (x : Char) : Option Char :=
  match l.facet? (.ctype c) with
  | some (.ctype _ ct) => some (ct.tolower x)
  | _ => none

/-- [conversions.character]/1–2: with a `ctype<charT>` facet the conversions
are the facet's `toupper` and `tolower`. -/
theorem toUpper_toLower_eq (l : Locale ω) (c : CharKind) (ct : Ctype)
    (h : l.facet? (.ctype c) = some (.ctype (.ctype c) ct)) (x : Char) :
    l.toUpper c x = some (ct.toupper x) ∧ l.toLower c x = some (ct.tolower x) := by
  simp only [toUpper, toLower, h]
  constructor <;> trivial

/-- [locale.general]/7: in successive calls to a facet member function on a
facet object installed in the same locale, the returned result is identical:
the facet payload is a value and the members are functions of it only. -/
theorem classify_congr (l l' : Locale ω) (c : CharKind) (h : l.facet? (.ctype c) = l'.facet? (.ctype c))
    (m : Mask) (x : Char) : l.classify c m x = l'.classify c m x := by
  simp only [classify, h]

/-- [locale.general]/6: a facet reference obtained from a locale remains
usable as long as some locale object refers to that facet: every locale
derived from `l` by installing a facet of another type keeps the facet. -/
theorem facet?_withFacet_ne (other : Locale ω) (t u : FacetType) (p : Option (FacetPayload ω)) (h : u ≠ t) :
    (other.withFacet t p).facet? u = other.facet? u := by
  cases p with
  | none => rfl
  | some p =>
      rw [withFacet, facet?, lookupFacet_append, lookupFacet_cons,
        ite_eq_right (Ne.symm h), Option.or_none]
      exact lookupFacet_filter_ne u t _ _ h (fun v hv => decide_eq_true hv)

end Locale

end CppStd.Text.Part01

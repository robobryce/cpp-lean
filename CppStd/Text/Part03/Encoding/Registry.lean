import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Text.Part03.Encoding.Id
import CppStd.Text.Part03.Encoding.CompName

/-!
# [text.encoding.general] General

The IANA Character Sets registry as seen by `std::text_encoding`
([text.encoding.general]/1–7).
-/

namespace CppStd.Text.Part03

open CppStd.Lex (basicCharset)

/-! ## Registered character encodings -/

/-- [text.encoding.general]/1: a *registered character encoding*: a
character encoding scheme in the IANA Character Sets registry. -/
structure RegisteredEncoding where
  /-- The `MIBenum` of the registry entry. -/
  mib : Int
  /-- The primary name: the name specified in the registry. -/
  primary : List Char
  /-- The aliases specified in the registry. -/
  ianaAliases : List (List Char)
  deriving Repr

/-- Every name of a registered encoding (primary name and registry aliases). -/
def RegisteredEncoding.names (e : RegisteredEncoding) : List (List Char) :=
  e.primary :: e.ianaAliases

/-- The registry: a set of registered character encodings. -/
abbrev Registry := List RegisteredEncoding

instance : Inhabited Registry := ⟨[]⟩

/-- [text.encoding.general]/2: the registered character encodings that are
*not* known: NATS-DANO (MIBenum 33) and NATS-DANO-ADD (MIBenum 34). -/
def isExcludedEncoding (e : RegisteredEncoding) : Bool :=
  e.mib = 33 || e.mib = 34

/-- [text.encoding.general]/2: the set of known registered character encodings
contains every registered character encoding except the excluded ones. -/
def Registry.known (R : Registry) : List RegisteredEncoding :=
  R.filter fun e => !isExcludedEncoding e

theorem mem_known {R : Registry} {e : RegisteredEncoding} (h : e ∈ R.known) :
    e ∈ R ∧ !isExcludedEncoding e := by
  simpa [Registry.known, List.mem_filter] using h

theorem known_of_mem {R : Registry} {e : RegisteredEncoding} (h : e ∈ R)
    (hx : !isExcludedEncoding e) : e ∈ R.known := by
  simp [Registry.known, List.mem_filter, h, hx]

/-- [text.encoding.general]/3: each known registered character encoding is
identified by an enumerator in `text_encoding::id`; the enumerator of an
encoding has the encoding's MIBenum as its value, and no other known encoding
shares it. -/
def Identifies (ident : RegisteredEncoding → Option Id) (R : Registry) : Prop :=
  (∀ e ∈ R.known, ∃ i, ident e = some i) ∧
  (∀ e, ident e = some (.other) ∨ ident e = some (.unknown) → False) ∧
  (∀ e i, ident e = some i → Id.toMIB i = e.mib) ∧
  (∀ e₁ e₂ i, e₁ ∈ R.known → e₂ ∈ R.known → ident e₁ = some i → ident e₂ = some i → e₁ = e₂)

/-- `text_encoding::max_name_length`. -/
def maxNameLength : Nat := 63

/-- The names of the encoding identified by `i`: its primary name followed
by its aliases. -/
def namesFor (primary : Id → List Char) (aliases : Id → List (List Char)) (i : Id) :
    List (List Char) :=
  primary i :: aliases i

/-- [text.encoding.general]/3–5: the implementation's registry data: the
registry, the enumerator identifying each known registered character encoding,
and the primary name and (implementation-defined) set of aliases of each. -/
structure EncodingRegistry where
  /-- The registered character encodings (the IANA Character Sets registry). -/
  encodings : Registry
  /-- The enumerator identifying each known registered character encoding. -/
  ident : RegisteredEncoding → Option Id
  /-- The primary name of the encoding identified by each enumerator. -/
  primary : Id → List Char
  /-- The set of aliases of each known registered character encoding
  ([text.encoding.general]/5, implementation-defined). -/
  aliases : Id → List (List Char)
  /-- Each known registered character encoding is identified by an enumerator
  whose value is its MIBenum ([text.encoding.general]/3). -/
  identifies : Identifies ident encodings
  /-- `primary` gives the registry's primary name of each known encoding. -/
  primary_matches : ∀ e ∈ encodings.known, ∀ i, ident e = some i → primary i = e.primary
  /-- The set of aliases of a known registered character encoding is a
  superset of the aliases specified in the registry ([text.encoding.general]/5). -/
  aliases_superset : ∀ e ∈ encodings.known, ∀ a ∈ e.ianaAliases,
    ∃ i, ident e = some i ∧ a ∈ aliases i
  /-- The set of aliases for US-ASCII includes `ASCII` ([text.encoding.general]/5). -/
  ascii_alias : "ASCII".toList ∈ aliases .ASCII
  /-- No two aliases or primary names of distinct registered encodings are
  equivalent under `comp-name` ([text.encoding.general]/5). -/
  distinct_names : ∀ i j, i ≠ j → ∀ a ∈ namesFor primary aliases i,
      ∀ b ∈ namesFor primary aliases j, compName a b = false
  /-- Every primary name and alias is non-empty and does not normalize to the
  empty string. -/
  names_nonempty : ∀ i a, a ∈ namesFor primary aliases i →
      a ≠ [] ∧ compNameNormalize a ≠ []
  /-- Every primary name and alias consists only of elements of the basic
  character set ([text.encoding.members] `aliases()`). -/
  names_basic : ∀ i a, a ∈ namesFor primary aliases i →
      ∀ c ∈ a, CppStd.Lex.basicCharset.contains c
  /-- Every primary name and alias fits in `name_`: at most
  `max_name_length` elements and no null element. -/
  names_fit : ∀ i a, a ∈ namesFor primary aliases i →
      a.length ≤ maxNameLength ∧ ¬ a.contains '\x00'
  /-- The primary name and aliases of one encoding are pairwise distinct
  (`aliases()` contains no duplicate values, [text.encoding.members]/7). -/
  names_nodup : ∀ i, (namesFor primary aliases i).Nodup
  /-- Every enumerator other than `other` and `unknown` has an alias, so that
  the `text_encoding(id)` constructor can choose a name
  ([text.encoding.members]). -/
  aliases_exist : ∀ i, i ≠ .other → i ≠ .unknown → ∃ a, a ∈ aliases i

/-- The names (primary name and aliases) of the encoding identified by `i`. -/
def EncodingRegistry.namesOf (R : EncodingRegistry) (i : Id) : List (List Char) :=
  namesFor R.primary R.aliases i

/-- [text.encoding.general]/5: `a` is a primary name or alias of the known
registered character encoding identified by `i`. -/
def EncodingRegistry.isNameOf (R : EncodingRegistry) (i : Id) (a : List Char) : Prop :=
  a ∈ R.namesOf i

/-- Every known registered encoding has an enumerator whose primary name is
the encoding's. -/
theorem EncodingRegistry.exists_id_of_known {R : EncodingRegistry}
    {e : RegisteredEncoding} (h : e ∈ R.encodings.known) :
    ∃ i, R.ident e = some i ∧ R.primary i = e.primary := by
  obtain ⟨i, hi⟩ := R.identifies.1 e h
  exact ⟨i, hi, R.primary_matches e h i hi⟩

/-- The enumerator identifying a known registered encoding is unique. -/
theorem EncodingRegistry.ident_unique {R : EncodingRegistry} {e₁ e₂ : RegisteredEncoding}
    {i : Id} (h₁ : e₁ ∈ R.encodings.known) (h₂ : e₂ ∈ R.encodings.known)
    (r₁ : R.ident e₁ = some i) (r₂ : R.ident e₂ = some i) : e₁ = e₂ :=
  R.identifies.2.2.2 e₁ e₂ i h₁ h₂ r₁ r₂

/-- Distinct enumerators have inequivalent names. -/
theorem EncodingRegistry.distinct_of_ne {R : EncodingRegistry} {i j : Id} (h : i ≠ j)
    {a b : List Char} (ha : a ∈ R.namesOf i) (hb : b ∈ R.namesOf j) :
    compName a b = false :=
  R.distinct_names i j h a ha b hb

/-- If a name of `i` and a name of `j` are `comp-name`-equivalent then `i = j`. -/
theorem EncodingRegistry.eq_of_compName {R : EncodingRegistry} {i j : Id}
    {a b : List Char} (ha : a ∈ R.namesOf i) (hb : b ∈ R.namesOf j)
    (h : compName a b = true) : i = j := by
  by_cases hne : i = j
  · exact hne
  · rw [R.distinct_of_ne hne ha hb] at h
    exact Bool.noConfusion h

/-- No name of a known registered encoding is `comp-name`-equivalent to the
empty string. -/
theorem EncodingRegistry.not_compName_empty {R : EncodingRegistry} {i : Id}
    {a : List Char} (ha : a ∈ R.namesOf i) : compName a [] = false := by
  simp [compName]
  exact (R.names_nonempty i a ha).2

/-! ## Representation ([text.encoding.general]/6–7) -/

/-- A character encoding scheme implemented in the translation or execution
environment; its identity is not exposed here. -/
structure EncodingScheme where
  /-- The scheme's designation. -/
  name : List Char
  deriving Repr

/-- [text.encoding.general]/6: how a `text_encoding` object is determined to
be representative of a character encoding scheme implemented in the
environment is implementation-defined; it is a relation here. -/
def Representation := Id → List Char → EncodingScheme → Prop

instance : Inhabited Representation := ⟨fun _ _ _ => False⟩

/-- [text.encoding.general]/7 (Recommended): implementations should not
consider registered encodings to be interchangeable. -/
def NotInterchangeable (rep : Representation) : Prop :=
  ∀ i₁ i₂ n₁ n₂ s, rep i₁ n₁ s → rep i₂ n₂ s → i₁ = i₂

/-- [text.encoding.general]/7 (Recommended): implementations should not use
the name of a registered encoding to describe another, different,
non-registered encoding unless there is a precedent on that implementation. -/
def NoMisuseOfRegisteredNames (rep : Representation) (hasPrecedent : Id → List Char → Prop) : Prop :=
  ∀ i n s, rep i n s → i ≠ .other → i ≠ .unknown → hasPrecedent i n

end CppStd.Text.Part03

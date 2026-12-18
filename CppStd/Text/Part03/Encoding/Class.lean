import CppStd.Text.Part03.Encoding.Registry

/-!
# [text.encoding.class] Class `text_encoding`

Draft: `source/text.tex`, [text.encoding.overview], [text.encoding.members],
[text.encoding.cmp], [text.encoding.aliases], [text.encoding.hash].
-/

namespace CppStd.Text.Part03

open CppStd.Lex (basicCharset)

/-! ## [text.encoding.overview] Overview -/

/-- The exposition-only array `char name_[max_name_length + 1]`: a string of
at most `max_name_length` elements without a null element. -/
abbrev Name : Type :=
  { s : List Char // s.length ≤ maxNameLength ∧ ¬ s.contains '\x00' }

/-- Build a name from a string, if it fits. -/
def Name.ofString? (s : List Char) : Option Name :=
  if h : s.length ≤ maxNameLength ∧ ¬ s.contains '\x00' then some ⟨s, h⟩ else none

theorem Name.chars_length (n : Name) : n.1.length ≤ maxNameLength := n.2.1

theorem Name.chars_no_nul (n : Name) : ¬ n.1.contains '\x00' := n.2.2

instance : Repr Name := ⟨fun n _ => repr n.1⟩

/-- The element at index `i` of the `name_` array: the string's element, or
the terminating null, or an element beyond the string (zero, from the `= {0}`
initialization). -/
def Name.buffer (n : Name) (i : Nat) : Char :=
  match n.1[i]? with
  | some c => c
  | none => '\x00'

/-- [text.encoding.members] `name()` remarks: `name()` is an NTBS — the
string has no null element and is terminated by a null. -/
theorem Name.buffer_ntbs (n : Name) :
    (∀ i, i < n.1.length → n.buffer i ≠ '\x00') ∧ n.buffer n.1.length = '\x00' := by
  refine ⟨fun i hi => ?_, by simp [Name.buffer]⟩
  cases h : n.1[i]? with
  | none => simp [List.getElem?_eq_none_iff] at h; omega
  | some c =>
      rw [Name.buffer, h]
      intro e
      subst e
      exact n.2.2 (by simpa using List.mem_of_getElem? h)

/-- [text.encoding.overview] 1: the class `text_encoding` describes an
interface for accessing the IANA Character Sets registry. Its state is the
exposition-only members `mib_` and `name_`. -/
structure TextEncoding where
  /-- `id mib_ = id::unknown;` -/
  mib_ : Id
  /-- `char name_[max_name_length + 1] = {0};` -/
  name_ : Name
  deriving Repr, DecidableEq

/-- `constexpr text_encoding() = default;`: `mib_` is `unknown` and `name_`
is empty. -/
def TextEncoding.default : TextEncoding where
  mib_ := .unknown
  name_ := ⟨[], by simp [maxNameLength, List.contains_nil]⟩

instance : Inhabited TextEncoding := ⟨TextEncoding.default⟩

/-- [text.encoding.overview] 2: `text_encoding` is a trivially copyable
type: in this model it is a plain pair of an enumerator and a string. -/
theorem TextEncoding.eq_of_fields {a b : TextEncoding} (h₁ : a.mib_ = b.mib_)
    (h₂ : a.name_ = b.name_) : a = b := by
  cases a; cases b
  simp only [TextEncoding.mk.injEq]
  exact ⟨h₁, h₂⟩

/-! ## Name lookup -/

/-- `a` matches `enc` under `comp-name`. -/
def NameMatches (a enc : List Char) : Prop := compName a enc = true

theorem NameMatches.elim {a enc : List Char} (h : NameMatches a enc) : compName a enc = true := h

/-- The known registered character encodings whose primary name or an alias
is `comp-name`-equivalent to `enc`. -/
def EncodingRegistry.matches (R : EncodingRegistry) (enc : List Char) (i : Id) : Prop :=
  ∃ a, a ∈ R.namesOf i ∧ NameMatches a enc

/-- Decidability of matching. -/
instance (R : EncodingRegistry) (enc : List Char) (i : Id) : Decidable (R.matches enc i) := by
  unfold EncodingRegistry.matches NameMatches
  infer_instance

/-- [text.encoding.members] `text_encoding(string_view)`: the enumerator of
the known registered character encoding whose primary name or alias is
`comp-name`-equivalent to `enc`, if any. By [text.encoding.general]/5 it is
unique when it exists. -/
def EncodingRegistry.lookup? (R : EncodingRegistry) (enc : List Char) : Option Id :=
  Id.all.find? fun i => R.matches enc i

/-- The enumerator for `enc`, or `id::other` if no name matches. -/
def EncodingRegistry.lookup (R : EncodingRegistry) (enc : List Char) : Id :=
  (R.lookup? enc).getD .other

theorem EncodingRegistry.matches_of_lookup? {R : EncodingRegistry} {enc : List Char}
    {i : Id} (h : R.lookup? enc = some i) : R.matches enc i := by
  exact of_decide_eq_true
    (List.find?_some (p := fun i => decide (R.matches enc i)) h)

/-- At most one enumerator matches a given string. -/
theorem EncodingRegistry.lookup_unique {R : EncodingRegistry} {enc : List Char} {i j : Id}
    (hi : R.matches enc i) (hj : R.matches enc j) : i = j := by
  obtain ⟨a, ha, hca⟩ := hi
  obtain ⟨b, hb, hcb⟩ := hj
  have hca' : compName a enc = true := hca
  have hcb' : compName b enc = true := hcb
  exact R.eq_of_compName ha hb (compName_trans hca' (compName_symm hcb'))

theorem EncodingRegistry.lookup?_eq_some {R : EncodingRegistry} {enc : List Char}
    {i : Id} (h : R.matches enc i) : R.lookup? enc = some i := by
  cases h' : R.lookup? enc with
  | none =>
      have hn := List.find?_eq_none.1 h'
      exact absurd h' (fun _ => (hn i (Id.mem_all i) (decide_eq_true h)).elim)
  | some j =>
      have hj := R.matches_of_lookup? h'
      have eij := R.lookup_unique h hj
      exact congrArg some eij.symm

theorem EncodingRegistry.lookup_eq_of_matches {R : EncodingRegistry} {enc : List Char}
    {i : Id} (h : R.matches enc i) : R.lookup enc = i := by
  simp [EncodingRegistry.lookup, R.lookup?_eq_some h]

theorem EncodingRegistry.lookup_of_no_match {R : EncodingRegistry} {enc : List Char}
    (h : ∀ i, ¬ R.matches enc i) : R.lookup enc = .other := by
  simp [EncodingRegistry.lookup]
  cases h' : R.lookup? enc with
  | none => rfl
  | some j => exact absurd (R.matches_of_lookup? h') (h j)

theorem EncodingRegistry.lookup_mem {R : EncodingRegistry} {enc : List Char} :
    R.lookup enc = .other ∨ R.matches enc (R.lookup enc) := by
  by_cases h : ∃ i, R.matches enc i
  · obtain ⟨i, hi⟩ := h
    exact Or.inr (R.lookup_eq_of_matches hi ▸ hi)
  · exact Or.inl (R.lookup_of_no_match fun i hi => h ⟨i, hi⟩)

/-! ## [text.encoding.general] 6: invariants -/

/-- [text.encoding.general]/6: an object `e` with `e.mib()` neither `unknown`
nor `other` has a non-empty name and its enumerator is the one looked up from
its name. -/
def HasInvariants (R : EncodingRegistry) (e : TextEncoding) : Prop :=
  e.mib_ ≠ .unknown → e.mib_ ≠ .other →
    e.name_ ≠ ⟨[], by simp [maxNameLength, List.contains_nil]⟩ ∧ e.mib_ = R.lookup e.name_.1

/-! ## [text.encoding.members] Constructors -/

/-- [text.encoding.members] `text_encoding(string_view enc)` preconditions:
`enc` is a string in the ordinary literal encoding consisting only of basic
character set elements, of length at most `max_name_length`, without a null. -/
def StringCtorPreconditions (enc : List Char) : Prop :=
  (∀ c ∈ enc, basicCharset.contains c) ∧ enc.length ≤ maxNameLength ∧ ¬ enc.contains '\x00'

instance (enc : List Char) : Decidable (StringCtorPreconditions enc) := by
  unfold StringCtorPreconditions
  infer_instance

theorem StringCtorPreconditions.len {enc : List Char} (h : StringCtorPreconditions enc) :
    enc.length ≤ maxNameLength := h.2.1

theorem StringCtorPreconditions.no_nul {enc : List Char} (h : StringCtorPreconditions enc) :
    ¬ enc.contains '\x00' := h.2.2

theorem StringCtorPreconditions.basic {enc : List Char} (h : StringCtorPreconditions enc) :
    ∀ c ∈ enc, basicCharset.contains c := h.1

/-- [text.encoding.members]/1–2: `constexpr explicit text_encoding(string_view
enc) noexcept;` with its preconditions (the result is `none` when they are
violated; the caller is responsible for them) and its postconditions. -/
def TextEncoding.ofString? (R : EncodingRegistry) (enc : List Char) : Option TextEncoding :=
  if h : StringCtorPreconditions enc then
    some ⟨R.lookup enc, ⟨enc, h.len, h.no_nul⟩⟩
  else none

/-- The string constructor, when its preconditions hold, produces the object
with `mib_ = lookup enc` and `name_ = enc`. -/
theorem TextEncoding.ofString?_some (R : EncodingRegistry) (enc : List Char)
    (h : StringCtorPreconditions enc) :
    TextEncoding.ofString? R enc = some ⟨R.lookup enc, ⟨enc, h.len, h.no_nul⟩⟩ := by
  unfold TextEncoding.ofString?
  rw [dite_eq_left h]

/-- The postcondition of the string constructor: `mib_` is the enumerator of
the matching encoding or `other`, and `name_` compares equal to `enc`. -/
theorem TextEncoding.ofString?_spec (R : EncodingRegistry) (enc : List Char)
    (h : StringCtorPreconditions enc) (e : TextEncoding)
    (he : TextEncoding.ofString? R enc = some e) :
    e.mib_ = R.lookup enc ∧ e.name_ = ⟨enc, h.len, h.no_nul⟩ := by
  rw [TextEncoding.ofString?_some R enc h] at he
  have h' := Option.some.inj he
  rw [← h']
  exact ⟨rfl, rfl⟩

/-- If a primary name or alias `a` of a known registered character encoding
matches `enc`, `mib_` is that encoding's enumerator; otherwise `other`. -/
theorem TextEncoding.ofString_mib (R : EncodingRegistry) (enc : List Char) :
    (R.lookup enc = .other ∨ R.matches enc (R.lookup enc)) ∧
      ∀ i, R.matches enc i → R.lookup enc = i :=
  ⟨R.lookup_mem, fun _ hi => R.lookup_eq_of_matches hi⟩

/-- The string constructor preserves the invariants of [text.encoding.general]/6. -/
theorem TextEncoding.invariants_ofString (R : EncodingRegistry) (enc : List Char)
    (h : StringCtorPreconditions enc) :
    HasInvariants R ⟨R.lookup enc, ⟨enc, h.len, h.no_nul⟩⟩ := by
  intro h₁ h₂
  refine ⟨?_, rfl⟩
  intro e
  have hne : enc = [] := congrArg (fun n => n.1) e
  subst hne
  rcases R.lookup_mem (enc := []) with h | ⟨a, ha, hca⟩
  · exact h₂ h
  · have hca' : compName a [] = true := hca
    rw [show compName a [] = false from R.not_compName_empty ha] at hca'
    exact Bool.noConfusion hca'

/-- [text.encoding.members]/3–4: `constexpr text_encoding(id i) noexcept;`
with its precondition (`i` is an enumerator; a value of the enumeration type
that is not an enumerator gives `none`) and its postconditions. -/
def TextEncoding.ofId? (R : EncodingRegistry) (i : Id) : Option TextEncoding :=
  if i = .other ∨ i = .unknown then
    some ⟨i, ⟨[], by simp [maxNameLength]⟩⟩
  else
    match R.aliases i with
    | [] => none
    | a :: _ =>
        if h : a.length ≤ maxNameLength ∧ ¬ a.contains '\x00' then some ⟨i, a, h⟩ else none

/-- [text.encoding.members]/3–4: `constexpr text_encoding(id i) noexcept;`
with its precondition (`i` has the value of one of the enumerators: a value
of the enumeration type that is not an enumerator gives `none`) and its
postconditions. -/
def TextEncoding.ofValue? (R : EncodingRegistry) (v : Int) : Option TextEncoding :=
  match Id.ofMIB v with
  | none => none
  | some i => TextEncoding.ofId? R i

theorem TextEncoding.ofValue?_enumerators (R : EncodingRegistry) (i : Id) :
    TextEncoding.ofValue? R (Id.toMIB i) = TextEncoding.ofId? R i := by
  simp [TextEncoding.ofValue?, Id.ofMIB_toMIB]

theorem TextEncoding.ofId?_mib (R : EncodingRegistry) (i : Id) :
    ∃ n, TextEncoding.ofId? R i = some ⟨i, n⟩ := by
  unfold TextEncoding.ofId?
  by_cases h : i = .other ∨ i = .unknown
  · rw [ite_eq_left h]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right h]
    obtain ⟨a, ha⟩ := R.aliases_exist i (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    split
    · rename_i hl
      rw [hl] at ha; exact absurd ha (by simp)
    · rename_i b l hl
      have hmem : b ∈ R.aliases i := by
        rw [hl]
        simp
      have hfb : b.length ≤ maxNameLength ∧ ¬ b.contains '\x00' :=
        R.names_fit i b (List.mem_cons_of_mem _ hmem)
      rw [dite_eq_left hfb]
      exact ⟨_, rfl⟩

/-! ## Observers -/

/-- [text.encoding.members]/5: `constexpr id mib() const noexcept;` returns
`mib_`. -/
def TextEncoding.mib (e : TextEncoding) : Id := e.mib_

/-- [text.encoding.members]/6: `constexpr const char* name() const noexcept;`
returns `name_`: an NTBS. -/
def TextEncoding.name (e : TextEncoding) : List Char := e.name_.1

theorem TextEncoding.name_ntbs (e : TextEncoding) :
    (∀ i, i < (TextEncoding.name e).length → e.name_.buffer i ≠ '\x00') ∧
      e.name_.buffer (TextEncoding.name e).length = '\x00' :=
  e.name_.buffer_ntbs

/-- [text.encoding.members]/6 (Remarks): accessing elements of `name_`
outside the range `[name(), strlen(name()) + 1)` is undefined behavior. -/
def TextEncoding.nameAccessClass (e : TextEncoding) (i : Nat) : BehaviorClass :=
  if i ≤ (TextEncoding.name e).length then .defined else .undefined

/-- The name is at most `max_name_length` elements long. -/
theorem TextEncoding.name_length (e : TextEncoding) :
    (TextEncoding.name e).length ≤ maxNameLength := e.name_.chars_length

/-- [text.encoding.general]/6: an object with `mib()` neither `unknown` nor
`other` has a non-empty name. -/
theorem TextEncoding.name_nonempty_of_invariants {R : EncodingRegistry}
    {e : TextEncoding} (h : HasInvariants R e) (h₁ : e.mib_ ≠ .unknown)
    (h₂ : e.mib_ ≠ .other) : TextEncoding.name e ≠ [] := by
  intro he
  exact (h h₁ h₂).1 (Subtype.ext he)

/-! ## [text.encoding.aliases] Class `text_encoding::aliases_view` -/

/-- [text.encoding.aliases]: the range returned by `aliases()`. The types of
`begin()` and `end()` are implementation-defined; the view supports random
access (`advance`), dereferencing to `const char*` (`read`, an NTBS), and
holds only iterators, so it is copyable and a borrowed range. -/
structure AliasesView where
  /-- Type of `begin()` and `end()`. -/
  It : Type
  /-- `begin()`. -/
  begin_ : It
  /-- `end()`. -/
  end_ : It
  /-- `*it`: the element, a `const char*`. -/
  read : It → List Char
  /-- Random access `it + n`. -/
  advance : It → Nat → It
  /-- The elements of the range, in order. -/
  elems : List (List Char)
  /-- Reading the `k`-th position. -/
  read_advance : ∀ k, k < elems.length → read (advance begin_ k) = elems.getD k []
  /-- The range is empty at its end. -/
  end_advance : advance begin_ elems.length = end_
  /-- Iteration is injective before the end. -/
  advance_inj : ∀ m n, m < elems.length + 1 → n < elems.length + 1 →
      advance begin_ m = advance begin_ n → m = n

/-- The value type and reference type of `aliases_view` are `const char*`
([text.encoding.aliases]/2): each element is a non-null, non-empty NTBS. -/
def AliasesView.elementsAreNtbs (v : AliasesView) : Prop :=
  ∀ a ∈ v.elems, a ≠ []

/-- The elements of `aliases()`: empty for `other` and `unknown`, otherwise
the primary name and aliases of the encoding. -/
def TextEncoding.aliasesElems (R : EncodingRegistry) (e : TextEncoding) : List (List Char) :=
  if e.mib_ = .other ∨ e.mib_ = .unknown then [] else R.namesOf e.mib_

theorem TextEncoding.aliasesElems_of_known {R : EncodingRegistry} {e : TextEncoding}
    (h₁ : e.mib_ ≠ .other) (h₂ : e.mib_ ≠ .unknown) :
    TextEncoding.aliasesElems R e = R.namesOf e.mib_ := by
  simp only [TextEncoding.aliasesElems]
  rw [ite_eq_right (fun h => h.elim h₁ h₂)]

theorem TextEncoding.aliasesElems_of_other_unknown {R : EncodingRegistry} {e : TextEncoding}
    (h : e.mib_ = .other ∨ e.mib_ = .unknown) :
    TextEncoding.aliasesElems R e = [] := by
  simp only [TextEncoding.aliasesElems]
  rw [ite_eq_left h]

/-- [text.encoding.members]/7–9: `constexpr aliases_view aliases() const
noexcept;`. If `*this` represents a known registered character encoding, the
range's first element is the primary name, the range contains the aliases,
and has no duplicates under `strcmp`; otherwise the range is empty. -/
def TextEncoding.aliases (R : EncodingRegistry) (e : TextEncoding) : AliasesView where
  It := Nat
  begin_ := 0
  end_ := (TextEncoding.aliasesElems R e).length
  read := fun it => (TextEncoding.aliasesElems R e).getD it []
  advance := fun it n => it + n
  elems := TextEncoding.aliasesElems R e
  read_advance := by
    intro k _
    rw [Nat.zero_add]
  end_advance := Nat.zero_add _
  advance_inj := by
    intro m n _ _ h
    omega

/-- The aliases range of an object with a known enumerator starts with the
primary name and consists of the primary name and the aliases. -/
theorem TextEncoding.aliases_of_known (R : EncodingRegistry) (e : TextEncoding)
    (h₁ : e.mib_ ≠ .other) (h₂ : e.mib_ ≠ .unknown) :
    (TextEncoding.aliases R e).elems = R.namesOf e.mib_ ∧
      (TextEncoding.aliases R e).elems.head? = some (R.primary e.mib_) := by
  refine ⟨TextEncoding.aliasesElems_of_known h₁ h₂, ?_⟩
  show (TextEncoding.aliasesElems R e).head? = _
  rw [TextEncoding.aliasesElems_of_known h₁ h₂]
  simp [EncodingRegistry.namesOf, namesFor]

/-- The aliases range is empty for `other` and `unknown`. -/
theorem TextEncoding.aliases_of_other_unknown (R : EncodingRegistry) (e : TextEncoding)
    (h : e.mib_ = .other ∨ e.mib_ = .unknown) :
    (TextEncoding.aliases R e).elems = [] ∧ (TextEncoding.aliases R e).end_ =
      (TextEncoding.aliases R e).begin_ := by
  refine ⟨TextEncoding.aliasesElems_of_other_unknown h, ?_⟩
  show (TextEncoding.aliasesElems R e).length = (0 : Nat)
  rw [TextEncoding.aliasesElems_of_other_unknown h]
  rfl

/-- Each element of the range is a non-empty NTBS comprising only basic
character set elements ([text.encoding.members]/8), and the range contains no
duplicate values ([text.encoding.members]/7). -/
theorem TextEncoding.aliases_elements (R : EncodingRegistry) (e : TextEncoding) :
    ∀ a ∈ (TextEncoding.aliases R e).elems, a ≠ [] ∧ a.length ≤ maxNameLength ∧
      ¬ a.contains '\x00' ∧ ∀ c ∈ a, basicCharset.contains c := by
  intro a ha
  have ha' : a ∈ TextEncoding.aliasesElems R e := ha
  unfold TextEncoding.aliasesElems at ha'
  split at ha'
  · exact absurd ha' (by simp)
  · have hn := R.names_nonempty _ a ha'
    have hf := R.names_fit _ a ha'
    have hb := R.names_basic _ a ha'
    exact ⟨hn.1, hf.1, hf.2, hb⟩

theorem TextEncoding.aliases_nodup (R : EncodingRegistry) (e : TextEncoding) :
    (TextEncoding.aliases R e).elems.Nodup := by
  show (TextEncoding.aliasesElems R e).Nodup
  rw [TextEncoding.aliasesElems]
  split
  · exact List.nodup_nil
  · exact R.names_nodup _

/-! ## Environment -/

/-- [text.encoding.members]/10–14: `literal()`, `environment()` and
`environment_is()` need `CHAR_BIT == 8` and return objects representing a
character encoding scheme of the translation or execution environment. -/
structure EnvironmentImpl where
  /-- `CHAR_BIT == 8` (Mandates). -/
  charBit : Nat
  charBit_eq : charBit = 8
  /-- The scheme of the ordinary character literal encoding ([lex.charset]). -/
  ordinaryLiteral : EncodingScheme
  /-- The scheme of the environment (implementation-defined). -/
  environmentScheme : EncodingScheme
  /-- On a POSIX implementation, the environment's scheme is the one of the
  POSIX locale denoted by `""`. -/
  posix : Bool
  /-- How objects are determined representative of a scheme
  ([text.encoding.general]/6). -/
  rep : Representation
  /-- `static consteval text_encoding literal() noexcept;` -/
  literal : TextEncoding
  /-- `static text_encoding environment();` -/
  environment : TextEncoding
  /-- `literal()` represents the ordinary character literal encoding. -/
  literal_rep : rep literal.mib_ literal.name_.1 ordinaryLiteral
  /-- `environment()` represents the environment's scheme; on POSIX it is
  the scheme of the locale `""`. -/
  environment_rep : rep environment.mib_ environment.name_.1 environmentScheme

/-- [text.encoding.cmp]/1: `operator==(const text_encoding& a, const
text_encoding& b)`: `comp-name(a.name_, b.name_)` if both `mib_`s are
`id::other`, otherwise `a.mib_ == b.mib_`. -/
def TextEncoding.eq (a b : TextEncoding) : Bool :=
  if a.mib_ = Id.other ∧ b.mib_ = Id.other then compName a.name_.1 b.name_.1
  else a.mib_ = b.mib_

/-- [text.encoding.cmp]/2: `operator==(const text_encoding& encoding, id i)`:
`encoding.mib_ == i`. -/
def TextEncoding.eqId (e : TextEncoding) (i : Id) : Bool := e.mib_ = i

/-- If both `mib_`s are `id::other`, `operator==` is `comp-name`. -/
theorem TextEncoding.eq_of_other {a b : TextEncoding} (ha : a.mib_ = Id.other)
    (hb : b.mib_ = Id.other) : a.eq b = compName a.name_.1 b.name_.1 := by
  simp only [TextEncoding.eq, ha, hb, true_and, ite_true]

/-- If either `mib_` is not `id::other`, `operator==` compares `mib_`s. -/
theorem TextEncoding.eq_of_not_other {a b : TextEncoding}
    (h : ¬ (a.mib_ = Id.other ∧ b.mib_ = Id.other)) : a.eq b = (a.mib_ = b.mib_) := by
  simp only [TextEncoding.eq, h, false_and, ite_false, decide_eq_true_eq]

/-- `operator==` on two `text_encoding`s is reflexive. -/
theorem TextEncoding.eq_refl (a : TextEncoding) : a.eq a = true := by
  by_cases ha : a.mib_ = Id.other
  · simp only [TextEncoding.eq, ha, decide_eq_true_eq, true_and, ite_true]
    exact compName_refl _
  · simp [TextEncoding.eq, ha]

/-- `operator==` on two `text_encoding`s is symmetric. -/
theorem TextEncoding.eq_symm {a b : TextEncoding} (h : a.eq b = true) : b.eq a = true := by
  by_cases ha : a.mib_ = Id.other
  · by_cases hb : b.mib_ = Id.other
    · have h' : compName a.name_.1 b.name_.1 = true := by
        simpa only [TextEncoding.eq, ha, hb, decide_eq_true_eq, true_and, ite_true] using h
      simp only [TextEncoding.eq, ha, hb, decide_eq_true_eq, true_and, ite_true]
      exact compName_symm h'
    · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using h
      have hb' : ¬ (b.mib_ = Id.other ∧ a.mib_ = Id.other) := fun h'' => hb h''.1
      simp only [TextEncoding.eq, ite_eq_right hb', decide_eq_true_eq, ite_false]
      exact h'.symm
  · by_cases hb : b.mib_ = Id.other
    · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using h
      have hb' : ¬ (b.mib_ = Id.other ∧ a.mib_ = Id.other) := fun h'' => ha h''.2
      simp only [TextEncoding.eq, ite_eq_right hb', decide_eq_true_eq, ite_false]
      exact h'.symm
    · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using h
      have hb' : ¬ (b.mib_ = Id.other ∧ a.mib_ = Id.other) := fun h'' => hb h''.1
      simp only [TextEncoding.eq, ite_eq_right hb', decide_eq_true_eq, ite_false]
      exact h'.symm

/-- `operator==` on two `text_encoding`s is transitive. -/
theorem TextEncoding.eq_trans {a b c : TextEncoding} (h₁ : a.eq b = true) (h₂ : b.eq c = true) :
    a.eq c = true := by
  by_cases ha : a.mib_ = Id.other
  · have hb : b.mib_ = Id.other := by
      by_cases hb : b.mib_ = Id.other
      · exact hb
      · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using h₁
        exact absurd (h'.symm.trans ha) hb
    have hc : c.mib_ = Id.other := by
      by_cases hc : c.mib_ = Id.other
      · exact hc
      · have h' : b.mib_ = c.mib_ := by simpa [TextEncoding.eq, hb, hc] using h₂
        exact absurd (h'.symm.trans hb) hc
    have h₁' : compName a.name_.1 b.name_.1 = true := by
      simpa only [TextEncoding.eq, ha, hb, decide_eq_true_eq, true_and, ite_true] using h₁
    have h₂' : compName b.name_.1 c.name_.1 = true := by
      simpa only [TextEncoding.eq, hb, hc, decide_eq_true_eq, true_and, ite_true] using h₂
    simp only [TextEncoding.eq, ha, hc, decide_eq_true_eq, true_and, ite_true]
    exact compName_trans h₁' h₂'
  · by_cases hb : b.mib_ = Id.other
    · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using h₁
      exact absurd (h'.trans hb) ha
    · by_cases hc : c.mib_ = Id.other
      · have h' : b.mib_ = c.mib_ := by simpa [TextEncoding.eq, hb, hc] using h₂
        exact absurd (h'.trans hc) hb
      · have h₁' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using h₁
        have h₂' : b.mib_ = c.mib_ := by simpa [TextEncoding.eq, hb, hc] using h₂
        have h' : ¬ (a.mib_ = Id.other ∧ c.mib_ = Id.other) := fun h'' => ha h''.1
        simp only [TextEncoding.eq, ite_eq_right h', decide_eq_true_eq, ite_false]
        exact h₁'.trans h₂'

/-- [text.encoding.cmp]/3: for `i != id::other`, the relation `x == i`
induces an equivalence relation: two encodings equal to `i` are equal. -/
theorem eq_of_eqId {i : Id} (h : i ≠ Id.other) {a b : TextEncoding}
    (ha : a.eqId i = true) (hb : b.eqId i = true) : a.eq b = true := by
  simp only [TextEncoding.eqId, decide_eq_true_eq] at ha hb
  by_cases ho : a.mib_ = Id.other
  · exact absurd (ho.symm.trans ha) (fun e => h e.symm)
  · unfold TextEncoding.eq
    rw [ite_eq_right (fun hb' => ho hb'.1)]
    simp only [decide_eq_true_eq]
    exact ha.trans hb.symm

/-- [text.encoding.cmp]/3 (remarks): for `i == id::other` the operator does
not induce an equivalence relation: `{other, "a"}` and `{other, "b"}` both
compare equal to `id::other`, yet do not compare equal to each other. -/
theorem eqId_other_not_equivalence :
    ¬ ∀ i : Id, ∀ a b : TextEncoding, a.eqId i = true → b.eqId i = true → a.eq b = true := by
  intro h
  have ha : (⟨Id.other, ⟨"a".toList, by decide⟩⟩ : TextEncoding).eqId Id.other = true := rfl
  have hb : (⟨Id.other, ⟨"b".toList, by decide⟩⟩ : TextEncoding).eqId Id.other = true := rfl
  exact absurd (h Id.other _ _ ha hb) (by decide)

/-- [text.encoding.members]/13–14: `template<id i> static bool
environment_is();` returns `environment() == i`. -/
def EnvironmentImpl.environment_is (I : EnvironmentImpl) (i : Id) : Bool :=
  TextEncoding.eqId I.environment i

/-! ## [text.encoding.hash] Hash support -/

/-- An unspecified hash of a sequence of characters. -/
def hashName : List Char → Nat
  | [] => 0
  | c :: cs => hashName cs * 131 + c.toNat

/-- [text.encoding.hash]/1: `template<> struct hash<text_encoding>`, a
specialization enabled by [unord.hash]: a hash function on `text_encoding`
values that agrees on values that compare equal with `operator==`. -/
structure Hash where
  /-- `size_t operator()(const text_encoding&) const`. -/
  hash : TextEncoding → Nat
  /-- [unord.hash]: equal values have equal hashes. -/
  eq_hash : ∀ a b : TextEncoding, a.eq b = true → hash a = hash b

/-- The hash specialization: the MIB value, or for `id::other` a hash of
the normalized (comp-name) name. -/
def hashTextEncoding : Hash where
  hash e := if e.mib_ = Id.other then hashName (compNameNormalize e.name_.1) else (Id.toMIB e.mib_).toNat
  eq_hash a b := by
    intro hab
    by_cases ha : a.mib_ = Id.other
    · have hb : b.mib_ = Id.other := by
        by_cases hb : b.mib_ = Id.other
        · exact hb
        · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using hab
          exact absurd (h'.symm.trans ha) hb
      simp only [ha, hb, ite_eq_left]
      have hn : compName a.name_.1 b.name_.1 = true := by
        simpa only [TextEncoding.eq, ha, hb, decide_eq_true_eq, true_and, ite_true] using hab
      exact congrArg hashName (compName_eq_normalize.mp hn)
    · by_cases hb : b.mib_ = Id.other
      · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using hab
        exact absurd (h'.trans hb) ha
      · have h' : a.mib_ = b.mib_ := by simpa [TextEncoding.eq, ha, hb] using hab
        simp only [ha, hb, ite_eq_right, h']
        rfl

end CppStd.Text.Part03

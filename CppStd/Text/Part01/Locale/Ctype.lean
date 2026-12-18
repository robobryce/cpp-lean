import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Text.Part01.Locale.Syn

/-!
# [category.ctype.general], [locale.ctype], [locale.ctype.byname]: `ctype_base`
and the class template `ctype<charT>`

Draft: `source/text.tex`, subclauses [category.ctype.general], [locale.ctype.general],
[locale.ctype.members], [locale.ctype.virtuals] and [locale.ctype.byname].

Ranges `[low, high)` are modelled as lists of `Char` values (`charT` values are
`Char`s), a returned pointer by its index (`high` being `low.length`), and
`vec[p - low]` by the corresponding element of the output list.
-/

namespace CppStd.Text.Part01

/-! ## [category.ctype.general]: `ctype_base` -/

/-- [category.ctype.general]: `ctype_base::mask` is a bitmask type; its
elements are the twelve named values below. -/
abbrev Mask := Nat

/-- [category.ctype.general]: the named members of `ctype_base`. -/
inductive CtypeMaskName where
  /-- `ctype_base::space` -/
  | space
  /-- `ctype_base::print` -/
  | print
  /-- `ctype_base::cntrl` -/
  | cntrl
  /-- `ctype_base::upper` -/
  | upper
  /-- `ctype_base::lower` -/
  | lower
  /-- `ctype_base::alpha` -/
  | alpha
  /-- `ctype_base::digit` -/
  | digit
  /-- `ctype_base::punct` -/
  | punct
  /-- `ctype_base::xdigit` -/
  | xdigit
  /-- `ctype_base::blank` -/
  | blank
  /-- `ctype_base::alnum` -/
  | alnum
  /-- `ctype_base::graph` -/
  | graph
  deriving Repr, DecidableEq, Inhabited, Ord

/-- The mask `ctype_base::<name>`. The numeric values of the ten single-bit
masks are for exposition only; `alnum = alpha | digit` and
`graph = alnum | punct`. -/
def CtypeMaskName.value : CtypeMaskName → Mask
  | .space => 1 <<< 0
  | .print => 1 <<< 1
  | .cntrl => 1 <<< 2
  | .upper => 1 <<< 3
  | .lower => 1 <<< 4
  | .alpha => 1 <<< 5
  | .digit => 1 <<< 6
  | .punct => 1 <<< 7
  | .xdigit => 1 <<< 8
  | .blank => 1 <<< 9
  | .alnum => (1 <<< 5) ||| (1 <<< 6)
  | .graph => ((1 <<< 5) ||| (1 <<< 6)) ||| (1 <<< 7)

/-- [category.ctype.general]: `alnum = alpha | digit`. -/
theorem CtypeMaskName.value_alnum :
    CtypeMaskName.alnum.value = CtypeMaskName.alpha.value ||| CtypeMaskName.digit.value := by decide

/-- [category.ctype.general]: `graph = alnum | punct`. -/
theorem CtypeMaskName.value_graph :
    CtypeMaskName.graph.value = CtypeMaskName.alnum.value ||| CtypeMaskName.punct.value := by decide

/-- The twelve named masks are pairwise distinct, so each named classification
is distinguishable ([bitmask.types]). -/
theorem CtypeMaskName.value_injective : ∀ a b : CtypeMaskName, a.value = b.value → a = b := by
  intro a b; cases a <;> cases b <;> intro h <;> first
    | rfl
    | exact absurd h (by decide)

/-- Every named mask is below `2^10`: it is a subset of the ten elements. -/
theorem CtypeMaskName.value_lt (a : CtypeMaskName) : a.value < 1024 := by
  cases a <;> decide

/-- The ten single-bit masks are non-zero. -/
theorem CtypeMaskName.value_ne_zero (a : CtypeMaskName) : a.value ≠ 0 := by
  cases a <;> decide

/-- [classification]/1: each function `isF` uses the mask value of its name. -/
def CtypeMaskName.function : CtypeMaskName → String
  | .space => "isspace" | .print => "isprint" | .cntrl => "iscntrl" | .upper => "isupper"
  | .lower => "islower" | .alpha => "isalpha" | .digit => "isdigit" | .punct => "ispunct"
  | .xdigit => "isxdigit" | .blank => "isblank" | .alnum => "isalnum" | .graph => "isgraph"

/-- The mask used by the classification function named `F`. -/
def classificationMask : String → Mask
  | "isspace" => CtypeMaskName.space.value | "isprint" => CtypeMaskName.print.value
  | "iscntrl" => CtypeMaskName.cntrl.value
  | "isupper" => CtypeMaskName.upper.value | "islower" => CtypeMaskName.lower.value
  | "isalpha" => CtypeMaskName.alpha.value
  | "isdigit" => CtypeMaskName.digit.value | "ispunct" => CtypeMaskName.punct.value
  | "isxdigit" => CtypeMaskName.xdigit.value
  | "isalnum" => CtypeMaskName.alnum.value | "isgraph" => CtypeMaskName.graph.value
  | "isblank" => CtypeMaskName.blank.value
  | _ => 0

/-- Every classification function of [locale.syn] has its mask. -/
theorem classificationMask_function (n : CtypeMaskName) : classificationMask n.function = n.value := by
  cases n <;> rfl

/-- Every classification function of [locale.syn] is named in the synopsis. -/
theorem CtypeMaskName.function_mem (n : CtypeMaskName) : n.function ∈ classificationFunctions := by
  cases n <;> decide

/-- The twelve functions are pairwise distinct. -/
theorem CtypeMaskName.function_injective : ∀ a b : CtypeMaskName, a.function = b.function → a = b := by
  intro a b; cases a <;> cases b <;> intro h <;> first
    | rfl
    | exact absurd h (by decide)

/-- A non-zero mask is a bitmask with at least one element set. -/
theorem mask_ne_zero_iff_testBit (M : Mask) : M ≠ 0 ↔ ∃ b, M.testBit b = true := by
  constructor
  · exact Nat.exists_testBit_of_ne_zero
  · intro h
    match h with
    | ⟨b, hb⟩ =>
        intro h0
        rw [h0] at hb
        exact absurd hb (by simp [Nat.testBit])

theorem testBit_or_iff (x y z : Bool) : ((x && (y || z)) = true) ↔ ((x && y) = true ∨ (x && z) = true) := by
  cases x <;> cases y <;> cases z <;> simp

/-- Bitwise AND distributes over bitwise OR as far as non-emptiness is
concerned: `M & (A | B) != 0` iff `M & A != 0` or `M & B != 0`. -/
theorem and_or_ne_zero (M A B : Mask) : (M &&& (A ||| B)) ≠ 0 ↔ ((M &&& A) ≠ 0 ∨ (M &&& B) ≠ 0) := by
  rw [mask_ne_zero_iff_testBit, mask_ne_zero_iff_testBit, mask_ne_zero_iff_testBit]
  simp only [Nat.testBit_and, Nat.testBit_or, testBit_or_iff]
  constructor
  · rintro ⟨b, h | h⟩
    · exact Or.inl ⟨b, h⟩
    · exact Or.inr ⟨b, h⟩
  · rintro (⟨b, h⟩ | ⟨b, h⟩)
    · exact ⟨b, Or.inl h⟩
    · exact ⟨b, Or.inr h⟩

/-- The Bool form of `and_or_ne_zero`: `(M & (A | B)) != 0` is
`(M & A) != 0 || (M & B) != 0`. -/
theorem and_or_bne (M A B : Mask) : ((M &&& (A ||| B)) != 0) = (((M &&& A) != 0) || ((M &&& B) != 0)) := by
  simp only [bne_eq]
  by_cases h : (M &&& (A ||| B)) ≠ 0
  · rcases (and_or_ne_zero M A B).1 h with h1 | h1
    · have e : (M &&& (A ||| B) == 0) = false := Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
      have e1 : (M &&& A == 0) = false := Bool.eq_false_iff.mpr (fun e => h1 (beq_iff_eq.mp e))
      rw [e, e1]; simp
    · have e : (M &&& (A ||| B) == 0) = false := Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
      have e1 : (M &&& B == 0) = false := Bool.eq_false_iff.mpr (fun e => h1 (beq_iff_eq.mp e))
      rw [e, e1]; simp
  · by_cases hA : (M &&& A) ≠ 0
    · exact absurd ((and_or_ne_zero M A B).2 (Or.inl hA)) h
    · by_cases hB : (M &&& B) ≠ 0
      · exact absurd ((and_or_ne_zero M A B).2 (Or.inr hB)) h
      · have e : (M &&& (A ||| B) == 0) = true := beq_iff_eq.mpr (Decidable.byContradiction h)
        have eA : (M &&& A == 0) = true := beq_iff_eq.mpr (Decidable.byContradiction hA)
        have eB : (M &&& B == 0) = true := beq_iff_eq.mpr (Decidable.byContradiction hB)
        rw [e, eA, eB]; simp

/-- [locale.ctype.virtuals]/9, /12: a *valid* `ctype_base::mask` value is a
bitmask over the twelve named elements. -/
def Mask.Valid (M : Mask) : Prop := ∃ ns : List CtypeMaskName, M = (ns.map CtypeMaskName.value).foldr (· ||| ·) 0

/-- Every named value is valid. -/
theorem Mask.valid_named (n : CtypeMaskName) : Mask.Valid n.value :=
  ⟨[n], by simp⟩

/-- The empty mask is valid. -/
theorem Mask.valid_zero : Mask.Valid 0 := ⟨[], rfl⟩

/-- The union of two valid masks is valid. -/
theorem Mask.valid_bor {a b : Mask} (ha : a.Valid) (hb : b.Valid) : (a ||| b).Valid := by
  obtain ⟨as, rfl⟩ := ha; obtain ⟨bs, rfl⟩ := hb
  refine ⟨as ++ bs, ?_⟩
  rw [List.map_append]
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, Nat.or_assoc]

/-- [locale.ctype.general]/1: the class `ctype<charT>`: its state is the set
of virtual functions; the public members forward to them. `charT` values are
`Char`s, and ranges are lists. -/
structure Ctype where
  /-- `do_is(mask m, charT c)` -/
  doIs : Mask → Char → Bool
  /-- `do_is(low, high, vec)`: fills `vec` with the classification of each
  element. -/
  doIsRange : List Char → List Mask
  /-- `do_scan_is(m, low, high)`: index of the first match, or `high`. -/
  doScanIs : Mask → List Char → Nat
  /-- `do_scan_not(m, low, high)` -/
  doScanNot : Mask → List Char → Nat
  /-- `do_toupper(charT c)` -/
  doToupper : Char → Char
  /-- `do_toupper(low, high)`: the transformed range. -/
  doToupperRange : List Char → List Char
  /-- `do_tolower(charT c)` -/
  doTolower : Char → Char
  /-- `do_tolower(low, high)` -/
  doTolowerRange : List Char → List Char
  /-- `do_widen(char c)` -/
  doWiden : Char → Char
  /-- `do_widen(low, high, dest)`: the transformed range. -/
  doWidenRange : List Char → List Char
  /-- `do_narrow(charT c, char dfault)` -/
  doNarrow : Char → Char → Char
  /-- `do_narrow(low, high, dfault, dest)`: the transformed range. -/
  doNarrowRange : List Char → Char → List Char
  deriving Inhabited

namespace Ctype

/-! ### [locale.ctype.members]: the public members -/

/-- [locale.ctype.members]/1: `is(mask m, charT c)` returns `do_is(m, c)`. -/
def is (v : Ctype) (m : Mask) (c : Char) : Bool := v.doIs m c

/-- [locale.ctype.members]/1: `is(low, high, vec)` returns `do_is(low, high, vec)`,
which fills `vec` and returns `high` (here: the length of the range). -/
def isRange (v : Ctype) (low : List Char) : List Mask × Nat := (v.doIsRange low, low.length)

/-- [locale.ctype.members]/2: `scan_is(m, low, high)`. -/
def scanIs (v : Ctype) (m : Mask) (low : List Char) : Nat := v.doScanIs m low

/-- [locale.ctype.members]/3: `scan_not(m, low, high)`. -/
def scanNot (v : Ctype) (m : Mask) (low : List Char) : Nat := v.doScanNot m low

/-- [locale.ctype.members]/4: `toupper(charT c)`. -/
def toupper (v : Ctype) (c : Char) : Char := v.doToupper c

/-- [locale.ctype.members]/4: `toupper(low, high)`: the transformed range and `high`. -/
def toupperRange (v : Ctype) (low : List Char) : List Char × Nat := (v.doToupperRange low, low.length)

/-- [locale.ctype.members]/5: `tolower(charT c)`. -/
def tolower (v : Ctype) (c : Char) : Char := v.doTolower c

/-- [locale.ctype.members]/5: `tolower(low, high)`. -/
def tolowerRange (v : Ctype) (low : List Char) : List Char × Nat := (v.doTolowerRange low, low.length)

/-- [locale.ctype.members]/6: `widen(char c)`. -/
def widen (v : Ctype) (c : Char) : Char := v.doWiden c

/-- [locale.ctype.members]/6: `widen(low, high, to)`. -/
def widenRange (v : Ctype) (low : List Char) : List Char × Nat := (v.doWidenRange low, low.length)

/-- [locale.ctype.members]/7: `narrow(charT c, char dfault)`. -/
def narrow (v : Ctype) (c : Char) (dfault : Char) : Char := v.doNarrow c dfault

/-- [locale.ctype.members]/7: `narrow(low, high, dfault, to)`. -/
def narrowRange (v : Ctype) (low : List Char) (dfault : Char) : List Char × Nat :=
  (v.doNarrowRange low dfault, low.length)

/-- [locale.ctype.members]/1–7: each member returns the corresponding virtual
function's result (and `high` for the range forms). -/
theorem members_forward (v : Ctype) (m : Mask) (c : Char) (low : List Char) (d : Char) :
    v.is m c = v.doIs m c ∧ v.isRange low = (v.doIsRange low, low.length) ∧
    v.scanIs m low = v.doScanIs m low ∧ v.scanNot m low = v.doScanNot m low ∧
    v.toupper c = v.doToupper c ∧ v.toupperRange low = (v.doToupperRange low, low.length) ∧
    v.tolower c = v.doTolower c ∧ v.tolowerRange low = (v.doTolowerRange low, low.length) ∧
    v.widen c = v.doWiden c ∧ v.widenRange low = (v.doWidenRange low, low.length) ∧
    v.narrow c d = v.doNarrow c d ∧ v.narrowRange low d = (v.doNarrowRange low d, low.length) := by
  simp [is, isRange, scanIs, scanNot, toupper, toupperRange, tolower, tolowerRange, widen, widenRange, narrow, narrowRange]

/-! ### [locale.ctype.virtuals]: the specification of the virtual functions -/

/-- [locale.ctype.virtuals]/1–14: what the draft requires of the virtual
functions of a `ctype<charT>` facet `v`, relative to the `ctype<char>` facet
`ctc` whose `is` is used for `char` arguments, and the digit value of a
digit character ([category.ctype], "digit value of the character"). -/
structure Conforms (v ctc : Ctype) (digitValue : Char → Nat) : Prop where
  /-- [locale.ctype.virtuals]/1–2: `do_is` identifies for each character a
  mask `M` (its classification); the first form returns `(M & m) != 0` and the
  second places the classifications in `vec`. -/
  is_spec : ∃ classify : Char → Mask,
      v.doIs = (fun m c => (classify c &&& m) != 0) ∧ v.doIsRange = (fun l => l.map classify)
  /-- [locale.ctype.virtuals]/3–4: `do_scan_is` returns the smallest `p` in
  the range with `is(m, *p)`, else `high`. -/
  scan_is_spec : ∀ m l, v.doScanIs m l = (l.findIdx? (fun c => v.doIs m c)).getD l.length
  /-- [locale.ctype.virtuals]/3–4: `do_scan_not` returns the smallest `p` in
  the range with `is(m, *p)` false, else `high`. -/
  scan_not_spec : ∀ m l, v.doScanNot m l = (l.findIdx? (fun c => !v.doIs m c)).getD l.length
  /-- [locale.ctype.virtuals]/5–6: `do_toupper` returns the corresponding
  upper-case character if one is known to exist, else its argument; the range
  form replaces each such character. -/
  toupper_spec : ∃ up : Char → Option Char,
      v.doToupper = (fun c => (up c).getD c) ∧ v.doToupperRange = (fun l => l.map v.doToupper)
  /-- [locale.ctype.virtuals]/7–8: as `toupper_spec`, for lower case. -/
  tolower_spec : ∃ lo : Char → Option Char,
      v.doTolower = (fun c => (lo c).getD c) ∧ v.doTolowerRange = (fun l => l.map v.doTolower)
  /-- [locale.ctype.virtuals]/9–10: the range form maps `do_widen`; and for
  every valid mask `M`, `ctc.is(M, c) || !is(M, do_widen(c))` is `true`. -/
  widen_spec : v.doWidenRange = (fun l => l.map v.doWiden) ∧
      ∀ M c, M.Valid → ctc.doIs M c = true → v.doIs M (v.doWiden c) = true
  /-- [locale.ctype.virtuals]/11–14: the range form maps `do_narrow`; for a
  basic character `c`, `do_widen(do_narrow(c, 0)) == c`; unless `dfault` is
  returned, `is(M, c) || !ctc.is(M, do_narrow(c, dfault))` is `true`; and
  `do_narrow(c, dfault)` is the digit character of the digit value of a digit
  `c`. -/
  narrow_spec : v.doNarrowRange = (fun l d => l.map (fun c => v.doNarrow c d)) ∧
      (∀ c ∈ CppStd.Lex.basicCharset, v.doWiden (v.doNarrow c '0') = c) ∧
      (∀ M c d, M.Valid → ctc.doIs M c = true → v.doNarrow c d ≠ d → v.doIs M (v.doNarrow c d) = true) ∧
      (∀ c d, ctc.doIs CtypeMaskName.digit.value c = true → v.doNarrow c d = Char.ofNat ('0'.toNat + digitValue c))

/-- [locale.ctype.general]/2: the implementation's native character set: the
classification, case mappings and `widen`/`narrow` transformations a
`ctype` facet is built from, together with the properties the draft requires
of them. -/
structure Tables (ctc : Ctype) (digitValue : Char → Nat) where
  /-- The classification of each character. -/
  classify : Char → Mask
  /-- The corresponding upper-case character, if known to exist. -/
  upper : Char → Option Char
  /-- The corresponding lower-case character, if known to exist. -/
  lower : Char → Option Char
  /-- The transformation from `char` to `charT`. -/
  widen : Char → Char
  /-- The transformed character is not a member of any classification `c`
  is not also a member of. -/
  widen_preserves : ∀ M c, ctc.doIs M c = true → (classify (widen c) &&& M) != 0
  /-- The transformation from `charT` to `char`, with `dfault` when no
  simple transformation is readily available. -/
  narrow : Char → Char → Char
  /-- For basic characters, widening the narrowing recovers the character. -/
  narrow_roundTrip : ∀ c ∈ CppStd.Lex.basicCharset, widen (narrow c '0') = c
  /-- Unless `dfault` is returned, the narrowing is not a member of any
  classification `c` is not also a member of. -/
  narrow_preserves : ∀ M c d, ctc.doIs M c = true → narrow c d ≠ d → (classify (narrow c d) &&& M) != 0
  /-- A digit narrows to the digit character of its digit value. -/
  narrow_digit : ∀ c d, ctc.doIs CtypeMaskName.digit.value c = true → narrow c d = Char.ofNat ('0'.toNat + digitValue c)

/-- The `ctype` facet whose virtual functions are defined from the tables as
[locale.ctype.virtuals] prescribes. -/
def ofTables (t : Tables ctc digitValue) : Ctype where
  doIs := fun m c => (t.classify c &&& m) != 0
  doIsRange := fun l => l.map t.classify
  doScanIs := fun m l => (l.findIdx? (fun c => (t.classify c &&& m) != 0)).getD l.length
  doScanNot := fun m l => (l.findIdx? (fun c => !(t.classify c &&& m) != 0)).getD l.length
  doToupper := fun c => (t.upper c).getD c
  doToupperRange := fun l => l.map (fun c => (t.upper c).getD c)
  doTolower := fun c => (t.lower c).getD c
  doTolowerRange := fun l => l.map (fun c => (t.lower c).getD c)
  doWiden := t.widen
  doWidenRange := fun l => l.map t.widen
  doNarrow := t.narrow
  doNarrowRange := fun l d => l.map (fun c => t.narrow c d)

/-- [locale.ctype.virtuals]/1–14: the facet built from tables conforms:
`ctc.is(M, c) || !is(M, do_widen(c))` and the narrow properties hold for every
valid mask because the tables guarantee them for the named masks and the empty
mask classifies nothing. -/
theorem ofTables_conforms (ctc : Ctype) (digitValue : Char → Nat) (t : Tables ctc digitValue) :
    (ofTables t).Conforms ctc digitValue := by
  refine ⟨⟨t.classify, rfl, rfl⟩, ?_, ?_, ⟨t.upper, rfl, rfl⟩, ⟨t.lower, rfl, rfl⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro m l; rfl
  · intro m l; rfl
  · intro M c _ hc
    show ((t.classify (t.widen c) &&& M) != 0) = true
    exact t.widen_preserves M c hc
  · intro c hc; exact t.narrow_roundTrip c hc
  · intro M c d _ hc hne
    show ((t.classify (t.narrow c d) &&& M) != 0) = true
    exact t.narrow_preserves M c d hc hne
  · intro c d hc; exact t.narrow_digit c d hc

/-! ### [locale.ctype.byname]: `ctype_byname<charT>` -/

/-- [locale.ctype.byname], [locale.facet]/5: a `ctype_byname<charT>` facet
constructed with the name `name` implements the virtual function semantics
of the `ctype<charT>` facet of the locale `locale(name)`; here `semantics`
maps a locale name to that facet. -/
def ctypeByName (semantics : String → Ctype) (name : String) : Ctype := semantics name

/-- [locale.facet]/5: a `ctype_byname` facet conforms whenever the named
facet does. -/
theorem ctypeByName_conforms {semantics : String → Ctype} {name : String} {ctc : Ctype}
    {digitValue : Char → Nat} (h : (semantics name).Conforms ctc digitValue) :
    (ctypeByName semantics name).Conforms ctc digitValue := h

end Ctype

end CppStd.Text.Part01

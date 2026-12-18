import CppStd.Core
import CppStd.Text.Part01.Locale.Syn
import CppStd.Text.Part01.Locale.Ctype

/-!
# [facet.ctype.special]: the `ctype<char>` specialization

Draft: `source/text.tex`, subclauses [facet.ctype.special.general],
[facet.ctype.char.dtor], [facet.ctype.char.members], [facet.ctype.char.statics]
and [facet.ctype.char.virtuals].

A `mask*` table is modelled as a list of masks indexed by `(unsigned char)`
values; a `char` value `c` indexes the table at `c.toNat`. For values at or
above `table_size` no array lookup is performed and the answer is an
implementation-specific value ([facet.ctype.char.members]/1).
-/

namespace CppStd.Text.Part01

/-! ## [facet.ctype.special.general] -/

/-- [facet.ctype.special.general]/1: the implementation-defined parameters of
`ctype<char>`: the value of `table_size` (at least 256) and the answers
given for `unsigned char` values `>= table_size` without an array lookup
([facet.ctype.char.members]/1). -/
structure CtypeCharImplementation where
  /-- `ctype<char>::table_size`. -/
  tableSize : Nat
  /-- The value is at least 256. -/
  tableSize_ge : 256 ≤ tableSize
  /-- The implementation-specific value of `table()[v]` for `v >= table_size`
  (possibly different for each such `v`). -/
  outOfRange : Nat → Mask

/-- [facet.ctype.char.statics]/1: the `"C"` locale classification of each
`(unsigned char)` value: the ASCII graphic and control characters with the
meanings the C locale gives them in `<cctype>`; values that are not
characters of the basic character set are not classified. -/
def classicTable : Nat → Mask
  | v =>
      let c := Char.ofNat v
      let isSpace := c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c' || c == '\r'
      let isDigit := '0' ≤ c && c ≤ '9'
      let isUpper := 'A' ≤ c && c ≤ 'Z'
      let isLower := 'a' ≤ c && c ≤ 'z'
      let isAlpha := isUpper || isLower
      let isXdigit := isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
      let isCntrl := v < 32 || v == 127
      let isBlank := c == ' ' || c == '\t'
      let isPunct := !isSpace && !isCntrl && !isAlpha && !isDigit && v < 128
      (if isSpace then CtypeMaskName.space.value else 0) |||
      (if isCntrl then CtypeMaskName.cntrl.value else 0) |||
      (if !isCntrl && v < 128 then CtypeMaskName.print.value else 0) |||
      (if isUpper then CtypeMaskName.upper.value else 0) |||
      (if isLower then CtypeMaskName.lower.value else 0) |||
      (if isAlpha then CtypeMaskName.alpha.value else 0) |||
      (if isDigit then CtypeMaskName.digit.value else 0) |||
      (if isPunct then CtypeMaskName.punct.value else 0) |||
      (if isXdigit then CtypeMaskName.xdigit.value else 0) |||
      (if isBlank then CtypeMaskName.blank.value else 0)

/-- Whether `c` has classification `n` in the classic table. -/
def classicIs (n : CtypeMaskName) (v : Nat) : Bool := (classicTable v &&& n.value) != 0

/-- In the classic table `alnum` is exactly `alpha | digit`. -/
theorem classicTable_alnum (v : Nat) : classicIs .alnum v = (classicIs .alpha v || classicIs .digit v) := by
  unfold classicIs
  rw [CtypeMaskName.value_alnum, and_or_bne]

/-- In the classic table `graph` is exactly `alnum | punct`. -/
theorem classicTable_graph (v : Nat) : classicIs .graph v = (classicIs .alnum v || classicIs .punct v) := by
  unfold classicIs
  rw [CtypeMaskName.value_graph, and_or_bne]

-- Checks of the classic table: a digit is `digit`, `xdigit` and `print`.
#guard classicTable '7'.toNat ==
  (CtypeMaskName.digit.value ||| CtypeMaskName.xdigit.value ||| CtypeMaskName.print.value)
#guard classicTable 'A'.toNat ==
  (CtypeMaskName.upper.value ||| CtypeMaskName.alpha.value ||| CtypeMaskName.xdigit.value ||| CtypeMaskName.print.value)
#guard classicTable ' '.toNat == (CtypeMaskName.space.value ||| CtypeMaskName.blank.value ||| CtypeMaskName.print.value)
#guard classicTable '\n'.toNat == (CtypeMaskName.space.value ||| CtypeMaskName.cntrl.value)
#guard classicTable 'a'.toNat ==
  (CtypeMaskName.lower.value ||| CtypeMaskName.alpha.value ||| CtypeMaskName.xdigit.value ||| CtypeMaskName.print.value)
#guard classicTable '.'.toNat == (CtypeMaskName.punct.value ||| CtypeMaskName.print.value)
#guard classicTable 200 == 0
#guard classicIs .alnum '5'.toNat == true
#guard classicIs .alpha '5'.toNat == false

/-! ## [facet.ctype.char.members]: the specialization -/

/-- [facet.ctype.special.general]/1, [facet.ctype.char.members]/2: the state
of a `ctype<char>` object: the table (the first constructor argument if
non-null, else `classic_table()`), whether the destructor deletes it, and
the tables of the virtual functions `do_toupper` … `do_narrow`
([facet.ctype.char.virtuals]/1), relative to the `ctype<char>` facet `ctc`
used to classify `char` arguments. -/
structure CtypeChar (ctc : Ctype) (digitValue : Char → Nat) where
  /-- The contents of `table()`, indexed by `(unsigned char)`. -/
  table : List Mask
  /-- The constructor's first argument was non-null. -/
  supplied : Bool
  /-- The constructor's `del` argument. -/
  del : Bool
  /-- The tables behind `do_toupper`, `do_tolower`, `do_widen`, `do_narrow`. -/
  tabs : Ctype.Tables ctc digitValue

/-- [facet.ctype.char.members]/2 (Preconditions): either `tbl == nullptr`
is `true` or `[tbl, tbl + table_size)` is a valid range, i.e. the array
`tbl` has at least `table_size` elements. -/
def CtypeChar.ctorPrecondition (I : CtypeCharImplementation) (tbl : Option (List Mask)) : Prop :=
  match tbl with
  | none => True
  | some t => I.tableSize ≤ t.length

instance (I : CtypeCharImplementation) (tbl : Option (List Mask)) :
    Decidable (CtypeChar.ctorPrecondition I tbl) := by
  unfold CtypeChar.ctorPrecondition
  cases tbl <;> infer_instance

/-- [facet.ctype.char.members]/2–3: `explicit ctype(const mask* tbl = nullptr, bool del = false, size_t refs = 0)`
passes its `refs` argument to the base class constructor (modelled by
`refs`) and uses `tbl` as its table, or `classic_table()` when `tbl` is null. -/
def CtypeChar.construct (I : CtypeCharImplementation) (tbl : Option (List Mask)) (del : Bool) (_refs : Nat)
    (tabs : Ctype.Tables ctc digitValue) : CtypeChar ctc digitValue :=
  { table := tbl.getD ((List.range I.tableSize).map classicTable), supplied := tbl.isSome, del := del, tabs := tabs }

/-- [facet.ctype.char.members]/11: `table()` returns the first constructor
argument if it was nonzero, otherwise `classic_table()`. -/
theorem CtypeChar.construct_table (I : CtypeCharImplementation) (tbl : Option (List Mask)) (del : Bool)
    (tabs : Ctype.Tables ctc digitValue) :
    (CtypeChar.construct I tbl del 0 tabs).table = tbl.getD ((List.range I.tableSize).map classicTable) := rfl

/-- [facet.ctype.char.members]/1: for `unsigned char` values
`v >= table_size`, `table()[v]` is assumed to have an implementation-specific
value without performing the array lookup. -/
def CtypeChar.lookup (I : CtypeCharImplementation) (cc : CtypeChar ctc digitValue) (v : Nat) : Mask :=
  if v < I.tableSize then cc.table[v]! else I.outOfRange v

/-- For `v < table_size` the lookup is the array element. -/
theorem CtypeChar.lookup_lt (I : CtypeCharImplementation) (cc : CtypeChar ctc digitValue) {v : Nat}
    (h : v < I.tableSize) : cc.lookup I v = cc.table[v]! := by
  simp [CtypeChar.lookup, h]

/-- [facet.ctype.char.members]/4: the second form of `is` fills `vec` with
`table()[(unsigned char)*p]` and returns `high`. -/
def CtypeChar.isRange (I : CtypeCharImplementation) (cc : CtypeChar ctc digitValue) (low : List Char) :
    List Mask × Nat :=
  (low.map (fun c => cc.lookup I c.toNat), low.length)

/-- [facet.ctype.char.members]/5: the first form of `is` returns
`table()[(unsigned char)c] & m` (as a `bool`). -/
def CtypeChar.is (I : CtypeCharImplementation) (cc : CtypeChar ctc digitValue) (m : Mask) (c : Char) : Bool :=
  (cc.lookup I c.toNat &&& m) != 0

/-- [facet.ctype.char.members]/6: `scan_is(m, low, high)` returns the smallest
`p` in the range with `table()[(unsigned char)*p] & m` true, else `high`. -/
def CtypeChar.scanIs (I : CtypeCharImplementation) (cc : CtypeChar ctc digitValue) (m : Mask)
    (low : List Char) : Nat :=
  (low.findIdx? (fun c => (cc.lookup I c.toNat &&& m) != 0)).getD low.length

/-- [facet.ctype.char.members]/7: `scan_not(m, low, high)` returns the smallest
`p` in the range with `table()[(unsigned char)*p] & m` false, else `high`. -/
def CtypeChar.scanNot (I : CtypeCharImplementation) (cc : CtypeChar ctc digitValue) (m : Mask)
    (low : List Char) : Nat :=
  (low.findIdx? (fun c => !(cc.lookup I c.toNat &&& m) != 0)).getD low.length

/-- [facet.ctype.char.members]/8–11: `toupper`, `tolower`, `widen` and `narrow`
return `do_toupper`, … `do_narrow` of the facet. -/
def CtypeChar.toupper (cc : CtypeChar ctc digitValue) (c : Char) : Char := (cc.tabs.upper c).getD c
/-- `toupper(low, high)` -/
def CtypeChar.toupperRange (cc : CtypeChar ctc digitValue) (low : List Char) : List Char × Nat :=
  (low.map (fun c => (cc.tabs.upper c).getD c), low.length)
/-- `tolower(c)` -/
def CtypeChar.tolower (cc : CtypeChar ctc digitValue) (c : Char) : Char := (cc.tabs.lower c).getD c
/-- `tolower(low, high)` -/
def CtypeChar.tolowerRange (cc : CtypeChar ctc digitValue) (low : List Char) : List Char × Nat :=
  (low.map (fun c => (cc.tabs.lower c).getD c), low.length)
/-- `widen(c)` -/
def CtypeChar.widen (cc : CtypeChar ctc digitValue) (c : Char) : Char := cc.tabs.widen c
/-- `widen(low, high, to)` -/
def CtypeChar.widenRange (cc : CtypeChar ctc digitValue) (low : List Char) : List Char × Nat :=
  (low.map cc.tabs.widen, low.length)
/-- `narrow(c, dfault)` -/
def CtypeChar.narrow (cc : CtypeChar ctc digitValue) (c : Char) (d : Char) : Char := cc.tabs.narrow c d
/-- `narrow(low, high, dfault, to)` -/
def CtypeChar.narrowRange (cc : CtypeChar ctc digitValue) (low : List Char) (d : Char) : List Char × Nat :=
  (low.map (fun c => cc.tabs.narrow c d), low.length)

/-- [facet.ctype.char.virtuals]/1: the virtual functions of the
specialization, described as those of the `ctype` class template
([locale.ctype.virtuals]) with the facet's tables; they conform when the
tables do. -/
def CtypeChar.virtuals (cc : CtypeChar ctc digitValue) : Ctype := Ctype.ofTables cc.tabs

/-- [facet.ctype.char.virtuals]/1: the facet's virtual functions conform to
the specification of the class template's virtual functions. -/
theorem CtypeChar.virtuals_conforms (ctc : Ctype) (digitValue : Char → Nat) (tabs : Ctype.Tables ctc digitValue) :
    (Ctype.ofTables tabs).Conforms ctc digitValue := Ctype.ofTables_conforms ctc digitValue tabs

/-- [facet.ctype.char.members]/8–11: the members forward to the virtual
functions. -/
theorem CtypeChar.forward (cc : CtypeChar ctc digitValue) (c : Char) (low : List Char) (d : Char) :
    cc.toupper c = cc.virtuals.doToupper c ∧ cc.tolower c = cc.virtuals.doTolower c ∧
    cc.widen c = cc.virtuals.doWiden c ∧ cc.narrow c d = cc.virtuals.doNarrow c d ∧
    cc.toupperRange low = (cc.virtuals.doToupperRange low, low.length) ∧
    cc.tolowerRange low = (cc.virtuals.doTolowerRange low, low.length) ∧
    cc.widenRange low = (cc.virtuals.doWidenRange low, low.length) ∧
    cc.narrowRange low d = (cc.virtuals.doNarrowRange low d, low.length) := by
  simp [CtypeChar.toupper, CtypeChar.tolower, CtypeChar.widen, CtypeChar.narrow, CtypeChar.toupperRange,
    CtypeChar.tolowerRange, CtypeChar.widenRange, CtypeChar.narrowRange, CtypeChar.virtuals, Ctype.ofTables]

/-- [facet.ctype.char.members]/5: for a byte value `c` (below `table_size`,
which holds for every `unsigned char` value when `table_size >= 256`),
`is(m, c)` is the virtual `do_is(m, c)` of a facet whose classification
is the table. -/
theorem CtypeChar.is_eq_doIs {ctc : Ctype} {digitValue : Char → Nat} {I : CtypeCharImplementation}
    (cc : CtypeChar ctc digitValue) (m : Mask) (c : Char) (hlt : c.toNat < I.tableSize)
    (hcl : ∀ x, cc.tabs.classify x = cc.table[x.toNat]!) : cc.is I m c = cc.virtuals.is m c := by
  simp only [CtypeChar.is, Ctype.is, CtypeChar.virtuals, Ctype.ofTables, CtypeChar.lookup_lt I cc hlt, hcl]

/-! ## [facet.ctype.char.dtor], [facet.ctype.char.statics] -/

/-- [facet.ctype.char.dtor]/1: the destructor does `delete[] table()` iff the
constructor's first argument was nonzero and its second argument was `true`. -/
def CtypeChar.dtorDeletes (cc : CtypeChar ctc digitValue) : Bool := cc.supplied && cc.del

/-- [facet.ctype.char.dtor]/1: the destructor never deletes `classic_table()`. -/
theorem CtypeChar.dtorDeletes_classic (I : CtypeCharImplementation) (del : Bool) (tabs : Ctype.Tables ctc digitValue) :
    (CtypeChar.construct I none del 0 tabs).dtorDeletes = false := by simp [CtypeChar.dtorDeletes, CtypeChar.construct]

/-- [facet.ctype.char.dtor]/1: a supplied table is deleted exactly when `del`
was `true`. -/
theorem CtypeChar.dtorDeletes_supplied (I : CtypeCharImplementation) (t : List Mask) (del : Bool)
    (tabs : Ctype.Tables ctc digitValue) :
    (CtypeChar.construct I (some t) del 0 tabs).dtorDeletes = del := by
  simp [CtypeChar.dtorDeletes, CtypeChar.construct]

/-- [facet.ctype.char.statics]/1: the specialization constructed with a null
table classifies with `classic_table()`: `classic_table()` has `table_size`
elements representing the `"C"` locale classifications. -/
def classicTableList (I : CtypeCharImplementation) : List Mask := (List.range I.tableSize).map classicTable

/-- The classic table lists the classification of every value below
`table_size`. -/
theorem classicTableList_length (I : CtypeCharImplementation) : (classicTableList I).length = I.tableSize := by
  simp [classicTableList]

/-- [facet.ctype.char.statics]/1: with the classic table, `is(m, c)` is the
`"C"` locale classification of `c`. -/
theorem CtypeChar.is_classic (I : CtypeCharImplementation) (del : Bool) (tabs : Ctype.Tables ctc digitValue)
    (m : Mask) (c : Char) (h : c.toNat < I.tableSize) :
    (CtypeChar.construct I none del 0 tabs).is I m c =
      ((classicTable c.toNat &&& m) != 0) := by
  simp only [CtypeChar.is, CtypeChar.lookup_lt I _ h, CtypeChar.construct_table, Option.getD_none]
  have hl : ((List.range I.tableSize).map classicTable).length = I.tableSize := by simp
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact h), List.getElem_map]
  simp

end CppStd.Text.Part01

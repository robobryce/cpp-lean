import CppStd.Text.Part03.Format.Syn

/-!
# [format.functions]: `output_iterator<const charT&>`, `a + n`, the
BasicFormatter precondition, and the signed `n` of `format_to_n`

The constraints and preconditions of `vformat_to`, `format_to_n` and
`formatted_size` ([format.functions]): `Out` satisfies and models
`output_iterator<const charT&>` ([iterator.concept.output]), the semantics of
`a + n` per [algorithms.requirements], the requirement that each
`formatter<remove_cvref_t<T_i>, charT>` meets the BasicFormatter requirements
([formatter.requirements]), and `iter_difference_t<Out> n` as a signed
integer.
-/

namespace CppStd.Text.Part03

/-! ## [iterator.concept.output]: output iterators -/

/-- [iterator.concepts] `iter_difference_t<Out>`: a signed-integer-like type,
modeled by its value as an integer. -/
structure IteratorDifference where
  /-- The type `iter_difference_t<Out>`. -/
  T : Type
  /-- Its value as an integer (`is-signed-integer-like`). -/
  toInt : T → Int

/-- [iterator.concept.output], [iterator.concept.writable],
[iterator.concept.winc], [iterator.concept.iterator]: an output iterator
`It` writing values of type `T` (`const charT&` for the formatting
functions) into an output state `S`. The expressions of the concept: `*o = t`
(`write`), `++i` (`incr`), `*i++ = t` (`postWrite`). -/
structure SatisfiesOutputIterator (It S T : Type) where
  /-- `iter_difference_t<It>`. -/
  difference : IteratorDifference
  /-- `*o = t`: writes `t` at the position `o` refers to, in the output
  state; `o` is not required to be dereferenceable afterwards and is not
  changed. -/
  write : It → S → T → S
  /-- `++i`: pre-increment. -/
  incr : It → It
  /-- `*i++ = t`: the incremented iterator and the written state. -/
  postWrite : It → S → T → It × S

/-- [iterator.concept.output]: `Out` *models* `output_iterator<T>` if the
expressions are valid and `*i++ = t` has effects equivalent to `*i = t;
++i`. -/
structure ModelsOutputIterator (It S T : Type) extends SatisfiesOutputIterator It S T where
  /-- [iterator.concept.output]/2: `*i++ = E` has effects equivalent to
  `*i = E; ++i`. -/
  postWrite_eq : ∀ i s t, postWrite i s t = (incr i, write i s t)

/-- [format.functions]: "Constraints: `Out` satisfies
`output_iterator<const charT&>`": a type that models the concept
satisfies it. -/
def ModelsOutputIterator.toSatisfies {It S T : Type} (M : ModelsOutputIterator It S T) :
    SatisfiesOutputIterator It S T where
  difference := M.difference
  write := M.write
  incr := M.incr
  postWrite := M.postWrite

/-- [algorithms.requirements]: the semantics of `a + n` when `+` need not be
defined: `a` if `n = 0`, otherwise `++` applied `n` times for `n > 0` (the
`--tmp` loop for `n < 0` is not available to output iterators, so negative
`n` is not modeled). -/
def advance (incr : It → It) : It → Nat → It
  | i, 0 => i
  | i, n + 1 => advance incr (incr i) n

/-- `a + 0` is `a`. -/
theorem advance_zero (incr : It → It) (i : It) : advance incr i 0 = i := rfl

/-- [algorithms.requirements]: `a + (n + 1)` is `(a + n) + 1`, i.e. `++`
applied one more time. -/
theorem advance_succ (incr : It → It) (i : It) (n : Nat) :
    advance incr i (n + 1) = advance incr (incr i) n := rfl

/-- `(a + m) + n` is `a + (m + n)`. -/
theorem advance_add (incr : It → It) (i : It) (m n : Nat) :
    advance incr (advance incr i m) n = advance incr i (m + n) := by
  induction m generalizing i with
  | zero => simp only [advance, Nat.zero_add]
  | succ m ih =>
      rw [advance_succ, ih]
      have h1 : m + 1 + n = (m + n) + 1 := by omega
      rw [h1, advance_succ]

/-- `a + 1` is `++a`. -/
theorem advance_one (incr : It → It) (i : It) : advance incr i 1 = incr i := rfl

/-! ## Output iterators in the sense of `OutIterator` -/

/-- An output iterator that models `output_iterator<T>` is an `OutIterator`:
each write is `*i++ = t`, and `a + n` is `n` increments
([algorithms.requirements]). -/
def toOutIterator {It S T : Type} (M : ModelsOutputIterator It S T) : OutIterator T where
  It := It × S
  write i t := M.postWrite i.1 i.2 t
  add i n := (advance M.incr i.1 n, i.2)

/-- `toOutIterator` writes each value with `*i++ = t`, i.e. `*i = t`
followed by `++i`, as [iterator.concept.output] requires. -/
theorem toOutIterator_write {It S T : Type} (M : ModelsOutputIterator It S T) (i : It × S)
    (t : T) : (toOutIterator M).write i t = (M.incr i.1, M.write i.1 i.2 t) := by
  simp only [toOutIterator]
  rw [M.postWrite_eq]

/-- `a + n` is `n` increments of the iterator; the output state is not
changed by `a + n`. -/
theorem toOutIterator_add {It S T : Type} (M : ModelsOutputIterator It S T) (i : It × S) :
    (toOutIterator M).add i = fun n => (advance M.incr i.1 n, i.2) := rfl

/-- The iterator returned after writing a sequence `s` with `*i++ = t` is
`out + s.length`. -/
theorem foldl_postWrite {It S T : Type} (M : ModelsOutputIterator It S T)
    (w : It × S → T → It × S) (hw : ∀ i t, w i t = (M.incr i.1, M.write i.1 i.2 t))
    (s : List T) (i : It × S) : (s.foldl w i).1 = advance M.incr i.1 s.length := by
  induction s generalizing i with
  | nil => rfl
  | cons c s ih =>
      simp only [List.foldl_cons]
      rw [hw]
      simp only [List.length_cons]
      rw [ih]
      exact advance_succ M.incr i.1 s.length

/-- The iterator returned after writing a sequence `s` is `out + s.length`. -/
theorem toOutIterator_foldl {It S T : Type} (M : ModelsOutputIterator It S T) (s : List T)
    (i : It × S) :
    (s.foldl (toOutIterator M).write i).1 = advance M.incr i.1 s.length :=
  foldl_postWrite M _ (fun i t => toOutIterator_write M i t) s i

/-! ## A model: positions into a growable buffer -/

/-- A concrete output iterator ([format.functions] `Out`): a position into a
buffer that grows as needed (as `std::string` with `push_back`, or an
`ostreambuf_iterator`). `*o = t` writes at the position, extending the
buffer with `t` if the position is at or beyond the end; it does not change
the position. -/
def bufferWrite (k : Nat) (b : List Char) (c : Char) : List Char :=
  if k < b.length then b.set k c else b ++ List.replicate (k - b.length) c ++ [c]

/-- Writing at the end of the buffer appends. -/
theorem bufferWrite_append (b : List Char) (c : Char) :
    bufferWrite b.length b c = b ++ [c] := by
  simp only [bufferWrite, Nat.lt_irrefl, ite_false, Nat.sub_self, List.replicate_zero,
    List.append_nil]

/-- Writing at a position within the buffer replaces the element. -/
theorem bufferWrite_set {k : Nat} {b : List Char} (h : k < b.length) (c : Char) :
    bufferWrite k b c = b.set k c := by
  simp only [bufferWrite, h, ite_true]

/-- Positions into a growable buffer satisfy `output_iterator<const char&>`
with difference type `ptrdiff_t`. -/
def bufferSatisfies : SatisfiesOutputIterator Nat (List Char) Char where
  difference := ⟨Int, id⟩
  write k b c := bufferWrite k b c
  incr k := k + 1
  postWrite k b c := (k + 1, bufferWrite k b c)

/-- Positions into a growable buffer model `output_iterator<const char&>`:
`*i++ = c` is `*i = c; ++i`. -/
def bufferOutputIterator : ModelsOutputIterator Nat (List Char) Char where
  toSatisfiesOutputIterator := bufferSatisfies
  postWrite_eq := fun _ _ _ => rfl

/-- Writing a sequence from the end of the buffer appends it to the buffer
and advances the position by its length. -/
theorem buffer_foldl {w : Nat × List Char → Char → Nat × List Char}
    (hw : ∀ i t, w i t = (i.1 + 1, bufferWrite i.1 i.2 t)) (s : List Char) (k : Nat) (b : List Char)
    (h : k = b.length) : s.foldl w (k, b) = (k + s.length, b ++ s) := by
  induction s generalizing k b with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.add_zero, List.append_nil]
  | cons c s ih =>
      simp only [List.foldl_cons]
      rw [hw]
      rw [show bufferWrite k b c = b ++ [c] from by rw [h]; exact bufferWrite_append b c]
      have hlen : (b ++ [c]).length = k + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil, h]
      rw [ih (k + 1) (b ++ [c]) hlen.symm]
      simp only [List.length_cons, List.singleton_append, List.append_assoc, Prod.mk.injEq]
      exact ⟨by omega, trivial⟩

/-- The buffer positions as an `OutIterator`: `*i++ = c` and `a + n`
(`It` is definitionally `Nat × List Char`). -/
abbrev bufferOut : OutIterator Char where
  It := Nat × List Char
  write i c := (i.1 + 1, bufferWrite i.1 i.2 c)
  add i n := (advance (fun k => k + 1) i.1 n, i.2)

/-- `bufferOut` is the `OutIterator` of the buffer model. -/
theorem bufferOut_eq : bufferOut = toOutIterator bufferOutputIterator := by
  simp only [toOutIterator]
  congr 1 <;> rfl

/-- [format.functions] `vformat_to`: with `Out` the buffer positions and
`out` the beginning of an empty buffer, the character representation is
placed into the range `[out, out + N)` (the buffer holds exactly the
representation afterwards) and the returned iterator is `out + N`. -/
theorem vformatTo_buffer (args : List Arg) (fmt : List Char) :
    vformatTo bufferOut (0, []) args fmt
      = (vformat default args fmt).map (fun s => (s.length, s)) := by
  simp only [vformatTo]
  cases hv : vformat default args fmt with
  | error e => rfl
  | ok s =>
      show Except.ok (List.foldl bufferOut.write ((0, []) : Nat × List Char) s) = _
      rw [buffer_foldl (w := bufferOut.write) (fun _ _ => rfl) s 0 [] (by rfl)]
      simp only [Except.map]
      simp

/-- [format.functions] `format_to` over the buffer positions is `vformat_to`
with the same arguments, and also places the representation into
`[out, out + N)`. -/
theorem formatTo_buffer (args : List Arg) (fmt : List Char) :
    formatTo bufferOut (0, []) args fmt
      = (vformat default args fmt).map (fun s => (s.length, s)) :=
  vformatTo_buffer args fmt

/-- [format.functions] `format_to_n`: the first `M = clamp(n, 0, N)`
characters are placed into `[out, out + M)` (the buffer holds exactly
them), and the returned pair is `{out + M, N}`. -/
theorem formatToN_buffer (args : List Arg) (fmt : List Char) (n : Nat) :
    formatToN bufferOut (0, []) n args fmt
      = (vformat default args fmt).map (fun s =>
          ⟨(min n s.length, s.take (min n s.length)), s.length⟩) := by
  simp only [formatToN]
  cases hv : vformat default args fmt with
  | error e => rfl
  | ok s =>
      show Except.ok (FormatToNResult.mk
        (List.foldl bufferOut.write ((0, []) : Nat × List Char) (List.take (min n s.length) s)) s.length) = _
      rw [buffer_foldl (w := bufferOut.write) (fun _ _ => rfl) _ 0 [] (by rfl)]
      simp only [Except.map]
      simp

/-! ## [format.functions] `format_to_n`: `n` is a signed integer -/

/-- `M = clamp(n, 0, N)` for a signed `n`: `n` if `0 ≤ n ≤ N`, `0` if
`n < 0`, `N` if `n > N`. -/
def clampInt (n : Int) (N : Nat) : Nat :=
  if n ≤ 0 then 0 else min n.toNat N

/-- `clamp(n, 0, N)` is at most `N`. -/
theorem clampInt_le (n : Int) (N : Nat) : clampInt n N ≤ N := by
  simp only [clampInt]
  split <;> omega

/-- `clamp(0, 0, N) = 0`. -/
theorem clampInt_zero (N : Nat) : clampInt 0 N = 0 := by simp [clampInt]

/-- `clamp(N, 0, N) = N`. -/
theorem clampInt_self (N : Nat) : clampInt (Int.ofNat N) N = N := by
  cases N with
  | zero => simp [clampInt]
  | succ N =>
      have hpos : (0 : Int) < Int.ofNat (N + 1) := by simp
      have hneg : ¬ (Int.ofNat (N + 1) ≤ (0 : Int)) := by omega
      rw [clampInt, ite_eq_right hneg]
      have hn : (Int.ofNat (N + 1)).toNat = N + 1 := rfl
      rw [hn]
      exact Nat.min_eq_right (Nat.le_refl _)

/-- [format.functions] `format_to_n(out, n, fmt, args...)` with
`iter_difference_t<Out> n`, a signed integer: `M = clamp(n, 0, N)`. -/
def formatToNSigned (out : OutIterator Char) (it : out.It) (n : Int) (args : List Arg)
    (fmt : List Char) : Except FormatError (FormatToNResult out.It) := do
  let s ← vformat default args fmt
  let m := clampInt n s.length
  .ok ⟨s.take m |>.foldl out.write it, s.length⟩

/-- For non-negative `n`, the signed `format_to_n` is `formatToN`. -/
theorem formatToNSigned_of_nonneg (out : OutIterator Char) (it : out.It) (n : Nat) (args : List Arg)
    (fmt : List Char) :
    formatToNSigned out it (Int.ofNat n) args fmt = formatToN out it n args fmt := by
  cases n with
  | zero =>
      simp only [formatToNSigned, formatToN, clampInt]
      rfl
  | succ n =>
      have hneg : ¬ (Int.ofNat (n + 1) ≤ (0 : Int)) := by
        have hpos : (0 : Int) < Int.ofNat (n + 1) := by simp
        omega
      simp only [formatToNSigned, formatToN, clampInt, ite_eq_right hneg]
      rw [show (Int.ofNat (n + 1)).toNat = n + 1 from rfl]

/-- A negative `n` places no characters: the result is `{out, N}`. -/
theorem formatToNSigned_of_neg (out : OutIterator Char) (it : out.It) {n : Int} (hn : n < 0)
    (args : List Arg) {s : List Char} (h : vformat default args fmt = .ok s) :
    formatToNSigned out it n args fmt = .ok ⟨it, s.length⟩ := by
  have hle : n ≤ 0 := Int.le_of_lt hn
  simp only [formatToNSigned, h, clampInt, ite_eq_left hle, List.take_zero, List.foldl_nil]
  rfl

/-! ## [formatter.requirements]: the BasicFormatter requirements -/

/-- [formatter.requirements]/1, Table [formatter.basic]: a type `F` meets the
BasicFormatter requirements for formatting values of type `T` with a parse
context and a format context if `F` is default-constructible and
copyable (modeled by `default`), and the expressions `g.parse(pc)` and
`f.format(t, fc)` are valid with the indicated semantics. `parsedSpec f pc`
is the length of the `format-spec` for `T` that `f` recognizes in
`[pc.begin(), pc.end())` until the first unmatched character; `parse`
succeeds exactly when the whole range is parsed or the unmatched character
is `}` (otherwise it throws `format_error`) and returns an iterator to the
first unmatched character; `format` formats `t` into `fc`. -/
structure MeetsBasicFormatter (F T : Type) (It : Type) where
  /-- `F` is default-constructible (and copy-constructible, -assignable,
  swappable, destructible: a value of `F` carries no state beyond its
  specification). -/
  default : F
  /-- The length of the `format-spec` recognized by `f` at `pc.begin()`. -/
  parsedSpec : F → BasicFormatParseContext → Option Nat
  /-- `g.parse(pc)`: returns the formatter and an iterator (`PC::iterator`,
  a position in the format string) to the first unmatched character. -/
  parse : F → BasicFormatParseContext → Except FormatError (F × Nat)
  /-- `f.format(t, fc)`: formats `t` according to the formatter's
  specification into the context's output. -/
  format : F → T → BasicFormatContext It → Except FormatError (List Char)
  /-- `parse` throws `format_error` unless the whole range is parsed or the
  unmatched character is `}`. -/
  parse_ok_iff : ∀ f ctx, (parse f ctx).isOk = true ↔
    ((parsedSpec f ctx).map (fun n => n = (ctx.whole.drop ctx.pos).length
      ∨ (ctx.whole.drop ctx.pos)[n]? = some '}')).getD False
  /-- On success, `parse` returns an iterator to the first unmatched
  character, which is within `[pc.begin(), pc.end()]` (a position at most
  `pc.begin() + (pc.end() - pc.begin())`). -/
  parse_pos : ∀ f ctx g r, parse f ctx = .ok (g, r) →
    r = ctx.pos + (parsedSpec f ctx).getD 0 ∧ ctx.pos ≤ r
      ∧ r ≤ ctx.pos + (ctx.whole.drop ctx.pos).length

/-- `formatter<T, charT>` as a formatter object: the `Formatter` together
with the `format-spec` that `parse` has stored in it ([formatter.requirements]:
`g.parse(pc)` parses into `g`, and `f.format(t, fc)` uses it). -/
structure ParsedFormatter (I : FormatImpl) (k : ArgKind) where
  /-- The formatter specialization. -/
  formatter : Formatter I k
  /-- The parsed `format-spec`. -/
  spec : StdFormatSpec

/-- The length of the `format-spec` the standard formatter for a kind
recognizes at `pc.begin()`: a standard format-specification valid for the
kind, parsed up to the end of the range or up to the first unmatched
character, provided that character is `}` ([format.string.general]/5: `}`
ends the `format-spec`; any other unmatched character makes `parse` throw
`format_error`). The unmatched character is the one at the reported
position in the range. -/
def stdParsedSpec (k : ArgKind) (ctx : BasicFormatParseContext) : Option Nat :=
  match parseStdFormatSpec (ctx.whole.drop ctx.pos) with
  | some (sp, rest) =>
      if validSpecFor k sp then
        if rest = [] ∨ (ctx.whole.drop ctx.pos)[(ctx.whole.drop ctx.pos).length - rest.length]? = some '}'
        then some ((ctx.whole.drop ctx.pos).length - rest.length)
        else none
      else none
  | none => none

/-- The specification recognized at `pc.begin()`, when there is one. -/
def stdParsedSpecValue (ctx : BasicFormatParseContext) : StdFormatSpec :=
  match parseStdFormatSpec (ctx.whole.drop ctx.pos) with
  | some (sp, _) => sp
  | none => default

/-- `g.parse(pc)` of the standard formatter: stores the recognized
specification in `g` and returns an iterator to the first unmatched
character; throws `format_error` if there is none. -/
def stdParse (k : ArgKind) {I : FormatImpl} (f : ParsedFormatter I k)
    (ctx : BasicFormatParseContext) : Except FormatError (ParsedFormatter I k × Nat) :=
  match stdParsedSpec k ctx with
  | some n => .ok (⟨f.formatter, stdParsedSpecValue ctx⟩, ctx.pos + n)
  | none => .error <| .mk "invalid format-spec"

/-- The element of `s` at which a non-empty suffix `rest` begins. -/
theorem List.getElem?_of_suffix {s rest : List Char} (h : rest <:+ s) {c : Char}
    (hc : rest.head? = some c) : s[s.length - rest.length]? = some c := by
  obtain ⟨t, rfl⟩ := h
  match rest, hc with
  | r :: rs, hc =>
      have hlt : t.length < (t ++ r :: rs).length := by simp [List.length_append]
      simp only [List.length_append, Nat.add_sub_cancel]
      rw [List.getElem?_eq_getElem hlt]
      show (some ((t ++ r :: rs)[t.length] : Char)) = some c
      rw [List.getElem_append_right (by simp)]
      show (some ((r :: rs)[t.length - t.length] : Char)) = some c
      simp only [Nat.sub_self]
      rw [show (r :: rs).head? = some r from rfl, Option.some.injEq] at hc
      exact congrArg _ hc
  | [], hc => simp at hc

/-- Every parser's remainder is a suffix of its input: the parser consumes
a prefix and leaves the rest ([formatter.requirements]: `parse` consumes
the range up to the first unmatched character). -/
theorem parseNonnegativeInteger_suffix : ∀ s n r, parseNonnegativeInteger s = some (n, r) → r <:+ s := by
  intro s n r h
  simp only [parseNonnegativeInteger] at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨s.take (s.takeWhile isAsciiDigit).length, List.take_append_drop _ s⟩

/-- Common shape of the component proofs: the impossible leaves are closed
from `none = some _`, the trivial ones by reflexivity of suffixes. -/
theorem parseArgId_suffix : ∀ s n r, parseArgId s = some (n, r) → r <:+ s := by
  intro s n r h
  cases s with
  | nil => simp [parseArgId] at h
  | cons c l =>
      simp only [parseArgId] at h
      split at h
      · injection ‹c :: l = '0' :: _› with h1 h2
        subst h1; subst h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨['0'], by simp⟩
      · split at h
        · exact parseNonnegativeInteger_suffix _ _ _ h
        · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem parseBracedArgId_suffix : ∀ s id r, parseBracedArgId s = some (id, r) → r <:+ s := by
  intro s id r h
  cases s with
  | nil => simp [parseBracedArgId] at h
  | cons c l =>
      simp only [parseBracedArgId] at h
      split at h
      · injection ‹c :: l = '{' :: '}' :: _› with h1 h2
        subst h1; subst h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨['{', '}'], by simp⟩
      · injection ‹c :: l = '{' :: _› with h1 h2
        subst h1
        split at h
        · obtain ⟨pre, hpre⟩ := parseArgId_suffix _ _ _ (by assumption)
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rw [h2]
          exact ⟨'{' :: pre ++ ['}'], by simp [hpre, List.cons_append]⟩
        · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem parseWidth_suffix : ∀ s w r, parseWidth s = some (w, r) → r <:+ s := by
  intro s w r h
  cases s with
  | nil => simp [parseWidth] at h
  | cons c l =>
      simp only [parseWidth] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨id, r'⟩, hid, hr⟩ := h
        obtain ⟨pre, hpre⟩ := parseBracedArgId_suffix (c :: l) id r' hid
        simp only [Prod.mk.injEq] at hr
        obtain ⟨_, rfl⟩ := hr
        exact ⟨pre, hpre⟩
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨n, r'⟩, hn, hr⟩ := h
          obtain ⟨pre, hpre⟩ := parseNonnegativeInteger_suffix (c :: l) n r' hn
          simp only [Prod.mk.injEq] at hr
          obtain ⟨_, rfl⟩ := hr
          exact ⟨pre, hpre⟩
        · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem parsePrecision_suffix : ∀ s p r, parsePrecision s = some (p, r) → r <:+ s := by
  intro s p r h
  cases s with
  | nil => simp [parsePrecision] at h
  | cons c l =>
      simp only [parsePrecision] at h
      split at h
      · injection ‹c :: l = '.' :: '{' :: _› with h1 h2
        subst h1
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨id, r'⟩, hid, hr⟩ := h
        obtain ⟨pre, hpre⟩ := parseBracedArgId_suffix _ _ _ hid
        simp only [Prod.mk.injEq] at hr
        obtain ⟨_, rfl⟩ := hr
        have hpre' : pre ++ r' = l := hpre
        rw [h2]
        exact ⟨['.'] ++ pre, by simp [hpre', h2, List.cons_append]⟩
      · injection ‹c :: l = '.' :: _› with h1 h2
        subst h1
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨n, r'⟩, hn, hr⟩ := h
        obtain ⟨pre, hpre⟩ := parseNonnegativeInteger_suffix _ _ _ hn
        simp only [Prod.mk.injEq] at hr
        obtain ⟨_, rfl⟩ := hr
        rw [h2]
        exact ⟨['.'] ++ pre, by simp [hpre, List.cons_append]⟩
      · exact absurd h (by simp)

theorem parseFillAlign_suffix : ∀ s fa r, parseFillAlign s = some (fa, r) → r <:+ s := by
  intro s fa r h
  cases s with
  | nil =>
      simp only [parseFillAlign, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨[], rfl⟩
  | cons c l =>
      cases l with
      | nil =>
          simp only [parseFillAlign] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨[c], by simp⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨[], rfl⟩
      | cons a rest =>
          simp only [parseFillAlign] at h
          split at h
          · split at h
            · rename_i al hal hne
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact ⟨[c, a], by simp⟩
            · split at h
              · rename_i al hal hne
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h
                exact ⟨[c], by simp⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h
                exact ⟨[], rfl⟩
          · split at h
            · rename_i al hal hne
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact ⟨[c], by simp⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact ⟨[], rfl⟩

/-- [format.string.general]/5: `parseStdFormatSpec` stops at `}` and
leaves it as the unmatched remainder. -/
theorem parseStdFormatSpec_close :
    parseStdFormatSpec "d}".toList = some ({ type := some 'd' }, "}".toList) := by decide

/-- `stdParse` throws `format_error` unless the whole range is parsed or the
character at the first unmatched position is `}`. -/
theorem stdParse_isOk (k : ArgKind) {I : FormatImpl} (f : ParsedFormatter I k)
    (ctx : BasicFormatParseContext) :
    (stdParse k f ctx).isOk = true ↔
      ((stdParsedSpec k ctx).map (fun n => n = (ctx.whole.drop ctx.pos).length
        ∨ (ctx.whole.drop ctx.pos)[n]? = some '}')).getD False := by
  simp only [stdParse]
  split
  · rename_i n hn
    rw [hn]
    simp only [Except.isOk, Except.toBool, true_iff, Option.map_some, Option.getD_some]
    simp only [stdParsedSpec] at hn
    split at hn
    · split at hn
      · split at hn
        · rename_i hcond
          simp only [Option.some.injEq] at hn
          subst hn
          cases hcond with
          | inl h => subst h; simp only [List.length_nil, Nat.sub_zero]; exact Or.inl trivial
          | inr h => exact Or.inr h
        · exact absurd hn (by simp)
      · exact absurd hn (by simp)
    · exact absurd hn (by simp)
  · rename_i h
    simp only [Except.isOk, Except.toBool]
    rw [h]
    simp

/-- On success, `stdParse` returns an iterator to the first unmatched
character, within `[pc.begin(), pc.end()]`. -/
theorem stdParse_pos (k : ArgKind) {I : FormatImpl} (f : ParsedFormatter I k)
    (ctx : BasicFormatParseContext) {g : ParsedFormatter I k} {r : Nat}
    (h : stdParse k f ctx = .ok (g, r)) :
    r = ctx.pos + (stdParsedSpec k ctx).getD 0 ∧ ctx.pos ≤ r
      ∧ r ≤ ctx.pos + (ctx.whole.drop ctx.pos).length := by
  simp only [stdParse] at h
  split at h
  · rename_i n hn
    cases h
    refine ⟨by simp only [hn, Option.getD_some], Nat.le_add_right _ _, ?_⟩
    simp only [stdParsedSpec] at hn
    split at hn
    · rename_i sp rest hps
      split at hn
      · split at hn
        · rename_i hcond
          simp only [Option.some.injEq] at hn
          subst hn
          cases hcond with
          | inl hl => subst hl; simp only [List.length_nil, Nat.sub_zero]; omega
          | inr _ => omega
        · exact absurd hn (by simp)
      · exact absurd hn (by simp)
    · exact absurd hn (by simp)
  · cases h

/-- `f.format(t, fc)` of the standard formatter: [format.string.std]
formatting with the parsed specification. -/
def stdFormat {I : FormatImpl} {k : ArgKind} {It : Type} (f : ParsedFormatter I k) (t : Arg)
    (_ctx : BasicFormatContext It) : Except FormatError (List Char) :=
  f.formatter.format f.spec 0 t

/-- The standard `formatter<T, charT>` for a kind meets the BasicFormatter
requirements ([formatter.requirements]), with the parsed specification
carried by the formatter object. -/
def stdMeetsBasicFormatter (I : FormatImpl) (k : ArgKind) (It : Type) :
    MeetsBasicFormatter (ParsedFormatter I k) Arg It where
  default := ⟨stdFormatter I k, default⟩
  parsedSpec _ := stdParsedSpec k
  parse := stdParse k
  format := stdFormat
  parse_ok_iff := stdParse_isOk k
  parse_pos := stdParse_pos k

/-- [format.functions] `vformat_to`, `format_to_n`, `formatted_size`:
"Expects: `formatter<remove_cvref_t<T_i>, charT>` meets the BasicFormatter
requirements for each `T_i` in `Args`" — the precondition of the calls, as
a property of the argument kinds. -/
def FormattersMeetBasicFormatter (I : FormatImpl) (kinds : List ArgKind) (It : Type) : Prop :=
  ∀ k ∈ kinds, Nonempty (MeetsBasicFormatter (ParsedFormatter I k) Arg It)

/-- The standard formatters meet the BasicFormatter requirements for every
kind, so the precondition of the formatting functions holds for every
argument list. -/
theorem stdFormatters_meet (I : FormatImpl) (kinds : List ArgKind) (It : Type) :
    FormattersMeetBasicFormatter I kinds It := by
  intro k _
  exact ⟨stdMeetsBasicFormatter I k It⟩

/-- The `format-spec` recognized by the standard formatter for a kind is all
of a valid specification. -/
theorem stdParsedSpec_of_valid {k : ArgKind} {sp : List Char} {s : StdFormatSpec}
    (h : parseStdFormatSpec sp = some (s, [])) (hv : validSpecFor k s = true)
    {ctx : BasicFormatParseContext} (hc : ctx.whole.drop ctx.pos = sp) :
    stdParsedSpec k ctx = some sp.length := by
  simp only [stdParsedSpec, hc, h, hv, ite_true, List.length_nil, Nat.sub_zero]
  simp

/-- No `format-spec` is recognized when the string does not start with one. -/
theorem stdParsedSpec_of_none {k : ArgKind} {ctx : BasicFormatParseContext}
    (h : parseStdFormatSpec (ctx.whole.drop ctx.pos) = none) :
    stdParsedSpec k ctx = none := by
  simp only [stdParsedSpec, h]

/-- [format.string.general]/5: a `}` ends the `format-spec`: the standard
formatter recognizes `"d}"` as the one-character specification `d`. -/
theorem stdParsedSpec_close : stdParsedSpec .int { whole := "d}".toList, pos := 0, nextArgId := 0 }
    = some 1 := by decide

/-- `parse` of the standard `int` formatter at `"d}"` succeeds and returns
an iterator to the `}`. -/
theorem stdParse_close :
    stdParse .int (⟨stdFormatter default .int, default⟩ : ParsedFormatter default .int)
        { whole := "d}".toList, pos := 0, nextArgId := 0 }
      = .ok (⟨stdFormatter default .int, { type := some 'd' }⟩, 1) := by
  simp only [stdParse, stdParsedSpec_close, stdParsedSpecValue]
  rfl

/-- [format.string.general]/5: a specification invalid for the type is not
recognized (`d` for a string), so `parse` throws `format_error`. -/
theorem stdParsedSpec_invalid : stdParsedSpec .string { whole := "d}".toList, pos := 0, nextArgId := 0 }
    = none := by decide

/-- No specification in an empty range: the whole range is parsed. -/
theorem stdParsedSpec_nil : stdParsedSpec .int { whole := [], pos := 0, nextArgId := 0 } = some 0 := by
  decide

/-- The `format` of the standard formatter is the [format.string.std]
formatting with the parsed specification. -/
theorem stdFormat_eq {I : FormatImpl} {k : ArgKind} {It : Type} {ctx : BasicFormatContext It}
    {f : ParsedFormatter I k} {t : Arg} :
    stdFormat f t ctx = f.formatter.format f.spec 0 t := rfl

end CppStd.Text.Part03

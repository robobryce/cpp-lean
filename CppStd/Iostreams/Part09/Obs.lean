import CppStd.Iostreams.Part09.Req

/-!
# Observers, allocation and `stem() + extension()`

The paragraphs of the observers and of decomposition that the member
definitions leave implicit: the allocator-based overloads of `string()` and
`generic_string()` ([fs.path.native.obs]/6, [fs.path.generic.obs]/4), the named
conversion overloads ([fs.path.native.obs]/7, [fs.path.generic.obs]/6), the
`generic_string()` example ([fs.path.generic.obs]/2), and the note on
`stem() + extension()` on non-POSIX operating systems ([fs.path.decompose]/13).
-/

namespace CppStd.Iostreams.Part09

open GenPath

/-! ## Allocation, [fs.path.native.obs]/5-6, [fs.path.generic.obs]/3-4 -/

/-- Storage for a character sequence, as allocated by an allocator. -/
structure Buffer where
  /-- The storage: the characters held, followed by spare room. -/
  data : List Char
  deriving Repr, Inhabited

/-- An allocator ([mem.req.allocator]): allocates storage for a given number
of characters. -/
structure Allocator where
  /-- Allocate storage for a sequence of characters. -/
  allocate : List Char → Buffer
  /-- The allocated storage holds the requested characters, possibly followed
  by spare room. -/
  data_append : ∀ (s : List Char), ∃ r, (allocate s).data = s ++ r

instance : Inhabited Allocator :=
  ⟨{ allocate := fun s => ⟨s⟩, data_append := fun s => ⟨[], (List.append_nil s).symm⟩ }⟩

/-- A `basic_string<EcharT, traits, Allocator>`: a sequence of characters held
in storage. -/
structure BasicString where
  /-- The storage holding the characters. -/
  buf : Buffer
  /-- The number of characters held. -/
  size : Nat
  deriving Repr, Inhabited

/-- The characters of a `basic_string`: the first `size` characters of its
storage. -/
def BasicString.chars (s : BasicString) : List Char := s.buf.data.take s.size

/-- "All memory allocation, including for the return value, shall be
performed by `a`": the string's storage is a block allocated by `a`. -/
def AllocatedBy (a : Allocator) (s : BasicString) : Prop := ∃ n, s.buf = a.allocate n

/-- `string<EcharT, traits, Allocator>(const Allocator& a)` ([fs.path.native.obs]/5):
returns `native()`, converted to the value type `t` if required
([fs.path.type.cvt]/2), in storage allocated by `a`. -/
def PathOS.stringWith (os : PathOS) (conv : EncodingConv os) (t : ValueType) (a : Allocator)
    (g : GenPath) : BasicString :=
  ⟨a.allocate (os.nativeAsString conv t g), (os.nativeAsString conv t g).length⟩

/-- `string()` returns `native()` ([fs.path.native.obs]/5). -/
theorem PathOS.stringWith_chars (os : PathOS) (conv : EncodingConv os) (t : ValueType) (a : Allocator)
    (g : GenPath) : (os.stringWith conv t a g).chars = os.nativeAsString conv t g := by
  simp only [PathOS.stringWith, BasicString.chars]
  obtain ⟨r, hr⟩ := a.data_append (os.nativeAsString conv t g)
  rw [hr, List.take_left]

/-- [fs.path.native.obs]/6 Remarks: all memory allocation for the result is
performed by `a`. -/
theorem PathOS.stringWith_allocatedBy (os : PathOS) (conv : EncodingConv os) (t : ValueType) (a : Allocator)
    (g : GenPath) : AllocatedBy a (os.stringWith conv t a g) := ⟨_, rfl⟩

/-- With the path's own value type no conversion is performed, so
`string()` yields `native()` itself ([fs.path.type.cvt]/2). -/
theorem PathOS.stringWith_self (os : PathOS) (conv : EncodingConv os) (a : Allocator) (g : GenPath) :
    (os.stringWith conv (valueTypeOf os.valueType) a g).chars = os.N g := by
  rw [PathOS.stringWith_chars, PathOS.nativeAsString_self]

/-- `generic_string<EcharT, traits, Allocator>(const Allocator& a)`
([fs.path.generic.obs]/3): returns the generic format pathname, converted to
the value type `t` if required, in storage allocated by `a`. -/
def PathOS.genericStringWith (os : PathOS) (conv : EncodingConv os) (t : ValueType) (a : Allocator)
    (g : GenPath) : BasicString :=
  ⟨a.allocate (os.genericAsString conv t g), (os.genericAsString conv t g).length⟩

/-- `generic_string()` returns the pathname in the generic format
([fs.path.generic.obs]/3). -/
theorem PathOS.genericStringWith_chars (os : PathOS) (conv : EncodingConv os) (t : ValueType) (a : Allocator)
    (g : GenPath) : (os.genericStringWith conv t a g).chars = os.genericAsString conv t g := by
  simp only [PathOS.genericStringWith, BasicString.chars]
  obtain ⟨r, hr⟩ := a.data_append (os.genericAsString conv t g)
  rw [hr, List.take_left]

/-- [fs.path.generic.obs]/4 Remarks: all memory allocation for the result is
performed by `a`. -/
theorem PathOS.genericStringWith_allocatedBy (os : PathOS) (conv : EncodingConv os) (t : ValueType) (a : Allocator)
    (g : GenPath) : AllocatedBy a (os.genericStringWith conv t a g) := ⟨_, rfl⟩

/-- With the path's own value type no conversion is performed, so
`generic_string()` yields the generic pathname itself ([fs.path.generic.obs]/4). -/
theorem PathOS.genericStringWith_self (os : PathOS) (conv : EncodingConv os) (a : Allocator) (g : GenPath) :
    (os.genericStringWith conv (valueTypeOf os.valueType) a g).chars = GenPath.text g := by
  rw [PathOS.genericStringWith_chars, PathOS.genericAsString_self]

/-- [fs.path.generic.obs]/1: the generic format observers use a single slash as
the directory-separator. -/
theorem genericStringWith_slash (os : PathOS) (conv : EncodingConv os) (a : Allocator) (g : GenPath) :
    (os.genericStringWith conv (valueTypeOf os.valueType) a g).chars = GenPath.text g :=
  os.genericStringWith_self conv a g

/-- The default allocator: fresh storage of the requested size. -/
def defaultAllocator : Allocator where
  allocate := fun s => ⟨s ++ List.replicate s.length ' '⟩
  data_append := fun s => ⟨List.replicate s.length ' ', rfl⟩

/-! ## The named conversion overloads, [fs.path.native.obs]/7, [fs.path.generic.obs]/5-6 -/

/-- `native_encoded_string()` ([fs.path.native.obs]/7): `native()` as a
`std::string`, i.e. in the `char` value type and the native ordinary encoding. -/
def PathOS.native_encoded_string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.nativeAsString conv .char g

/-- `wstring()` ([fs.path.native.obs]/7): `native()` in the native wide encoding. -/
def PathOS.wstring (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.nativeAsString conv .wcharT g

/-- `u8string()` ([fs.path.native.obs]/7): `native()` in UTF-8. -/
def PathOS.u8string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.nativeAsString conv .char8 g

/-- `u16string()` ([fs.path.native.obs]/7): `native()` in UTF-16. -/
def PathOS.u16string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.nativeAsString conv .char16 g

/-- `u32string()` ([fs.path.native.obs]/7): `native()` in UTF-32. -/
def PathOS.u32string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.nativeAsString conv .char32 g

/-- The conversion performed for the value type `t`: `native()` when `t` is
the path's own value type, the encoder's conversion otherwise
([fs.path.type.cvt]/2). -/
def PathOS.convertTo' (os : PathOS) (conv : EncodingConv os) (t : ValueType) (s : List Char) : List Char :=
  if GenPath.needsConversion os t then conv.convertTo t s else s

/-- [fs.path.native.obs]/7: each named overload returns `native()`, and the
conversion, if any, is the one [fs.path.cvt] prescribes for its value type
([fs.path.type.cvt]/2). -/
theorem PathOS.named_returns_native (os : PathOS) (conv : EncodingConv os) (g : GenPath) :
    os.native_encoded_string conv g = os.convertTo' conv .char (os.N g) ∧
      os.wstring conv g = os.convertTo' conv .wcharT (os.N g) ∧
      os.u8string conv g = os.convertTo' conv .char8 (os.N g) ∧
      os.u16string conv g = os.convertTo' conv .char16 (os.N g) ∧
      os.u32string conv g = os.convertTo' conv .char32 (os.N g) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- No conversion for the path's own value type ([fs.path.type.cvt]/2). -/
theorem PathOS.convertTo'_self (os : PathOS) (conv : EncodingConv os) (s : List Char) :
    os.convertTo' conv (valueTypeOf os.valueType) s = s := by
  simp only [PathOS.convertTo', GenPath.needsConversion_self, Bool.false_eq_true, ite_false]

/-- When a conversion is needed, the `EncodingConv` performs it. -/
theorem PathOS.convertTo'_conv (os : PathOS) (conv : EncodingConv os) (t : ValueType) (s : List Char)
    (h : GenPath.needsConversion os t = true) : os.convertTo' conv t s = conv.convertTo t s := by
  simp only [PathOS.convertTo', h, ite_true]

/-- On POSIX (`value_type` is `char`) `native_encoded_string()` is `native()`
unchanged. -/
theorem posix_native_encoded_string (conv : EncodingConv posix) (g : GenPath) :
    posix.native_encoded_string conv g = posix.N g := by
  have hc : GenPath.needsConversion posix .char = false := by simp [GenPath.needsConversion, posix_valueType]
  simp [PathOS.native_encoded_string, PathOS.nativeAsString, hc]

/-- On Windows (`value_type` is `wchar_t`) `wstring()` is `native()` unchanged. -/
theorem windows_wstring (conv : EncodingConv windows) (g : GenPath) :
    windows.wstring conv g = windows.N g := by
  have hc : GenPath.needsConversion windows .wcharT = false := by simp [GenPath.needsConversion, windows_valueType]
  simp [PathOS.wstring, PathOS.nativeAsString, hc]

/-- `generic_native_encoded_string()` ([fs.path.generic.obs]/5). -/
def PathOS.generic_native_encoded_string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.genericAsString conv .char g

/-- `generic_wstring()` ([fs.path.generic.obs]/5). -/
def PathOS.generic_wstring (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.genericAsString conv .wcharT g

/-- `generic_u8string()` ([fs.path.generic.obs]/5). -/
def PathOS.generic_u8string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.genericAsString conv .char8 g

/-- `generic_u16string()` ([fs.path.generic.obs]/5). -/
def PathOS.generic_u16string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.genericAsString conv .char16 g

/-- `generic_u32string()` ([fs.path.generic.obs]/5). -/
def PathOS.generic_u32string (os : PathOS) (conv : EncodingConv os) (g : GenPath) : List Char :=
  os.genericAsString conv .char32 g

/-- [fs.path.generic.obs]/6: each named overload returns the generic format
pathname, converted for its value type as [fs.path.cvt] prescribes. -/
theorem PathOS.generic_named_returns_text (os : PathOS) (conv : EncodingConv os) (g : GenPath) :
    os.generic_native_encoded_string conv g = os.convertTo' conv .char (GenPath.text g) ∧
      os.generic_wstring conv g = os.convertTo' conv .wcharT (GenPath.text g) ∧
      os.generic_u8string conv g = os.convertTo' conv .char8 (GenPath.text g) ∧
      os.generic_u16string conv g = os.convertTo' conv .char16 (GenPath.text g) ∧
      os.generic_u32string conv g = os.convertTo' conv .char32 (GenPath.text g) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- On Windows (`value_type` is `wchar_t`) `generic_wstring()` is the generic
pathname unchanged ([fs.path.generic.obs]/6). -/
theorem windows_generic_wstring (conv : EncodingConv windows) (g : GenPath) :
    windows.generic_wstring conv g = GenPath.text g := by
  have hc : GenPath.needsConversion windows .wcharT = false := by simp [GenPath.needsConversion, windows_valueType]
  simp [PathOS.generic_wstring, PathOS.genericAsString, hc]

/-! ## The example of [fs.path.generic.obs]/2 and `generic_display_string()` -/

/-- On an operating system that uses backslash as its preferred separator,
`path("foo\\bar").generic_string()` returns `"foo/bar"`
([fs.path.generic.obs]/2). -/
example : genericString (windows.parse "foo\\bar".toList) = "foo/bar".toList := by decide

/-- `generic_display_string()` ([fs.path.generic.obs]/7): `std::format("{:g}", *this)`. -/
def PathOS.genericDisplayString (os : PathOS) (g : GenPath) : List Char :=
  os.formatPath { generic := true } g

/-- `generic_display_string()` is the generic format pathname. -/
theorem PathOS.genericDisplayString_text (os : PathOS) (g : GenPath) :
    os.genericDisplayString g = GenPath.text g := by
  simp [PathOS.genericDisplayString, PathOS.formatPath]

/-- `display_string()` ([fs.path.native.obs]/9): `std::format("{}", *this)`. -/
def PathOS.displayStringFormat (os : PathOS) (g : GenPath) : List Char :=
  os.formatPath {} g

/-- `display_string()` is the native format pathname. -/
theorem PathOS.displayStringFormat_native (os : PathOS) (g : GenPath) :
    os.displayStringFormat g = os.N g := GenPath.formatPath_default os g

/-! ## `stem() + extension()`, [fs.path.decompose]/13 -/

/-- The concatenation of the native pathnames of `stem()` and `extension()`,
whose generic representation is chosen by `G` ([fs.path.concat]/1: the
model of adding two paths). -/
def GenPath.stemPlusExt (os : PathOS) (g : GenPath) : GenPath :=
  concatG os g.stemPath (os.N g.extensionPath)

/-- A filename element as a path has that filename as its generic pathname. -/
theorem ofElem_text {e : List Char} (h1 : e ≠ []) (h2 : e ≠ ['/']) : (ofElem e).text = e := by
  simp [ofElem, h1, h2, text, joinSep]

/-- A filename element as a path is well-formed. -/
theorem ofElem_Wf (os : PathOS) {e : List Char} (h1 : e ≠ []) (h2 : e ≠ ['/'])
    (hsep : ∀ c ∈ e, os.isSep c = false) (h3 : os.legal e = true) : (ofElem e).Wf os := by
  refine ⟨fun n hn => ?_, fun h => absurd h (by simp [ofElem, h1, h2] at h), fun h => ?_⟩
  · have hn' : n = e := by
      rw [ofElem, if_neg h2, if_neg h1] at hn
      simp only [List.mem_cons, List.not_mem_nil, false_or] at hn
      exact hn.elim id False.elim
    refine hn' ▸ ⟨h1, ?_, h3⟩
    exact List.all_eq_true.mpr fun c hc => by simp [hsep c hc]
  · simp [ofElem, h1, h2] at h

/-- A filename element whose prefixes are not root-names yields a path with no
root-name prefix in its filenames. -/
theorem ofElem_NoRootPrefix (os : PathOS) {e : List Char} (h1 : e ≠ []) (h2 : e ≠ ['/'])
    (h : ∀ q, q <+: e → os.isRootName q = false) : os.NoRootPrefix (ofElem e) := by
  intro p hp q hq
  rw [ofElem, if_neg h2, if_neg h1] at hp
  simp only [List.mem_cons, List.not_mem_nil, false_or] at hp
  exact h q (hp.elim (fun hp => hp ▸ hq) False.elim)

/-- On POSIX the native pathname of a filename element is the filename. -/
theorem ofElem_native_posix {e : List Char} (h1 : e ≠ []) (h2 : e ≠ ['/']) : posix.N (ofElem e) = e :=
  ofElem_text h1 h2

/-- On Windows the native pathname of a separator-free filename element is
the filename (`\` is only substituted for `/`). -/
theorem ofElem_native_windows {e : List Char} (h1 : e ≠ []) (h2 : e ≠ ['/'])
    (hsep : ∀ c ∈ e, windows.isSep c = false) : windows.N (ofElem e) = e := by
  show (GenPath.text (ofElem e)).map (fun c => if c == '/' then '\\' else c) = e
  rw [ofElem_text h1 h2]
  refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id e)
  simp only [windows, windowsCore] at hsep
  have h' := (Bool.or_eq_false_iff.mp (hsep c hc)).1
  simp [h']

/-- The conditions on an operating system under which `stem() + extension()`
recomposes `filename()`: the generic value is parsed back, the root-name is
stable, and the native pathname of a separator-free filename element is the
filename. -/
structure StemExtRecompose (os : PathOS) : Prop where
  /-- The native-to-generic conversion is the generic parser. -/
  G_parse : os.G = os.parse
  /-- The stable-root-name law. -/
  stable : os.RootStable
  /-- The native pathname of a separator-free non-empty filename element is
  the filename. -/
  native_ofElem : ∀ e, e ≠ [] → e ≠ ['/'] → (∀ c ∈ e, os.isSep c = false) → os.N (ofElem e) = e
  /-- The native pathname of the empty path is empty. -/
  native_default : os.N PathOS.default = []
  /-- Parsing the empty pathname yields the empty path. -/
  parse_nil : os.parse [] = PathOS.default

/-- POSIX satisfies the conditions. -/
theorem posix_StemExtRecompose : StemExtRecompose posix where
  G_parse := rfl
  stable := posix_RootStable
  native_ofElem := fun e h1 h2 _ => ofElem_native_posix h1 h2
  native_default := rfl
  parse_nil := rfl

/-- Windows satisfies the conditions. -/
theorem windows_StemExtRecompose : StemExtRecompose windows where
  G_parse := rfl
  stable := windows_RootStable
  native_ofElem := fun e h1 h2 hsep => ofElem_native_windows h1 h2 hsep
  native_default := rfl
  parse_nil := rfl

/-- Every character of the stem of a filename is a character of the filename. -/
theorem stemStr_mem (n : List Char) : ∀ c ∈ stemStr n, c ∈ n := by
  intro c hc
  by_cases h' : n = GenPath.dot
  · subst h'; simpa [stemStr] using hc
  by_cases h'' : n = GenPath.dotDot
  · subst h''; simpa [stemStr] using hc
  simp only [stemStr, h', h'', false_or, Bool.false_eq_true, if_false] at hc
  cases hl : lastPeriodIdx n with
  | none => simp only [hl] at hc; exact hc
  | some i => cases i with
    | zero => simp only [hl] at hc; exact hc
    | succ i =>
      simp only [hl] at hc
      exact List.mem_of_mem_take (by simpa using hc)

/-- Every character of the extension of a filename is a character of the filename. -/
theorem extensionStr_mem (n : List Char) : ∀ c ∈ extensionStr n, c ∈ n := by
  intro c hc
  by_cases h' : n = GenPath.dot
  · subst h'; simp [extensionStr] at hc
  by_cases h'' : n = GenPath.dotDot
  · subst h''; simp [extensionStr] at hc
  simp only [extensionStr, h', h'', false_or, Bool.false_eq_true, if_false] at hc
  cases hl : lastPeriodIdx n with
  | none => simp only [hl] at hc; exact absurd hc (by simp)
  | some i => cases i with
    | zero => simp only [hl] at hc; exact absurd hc (by simp)
    | succ i =>
      simp only [hl] at hc
      exact List.mem_of_mem_drop (by simpa using hc)

/-- The stem of a non-empty filename is non-empty. -/
theorem stemStr_ne_nil {n : List Char} (h : n ≠ []) : stemStr n ≠ [] := by
  intro hs
  by_cases h' : n = GenPath.dot
  · subst h'; simp [stemStr] at hs; exact h (by rw [hs])
  by_cases h'' : n = GenPath.dotDot
  · subst h''; simp [stemStr] at hs; exact h (by rw [hs])
  simp only [stemStr, h', h'', false_or, Bool.false_eq_true, if_false] at hs
  cases hl : lastPeriodIdx n with
  | none => simp only [hl] at hs; exact h hs
  | some i => cases i with
    | zero => simp only [hl] at hs; exact h hs
    | succ i =>
      simp only [hl] at hs
      rw [List.take_eq_nil_iff] at hs
      rcases hs with hs | hs
      · exact absurd hs (by omega)
      · exact h hs

/-- The stem of a filename containing no separator is not the root-directory
element `/` (and is not `[]`). -/
theorem stemStr_not_rootDir (os : PathOS) {n : List Char} (hne : n ≠ [])
    (hsep : ∀ c ∈ n, os.isSep c = false) : stemStr n ≠ ['/'] := by
  intro hs
  have hm := stemStr_mem n '/' (by rw [hs]; exact List.mem_cons_self)
  have := hsep '/' hm
  rw [os.sep_slash] at this
  exact Bool.noConfusion this

/-- The extension of a filename containing no separator is not the root-directory
element `/`. -/
theorem extensionStr_not_rootDir (os : PathOS) {n : List Char}
    (hsep : ∀ c ∈ n, os.isSep c = false) : extensionStr n ≠ ['/'] := by
  intro hs
  have hm := extensionStr_mem n '/' (by rw [hs]; exact List.mem_cons_self)
  have := hsep '/' hm
  rw [os.sep_slash] at this
  exact Bool.noConfusion this

/-- A non-empty last element is an element of the path's relative path. -/
theorem lastElem_mem_relElems {g : GenPath} (h : g.lastElem ≠ []) : g.lastElem ∈ g.relElems := by
  simp only [lastElem] at h
  refine List.mem_of_getLast? ?_
  simp only [lastElem]
  cases hg : g.relElems.getLast? with
  | none => rw [hg] at h; simp at h
  | some a => rfl

/-- A non-empty last element is a filename of the path. -/
theorem lastElem_mem_names {g : GenPath} (h : g.lastElem ≠ []) : g.lastElem ∈ g.names := by
  have hmem := lastElem_mem_relElems h
  simp only [relElems] at hmem
  cases ht : g.trailing with
  | true => simp [lastElem, relElems, ht] at h
  | false => simpa [ht] using hmem

/-- A well-formed path's filenames contain no directory-separator and only
permitted characters. -/
theorem Wf_names_sep {os : PathOS} {g : GenPath} (hw : g.Wf os) {n : List Char} (h : n ∈ g.names) :
    ∀ c ∈ n, os.isSep c = false := by
  intro c hc
  have := List.all_eq_true.mp (hw.1 _ h).2.1 c hc
  simpa using this

/-- A well-formed path's filenames are permitted. -/
theorem Wf_names_legal {os : PathOS} {g : GenPath} (hw : g.Wf os) {n : List Char} (h : n ∈ g.names) :
    os.legal n = true := (hw.1 _ h).2.2

/-- The last element of a well-formed path with a non-empty last element
contains no directory-separator, is permitted and is not the root-directory
element. -/
theorem Wf_lastElem {os : PathOS} {g : GenPath} (hw : g.Wf os) (h : g.lastElem ≠ []) :
    (∀ c ∈ g.lastElem, os.isSep c = false) ∧ os.legal g.lastElem = true ∧ g.lastElem ≠ ['/'] := by
  have hmem := lastElem_mem_names h
  have hsep := Wf_names_sep hw hmem
  refine ⟨hsep, Wf_names_legal hw hmem, fun hs => ?_⟩
  have := hsep '/' (by rw [hs]; exact List.mem_cons_self)
  rw [os.sep_slash] at this
  exact Bool.noConfusion this

/-- The native pathname of the filename of a well-formed path is the filename
itself. -/
theorem StemExtRecompose.native_filename (os : PathOS) (h : StemExtRecompose os) {g : GenPath}
    (hw : g.Wf os) (hne : g.lastElem ≠ []) : os.N g.filenamePath = g.lastElem := by
  obtain ⟨hsep, hlegal, hslash⟩ := Wf_lastElem hw hne
  rw [filenamePath, if_neg (by intro h'; have := lastElem_mem_relElems hne; rw [h'] at this; simp at this)]
  exact h.native_ofElem _ hne hslash hsep

/-- [fs.path.decompose]/13: on an operating system satisfying the round-trip
conditions (as POSIX and Windows do for paths without drive-name-prefixed
filenames), `p.stem() + p.extension() == p.filename()`. -/
theorem stemPlusExt_eq_filename (os : PathOS) (h : StemExtRecompose os) {g : GenPath} (hw : g.Wf os)
    (hr : os.NoRootPrefix g) : g.stemPlusExt os = g.filenamePath := by
  rw [GenPath.stemPlusExt]
  by_cases hf : g.lastElem = []
  · -- The filename is the empty element: stem, extension and filename are
    -- all the empty path, and `G([] ++ [])` is the empty path.
    have hstem : g.stemPath = PathOS.default := by
      rw [stemPath, hf]
      by_cases hre : g.relElems = []
      · rw [if_pos hre]
      · rw [if_neg hre]; rfl
    have hext : g.extensionPath = PathOS.default := by
      rw [extensionPath, hf]
      by_cases hre : g.relElems = []
      · rw [if_pos hre]
      · rw [if_neg hre]; rfl
    have hfn : g.filenamePath = PathOS.default := by
      rw [filenamePath]
      by_cases hre : g.relElems = []
      · rw [if_pos hre]
      · rw [if_neg hre]; show ofElem g.lastElem = _
        rw [hf]; rfl
    rw [hstem, hext, hfn]
    simp only [concatG]
    show os.G (os.N PathOS.default ++ os.N PathOS.default) = _
    rw [h.G_parse, h.native_default]
    exact h.parse_nil
  · -- A real filename: its stem and extension are separator-free, so their
    -- native pathnames are themselves, and parsing their concatenation (which
    -- is the filename) gives the filename as a path.
    obtain ⟨hsep, hlegal, hslash⟩ := Wf_lastElem hw hf
    have hmem : g.lastElem ∈ g.names := lastElem_mem_names hf
    have hre : g.relElems ≠ [] := by
      intro h'
      have := lastElem_mem_relElems hf
      rw [h'] at this; simp at this
    have hsf : ∀ c ∈ stemStr g.lastElem, os.isSep c = false := fun c hc => hsep c (stemStr_mem _ c hc)
    have hes : ∀ c ∈ extensionStr g.lastElem, os.isSep c = false := fun c hc => hsep c (extensionStr_mem _ c hc)
    have h1 : os.N (ofElem (stemStr g.lastElem)) = stemStr g.lastElem :=
      h.native_ofElem _ (stemStr_ne_nil hf) (stemStr_not_rootDir os hf hsep) hsf
    have h2 : os.N (ofElem (extensionStr g.lastElem)) = extensionStr g.lastElem := by
      by_cases he : extensionStr g.lastElem = []
      · rw [he]; exact h.native_default
      · exact h.native_ofElem _ he (extensionStr_not_rootDir os hsep) hes
    rw [stemPath, if_neg hre, extensionPath, if_neg hre, filenamePath, if_neg hre]
    simp only [concatG]
    show os.G (os.N (ofElem (stemStr g.lastElem)) ++ os.N (ofElem (extensionStr g.lastElem))) = _
    rw [h1, h2, h.G_parse, stem_append_extension g.lastElem]
    conv => lhs; rw [← ofElem_text hf hslash]
    exact PathOS.parse_text os h.stable (ofElem g.lastElem) (ofElem_Wf os hf hslash hsep hlegal)
      (ofElem_NoRootPrefix os hf hslash (fun q hq => hr g.lastElem hmem q hq))

/-! ### The decomposition examples of [fs.path.decompose]/7, /9, /11 on Windows -/

/-- Parses a Windows pathname into the model. -/
def wp (s : String) : GenPath := windows.parse s.toList

/-- [fs.path.decompose]/7 on Windows: `filename()` of a pathname with a
root-directory and a trailing slash. -/
example : (wp "/foo/bar.txt").filenamePath = wp "bar.txt" := by rfl
example : (wp "/foo/bar/").filenamePath = wp "" := by rfl
example : (wp "c:/foo").rootPath = wp "c:/" := by rfl

/-- [fs.path.decompose]/9 on Windows: `stem()` and `extension()`. -/
example : (wp "/foo/bar.txt").stemPath = wp "bar" := by rfl
example : (wp "foo.bar.baz.tar").extensionPath = wp ".tar" := by rfl
example : (wp "/foo/.profile").stemPath = wp ".profile" := by rfl
example : (wp "/foo/.profile").extensionPath = wp "" := by rfl
example : (wp "..bar").stemPath = wp "." := by rfl

/-- [fs.path.decompose]/11 on Windows: `parent_path()`. -/
example : (wp "/a/d").parentPath = wp "/a/" := by rfl
example : (wp "/a/d/").parentPath = wp "/a/d" := by rfl
example : (wp "/").parentPath = wp "/" := by rfl

/-- [fs.path.decompose]/13 on Windows for a filename that is not a drive name:
`stem() + extension() == filename()`. -/
example :
    (wp "/foo/bar.txt").stemPlusExt windows = (wp "/foo/bar.txt").filenamePath := by decide

/-! ### The note's counterexample: a drive-name-prefixed filename on Windows -/

/-- [fs.path.decompose]/13: on a non-POSIX operating system it is possible that
`p.stem() + p.extension() == p.filename()` is `false` even though the generic
format pathnames are the same: on Windows, the filename `c:` of `path("a/c:")`
has stem `c:` and no extension, and adding them yields a path whose root-name
is `c:`, which is not equal to the filename `c:`. -/
example :
    (windows.parse "a/c:".toList).stemPlusExt windows ≠ (windows.parse "a/c:".toList).filenamePath := by
  decide

/-- The two paths of the counterexample have the same native pathname: the
difference is only in how the characters are interpreted ([fs.path.decompose]/13). -/
example :
    windows.N ((windows.parse "a/c:".toList).stemPlusExt windows) =
      windows.N (windows.parse "a/c:".toList).filenamePath := by decide

end CppStd.Iostreams.Part09

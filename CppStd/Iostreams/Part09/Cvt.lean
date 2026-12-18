import CppStd.Iostreams.Part09.PathMore

/-!
# Conversion paragraphs: [fs.path.fmt.cvt]/1, /3, /6, /8 and [fs.path.type.cvt]/3

This module adds the content of the conversion paragraphs that the member
definitions leave implicit: the conditions under which no format conversion
is needed ([fs.path.fmt.cvt]/1) and those under which native and generic
arguments cannot be distinguished (/3); the "acts as if it stores" model of a
path object (/6); the choice of the other representation when a pathname is
derived (/8); the Windows round trip `G(N(g)) = g`; and a partial encoding
conversion whose result is unspecified when the target encoding has no
representation for a source character ([fs.path.type.cvt]/3).
-/

namespace CppStd.Iostreams.Part09

open GenPath

/-! ## When no format conversion is needed, [fs.path.fmt.cvt]/1 -/

/-- [fs.path.fmt.cvt]/1: the format conversions of this subclause are not
applied on an operating system where (a) the generic format is acceptable as
a native path, (b) there is no need to distinguish native and generic format
in function arguments because every character sequence is acceptable as a
native path, and (c) paths for regular files and paths for directories share
the same syntax, so no conversion distinguishes them. -/
structure PathOS.NoConversionNeeded (os : PathOS) : Prop where
  /-- The generic format is acceptable as a native path. -/
  generic_isNative : ∀ g : GenPath, os.isNative (GenPath.text g) = true
  /-- Every character sequence is acceptable as a native path, so no
  argument needs to be taken in the generic format. -/
  all_isNative : ∀ s : List Char, os.isNative s = true
  /-- The native pathname of a path is its generic pathname: directory paths
  and regular-file paths are written alike. -/
  native_isText : ∀ g : GenPath, os.native_of g = GenPath.text g

/-- [fs.path.fmt.cvt]/1: the generic-to-native conversion is not applied: `N`
is the identity and `G` is the generic parser. -/
theorem PathOS.NoConversionNeeded.N_text (os : PathOS) (h : os.NoConversionNeeded) (g : GenPath) :
    os.N g = GenPath.text g := h.native_isText g

/-- POSIX needs no format conversion ([fs.path.fmt.cvt]/1). -/
theorem posix_NoConversionNeeded : posix.NoConversionNeeded :=
  ⟨fun _ => posix_isNative _, posix_isNative, fun _ => rfl⟩

/-- [fs.path.fmt.cvt]/1: when no conversion is needed, the detected format of
every argument is the native format (which coincides with the generic one). -/
theorem PathOS.NoConversionNeeded.detectedFormat (os : PathOS) (h : os.NoConversionNeeded)
    (s : List Char) : os.detectedFormat s = .native_format := by
  simp only [PathOS.detectedFormat, h.all_isNative s, ite_true]

/-- [fs.path.fmt.cvt]/1: when no conversion is needed, an argument in detected
format is taken as native, and the other representation is obtained by `G`. -/
theorem PathOS.NoConversionNeeded.ofFormat_auto (os : PathOS) (h : os.NoConversionNeeded)
    (s : List Char) : os.ofFormat s .auto_format = os.G s :=
  ofFormat_auto_native os s (h.all_isNative s)

/-- [fs.path.fmt.cvt]/1 (a): the generic format is acceptable as a native
path, so constructing from a generic pathname in native format and parsing it
give the same well-formedness. -/
theorem PathOS.NoConversionNeeded.native_of_parse (os : PathOS) (h : os.NoConversionNeeded)
    (s : List Char) : os.N (os.parse s) = GenPath.text (os.parse s) := h.native_isText _

/-! ## Distinguishing the formats, [fs.path.fmt.cvt]/3 -/

/-- [fs.path.fmt.cvt]/3: an operating system has no unambiguous way to
distinguish native format from generic format arguments when every character
sequence is acceptable as a native path; the implementation then never needs
to disambiguate. -/
def PathOS.NoDisambiguation (os : PathOS) : Prop := ∀ s : List Char, os.isNative s = true

/-- [fs.path.fmt.cvt]/3: ... an operating system for which disambiguation is
needed has some character sequence that is not acceptable as a native path. -/
def PathOS.Disambiguates (os : PathOS) : Prop := ∃ s : List Char, os.isNative s = false

/-- By design ([fs.path.fmt.cvt]/3), an implementation for an operating system
without disambiguation takes every argument to be in the native format. -/
theorem PathOS.NoDisambiguation.detectedFormat (os : PathOS) (h : os.NoDisambiguation)
    (s : List Char) : os.detectedFormat s = .native_format := by
  simp only [PathOS.detectedFormat, h s, ite_true]

/-- [fs.path.fmt.cvt]/3: the two conditions are each other's negation. -/
theorem PathOS.disambiguates_iff (os : PathOS) : os.Disambiguates ↔ ¬ os.NoDisambiguation := by
  constructor
  · intro ⟨s, hs⟩ h; rw [h s] at hs; exact Bool.noConfusion hs
  · intro h
    by_cases ha : ∃ s : List Char, os.isNative s = false
    · exact ha
    · exfalso
      apply h
      intro s
      by_cases hs : os.isNative s = true
      · exact hs
      · exact absurd ⟨s, Bool.not_eq_true _ |>.mp hs⟩ ha

/-- [fs.path.fmt.cvt]/3: an implementation for an operating system where
disambiguation is needed distinguishes the formats: a sequence that is not
acceptable as a native path is taken in the generic format and parsed. -/
theorem PathOS.Disambiguates.distinguishes (os : PathOS) (h : os.Disambiguates) :
    ∃ s : List Char, os.detectedFormat s = .generic_format ∧ os.ofFormat s .auto_format = os.parse s := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, detectedFormat_eq os s |>.mpr hs, ofFormat_auto_generic os s hs⟩

/-- POSIX does not need to disambiguate ([fs.path.fmt.cvt]/3). -/
theorem posix_NoDisambiguation : posix.NoDisambiguation := posix_isNative

/-- The Windows model does not need to disambiguate either. -/
theorem windows_NoDisambiguation : windows.NoDisambiguation := windows_isNative

/-- A detected-format argument is in the generic format exactly when it is
not acceptable as a native path; this is the only way the implementation
distinguishes the formats ([fs.path.fmt.cvt]/2-3). -/
theorem PathOS.detectedFormat_native_iff (os : PathOS) (s : List Char) :
    os.detectedFormat s = .native_format ↔ os.isNative s = true := by
  simp only [PathOS.detectedFormat]
  split <;> simp_all

/-! ## The two representations of a path object, [fs.path.fmt.cvt]/6 -/

/-- [fs.path.fmt.cvt]/6: a path stores a native format pathname and acts as if
it also stored a generic format pathname; the implementation can generate the
generic format pathname from the native one (and possibly other information,
`info`) when requested. -/
structure PathOS.PathStore (os : PathOS) where
  /-- The stored native format pathname. -/
  native : List Char
  /-- Other information the implementation may use when generating the
  generic format pathname. -/
  info : Nat
  /-- The implementation's function generating the generic format pathname
  from the native pathname and the other information. -/
  generate : List Char → Nat → GenPath
  /-- The generic format pathname, generated when requested. -/
  generic : GenPath := generate native info

/-- [fs.path.fmt.cvt]/5, /7: the store of a path whose generic representation
is `g`: the native pathname is `N(g)`, and the generic pathname is generated
from it by the implementation's `G` (no other information). -/
def PathOS.storeOf (os : PathOS) (g : GenPath) : os.PathStore where
  native := os.N g
  info := 0
  generate := fun n _ => os.G n

/-- The stored native pathname is `N(g)`. -/
theorem PathOS.storeOf_native (os : PathOS) (g : GenPath) : (os.storeOf g).native = os.N g := rfl

/-- [fs.path.fmt.cvt]/6: the generic pathname the store acts as if it held is
`G(N(g))`; it equals the original generic representation when the round trip
of /4 holds. -/
theorem PathOS.storeOf_generic (os : PathOS) (g : GenPath) :
    (os.storeOf g).generic = os.G (os.N g) := rfl

/-- On POSIX the generated generic pathname is the original one. -/
theorem posix_storeOf_generic {g : GenPath} (hw : g.Wf posix) :
    (posix.storeOf g).generic = g := posix_G_N hw

/-- [fs.path.native.obs]/2 and [fs.path.generic.obs]/3: `native()` returns the
stored pathname and `generic_string()` the generated one. -/
theorem PathOS.storeOf_observers (os : PathOS) (g : GenPath) :
    (os.storeOf g).native = os.native_of g ∧ (os.storeOf g).generic = os.G (os.N g) := ⟨rfl, rfl⟩

/-! ## The other representation of a derived pathname, [fs.path.fmt.cvt]/8 -/

/-- [fs.path.fmt.cvt]/8: a generic value `q` "converts to" `p` when `G(N(q)) = p`. -/
def PathOS.convertsTo (os : PathOS) (q p : GenPath) : Prop := os.G (os.N q) = p

/-- [fs.path.fmt.cvt]/8: when the new value `p` of one representation is derived
from the representation of another path, the implementation chooses a value
`choose p` for the other representation that converts to `p` whenever any
value does. -/
def PathOS.OtherReprChoice (os : PathOS) (choose : GenPath → GenPath) : Prop :=
  ∀ p : GenPath, (∃ q, os.convertsTo q p) → os.convertsTo (choose p) p

/-- The identity is a valid choice whenever every well-formed generic value is
in the image of `G ∘ N` ([fs.path.fmt.cvt]/4: `G(N(g)) = g`). -/
theorem PathOS.otherReprChoice_id (os : PathOS)
    (h : ∀ g : GenPath, g.Wf os → os.G (os.N g) = g) :
    ∀ p : GenPath, p.Wf os → (∃ q, os.convertsTo q p) → os.convertsTo (id p) p := by
  intro p hw _
  show os.G (os.N p) = p
  exact h p hw

/-- On POSIX every derived representation is the generic value itself: `p /= q`
derives its generic value from `p` and `q`, and it converts to itself. -/
theorem posix_otherReprChoice_append {p q : GenPath} (hp : p.Wf posix) (hq : q.Wf posix) :
    posix.convertsTo (appendG posix p q) (appendG posix p q) :=
  posix_appendG_converts hp hq

/-! ## The Windows round trip, [fs.path.fmt.cvt]/4 -/

theorem takeWhile_map {α β : Type _} (q : β → Bool) (f : α → β) (l : List α) :
    (l.map f).takeWhile q = (l.takeWhile (fun x => q (f x))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons, ih]
    by_cases h : q (f a) = true
    · simp only [h, ite_true, List.map_cons]
    · simp only [h, Bool.false_eq_true, ite_false]; rfl

/-- The non-separator prefix of a sequence is unchanged by a substitution
that fixes non-separators. -/
theorem takeWhile_map_id (isSep : Char → Bool) (f : Char → Char) (hid : ∀ c, isSep c = false → f c = c) :
    ∀ (l : List Char), (l.takeWhile (fun x => !isSep x)).map f = l.takeWhile (fun x => !isSep x) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.takeWhile_cons]
    by_cases h : (!isSep a) = true
    · have h' : isSep a = false := by simpa using h
      simp only [h, ite_true, List.map_cons, hid a h', ih]
    · simp only [h, Bool.false_eq_true, ite_false, List.map_nil]

theorem dropWhile_map {α β : Type _} (q : β → Bool) (f : α → β) (l : List α) :
    (l.map f).dropWhile q = (l.dropWhile (fun x => q (f x))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.dropWhile_cons, List.dropWhile_cons, ih]
    by_cases h : q (f a) = true
    · simp only [h, ite_true]
    · simp only [h, Bool.false_eq_true, ite_false, List.map_cons]

/-- Splitting a sequence into words is unchanged by a substitution that
preserves which characters are separators. -/
theorem words_map (isSep : Char → Bool) (f : Char → Char) (h : ∀ c, isSep (f c) = isSep c)
    (hid : ∀ c, isSep c = false → f c = c) :
    ∀ (n : Nat) (l : List Char), l.length ≤ n → PathOS.words isSep (l.map f) = PathOS.words isSep l := by
  intro n
  induction n with
  | zero =>
    intro l hl
    have hl0 : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hl0; rfl
  | succ m ih =>
    intro l hl
    cases l with
    | nil => rfl
    | cons c cs =>
      have hcs : cs.length ≤ m := by
        simp only [List.length_cons] at hl; omega
      rw [List.map_cons, PathOS.words_cons, PathOS.words_cons, h c]
      by_cases hc : isSep c = true
      · simp only [hc, ite_true]
        exact ih cs hcs
      · have hq : (fun x => !isSep (f x)) = (fun x => !isSep x) := by funext x; rw [h x]
        rw [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ite_false, hid c hc]
        rw [takeWhile_map, dropWhile_map, hq, takeWhile_map_id isSep f hid cs]
        exact congrArg _ (ih (List.dropWhile (fun x => !isSep x) cs)
          (Nat.le_trans (PathOS.length_dropWhile_le (fun x => !isSep x) cs) hcs))

/-- The separators at both ends of a sequence are unchanged by a substitution
that preserves which characters are separators. -/
theorem head?_isSep_map (isSep : Char → Bool) (f : Char → Char)
    (h : ∀ c, isSep (f c) = isSep c) (l : List Char) :
    ((l.map f).head?.map isSep).getD false = (l.head?.map isSep).getD false := by
  rw [List.head?_map]
  cases hl : l.head? with
  | none => rfl
  | some c => simp only [Option.map_some, h c]

theorem getLast?_isSep_map (isSep : Char → Bool) (f : Char → Char)
    (h : ∀ c, isSep (f c) = isSep c) (l : List Char) :
    ((l.map f).getLast?.map isSep).getD false = (l.getLast?.map isSep).getD false := by
  rw [List.getLast?_map]
  cases hl : l.getLast? with
  | none => rfl
  | some c => simp only [Option.map_some, h c]

/-- What follows the root-name parses alike for a sequence and its image
under a substitution preserving separators. -/
theorem PathOS.parseRest_map (os : PathOS) (f : Char → Char) (hs : ∀ c, os.isSep (f c) = os.isSep c)
    (hid : ∀ c, os.isSep c = false → f c = c) (rest : List Char) :
    os.parseRest (rest.map f) = os.parseRest rest := by
  have hf : (fun x => os.isSep (f x)) = os.isSep := by funext x; exact hs x
  have hdrop : ∀ X : List Char, (X.map f).dropWhile os.isSep = (X.dropWhile os.isSep).map f := by
    intro X; rw [dropWhile_map os.isSep f X, hf]
  have hw : ∀ X : List Char, PathOS.words os.isSep (X.map f) = PathOS.words os.isSep X :=
    fun X => words_map os.isSep f hs hid X.length X (Nat.le_refl _)
  have hhead : ∀ X : List Char, (X.map f).head?.isSome = X.head?.isSome := by
    intro X; rw [List.head?_map, Option.isSome_map]
  have hlast : ∀ X : List Char,
      ((X.map f).getLast?.map os.isSep).getD false = (X.getLast?.map os.isSep).getD false :=
    fun X => getLast?_isSep_map os.isSep f hs X
  simp only [parseRest]
  rw [head?_isSep_map os.isSep f hs]
  by_cases hrd : (rest.head?.map os.isSep).getD false = true
  · simp only [hrd, ite_true, hdrop, hw, hhead, hlast]
  · simp only [hrd, Bool.false_eq_true, ite_false, hw, hhead, hlast]

/-- Parsing is unchanged by a substitution that preserves separators and
root-names (such as the Windows replacement of `/` by `\`). -/
theorem PathOS.parse_map (os : PathOS) (f : Char → Char)
    (hs : ∀ c, os.isSep (f c) = os.isSep c)
    (hrn : ∀ p, os.isRootName p = true → p.length = 2)
    (hrn2 : ∀ p, p.length = 2 → os.isRootName (p.map f) = os.isRootName p)
    (hrn3 : ∀ p, os.isRootName p = true → p.map f = p)
    (hid : ∀ c, os.isSep c = false → f c = c) :
    ∀ s : List Char, os.parse (s.map f) = os.parse s := by
  intro s
  have hlen : ∀ i, os.isRootName (List.take i (List.map f s)) = os.isRootName (List.take i s) := by
    intro i
    rw [← List.map_take]
    by_cases h : (List.take i s).length = 2
    · exact hrn2 _ h
    · have h2 : (List.take i s).length ≠ 2 := h
      have hm : os.isRootName (List.take i s) = false := by
        cases h3 : os.isRootName (List.take i s) with
        | false => rfl
        | true => exact absurd (hrn _ h3) h2
      have hm2 : os.isRootName ((List.take i s).map f) = false := by
        cases h3 : os.isRootName ((List.take i s).map f) with
        | false => rfl
        | true =>
          have hm3 := hrn _ h3
          rw [List.length_map] at hm3
          exact absurd hm3 h2
      rw [hm, hm2]
  have hroot : os.rootNameLen (s.map f) = os.rootNameLen s := by
    simp only [PathOS.rootNameLen, List.length_map]
    exact congrArg _ (List.filter_congr (l := List.range (s.length + 1)) (fun x _ => hlen x))
  have hrootOf : os.rootNameOf (s.map f) = os.rootNameOf s := by
    simp only [PathOS.rootNameOf, hroot, hlen (os.rootNameLen s)]
    by_cases hr : os.isRootName (List.take (os.rootNameLen s) s) = true
    · simp only [hr, ite_true, ← List.map_take]
      exact congrArg _ (hrn3 _ hr)
    · simp only [hr, Bool.false_eq_true, ite_false]
  have hrest : (s.map f).drop ((os.rootNameOf s).getD []).length =
      (s.drop ((os.rootNameOf s).getD []).length).map f := by rw [List.map_drop]
  simp only [parse, hrootOf]
  rw [hrest, PathOS.parseRest_map os f hs hid]

/-- The Windows model's root-names have length two and are unchanged by
replacing `/` by `\`. -/
theorem windows_isDriveName_len (p : List Char) (h : windows.isRootName p = true) : p.length = 2 :=
  isDriveName_len h

/-- A Windows root-name (a drive name) contains no slash, so replacing `/` by
`\\` leaves it unchanged. -/
theorem windows_sep_id : ∀ c, windows.isSep c = false → (if c == '/' then '\\' else c) = c := by
  intro c hc
  have hc' : c ≠ '/' := by
    intro h'; rw [h'] at hc; rw [windows, windowsCore] at hc; exact Bool.noConfusion hc
  simp [hc']

theorem windows_driveName_map_id (p : List Char) (h : windows.isRootName p = true) :
    p.map (fun c => if c == '/' then '\\' else c) = p := by
  have h2 : p.length = 2 := isDriveName_len h
  obtain ⟨a, b, rfl⟩ : ∃ a b, p = [a, b] := by
    cases p with
    | nil => exact absurd h2 (by simp)
    | cons a p => cases p with
      | nil => exact absurd h2 (by simp)
      | cons b p => cases p with
        | nil => exact ⟨a, b, rfl⟩
        | cons c p => exact absurd h2 (by simp)
  have hb : b = ':' := by
    rw [windows_isRootName] at h
    simp only [isDriveName, List.isEmpty_nil, Bool.true_and] at h
    rw [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  have ha : a ≠ '/' := by
    intro h'
    rw [h', windows_isRootName] at h
    exact absurd h (by simp [isDriveName])
  simp only [List.map_cons, List.map_nil, hb, List.cons.injEq]
  simp [ha]

/-- [fs.path.fmt.cvt]/4: on Windows, `G(N(g)) = g` for every well-formed path
whose filenames have no drive name as a prefix (the condition of
[fs.path.gen]/2): the native pathname differs from the generic one only by
the separator, and the parser reads both separators alike. -/
theorem windows_G_N {g : GenPath} (hw : g.Wf windows) (hr : windows.NoRootPrefix g) :
    windows.G (windows.N g) = g := by
  have h : ∀ c, windows.isSep ((fun c => if c == '/' then '\\' else c) c) = windows.isSep c := by
    intro c; by_cases hc : c = '/' <;> simp [windows, windowsCore, hc]
  have hid' : ∀ c, windows.isSep c = false → (if c == '/' then '\\' else c) = c := by
    intro c hc
    have hc' : c ≠ '/' := by
      intro h'; rw [h'] at hc; rw [windows, windowsCore] at hc; exact Bool.noConfusion hc
    simp [hc']
  have hm : (GenPath.text g).map (fun c => if c == '/' then '\\' else c) = windows.native_of g := rfl
  show windows.parse (windows.native_of g) = g
  rw [← hm, PathOS.parse_map windows _ h (fun p hp => isDriveName_len hp) (fun p hp => isDriveName_map p)
    windows_driveName_map_id windows_sep_id]
  exact windows_parse_text hw hr

/-- [fs.path.fmt.cvt]/4: on Windows, `N(G(n)) = n` for every native pathname
of a well-formed path (again without drive-name-prefixed filenames). -/
theorem windows_N_G {n : List Char} (h : ∃ g : GenPath, g.Wf windows ∧ windows.NoRootPrefix g ∧ n = windows.N g) :
    windows.N (windows.G n) = n := by
  obtain ⟨g, hw, hr, rfl⟩ := h
  rw [windows_G_N hw hr]

/-! ## Partial encoding conversions, [fs.path.type.cvt]/3 -/

/-- [fs.path.type.cvt]/2-3: a conversion to another value type and encoding,
character by character. A character for which the target encoding has no
representation yields `none`. -/
structure Encoder where
  /-- The code units of a character in the target encoding, `none` when the
  target encoding has no representation for it. -/
  encode : Char → Option (List Char)

/-- The conversion of a character sequence ([fs.path.type.cvt]/2): the
concatenation of the encodings of its characters; `none` when some source
character has no representation in the target encoding. -/
def Encoder.converts (e : Encoder) (s : List Char) : Option (List Char) :=
  s.foldr (fun c acc => e.encode c |>.bind fun d => acc.map (d ++ ·)) (some [])

/-- The empty sequence converts to the empty sequence. -/
theorem Encoder.converts_nil (e : Encoder) : e.converts [] = some [] := rfl

/-- The defining equation on a non-empty sequence. -/
theorem Encoder.converts_cons (e : Encoder) (c : Char) (s : List Char) :
    e.converts (c :: s) = (e.encode c).bind (fun d => (e.converts s).map (fun d' => d ++ d')) := rfl

/-- A sequence converts successfully exactly when each of its characters has a
representation in the target encoding. -/
theorem Encoder.converts_isSome_iff (e : Encoder) (s : List Char) :
    (e.converts s).isSome = true ↔ ∀ c ∈ s, (e.encode c).isSome = true := by
  induction s with
  | nil => simp [Encoder.converts_nil]
  | cons c s ih =>
    rw [Encoder.converts_cons]
    cases h : e.encode c with
    | none =>
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true]
      exact ⟨fun h' => h'.elim, fun hall => by
        have hc := hall c List.mem_cons_self
        rw [h] at hc
        exact absurd hc (by simp)⟩
    | some d =>
      rw [Option.bind_some, Option.isSome_map, ih]
      constructor
      · intro hall
        exact fun c' hc' => by
          rcases List.mem_cons.mp hc' with rfl | hc'
          · rw [h]; rfl
          · exact hall c' hc'
      · intro hall c' hc'; exact hall c' (List.mem_cons_of_mem _ hc')

/-- [fs.path.type.cvt]/3: the result of a conversion is defined when every
source character is representable; otherwise "the resulting converted
characters, if any, are unspecified". -/
def Encoder.behaviorClass (e : Encoder) (s : List Char) : CppStd.BehaviorClass :=
  if (e.converts s).isSome then .defined else .unspecified

/-- The classification: defined exactly when all source characters are
representable in the target encoding ([fs.path.type.cvt]/3). -/
theorem Encoder.behaviorClass_iff (e : Encoder) (s : List Char) :
    e.behaviorClass s = .defined ↔ ∀ c ∈ s, (e.encode c).isSome = true := by
  simp only [Encoder.behaviorClass]
  split
  · rename_i hs
    exact ⟨fun _ => (Encoder.converts_isSome_iff e s).mp hs, fun _ => rfl⟩
  · rename_i h
    rw [Encoder.converts_isSome_iff] at h
    exact ⟨fun h' => absurd h' (by simp), fun h2 => absurd h2 h⟩

/-- An encoder that represents every character ([fs.path.type.cvt]/2:
UTF-8, UTF-16 and UTF-32 represent all characters of the Unicode set, so a
conversion to them is defined for every source). -/
def Encoder.Total (e : Encoder) : Prop := ∀ c, (e.encode c).isSome = true

/-- A total encoder never produces an unspecified result. -/
theorem Encoder.Total.behaviorClass (e : Encoder) (h : e.Total) (s : List Char) :
    e.behaviorClass s = .defined := by
  rw [Encoder.behaviorClass]
  have hs : (e.converts s).isSome = true := Encoder.converts_isSome_iff e s |>.mpr (fun c _ => h c)
  simp only [hs, ite_true]

/-- The ISO/IEC 8859-1 facet of the example of [fs.path.construct]/6: each of
the 256 characters of Latin-1 is converted to its Unicode representation;
no other character occurs in a Latin-1 string. -/
def latin1 : Encoder where
  encode := fun c => if c.toNat < 256 then some [c] else none

/-- Every Latin-1 character is converted. -/
theorem latin1_encode (c : Char) (h : c.toNat < 256) : latin1.encode c = some [c] := by
  simp only [latin1, h, ite_true]

/-- Every character sequence of Latin-1 characters converts to its Unicode
representation. -/
theorem latin1_converts (s : List Char) (h : ∀ c ∈ s, c.toNat < 256) : latin1.converts s = some s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [Encoder.converts_cons, latin1_encode c (h c List.mem_cons_self),
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd)), Option.bind_some, Option.map_some]
    rfl

/-- An ordinary encoding that represents only ASCII: characters outside
ASCII have no representation, so a conversion yields an unspecified result
([fs.path.construct]/6: "for other native ordinary encodings some characters
may have no representation"). -/
def asciiOrdinary : Encoder where
  encode := fun c => if c.toNat < 128 then some [c] else none

/-- ASCII has no representation for the characters of Latin-1 beyond ASCII. -/
theorem asciiOrdinary_not_total : ¬ asciiOrdinary.Total := by
  intro h
  exact absurd (h 'é') (by decide)

/-- A Latin-1 character outside ASCII has no ASCII representation, so the
conversion of a string containing it is unspecified ([fs.path.type.cvt]/3). -/
theorem asciiOrdinary_latin1_unspecified (c : Char) (h : 128 ≤ c.toNat) (h2 : c.toNat < 256) :
    asciiOrdinary.behaviorClass [c] = .unspecified := by
  rw [Encoder.behaviorClass]
  have hnone : asciiOrdinary.encode c = none := by
    have h' : ¬ (c.toNat < 128) := by omega
    simp only [asciiOrdinary, h', ite_false]
  rw [Encoder.converts_cons, hnone, Option.bind_none, Option.isSome_none]
  rfl

/-- The value type and encoding conversion of [fs.path.type.cvt]/2 performed
by a concrete encoder for a value type `t`: no conversion when `t` is
`path::value_type`, the encoder's conversion otherwise ([fs.path.type.cvt]/3:
"implementations should not modify member function arguments if already of
type `path::value_type`"). -/
def PathOS.encodedAs (os : PathOS) (e : Encoder) (t : ValueType) (s : List Char) : Option (List Char) :=
  if GenPath.needsConversion os t then e.converts s else some s

/-- Arguments already of type `path::value_type` are not modified
([fs.path.type.cvt]/3). -/
theorem PathOS.encodedAs_self (os : PathOS) (e : Encoder) (s : List Char) :
    os.encodedAs e (valueTypeOf os.valueType) s = some s := by
  simp only [PathOS.encodedAs, GenPath.needsConversion_self, Bool.false_eq_true, ite_false]

/-- When a conversion is needed, the encoder performs it and the result is
unspecified exactly when a source character has no representation. -/
theorem PathOS.encodedAs_needs (os : PathOS) (e : Encoder) (t : ValueType) (s : List Char)
    (h : GenPath.needsConversion os t = true) : os.encodedAs e t s = e.converts s := by
  simp only [PathOS.encodedAs, h, ite_true]

/-- A total encoder gives a defined result for every value type. -/
theorem PathOS.encodedAs_total (os : PathOS) (e : Encoder) (ht : e.Total) (t : ValueType) (s : List Char) :
    (os.encodedAs e t s).isSome = true := by
  rw [PathOS.encodedAs]
  split
  · exact Encoder.converts_isSome_iff e s |>.mpr (fun c _ => ht c)
  · rfl

end CppStd.Iostreams.Part09

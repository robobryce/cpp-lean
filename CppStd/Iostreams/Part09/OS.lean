import CppStd.Iostreams.Part09.Generic

/-!
# Operating system models: POSIX and Windows

[fs.class.path.general]/9-10 gives two examples of operating system dependent
values: on POSIX-based systems `value_type` is `char` and the preferred
separator is `/`; on Windows-based systems `value_type` is `wchar_t` and the
preferred separator is `\`. This file instantiates `PathOS` for both and
discharges the `RootStable` law of `CppStd.Iostreams.Part09.Generic` for them.
The choices that the draft leaves implementation-defined are recorded in the
documentation of each field.
-/

namespace CppStd.Iostreams.Part09

/-! ## POSIX -/

/-- The POSIX operating system parameters, without the native-to-generic
conversion (added in `posix` below, since it is the generic parser itself). -/
def posixCore : PathOS where
  valueType := .char
  valueType_char := Or.inr rfl
  preferred := '/'
  isSep := fun c => c == '/'
  sep_pref := by decide
  sep_slash := by decide
  isRootName := fun _ => false
  root_nil := rfl
  legal := fun s => !(s.any (fun c => c = '\x00'))
  isAbsolute := fun s => s.head? = some '/'
  isNative := fun _ => true
  native_of := GenPath.text
  generic_of := fun _ => default

/-- The POSIX operating system: no root-names ([fs.path.generic]/5 note: "On a
POSIX-like operating system, it is impossible to have a root-name and a
relative-path without an intervening root-directory"), `/` as the only
separator, NUL as the only character not permitted in a filename, every
character sequence acceptable as a native path, native and generic formats
identical, so `N` is `text` and `G` is the generic parser. -/
def posix : PathOS := { posixCore with generic_of := posixCore.parse }

theorem posix_parse (s : List Char) : posix.parse s = posixCore.parse s := rfl

/-- POSIX has no root-names, so no prefix is one. -/
theorem posix_isRootName (s : List Char) : posix.isRootName s = false := by
  simp only [posix, posixCore]

/-- No prefix of the generic pathname is a root-name on POSIX. -/
theorem posix_rootNameLen (s : List Char) : posix.rootNameLen s = 0 := by
  rw [PathOS.rootNameLen, List.filter_eq_nil_iff.mpr (fun i _ h => Bool.noConfusion h),
    List.foldl_nil]

/-- `rootNameOf` never finds a root-name on POSIX. -/
theorem posix_rootNameOf (s : List Char) : posix.rootNameOf s = none := by
  simp only [PathOS.rootNameOf, posix_rootNameLen, List.take_zero, posix_isRootName, Bool.false_eq_true,
    ite_false]

/-- A well-formed POSIX path has no root-name element. -/
theorem posix_Wf_rootName {g : GenPath} (hw : g.Wf posix) : g.rootName = [] := by
  cases h : g.rootName with
  | nil => rfl
  | cons a l =>
    have hr := hw.2.2 (by rw [h]; simp)
    rw [posix_isRootName] at hr
    exact Bool.noConfusion hr

/-- POSIX paths satisfy the "no filename can be interpreted as a root-name"
condition of [fs.path.gen]/9 trivially. -/
theorem posix_NoRootPrefix (g : GenPath) : posix.NoRootPrefix g := by
  intro p _ q _
  exact posix_isRootName q

/-- The native and generic formats coincide on POSIX, so round-tripping is
the identity ([fs.path.fmt.cvt]/4: `G(N(g)) = g`). -/
theorem posix_RootStable : posix.RootStable := by
  intro g _ _
  simp only [posix_rootNameOf, posix_Wf_rootName ‹_›, ite_true]

/-- `text` and `parse` are inverse on well-formed POSIX paths. -/
theorem posix_parse_text {g : GenPath} (hw : g.Wf posix) : posix.parse (GenPath.text g) = g :=
  PathOS.parse_text posix posix_RootStable g hw (posix_NoRootPrefix g)

/-- On POSIX a native pathname contains an absolute path exactly when it
starts with the root-directory. -/
theorem posix_isAbsolute_text {g : GenPath} (hw : g.Wf posix) :
    posix.isAbsolute (posix.native_of g) = g.rootDir := by
  simp only [posix, posixCore, posix_Wf_rootName hw, GenPath.text, List.nil_append, List.append_assoc]
  cases hr : g.rootDir with
  | true => simp only [ite_true, List.singleton_append, List.head?_cons]; rfl
  | false =>
    simp only [ite_false, Bool.false_eq_true, List.nil_append, decide_eq_false_iff_not]
    intro h
    obtain ⟨ys, hy⟩ := List.head?_eq_some_iff.mp h
    cases hn : g.names with
    | nil =>
      rw [hn] at hy
      rw [hw.2.1 hn] at hy
      simp only [GenPath.joinSep] at hy
      simp at hy
    | cons p ps =>
      rw [hn] at hy
      rcases GenPath.joinSep_cons p ps with ⟨q, qs, hps, hje⟩ | ⟨hps, hje⟩
      all_goals
        rw [hje] at hy
        first
          | simp only [List.append_assoc] at hy
          | skip
        have hp : p ≠ [] := (hw.1 p (by rw [hn]; exact List.mem_cons_self ..)).1
        obtain ⟨a, pa, rfl⟩ := List.exists_cons_of_ne_nil hp
        simp only [List.cons_append, List.cons.injEq] at hy
        have hsep := List.all_eq_true.mp (hw.1 (a :: pa) (by rw [hn]; exact List.mem_cons_self ..)).2.1
          a List.mem_cons_self
        rw [hy.1] at hsep
        simp [posix, posixCore] at hsep

/-- Every character sequence is a native pathname on POSIX. -/
theorem posix_isNative (s : List Char) : posix.isNative s = true := by
  simp only [posix, posixCore]

/-- A detected-format argument is taken to be in the generic format if and
only if it matches the generic format and is not acceptable as a native path
([fs.path.fmt.cvt]/2); on POSIX every sequence is acceptable, so the format is
always the native one, which coincides with the generic one. -/
theorem posix_detectedFormat (s : List Char) :
    (if posix.isNative s = true then false else true) = false := by
  simp only [posix_isNative, ite_true]

/-! ## Windows -/

/-- A Windows root-name in this model: a drive letter followed by a colon,
the operating system dependent root-names of [fs.path.generic]/4. (The draft
notes that implementations may also treat `//host` as a root-name; this
model does not.) -/
def isDriveName : List Char → Bool
  | [] => false
  | [_] => false
  | c :: d :: rest => rest.isEmpty && d == ':' && c.isAlpha

theorem isDriveName_len {p : List Char} (h : isDriveName p = true) : p.length = 2 := by
  cases p with
  | nil => exact Bool.noConfusion h
  | cons c p =>
    cases p with
    | nil => exact Bool.noConfusion h
    | cons d p =>
      cases p with
      | nil => rfl
      | cons e p =>
        rw [show isDriveName (c :: d :: e :: p) = false from rfl] at h
        exact Bool.noConfusion h

/-- The Windows operating system parameters, without the native-to-generic
conversion. -/
def windowsCore : PathOS where
  valueType := .wcharT
  valueType_char := Or.inl rfl
  preferred := '\\'
  isSep := fun c => c == '/' || c == '\\'
  sep_pref := by decide
  sep_slash := by decide
  isRootName := isDriveName
  root_nil := rfl
  legal := fun s => !(s.any (fun c => c = '\x00'))
  isAbsolute := fun s => isDriveName (List.take 2 s) && (List.drop 2 s).head? == some '\\' 
  isNative := fun _ => true
  native_of := fun g => (GenPath.text g).map (fun c => if c == '/' then '\\' else c)
  generic_of := fun _ => default

/-- The Windows operating system: drive letters as root-names, `\` as the
preferred separator with `/` as the fallback separator, every character
sequence acceptable as a native path, and the generic-to-native conversion
replacing each `/` by `\`. -/
def windows : PathOS := { windowsCore with generic_of := windowsCore.parse }

theorem windows_parse (s : List Char) : windows.parse s = windowsCore.parse s := rfl

theorem windows_isRootName : windows.isRootName = isDriveName := rfl

theorem foldl_max_le_of_forall : ∀ (l : List Nat) (acc x : Nat), (∀ y ∈ l, y ≤ x) → acc ≤ x →
    l.foldl Nat.max acc ≤ x := by
  intro l
  induction l with
  | nil => intro acc x _ h; exact h
  | cons a l ih =>
    intro acc x hall hacc
    simp only [List.foldl_cons]
    exact ih _ x (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      (Nat.max_le.mpr ⟨hacc, hall a List.mem_cons_self⟩)

theorem isDriveName_slash : isDriveName ['/'] = false := by decide
theorem isDriveName_slash_cons (rest : List Char) : isDriveName ('/' :: rest) = false := by
  cases rest with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil =>
      have ha : (('/' : Char).isAlpha) = false := by decide
      simp only [isDriveName, List.isEmpty_nil, Bool.true_and, ha, Bool.and_false]
    | cons y rest =>
      have ha : (('/' : Char).isAlpha) = false := by decide
      simp only [isDriveName, List.isEmpty_cons, Bool.false_and]
theorem isDriveName_cons_slash (a : Char) : isDriveName [a, '/'] = false := by
  have hcolon : (('/' : Char) == ':') = false := by decide
  simp only [isDriveName, List.isEmpty_nil, Bool.true_and, hcolon, Bool.false_and]

/-- The first two characters of `p ++ X` where `p` is a non-empty filename none
of whose prefixes is a drive name, and `X` is empty or starts with `/`. -/
theorem isDriveName_take2_append (p : List Char) {X : List Char} (hp : p ≠ [])
    (hX : X = [] ∨ X.head? = some '/')
    (hp2 : ∀ q, q <+: p → isDriveName q = false) : isDriveName (List.take 2 (p ++ X)) = false := by
  obtain ⟨a, pa, rfl⟩ := List.exists_cons_of_ne_nil hp
  rw [List.cons_append, List.take_succ_cons]
  cases pa with
  | nil =>
    rw [List.nil_append]
    cases hX with
    | inl h => rw [h, List.take_nil]; rfl
    | inr h =>
      obtain ⟨xs, hx⟩ := List.head?_eq_some_iff.mp h
      rw [hx, List.take_succ_cons, List.take_zero]
      exact isDriveName_cons_slash a
  | cons b pb =>
    simp only [List.cons_append, List.take_succ_cons, List.take_zero]
    exact hp2 (List.take 2 (a :: b :: pb)) (List.take_prefix 2 (a :: b :: pb))

/-- On the body of a Windows generic pathname without a root-name, the first
two characters never form a drive name. -/
theorem windows_notDriveName_body {g : GenPath} (hg : g.rootName = []) (hw : g.Wf windows)
    (hr : windows.NoRootPrefix g) : isDriveName (List.take 2 (GenPath.text g)) = false := by
  obtain ⟨rn, rd, names, tr⟩ := g
  cases hg
  simp only [GenPath.text, List.nil_append]
  cases rd with
  | true =>
    have h2 : List.take 2 ((['/'] : List Char) ++ GenPath.joinSep names ++
        (if tr then ['/'] else [])) =
        '/' :: List.take 1 (GenPath.joinSep names ++ (if tr then ['/'] else [])) := by
      rw [List.append_assoc, List.singleton_append, List.take_succ_cons, List.take_one]
    simp only [eq_self_iff_true, ite_true]
    rw [h2]
    cases h1 : List.take 1 (GenPath.joinSep names ++ (if tr then ['/'] else [])) with
    | nil => exact isDriveName_slash
    | cons x xs => exact isDriveName_slash_cons (x :: xs)

  | false =>
    simp only [Bool.false_eq_true, ite_false, List.nil_append]
    cases names with
    | nil =>
      cases hw.2.1 rfl
      simp only [GenPath.joinSep, List.append_nil, Bool.false_eq_true, ite_false, List.take_nil]
      rfl
    | cons p ps =>
      rcases GenPath.joinSep_cons p ps with ⟨q, qs, hps, hje⟩ | ⟨hps, hje⟩
      · rw [hje]
        simp only [List.append_assoc]
        have hX : ((['/'] : List Char) ++ (GenPath.joinSep (q :: qs) ++
            (if tr then ['/'] else []))).head? = some '/' := by
          rw [List.singleton_append, List.head?_cons]
        exact isDriveName_take2_append p (hw.1 p List.mem_cons_self).1
          (Or.inr hX) (fun q hq => hr p List.mem_cons_self q hq)
      · rw [hje]
        exact isDriveName_take2_append p (hw.1 p List.mem_cons_self).1
          (by
            cases tr with
            | false => exact Or.inl rfl
            | true => exact Or.inr (by simp [List.head?_cons]))
          (fun q hq => hr p List.mem_cons_self q hq)

/-- The longest root-name prefix of the generic pathname of a well-formed
Windows path is its root-name element ([fs.path.generic]/5). -/
theorem windows_rootNameLen {g : GenPath} (hw : g.Wf windows) (hr : windows.NoRootPrefix g) :
    windows.rootNameLen (GenPath.text g) = g.rootName.length := by
  have hle : ∀ i ∈ (List.range ((GenPath.text g).length + 1)).filter
      (fun i => windows.isRootName (List.take i (GenPath.text g))), i ≤ g.rootName.length := by
    intro i hi
    rw [List.mem_filter] at hi
    have hi2 : i < (GenPath.text g).length + 1 := List.mem_range.mp hi.1
    have h2 := isDriveName_len hi.2
    rw [List.length_take_of_le (Nat.le_of_lt_succ hi2)] at h2
    rw [h2]
    cases hrn : g.rootName with
    | nil =>
      have hbody : isDriveName (List.take 2 (GenPath.text g)) = false := by
        obtain ⟨rn, rd, names, tr⟩ := g
        exact windows_notDriveName_body hrn hw hr
      have hi3 : isDriveName (List.take 2 (GenPath.text g)) = true := h2 ▸ hi.2
      rw [hbody] at hi3
      exact absurd hi3 (by simp)
    | cons c l =>
      have h3 : (c :: l).length = 2 :=
        isDriveName_len (show isDriveName (c :: l) = true from hrn ▸ hw.2.2 (by rw [hrn]; simp))
      exact h3 ▸ Nat.le_refl 2
  refine Nat.le_antisymm (foldl_max_le_of_forall _ _ _ hle (Nat.zero_le _)) ?_
  cases hrn : g.rootName with
  | nil => exact Nat.zero_le _
  | cons c l =>
    refine PathOS.foldl_max_le _ _ _ (Or.inr ?_)
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · have h3 : (c :: l).length = 2 :=
        isDriveName_len (show isDriveName (c :: l) = true from hrn ▸ hw.2.2 (by rw [hrn]; simp))
      rw [h3]
      have hpre : (c :: l) <+: GenPath.text g := by
        simp only [GenPath.text, hrn]
        refine ⟨?_, ?_⟩
        · exact (if g.rootDir = true then ['/'] else []) ++ (GenPath.joinSep g.names ++
            (if g.trailing = true then ['/'] else []))
        rw [List.append_assoc, List.append_assoc]
      exact Nat.lt_succ_of_le (h3 ▸ List.IsPrefix.length_le (l₁ := c :: l) (l₂ := GenPath.text g) hpre)
    · have hpre : (c :: l) <+: GenPath.text g := by
        simp only [GenPath.text, hrn]
        refine ⟨?_, ?_⟩
        · exact (if g.rootDir = true then ['/'] else []) ++ (GenPath.joinSep g.names ++
            (if g.trailing = true then ['/'] else []))
        rw [List.append_assoc, List.append_assoc]
      rw [← List.prefix_iff_eq_take.mp hpre]
      exact hrn ▸ hw.2.2 (by rw [hrn]; simp)

/-- The stable-root-name law holds for Windows. -/
theorem windows_RootStable : windows.RootStable := by
  intro g hw hr
  rw [PathOS.rootNameOf, windows_rootNameLen hw hr]
  cases hrn : g.rootName with
  | nil => simp only [List.length_nil, List.take_zero, windows.root_nil, Bool.false_eq_true, ite_false, ite_true]
  | cons c l =>
    have hpre : (c :: l) <+: GenPath.text g := by
      refine ⟨?_, ?_⟩
      · exact (if g.rootDir = true then ['/'] else []) ++ (GenPath.joinSep g.names ++
          (if g.trailing = true then ['/'] else []))
      simp only [GenPath.text, hrn]
      rw [List.append_assoc, List.append_assoc]
    rw [← List.prefix_iff_eq_take.mp hpre,
      show windows.isRootName (c :: l) = true from hrn ▸ hw.2.2 (by rw [hrn]; simp)]
    simp

theorem windows_parse_text {g : GenPath} (hw : g.Wf windows) (hr : windows.NoRootPrefix g) :
    windows.parse (GenPath.text g) = g :=
  PathOS.parse_text windows windows_RootStable g hw hr

/-- Every character sequence is a native pathname in this Windows model. -/
theorem windows_isNative (s : List Char) : windows.isNative s = true := by
  simp only [windows, windowsCore]


/-! ## Laws of the two models used by the path operations -/

/-- On POSIX an absolute path has a root directory. -/
theorem posix_AbsHasRootDir : posix.AbsHasRootDir := by
  intro g hw h
  unfold GenPath.isAbsolute at h
  rw [posix_isAbsolute_text hw] at h
  exact h

/-- On POSIX the empty pathname is not absolute, and the native pathname of
the empty path is empty. -/
theorem posix_isAbsolute_nil : posix.isAbsolute [] = false := rfl
theorem posix_native_default : posix.native_of default = [] := rfl

/-- The generic-to-native conversion of the Windows model leaves drive names
unchanged. -/
theorem isDriveName_map (s : List Char) :
    isDriveName (s.map (fun c => if c == '/' then '\\' else c)) = isDriveName s := by
  cases s with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil =>
        by_cases ha : a = '/'
        · subst ha; simp [isDriveName]
        · have hfa : (if a == '/' then ('\\' : Char) else a) = a := by
            simp [ha]
          simp only [List.map_cons, List.map_nil, isDriveName, List.isEmpty_nil, hfa]
          by_cases hb : b = '/'
          · subst hb; simp [isDriveName]
          · simp [hb, isDriveName]
      | cons e l => simp [isDriveName]

/-- The Windows native pathname of a well-formed path is absolute exactly
when it has both a root-name and a root-directory: a drive name followed by
a separator. -/
theorem windows_isAbsolute_text {g : GenPath} (hw : g.Wf windows) (hr : windows.NoRootPrefix g) :
    windows.isAbsolute (windows.native_of g) = (!g.rootName.isEmpty && g.rootDir) := by
  obtain ⟨rn, rd, names, tr⟩ := g
  cases rn with
  | nil =>
    have hbody := windows_notDriveName_body (g := ⟨[], rd, names, tr⟩) rfl hw hr
    simp only [windows, windowsCore]
    rw [← List.map_take, isDriveName_map, hbody]
    simp
  | cons c l =>
    cases l with
    | nil =>
      have h3 : isDriveName [c] = true := hw.2.2 (by simp)
      rw [show isDriveName [c] = false from rfl] at h3
      exact Bool.noConfusion h3
    | cons d l =>
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons e l =>
          have h3 : isDriveName (c :: d :: e :: l) = true := hw.2.2 (by simp)
          simp only [isDriveName, List.isEmpty_cons, Bool.false_and] at h3
          exact Bool.noConfusion h3
      subst l
      have hd : isDriveName [c, d] = true := hw.2.2 (by simp)
      have htake : List.take 2 (GenPath.text ⟨[c, d], rd, names, tr⟩) = [c, d] := by
        simp only [GenPath.text, List.append_assoc]
        exact List.take_left' rfl
      have hsplit : GenPath.text ⟨[c, d], rd, names, tr⟩ = [c, d] ++
          ((if rd then ['/'] else []) ++ (GenPath.joinSep names ++ (if tr then ['/'] else []))) := by
        simp only [GenPath.text, List.append_assoc]
      have hdrop : List.drop 2 (GenPath.text ⟨[c, d], rd, names, tr⟩) =
          (if rd then ['/'] else []) ++ (GenPath.joinSep names ++ (if tr then ['/'] else [])) :=
        List.append_inj_right ((List.take_append_drop 2 (GenPath.text ⟨[c, d], rd, names, tr⟩)).trans
          hsplit) (by rw [htake])
      have hh : ∀ c, ((if rd then ['/'] else []) ++ (GenPath.joinSep names ++
          (if tr then ['/'] else []))).head? = some c →
          rd = true ∨ (c ≠ '/' ∧ c ≠ '\\') := by
        intro c hc
        cases rd with
        | true => exact Or.inl rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, List.nil_append] at hc
          cases names with
          | nil =>
            cases hw.2.1 rfl
            simp [GenPath.joinSep] at hc
          | cons p ps =>
            have hp : p ≠ [] := (hw.1 p List.mem_cons_self).1
            obtain ⟨a, pa, rfl⟩ := List.exists_cons_of_ne_nil hp
            have hs : windows.isSep a = false := by
              have h := List.all_eq_true.mp (hw.1 (a :: pa) List.mem_cons_self).2.1 a List.mem_cons_self
              simp only [Bool.not_eq_true'] at h
              exact h
            rcases GenPath.joinSep_cons (a :: pa) ps with ⟨q, qs, hps, hje⟩ | ⟨hps, hje⟩
            · simp only [hje, List.cons_append, List.head?_cons] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              refine Or.inr ⟨fun h => ?_, fun h => ?_⟩
              · rw [h] at hs; exact absurd hs (by rw [windows, windowsCore]; decide)
              · rw [h] at hs; exact absurd hs (by rw [windows, windowsCore]; decide)
            · simp only [hje, List.cons_append, List.head?_cons] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              refine Or.inr ⟨fun h => ?_, fun h => ?_⟩
              · rw [h] at hs; exact absurd hs (by rw [windows, windowsCore]; decide)
              · rw [h] at hs; exact absurd hs (by rw [windows, windowsCore]; decide)
      simp only [windows, windowsCore]
      rw [← List.map_take, isDriveName_map, htake, ← List.map_drop, hdrop, List.head?_map, hd]
      cases rd with
      | true => rfl
      | false =>
        have hne : ((if false then ['/'] else []) ++ (GenPath.joinSep names ++
            (if tr then ['/'] else []))).head? ≠ some '\\' := by
          intro h
          have h2 := hh '\\' (by simpa using h)
          rcases h2 with h2 | h2
          · exact Bool.noConfusion h2
          · exact h2.2 rfl
        simp only [Bool.false_eq_true, ite_false, List.nil_append]
        cases h : (GenPath.joinSep names ++ (if tr then ['/'] else [])).head? with
        | none => rfl
        | some c =>
          have h2 := hh c (by simpa using h)
          rcases h2 with h2 | h2
          · exact Bool.noConfusion h2
          · simp only [Option.map_some]
            by_cases hc : c = '/'
            · exact absurd hc h2.1
            · simp [hc, h2.2]

/-- On Windows an absolute well-formed path has a root directory, provided
no filename has a drive name as a prefix (e.g. `c:` followed by further
characters): under that side condition the native format of a well-formed
path is absolute only when it contains a root-directory ([fs.class.path.general]/4). -/
theorem windows_AbsHasRootDir (hr : ∀ g, windows.NoRootPrefix g) : windows.AbsHasRootDir := by
  intro g hw h
  unfold GenPath.isAbsolute at h
  rw [windows_isAbsolute_text hw (hr g)] at h
  simp at h
  exact h.2

end CppStd.Iostreams.Part09





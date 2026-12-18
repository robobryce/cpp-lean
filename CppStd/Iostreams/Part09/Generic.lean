import CppStd.Core
import CppStd.Grammar

/-!
# [fs.class.path.general], [fs.path.generic]: paths, pathnames and the
generic pathname format

A `path` object stores a native-format pathname and acts as if it also
stored a generic-format pathname ([fs.path.fmt.cvt]/5). The generic format is
modelled as its sequence of elements ([fs.class.path.general]/3): an optional
root-name, an optional root-directory, a sequence of filenames and an optional
trailing separator. The operating-system dependent parts are collected in the
structure `PathOS`; the generic algorithms of [fs.path.member] are stated on
`GenPath` in the later files.
-/

namespace CppStd.Iostreams.Part09

/-! ## Generic pathname format, [fs.path.generic] -/

/-- The grammar of [fs.path.generic] as data: `pathname`, `root-name`,
`root-directory`, `relative-path`, `filename`, `directory-separator`,
`preferred-separator`, `fallback-separator`. -/
def genericGrammar : CppStd.Grammar.Grammar :=
  [ { name := "pathname", label := "fs.path.generic",
      alts := [[.opt (.nt "root-name"), .opt (.nt "root-directory"), .nt "relative-path"]] },
    { name := "root-name", label := "fs.path.generic",
      alts := [[.prose "operating system dependent sequences of characters"],
               [.prose "implementation-defined supported root-names"]] },
    { name := "root-directory", label := "fs.path.generic", alts := [[.nt "directory-separator"]] },
    { name := "relative-path", label := "fs.path.generic",
      alts := [[.nt "filename"], [.nt "filename", .nt "directory-separator", .nt "relative-path"],
               [.prose "an empty path"]] },
    { name := "filename", label := "fs.path.generic",
      alts := [[.prose "non-empty sequence of characters other than directory-separator characters"]] },
    { name := "directory-separator", label := "fs.path.generic",
      alts := [[.nt "preferred-separator", .opt (.nt "directory-separator")],
               [.nt "fallback-separator", .opt (.nt "directory-separator")]] },
    { name := "preferred-separator", label := "fs.path.generic",
      alts := [[.prose "operating system dependent directory separator character"]] },
    { name := "fallback-separator", label := "fs.path.generic",
      alts := [[.prose "/, if preferred-separator is not /"]] } ]

/-- Every nonterminal used by the generic grammar is defined by it (the
prose descriptions are given meaning by `PathOS` below). -/
example : genericGrammar.undefined = [] := by decide

/-- [fs.class.path.general]/3: a path is a sequence of elements: the optional
`root-name`, the optional `root-directory` and an optional sequence of
filenames ([fs.path.generic]). `[]` as a root-name means "absent" (a root-name
is a non-empty sequence of characters). -/
structure GenPath where
  /-- The `root-name` element, `[]` if absent. -/
  rootName : List Char := []
  /-- Whether the `root-directory` element is present. -/
  rootDir : Bool := false
  /-- The `filename` elements in order. -/
  names : List (List Char) := []
  /-- Whether a trailing non-root `directory-separator` follows the last
  filename; [fs.path.itr]/4 calls the result "an empty element". -/
  trailing : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace GenPath

/-- Concatenation of filenames with a single slash between consecutive ones. -/
def joinSep : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: ps => p ++ ['/'] ++ joinSep ps

/-- The generic format pathname: root-name, root-directory `/`, filenames
separated by `/`, and a trailing `/` ([fs.path.generic.obs]/1: a single slash
is used as the directory-separator). -/
def text (g : GenPath) : List Char :=
  g.rootName ++ (if g.rootDir then ['/'] else []) ++ joinSep g.names ++ (if g.trailing then ['/'] else [])

theorem joinSep_cons_cons (p : List Char) (q : List Char) (ps : List (List Char)) :
    joinSep (p :: q :: ps) = p ++ ['/'] ++ joinSep (q :: ps) := rfl

theorem joinSep_cons (p : List Char) (ps : List (List Char)) :
    (∃ q qs, ps = q :: qs ∧ joinSep (p :: ps) = p ++ ['/'] ++ joinSep (q :: qs)) ∨
      (ps = [] ∧ joinSep (p :: ps) = p) := by
  cases ps with
  | nil => exact Or.inr ⟨rfl, rfl⟩
  | cons q qs => exact Or.inl ⟨q, qs, rfl, joinSep_cons_cons p q qs⟩

/-- [fs.path.itr]/4: the forward traversal order: the root-name element if
present, the root-directory element if present, each filename, and an empty
element if a trailing non-root directory-separator is present. -/
def elems (g : GenPath) : List (List Char) :=
  (if g.rootName = [] then [] else [g.rootName]) ++ (if g.rootDir then [['/']] else []) ++
    g.names ++ (if g.trailing then [[]] else [])

/-- The elements after the root path, i.e. the elements iterated over by
`relative_path()` ([fs.path.decompose]/4). -/
def relElems (g : GenPath) : List (List Char) :=
  g.names ++ (if g.trailing then [[]] else [])

/-- `.` -/
def dot : List Char := ['.']
/-- `..` -/
def dotDot : List Char := ['.', '.']

/-- Whether the generic pathname is empty ([fs.path.query]/1). -/
def isEmpty (g : GenPath) : Bool := g.rootName = [] && !g.rootDir && g.names = [] && !g.trailing


end GenPath

/-! ## Operating system dependent parameters -/

/-- The operating-system dependent (and implementation-defined) parts of the
pathname model: [fs.class.path.general]/4 (absolute and relative paths),
[fs.class.path.general]/7-8 (`value_type`, `preferred_separator`),
[fs.path.generic]/1 (permitted filename characters), [fs.path.generic]/4-5
(root-names), [fs.path.fmt.cvt]/4 (the conversions `G` and `N`). -/
structure PathOS where
  /-- `path::value_type` is `char` or `wchar_t` ([fs.class.path.general]/9). -/
  valueType : CppStd.Fundamental
  valueType_char : valueType = .wcharT ∨ valueType = .char
  /-- The operating system dependent `preferred-separator` character
  ([fs.class.path.general]/8). -/
  preferred : Char
  /-- The characters that are `directory-separator`s: the preferred separator
  and the fallback separator `/`. -/
  isSep : Char → Bool
  sep_pref : isSep preferred = true
  sep_slash : isSep '/' = true
  /-- Which character sequences are `root-name`s: operating system dependent
  sequences plus implementation-defined ones ([fs.path.generic]/4). -/
  isRootName : List Char → Bool
  /-- The empty sequence is not a root-name (a root-name is an element, and
  `[]` denotes absence). -/
  root_nil : isRootName [] = false
  /-- Whether the characters of a filename are permitted by the operating
  system ([fs.path.generic]/1, "The permitted characters"). -/
  legal : List Char → Bool
  /-- Whether a native format pathname "contains an absolute path"
  ([fs.class.path.general]/4, [fs.path.query]/11). -/
  isAbsolute : List Char → Bool
  /-- Whether a character sequence is acceptable to the operating system as a
  native path ([fs.path.fmt.cvt]/2). -/
  isNative : List Char → Bool
  /-- The implementation's generic-to-native conversion `N(g)`
  ([fs.path.fmt.cvt]/4). -/
  native_of : GenPath → List Char
  /-- The implementation's native-to-generic conversion `G(n)`
  ([fs.path.fmt.cvt]/4). -/
  generic_of : List Char → GenPath

/-- `is_absolute()` ([fs.path.query]/11): the native format pathname contains
an absolute path; the elements that determine this are operating system
dependent ([fs.class.path.general]/4). -/
def GenPath.isAbsolute (os : PathOS) (g : GenPath) : Bool := os.isAbsolute (os.native_of g)
/-- A generic path whose filenames are non-empty, contain no
directory-separator and only permitted characters, and whose root-name is
recognized by the operating system; a trailing separator needs a filename
before it ([fs.path.generic]: `relative-path` is `filename directory-separator
relative-path`). -/
def GenPath.Wf (os : PathOS) (g : GenPath) : Prop :=
  (∀ n ∈ g.names, n ≠ [] ∧ n.all (fun c => !os.isSep c) ∧ os.legal n = true) ∧
    (g.names = [] → g.trailing = false) ∧
    (g.rootName ≠ [] → os.isRootName g.rootName = true)

namespace PathOS

/-! ### Root-names and parsing -/

theorem foldl_max_le : ∀ (l : List Nat) (acc x : Nat), x ≤ acc ∨ x ∈ l → x ≤ l.foldl Nat.max acc := by
  intro l
  induction l with
  | nil => intro acc x h; rcases h with h | h; exact h; cases h
  | cons a l ih =>
    intro acc x h
    rw [List.foldl_cons]
    rcases h with h | h
    · exact ih _ _ (Or.inl (Nat.le_trans h (Nat.le_max_left _ _)))
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact ih _ _ (Or.inl (Nat.le_max_right _ _))
      · exact ih _ _ (Or.inr h)

theorem foldl_max_mem : ∀ (l : List Nat) (acc : Nat), l ≠ [] → l.foldl Nat.max acc ∈ acc :: l := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons a l ih =>
    intro acc h
    rw [List.foldl_cons]
    by_cases hl : l = []
    · subst hl; rw [List.foldl_nil]
      rcases Nat.le_total acc a with hle | hle
      · simp only [Nat.max_eq_right hle]; simp
      · simp only [Nat.max_eq_left hle]; simp
    · by_cases hle : acc ≤ a
      · simp only [Nat.max_eq_right hle]; exact List.mem_cons_of_mem _ (ih a hl)
      · simp only [Nat.max_eq_left (Nat.le_of_not_le hle)]
        rcases List.mem_cons.mp (ih acc hl) with h' | h'
        · rw [h']; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')

/-- The length of the longest prefix of `s` that is a root-name. -/
def rootNameLen (os : PathOS) (s : List Char) : Nat :=
  ((List.range (s.length + 1)).filter (fun i => os.isRootName (s.take i))).foldl Nat.max 0

/-- The longest candidate that is a root-name, as a prefix of `s`
([fs.path.generic]/5: "If a root-name is otherwise ambiguous, the possibility
with the longest sequence of characters is chosen"). -/
def rootNameOf (os : PathOS) (s : List Char) : Option (List Char) :=
  if os.isRootName (s.take (os.rootNameLen s)) then some (s.take (os.rootNameLen s)) else none

/-- A root-name reported by `rootNameOf` is a prefix of the sequence and is a
root-name. -/
theorem rootNameOf_spec (os : PathOS) (s : List Char) (p : List Char)
    (h : os.rootNameOf s = some p) : p <+: s ∧ os.isRootName p = true := by
  simp only [rootNameOf] at h
  split at h
  · rename_i hc
    have hm : s.take (os.rootNameLen s) = p := Option.some.inj h
    have hp : p <+: s := by rw [← hm]; exact List.take_prefix _ _
    exact ⟨hp, by rw [← hm]; exact hc⟩
  · exact absurd h (by simp)

/-- `rootNameOf` chooses a possibility at least as long as any root-name
prefix. -/
theorem rootNameOf_longest (os : PathOS) (s : List Char) (p : List Char)
    (hp : p <+: s) (hr : os.isRootName p = true) :
    ∃ q, os.rootNameOf s = some q ∧ p.length ≤ q.length := by
  have hlen : p.length ≤ s.length := hp.length_le
  have hm : p.length ∈ (List.range (s.length + 1)).filter (fun i => os.isRootName (s.take i)) := by
    rw [List.mem_filter]; refine ⟨?_, ?_⟩
    · rw [List.mem_range]; omega
    · rw [← List.prefix_iff_eq_take.mp hp]; exact hr
  have hne : (List.range (s.length + 1)).filter (fun i => os.isRootName (s.take i)) ≠ [] :=
    List.ne_nil_of_mem hm
  have hmem := foldl_max_mem _ 0 hne
  have hmem' : os.isRootName (s.take (os.rootNameLen s)) = true := by
    simp only [PathOS.rootNameLen]
    rcases List.mem_cons.mp hmem with h | h
    · have hle := foldl_max_le _ 0 _ (Or.inr hm)
      rw [h] at hle
      have hp0 : p = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hle)
      subst hp0; exact absurd hr (by rw [os.root_nil]; simp)
    · exact (List.mem_filter .. |>.mp h).2
  unfold PathOS.rootNameOf
  simp only [hmem', ite_true]
  have hpm : p.length ≤ os.rootNameLen s := foldl_max_le _ 0 _ (Or.inr hm)
  refine ⟨s.take (os.rootNameLen s), rfl, ?_⟩
  have htake : (s.take (os.rootNameLen s)).take p.length = p := by
    rw [List.take_take, Nat.min_eq_left hpm]
    exact (List.prefix_iff_eq_take.mp hp).symm
  exact (List.prefix_iff_eq_take.mpr htake.symm).length_le

/-! ### Filenames -/

theorem dropWhile_all {α : Type _} (p : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = false) :
    l.dropWhile p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.dropWhile_cons, h a List.mem_cons_self, hih, ite_true]
    simp

theorem takeWhile_all {α : Type _} (p : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.takeWhile_cons, h a List.mem_cons_self, hih]
    simp

theorem length_dropWhile_le {α : Type _} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.dropWhile_cons]
    have h2 : (a :: l).length = l.length + 1 := rfl
    split
    · have h := Nat.le_succ (l.dropWhile p).length
      omega
    · have h := Nat.le_succ (l.dropWhile p).length
      omega

/-- Fuel for structural recursion: `more` adds one step. -/
inductive Fuel where
  | zero
  | more : Fuel → Fuel

/-- The number of steps a fuel allows. -/
def Fuel.size : Fuel → Nat
  | .zero => 0
  | .more f => f.size + 1

/-- Fuel for `n` steps. -/
def fuel : Nat → Fuel
  | 0 => .zero
  | n + 1 => .more (fuel n)

/-- `fuel n` allows `n` steps. -/
theorem fuel_size (n : Nat) : (fuel n).size = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [fuel, Fuel.size, ih]

/-- `words` with an explicit fuel: the fuel suffices for inputs no longer
than its size. -/
def wordsFuel (isSep : Char → Bool) : Fuel → List Char → List (List Char)
  | _, [] => []
  | .zero, _ :: _ => []
  | .more n, c :: cs =>
      if isSep c then wordsFuel isSep n cs
      else (c :: cs.takeWhile (fun x => !isSep x)) :: wordsFuel isSep n (cs.dropWhile (fun x => !isSep x))

/-- Split a sequence into the maximal non-empty runs of non-separator
characters; multiple successive directory-separators count as one
([fs.path.generic]/2). -/
def words (isSep : Char → Bool) (l : List Char) : List (List Char) :=
  wordsFuel isSep (fuel l.length) l

/-- Two fuels that both suffice give the same result. -/
theorem wordsFuel_congr (isSep : Char → Bool) : ∀ (f g : Fuel) (l : List Char), l.length ≤ f.size →
    l.length ≤ g.size → wordsFuel isSep f l = wordsFuel isSep g l := by
  intro f
  induction f with
  | zero =>
    intro g l hf hg
    cases l with
    | nil => cases g <;> rfl
    | cons c cs => simp only [Fuel.size, List.length_cons] at hf; exact absurd hf (Nat.not_succ_le_zero _)
  | more m ih =>
    intro g l hf hg
    cases l with
    | nil => cases g <;> rfl
    | cons c cs =>
      have hf' : cs.length ≤ m.size := by
        simp only [Fuel.size, List.length_cons] at hf; omega
      have hg' : cs.length ≤ g.size := by
        simp only [Fuel.size, List.length_cons] at hg; omega
      cases g with
      | zero =>
        simp only [Fuel.size, List.length_cons] at hg; exact absurd hg (Nat.not_succ_le_zero _)
      | more n =>
        have hn : cs.length ≤ n.size := by
          simp only [Fuel.size, List.length_cons] at hg; omega
        simp only [wordsFuel]
        by_cases hc : isSep c = true
        · rw [ite_eq_left hc, ih n cs hf' hn, ite_eq_left hc]
        · rw [Bool.not_eq_true] at hc
          rw [hc]
          simp only [Bool.false_eq_true, ite_false]
          rw [ih n _ (Nat.le_trans (length_dropWhile_le _ cs) hf')
            (Nat.le_trans (length_dropWhile_le _ cs) hn)]

/-- The fuel is sufficient whenever its size is at least the length of the
input. -/
theorem wordsFuel_eq (isSep : Char → Bool) (f : Fuel) (l : List Char) (h : l.length ≤ f.size) :
    wordsFuel isSep f l = words isSep l :=
  wordsFuel_congr isSep f (fuel l.length) l h (by rw [fuel_size]; exact Nat.le_refl _)

/-- `words` of the empty sequence. -/
theorem words_nil (isSep : Char → Bool) : words isSep [] = [] := rfl

/-- The defining equation of `words` on a non-empty sequence. -/
theorem words_cons (isSep : Char → Bool) (c : Char) (cs : List Char) :
    words isSep (c :: cs) =
      if isSep c then words isSep cs
      else (c :: cs.takeWhile (fun x => !isSep x)) :: words isSep (cs.dropWhile (fun x => !isSep x)) := by
  show wordsFuel isSep (.more (fuel cs.length)) (c :: cs) =
      if isSep c then wordsFuel isSep (fuel cs.length) cs
      else (c :: cs.takeWhile (fun x => !isSep x)) ::
        wordsFuel isSep (fuel (cs.dropWhile (fun x => !isSep x)).length) (cs.dropWhile (fun x => !isSep x))
  simp only [wordsFuel]
  rw [wordsFuel_eq isSep (fuel (List.dropWhile (fun x => !isSep x) cs).length)
    (List.dropWhile (fun x => !isSep x) cs) (by rw [fuel_size]; exact Nat.le_refl _),
    wordsFuel_eq isSep (fuel cs.length) (List.dropWhile (fun x => !isSep x) cs)
      (by rw [fuel_size]; exact length_dropWhile_le _ cs)]

theorem dropWhile_all_true {α : Type _} (p : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = true) :
    l.dropWhile p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.dropWhile_cons, h a List.mem_cons_self, hih, ite_true]

/-- The words of `p ++ rest` for a non-empty, separator-free `p` and a
`rest` that is empty or starts with a separator. -/
theorem words_append (isSep : Char → Bool) (hs : isSep '/' = true) (p rest : List Char)
    (hp : p ≠ []) (hns : ∀ c ∈ p, isSep c = false) (hrest : rest = [] ∨ ∃ r, rest = '/' :: r) :
    words isSep (p ++ rest) = p :: words isSep rest := by
  obtain ⟨c, cs, rfl⟩ : ∃ c cs, p = c :: cs := by
    cases p with
    | nil => exact absurd rfl hp
    | cons c cs => exact ⟨c, cs, rfl⟩
  have hq : ∀ a ∈ (c :: cs : List Char), (fun x => !isSep x) a = true := by
    intro a ha; simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    exact hns a ha
  have hslash : (fun x => !isSep x) '/' = false := by simp only [hs, Bool.not_true]
  rw [List.cons_append, words_cons]
  simp only [hns c (by simp), Bool.false_eq_true, ite_false]
  rw [List.takeWhile_append_of_pos (fun b hb => hq b (List.mem_cons_of_mem _ hb)),
    List.dropWhile_append_of_pos (fun b hb => hq b (List.mem_cons_of_mem _ hb))]
  rcases hrest with rfl | ⟨r, rfl⟩
  · rw [List.takeWhile_nil, List.append_nil, List.dropWhile_nil, words_nil]
  · rw [List.takeWhile_cons, List.dropWhile_cons]
    simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, words_cons, List.append_nil]


/-- Round trip of the filenames of a generic pathname. -/
theorem words_joinSep (isSep : Char → Bool) (hs : isSep '/' = true) (ps : List (List Char))
    (hp : ∀ p ∈ ps, p ≠ [] ∧ ∀ c ∈ p, isSep c = false) (t : List Char)
    (ht : t = [] ∨ t = ['/']) : words isSep (GenPath.joinSep ps ++ t) = ps := by
  induction ps with
  | nil =>
    rw [show GenPath.joinSep [] = [] from rfl, List.nil_append]
    cases ht with
    | inl h => subst h; exact words_nil isSep
    | inr h => subst h; rw [words_cons, hs]; show words isSep [] = []; exact words_nil isSep
  | cons p ps ih =>
    rcases GenPath.joinSep_cons p ps with ⟨q, qs, rfl, h⟩ | ⟨rfl, h⟩
    · rw [h]
      simp only [List.append_assoc]
      rw [words_append isSep hs p (['/'] ++ (GenPath.joinSep (q :: qs) ++ t)) (hp p (by simp)).1
        (hp p (by simp)).2 (Or.inr ⟨_, rfl⟩)]
      simp only [List.singleton_append, words_cons, hs, ite_true]
      exact congrArg _ (ih (fun r hr => hp r (List.mem_cons_of_mem _ hr)))
    · rw [h, words_append isSep hs p t (hp p (by simp)).1 (hp p (by simp)).2 (by cases ht with
        | inl h => subst h; exact Or.inl rfl
        | inr h => subst h; exact Or.inr ⟨[], rfl⟩)]
      cases ht with
      | inl h => subst h; rw [words_nil]
      | inr h => subst h; simp only [words_cons, hs, ite_true, words_nil]

theorem head?_of_ne_nil {α : Type _} {l : List α} (h : l ≠ []) : ∃ a, l.head? = some a := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨a, rfl⟩
theorem joinSep_getLast? : ∀ names : List (List Char), (∀ n ∈ names, n ≠ []) →
    (GenPath.joinSep names).getLast? = names.getLast?.bind List.getLast? := by
  intro names
  induction names with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro hne
    rcases GenPath.joinSep_cons p ps with ⟨q, qs, rfl, h1⟩ | ⟨rfl, h1⟩
    · rw [h1, List.getLast?_append, ih (fun n hn => hne n (List.mem_cons_of_mem _ hn)),
        List.getLast?_append, List.getLast?_singleton]
      have hx : ∃ x, (q :: qs).getLast? = some x := by
        cases hL : (q :: qs).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hL) (by simp)
        | some x => exact ⟨x, rfl⟩
      obtain ⟨x, hx⟩ := hx
      have hxne : x ≠ [] := by
        rw [List.getLast?_eq_some_iff] at hx
        obtain ⟨ys, hy⟩ := hx
        intro h
        apply hne x _ h
        simp [hy]
      have hy : ∃ y, List.getLast? x = some y := by
        cases hL : List.getLast? x with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hL) hxne
        | some y => exact ⟨y, rfl⟩
      obtain ⟨y, hy⟩ := hy
      rw [hx, Option.bind_some, hy, List.getLast?_cons, hx, Option.getD_some, Option.bind_some, hy]
      rfl
    · simp only [h1, List.getLast?_cons, List.getLast?_nil, Option.getD_none, Option.bind_some]

theorem joinSep_head? : ∀ names : List (List Char), (∀ n ∈ names, n ≠ []) →
    (GenPath.joinSep names).head? = names.head?.bind List.head? := by
  intro names
  induction names with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro hne
    rcases GenPath.joinSep_cons p ps with ⟨q, qs, rfl, h1⟩ | ⟨rfl, h1⟩
    · obtain ⟨a, ha⟩ : ∃ a, p.head? = some a := head?_of_ne_nil (hne p List.mem_cons_self)
      rw [h1, List.head?_append, List.head?_append, ih (fun n hn => hne n (List.mem_cons_of_mem _ hn)),
        ha, List.head?_cons, Option.some_or, Option.some_or, List.head?_cons, Option.bind_some]
      exact ha.symm
    · simp only [h1, List.head?_cons, Option.bind_some]


/-! ### Parsing -/

/-- Parse what follows the root-name: a root-directory if a separator
leads (multiple successive separators count as one), then the filenames and
whether a separator trails. -/
def parseRest (os : PathOS) (rest : List Char) : Bool × List (List Char) × Bool :=
  let rd := rest.head?.map os.isSep |>.getD false
  let rest := if rd then rest.dropWhile os.isSep else rest
  (rd, words os.isSep rest, rest.head?.isSome && (rest.getLast?.map os.isSep).getD false)

/-- Parse a character sequence in the generic format (or in a format whose
separators and root-names are those of the operating system): the longest
root-name prefix ([fs.path.generic]/5), then a root-directory if a separator
follows, then the filenames, and whether a separator trails. -/
def parse (os : PathOS) (s : List Char) : GenPath :=
  let rn := (os.rootNameOf s).getD []
  let (rd, names, tr) := parseRest os (s.drop rn.length)
  ⟨rn, rd, names, tr⟩

/-- The body of a generic pathname (what follows the root-directory) starts
with a non-separator whenever it is non-empty. -/
theorem body_head (os : PathOS) {names : List (List Char)} {tr : Bool}
    (hp : ∀ p ∈ names, p ≠ [] ∧ ∀ c ∈ p, os.isSep c = false)
    (htr : names = [] → tr = false) {c : Char}
    (h : (GenPath.joinSep names ++ (if tr then ['/'] else [])).head? = some c) :
    os.isSep c = false := by
  by_cases hn : names = []
  · subst hn; rw [htr rfl] at h
    simp only [ite_false, GenPath.joinSep, List.nil_append] at h
    simp at h
  · obtain ⟨p, ps, rfl⟩ : ∃ p ps, names = p :: ps := by
      cases names with
      | nil => exact absurd rfl hn
      | cons p ps => exact ⟨p, ps, rfl⟩
    obtain ⟨q, qs, rfl⟩ : ∃ q qs, p = q :: qs := by
      have := hp p (List.mem_cons_self)
      cases p with
      | nil => exact absurd rfl this.1
      | cons q qs => exact ⟨q, qs, rfl⟩
    have hq := (hp (q :: qs) (by simp)).2 q (by simp)
    rcases GenPath.joinSep_cons (q :: qs) ps with ⟨q', qs', rfl, h1⟩ | ⟨rfl, h1⟩
    · rw [h1, List.append_assoc, List.head?_append, List.head?_append] at h
      simp only [List.head?_cons, List.cons_append, reduceCtorEq, ite_false, Option.or] at h
      rw [← Option.some.inj h]; exact hq
    · rw [h1, List.head?_append] at h
      simp only [List.head?_cons, reduceCtorEq, ite_false] at h
      rw [← Option.some.inj h]; exact hq

/-- The body of a generic pathname is empty exactly when there is neither a
filename nor a trailing separator. -/
theorem body_eq_nil {names : List (List Char)} (hp : ∀ p ∈ names, p ≠ []) (tr : Bool) :
    GenPath.joinSep names ++ (if tr then ['/'] else []) = [] ↔ names = [] ∧ tr = false := by
  constructor
  · intro h
    have h1 : GenPath.joinSep names = [] := (List.append_eq_nil_iff.mp h).1
    cases names with
    | nil => exact ⟨rfl, by simpa using (List.append_eq_nil_iff.mp h).2⟩
    | cons p ps =>
      cases ps with
      | nil => exact absurd h1 (hp p List.mem_cons_self)
      | cons q qs =>
        rw [GenPath.joinSep_cons_cons] at h1
        have h2 := (List.append_eq_nil_iff.mp h1).1
        exact absurd (List.append_eq_nil_iff.mp h2).1 (hp p List.mem_cons_self)
  · rintro ⟨rfl, h⟩; subst h; rfl

theorem body_head? {names : List (List Char)} {tr : Bool} (hp : ∀ p ∈ names, p ≠ []) :
    (GenPath.joinSep names ++ (if tr then ['/'] else [])).head? = none ↔ names = [] ∧ tr = false :=
  List.head?_eq_none_iff.trans (body_eq_nil hp tr)

/-- The head and last characters of the body of a generic pathname determine
its trailing-separator flag exactly. -/
theorem body_trailing (os : PathOS) {names : List (List Char)} {tr : Bool}
    (hp : ∀ p ∈ names, p ≠ [] ∧ ∀ c ∈ p, os.isSep c = false)
    (htr : names = [] → tr = false) :
    ((GenPath.joinSep names ++ (if tr then ['/'] else [])).head?.isSome &&
      ((GenPath.joinSep names ++ (if tr then ['/'] else [])).getLast?.map os.isSep).getD false) = tr := by
  have hp' : ∀ n ∈ names, n ≠ [] := fun n hn => (hp n hn).1
  cases tr
  · simp only [Bool.false_eq_true, ite_false, List.append_nil]
    by_cases hn : names = []
    · subst hn; rfl
    · obtain ⟨p, ps, rfl⟩ : ∃ p ps, names = p :: ps := by
        cases names with
        | nil => exact absurd rfl hn
        | cons p ps => exact ⟨p, ps, rfl⟩
      rw [joinSep_head? _ hp', joinSep_getLast? _ hp']
      have hx : ∃ x, (p :: ps).getLast? = some x := by
        cases hL : (p :: ps).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hL) (by simp)
        | some x => exact ⟨x, rfl⟩
      obtain ⟨x, hx⟩ := hx
      have hxmem : x ∈ p :: ps := by
        rw [List.getLast?_eq_some_iff] at hx
        obtain ⟨ys, hy⟩ := hx
        simp [hy]
      have hy : ∃ y, List.getLast? x = some y := by
        cases hL : List.getLast? x with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hL) (hp' x hxmem)
        | some y => exact ⟨y, rfl⟩
      obtain ⟨y, hy⟩ := hy
      have hymem : y ∈ x := by
        rw [List.getLast?_eq_some_iff] at hy
        obtain ⟨ys, hys⟩ := hy
        rw [hys]; exact List.mem_append_right _ (by simp)
      rw [hx, Option.bind_some, hy]
      simp only [List.head?_cons, Option.bind_some, Option.isSome_some, Bool.true_and,
        Option.map_some, (hp x hxmem).2 y hymem, Option.getD_some, Bool.and_false]
  · have hne : names ≠ [] := fun h => Bool.noConfusion (htr h)
    simp only [ite_true]
    rw [List.head?_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.map_some, Option.getD_some]
    simp only [List.head?_singleton, Option.or_some, Option.isSome_some, Bool.true_and, os.sep_slash]

/-- The root-directory flag of a generic pathname: a root-directory is
present exactly when the body is preceded by a separator, which the body
itself never supplies. -/
theorem body_rootDir (os : PathOS) (rd0 : Bool) {names : List (List Char)} {tr : Bool}
    (hp : ∀ p ∈ names, p ≠ [] ∧ ∀ c ∈ p, os.isSep c = false)
    (htr : names = [] → tr = false) :
    ((((if rd0 then ['/'] else []) ++ (GenPath.joinSep names ++ (if tr then ['/'] else [])))).head?.map os.isSep |>.getD false) =
      rd0 := by
  cases rd0
  · have h1 : ((if (false = true) then ['/'] else []) : List Char) = [] := rfl
    rw [h1, List.nil_append]
    cases hb : (GenPath.joinSep names ++ (if tr then ['/'] else [])).head? with
    | none => rfl
    | some c => simp only [Option.map_some, Option.getD_some, body_head os hp htr hb]
  · have h1 : ((if (true = true) then ['/'] else []) : List Char) = ['/'] := rfl
    rw [h1, List.singleton_append]
    exact os.sep_slash

theorem parseRest_body (os : PathOS) (rd0 : Bool) {names : List (List Char)} {tr : Bool}
    (hp : ∀ p ∈ names, p ≠ [] ∧ ∀ c ∈ p, os.isSep c = false)
    (htr : names = [] → tr = false) :
    parseRest os ((if rd0 then ['/'] else []) ++ (GenPath.joinSep names ++ (if tr then ['/'] else []))) =
      (rd0, names, tr) := by
  rw [parseRest, body_rootDir os rd0 hp htr]
  have ht : (if tr then ['/'] else []) = [] ∨ (if tr then ['/'] else []) = ['/'] := by
    cases tr <;> simp
  cases rd0
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    rw [words_joinSep os.isSep os.sep_slash names (fun q hq => hp q hq) _ ht, body_trailing os hp htr]
  · simp only [eq_self_iff_true, ite_true]
    have hdrop : ((['/'] : List Char) ++ (GenPath.joinSep names ++ (if tr then ['/'] else []))).dropWhile os.isSep =
        GenPath.joinSep names ++ (if tr then ['/'] else []) := by
      simp only [List.singleton_append, List.dropWhile_cons, os.sep_slash, eq_self_iff_true, ite_true]
      cases hb : (GenPath.joinSep names ++ (if tr then ['/'] else [])) with
      | nil => rfl
      | cons c cs =>
        have hc : (GenPath.joinSep names ++ (if tr then ['/'] else [])).head? = some c := by rw [hb]; rfl
        rw [List.dropWhile_cons]
        simp only [body_head os hp htr hc, Bool.false_eq_true, ite_false]
    rw [hdrop, words_joinSep os.isSep os.sep_slash names (fun q hq => hp q hq) _ ht, body_trailing os hp htr]

/-- No prefix of a filename of `g` is a root-name of the operating system
(the condition of [fs.path.gen]/9: "any filename in `relative_path()` can be
interpreted as a root-name" must fail). -/
def NoRootPrefix (os : PathOS) (g : GenPath) : Prop :=
  ∀ p ∈ g.names, ∀ q, q <+: p → os.isRootName q = false

/-- The law "an absolute path has a root directory", satisfied by the POSIX
and Windows models of `CppStd.Iostreams.Part09.OS`; it keeps `operator/=`
well-formedness preserving ([fs.path.append]). -/
def AbsHasRootDir (os : PathOS) : Prop :=
  ∀ g : GenPath, g.Wf os → (GenPath.isAbsolute os g) = true → g.rootDir = true

/-- The stable-root-name law an operating system must satisfy for the generic
format to round-trip through the native format: on the generic pathname of a
well-formed path, the root-name is exactly the path's root-name element
([fs.path.generic]/5 as applied to generic pathnames). -/
def RootStable (os : PathOS) : Prop :=
  ∀ g : GenPath, g.Wf os → os.NoRootPrefix g →
    os.rootNameOf (GenPath.text g) = if g.rootName = [] then none else some g.rootName

/-- Parsing the generic format pathname of a well-formed generic path yields
the path back. -/
theorem parse_text_nil (os : PathOS) (hstab : os.RootStable) (rd0 : Bool) (names : List (List Char))
    (tr : Bool) (hw : (⟨[], rd0, names, tr⟩ : GenPath).Wf os) (hr : os.NoRootPrefix ⟨[], rd0, names, tr⟩) :
    os.parse (GenPath.text ⟨[], rd0, names, tr⟩) = ⟨[], rd0, names, tr⟩ := by
  have hr' : os.NoRootPrefix ⟨[], rd0, names, tr⟩ := hr
  have hp : ∀ p ∈ names, p ≠ [] ∧ ∀ c ∈ p, os.isSep c = false := by
    intro p hp
    obtain ⟨a, b, _⟩ := hw.1 p hp
    refine ⟨a, fun c hc => ?_⟩
    have hb := List.all_eq_true.mp b c hc
    simp only [Bool.not_eq_true'] at hb
    exact hb
  simp only [parse]
  have hroot := hstab ⟨[], rd0, names, tr⟩ hw hr'
  rw [hroot]
  simp only [eq_self_iff_true, ite_true, Option.getD_none, GenPath.text, List.append_assoc,
    List.length_nil, List.drop_zero, List.nil_append]
  rw [parseRest_body os rd0 hp hw.2.1]

theorem parse_text_cons (os : PathOS) (hstab : os.RootStable) (a : Char) (l : List Char)
    (rd0 : Bool) (names : List (List Char)) (tr : Bool)
    (hw : (⟨a :: l, rd0, names, tr⟩ : GenPath).Wf os) (hr : os.NoRootPrefix ⟨a :: l, rd0, names, tr⟩) :
    os.parse (GenPath.text ⟨a :: l, rd0, names, tr⟩) = ⟨a :: l, rd0, names, tr⟩ := by
  have hr' : os.NoRootPrefix ⟨a :: l, rd0, names, tr⟩ := hr
  have hp : ∀ p ∈ names, p ≠ [] ∧ ∀ c ∈ p, os.isSep c = false := by
    intro p hp
    obtain ⟨a, b, _⟩ := hw.1 p hp
    refine ⟨a, fun c hc => ?_⟩
    have hb := List.all_eq_true.mp b c hc
    simp only [Bool.not_eq_true'] at hb
    exact hb
  simp only [parse]
  have hroot := hstab ⟨a :: l, rd0, names, tr⟩ hw hr'
  rw [hroot, ite_eq_right (by simp), Option.getD_some, GenPath.text, List.append_assoc]
  dsimp only
  simp only [List.append_assoc]
  have hd : ((a :: l) ++ ((if rd0 then ['/'] else []) ++ (GenPath.joinSep names ++
      (if tr then ['/'] else [])))).drop (a :: l).length =
      (if rd0 then ['/'] else []) ++ (GenPath.joinSep names ++ (if tr then ['/'] else [])) := by
    rw [List.drop_append, List.drop_length]; simp
  rw [hd, parseRest_body os rd0 hp hw.2.1]

/-- Parsing the generic format pathname of a well-formed generic path yields
the path back. -/
theorem parse_text (os : PathOS) (hstab : os.RootStable) (g : GenPath) (hw : g.Wf os)
    (hr : os.NoRootPrefix g) : os.parse (GenPath.text g) = g := by
  obtain ⟨rn, rd0, names, tr⟩ := g
  cases rn with
  | nil => exact parse_text_nil os hstab rd0 names tr hw hr
  | cons a l => exact parse_text_cons os hstab a l rd0 names tr hw hr

/-- `text` is empty exactly for the empty path. -/
theorem text_eq_nil_iff (os : PathOS) (g : GenPath) (hw : g.Wf os) :
    GenPath.text g = [] ↔ GenPath.isEmpty g = true := by
  have hbody := body_eq_nil (fun p hp => (hw.1 p hp).1) g.trailing
  constructor
  · intro h
    simp only [GenPath.text, List.append_assoc, List.append_eq_nil_iff] at h
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1; have h4 := h.2.2.2
    obtain ⟨hn, ht⟩ := hbody.mp (List.append_eq_nil_iff.mpr ⟨h3, h4⟩)
    by_cases hrd : g.rootDir = false
    · simp [GenPath.isEmpty, h1, hrd, hn, ht]
    · simp only [Bool.not_eq_false] at hrd
      rw [hrd] at h2; simp at h2
  · intro h
    simp only [GenPath.isEmpty, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [GenPath.text, h1, h2, h3, h4, Bool.false_eq_true, ite_false]
    rfl

end PathOS

end CppStd.Iostreams.Part09

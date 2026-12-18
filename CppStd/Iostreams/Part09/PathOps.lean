import CppStd.Iostreams.Part09.Path

/-!
# Path normalization, lexical operations, iterators, I/O, non-member functions,
  hashing and formatting

This module continues the coverage of class `path` ([fs.path.gen] through
[fs.path.hash]): the normal form of a pathname ([fs.path.generic]/8),
`lexically_normal`, `lexically_relative` and `lexically_proximate`, the
element iterator, the quoted inserter and extractor, the comparison and
equality operators, `hash_value` and the `formatter` specialization.
-/

namespace CppStd.Iostreams.Part09

namespace GenPath

/-! ## Normal form, [fs.path.generic]/8 -/

/-- Normalization steps 5–6, with `f` the continuation folding the remaining
filenames: a dot-dot filename cancels the preceding non-dot-dot filename (and
any following separator), otherwise it is dropped when there is a
root-directory and kept when there is not. The second component records
whether the result ends with a directory-separator exposed by the
cancellation (as in `foo/bar/..` becoming `foo/`). -/
def normDotDot (rootDir : Bool) (f : List (List Char) → List (List Char) × Bool)
    (acc rest : List (List Char)) : List (List Char) × Bool :=
  match acc with
  | a :: acc' =>
      if a = ['.', '.'] then
        if rootDir then f acc'
        else f (['.', '.'] :: acc)
      else
        let r := f acc'
        (r.1, rest.isEmpty || r.2)
  | [] => if rootDir then f [] else f [['.', '.']]

/-- Normalization steps 4–6 as a left fold over the filenames: `acc` holds
the already normalized filenames in reverse order. A dot filename is dropped;
a dot-dot filename is handled by `normDotDot`; any other filename is kept.
The second component records a trailing directory-separator left by a
cancellation (step 7 does not apply to it). The recursion is structural in
the remaining filename list. -/
def normStep (rootDir : Bool) (acc : List (List Char)) :
    List (List Char) → List (List Char) × Bool
  | [] => (acc.reverse, false)
  | ['.', '.'] :: rest =>
      match acc with
      | a :: acc' =>
          if a = ['.', '.'] then
            if rootDir then normStep rootDir acc' rest else normStep rootDir (['.', '.'] :: acc) rest
          else
            let r := normStep rootDir acc' rest
            (r.1, rest.isEmpty || r.2)
      | [] => if rootDir then normStep rootDir [] rest else normStep rootDir [['.', '.']] rest
  | e :: rest =>
      if e = ['.'] then normStep rootDir acc rest
      else
        let r := normStep rootDir (e :: acc) rest
        (r.1, r.2)

/-- The defining equations of `normStep` on an empty list. -/
theorem normStep_nil (rootDir : Bool) (acc : List (List Char)) :
    normStep rootDir acc [] = (acc.reverse, false) := rfl

/-- The defining equation of `normStep` on a non-empty list, in terms of
`normDotDot`. -/
theorem normStep_cons (rootDir : Bool) (acc rest : List (List Char)) (e : List Char) :
    normStep rootDir acc (e :: rest) =
      if e = ['.'] then normStep rootDir acc rest
      else if e = ['.', '.'] then normDotDot rootDir (fun acc' => normStep rootDir acc' rest) acc rest
      else normStep rootDir (e :: acc) rest := by
  by_cases h : e = ['.', '.']
  · subst h
    cases acc with
    | nil => rw [normStep.eq_3]; simp only [normDotDot]; rfl
    | cons a acc' =>
      rw [normStep.eq_2]
      simp only [ite_eq_left rfl, normDotDot]
      rfl
  · rw [normStep.eq_4, ite_eq_right h]
    intro h'
    exact absurd h' h

/-- The normalized filename list. -/
def normNames (rootDir : Bool) (names : List (List Char)) : List (List Char) :=
  (normStep rootDir [] names).1

/-- Whether normalization left a trailing directory-separator. -/
def normTrailing (rootDir : Bool) (names : List (List Char)) : Bool :=
  (normStep rootDir [] names).2

/-- `lexically_normal()` ([fs.path.gen]/1): the normal form of the generic
format pathname, obtained by applying steps 4–8 of [fs.path.generic]/8 to
the filenames. A trailing directory-separator is dropped when the last
filename is dot-dot (step 7); an otherwise empty result becomes `.` (step 8). -/
def lexicallyNormal (g : GenPath) : GenPath :=
  let names := normNames g.rootDir g.names
  let trailing := (g.trailing || normTrailing g.rootDir g.names) && !names.isEmpty &&
    !(names.getLast? == some ['.', '.'])
  if names.isEmpty && !g.rootDir && g.rootName = [] then ⟨[], false, [['.']], false⟩
  else ⟨g.rootName, g.rootDir, names, trailing⟩

/-- A normal form never contains a dot filename. -/
theorem normStep_no_dot (rootDir : Bool) :
    ∀ (acc l : List (List Char)), acc.all (fun e => e ≠ ['.']) = true →
      ((normStep rootDir acc l).1).all (fun e => e ≠ ['.']) = true := by
  intro acc l
  induction l generalizing acc with
  | nil =>
    intro h
    rw [normStep_nil, List.all_reverse]
    exact h
  | cons e rest ih =>
    intro h
    rw [normStep_cons]
    by_cases h1 : e = ['.']
    · rw [if_pos h1]
      exact ih acc h
    · rw [if_neg h1]
      by_cases h2 : e = ['.', '.']
      · rw [if_pos h2]
        cases acc with
        | nil =>
          simp only [normDotDot]
          split
          · exact ih [] (by simp)
          · exact ih [['.', '.']] (by rw [List.all_cons, List.all_nil]; rfl)
        | cons a acc' =>
          simp only [List.all_cons, Bool.and_eq_true] at h
          by_cases h3 : a = ['.', '.']
          · simp only [normDotDot, h3, ite_true]
            split
            · exact ih _ h.2
            · exact ih _ (by
                simp only [List.singleton_append, List.all_cons, decide_eq_true_eq, Bool.true_and]
                exact h.2)
          · simp only [normDotDot, h3, ite_false]
            exact ih _ h.2
      · rw [if_neg h2]
        exact ih (e :: acc) (by
          rw [List.all_cons, Bool.and_eq_true, decide_eq_true_iff]
          exact ⟨h1, h⟩)

/-- The filenames in the normal form of a path contain no dot filename
([fs.path.generic]/8, step 4); the only normal form containing a dot is
the normal form of the empty path. -/
theorem lexicallyNormal_no_dot (g : GenPath) :
    (lexicallyNormal g).names.all (fun e => e ≠ ['.']) = true ∨
      lexicallyNormal g = ⟨[], false, [['.']], false⟩ := by
  simp only [lexicallyNormal]
  split
  · exact Or.inr rfl
  · exact Or.inl (normStep_no_dot g.rootDir [] g.names (by simp))

/-- `path().lexically_normal()` is `path(".")` (step 8). -/
theorem lexicallyNormal_default : lexicallyNormal PathOS.default = ⟨[], false, [['.']], false⟩ := by
  decide

/-! ## Lexical operations, [fs.path.gen] -/

/-- The number of elements in the common prefix of two element lists. -/
def commonLen : List (List Char) → List (List Char) → Nat
  | a :: as, b :: bs => if a = b then commonLen as bs + 1 else 0
  | _, _ => 0

/-- `n` of [fs.path.gen]/4: the number of filename elements that are not
dot, dot-dot or empty, minus the number of dot-dot elements. -/
def dotCount (l : List (List Char)) : Int :=
  ((l.filter fun e => e ≠ ['.'] && e ≠ ['.', '.'] && !e.isEmpty).length : Int)
    - ((l.count ['.', '.'] : Nat) : Int)

end GenPath

namespace PathOS

/-- Whether a filename element can be interpreted as a root-name on this
operating system: it starts with a root-name ([fs.path.gen]/2). -/
def hasRootNamePrefix (os : PathOS) (e : List Char) : Bool :=
  let n := os.rootNameLen e
  0 < n && os.isRootName (e.take n)

end PathOS

namespace GenPath

end GenPath

namespace PathOS

/-- `lexically_relative(base)` ([fs.path.gen]/2-4). -/
def lexicallyRelative (os : PathOS) (p base : GenPath) : GenPath :=
  if p.rootName != base.rootName || p.isAbsolute os != base.isAbsolute os ||
      (!p.rootDir && base.rootDir) ||
      p.names.any (os.hasRootNamePrefix) || base.names.any (os.hasRootNamePrefix) then
    PathOS.default
  else
    let k := GenPath.commonLen p.elems base.elems
    let a := p.elems.drop k
    let b := base.elems.drop k
    if a.isEmpty && b.isEmpty then ⟨[], false, [['.']], false⟩
    else
      let n := GenPath.dotCount b
      if n < 0 then PathOS.default
      else if n = 0 && (a.isEmpty || a.head? == some []) then ⟨[], false, [['.']], false⟩
      else
        ⟨[], false, List.replicate n.toNat ['.', '.'] ++ (if a.getLast? == some [] then a.dropLast else a),
          a.getLast? == some []⟩

/-- `lexically_proximate(base)` ([fs.path.gen]/3). -/
def lexicallyProximate (os : PathOS) (p base : GenPath) : GenPath :=
  if (lexicallyRelative os p base).isEmpty then p else lexicallyRelative os p base

/-- `lexically_relative` yields an empty path when the root-names differ
([fs.path.gen]/2). -/
theorem lexicallyRelative_rootName (os : PathOS) {p base : GenPath} (h : p.rootName != base.rootName) :
    lexicallyRelative os p base = PathOS.default := by
  simp [lexicallyRelative, h]

/-- `lexically_relative` yields an empty path when exactly one of the paths
is absolute ([fs.path.gen]/2). -/
theorem lexicallyRelative_abs (os : PathOS) {p base : GenPath} (hr : p.rootName = base.rootName)
    (h : p.isAbsolute os != base.isAbsolute os) : lexicallyRelative os p base = PathOS.default := by
  simp [lexicallyRelative, hr, h]

/-- `lexically_relative` yields `path(".")` for equal paths whose
filenames are not root-names ([fs.path.gen]/4). -/
theorem lexicallyRelative_self (os : PathOS) {p : GenPath}
    (hn : ∀ e ∈ p.names, !os.hasRootNamePrefix e = true) :
    lexicallyRelative os p p = ⟨[], false, [['.']], false⟩ := by
  have hany : p.names.any (fun e => os.hasRootNamePrefix e) = false :=
    List.any_eq_false.mpr (fun e he => by
      have := hn e he
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this)
  simp only [lexicallyRelative, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.false_and,
    or_false, and_false, Bool.not_false, hany, List.drop_length]
  have he : GenPath.commonLen p.elems p.elems = p.elems.length := by
    induction p.elems with
    | nil => rfl
    | cons e es ih => rw [GenPath.commonLen, if_pos rfl, ih, List.length_cons]
  simp only [he, List.drop_length, List.drop_nil, List.isEmpty_cons, Bool.and_false, Bool.false_or]
  simp

end PathOS

namespace GenPath

/-! ## Iterators, [fs.path.itr] -/

/-- `path::iterator`: a position in the sequence of elements of a path
([fs.path.itr]/1). -/
structure Iterator (g : GenPath) where
  /-- The position in the element list. -/
  idx : Nat
  hidx : idx ≤ g.elems.length

/-- `*it`: the element at the iterator's position, as a path ([fs.path.itr]/2). -/
def Iterator.deref (g : GenPath) (it : Iterator g) : GenPath :=
  ofElem (g.elems.getD it.idx [])

/-- Whether the iterator is the end iterator. -/
def Iterator.atEnd (g : GenPath) (it : Iterator g) : Bool := it.idx = g.elems.length

/-- `begin()` ([fs.path.itr]/3). -/
def Iterator.begin (g : GenPath) : Iterator g := ⟨0, Nat.zero_le _⟩

/-- `end()` ([fs.path.itr]/4). -/
def Iterator.end (g : GenPath) : Iterator g := ⟨g.elems.length, Nat.le_refl _⟩

/-- `++it`. -/
def Iterator.next {g : GenPath} (it : Iterator g) : Iterator g :=
  if h : it.idx < g.elems.length then ⟨it.idx + 1, Nat.succ_le_of_lt h⟩ else it

/-- `--it`. -/
def Iterator.prev {g : GenPath} (it : Iterator g) : Iterator g :=
  if h : 0 < it.idx then ⟨it.idx - 1, Nat.le_trans (Nat.sub_le it.idx 1) it.hidx⟩ else it

/-- The element sequence of a path with no root-name and no root-directory is
its filename list. -/
theorem elems_no_root {g : GenPath} (h1 : g.rootName = []) (h2 : g.rootDir = false) :
    g.elems = g.names ++ (if g.trailing then [[]] else []) := by
  simp [elems, h1, h2]

/-- Iterating from `begin()` to `end()` visits exactly the elements. -/
theorem Iterator.next_atEnd {g : GenPath} {it : Iterator g} (h : it.idx = g.elems.length) :
    it.next = Iterator.end g := by
  have hlt : ¬ it.idx < g.elems.length := by rw [h]; exact Nat.lt_irrefl _
  obtain ⟨idx, hidx⟩ := it
  rw [Iterator.next, dif_neg hlt]
  subst h
  rfl

/-- The first element of a non-empty element sequence is `*begin()`. -/
theorem Iterator.deref_begin {g : GenPath} {e : List Char} {es : List (List Char)}
    (h : g.elems = e :: es) : (Iterator.begin g).deref = ofElem e := by
  simp [Iterator.deref, Iterator.begin, h]

/-- The empty path has an empty element list; `begin() == end()`. -/
theorem Iterator.begin_eq_end_default : (Iterator.begin PathOS.default).idx = (Iterator.end PathOS.default).idx := by
  decide

/-! ## Inserter and extractor, [fs.path.io] -/

/-- The body of `quotedOut` without the quotes. -/
def quotedBody (s : List Char) : List Char :=
  s.flatMap fun c => if c == '"' || c == '\\' then ['\\', c] else [c]

/-- `quoted(s)` ([quoted.manip]): the string surrounded by double quotes with
backslashes and double quotes escaped. -/
def quotedOut (s : List Char) : List Char := ['"'] ++ quotedBody s ++ ['"']

theorem quotedBody_cons (c : Char) (cs : List Char) :
    quotedBody (c :: cs) =
      (if c == '"' || c == '\\' then ['\\', c] else [c]) ++ quotedBody cs := rfl

end GenPath

namespace PathOS

/-- The inserter `os << p` ([fs.path.io]/1): `os << quoted(p.string())`,
appended to the output so far. -/
def insertPath (os : PathOS) (g : GenPath) (out : List Char) : List Char :=
  out ++ GenPath.quotedOut (os.native_of g)

/-- Skip leading whitespace, then read a quoted string: the opening quote,
the unescaped contents and the closing quote. Returns the string and the
remaining input, or `none` when the input is not a quoted string. -/
def readQuoted : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
      if c = '"' then readQuotedBody rest [] |>.map (fun (s, r) => (s.reverse, r))
      else if c.isWhitespace then readQuoted rest else none
where
  /-- Reads the body of a quoted string until the closing quote; `acc`
  holds the characters read so far, reversed. -/
  readQuotedBody (input : List Char) (acc : List Char) : Option (List Char × List Char) :=
    match input with
    | [] => none
    | c :: rest =>
        if c = '"' then some (acc, rest)
        else if c = '\\' then readEscaped rest acc
        else readQuotedBody rest (c :: acc)
  /-- Reads the character following a backslash. -/
  readEscaped (rest : List Char) (acc : List Char) : Option (List Char × List Char) :=
    match rest with
    | c :: rest' => readQuotedBody rest' (c :: acc)
    | [] => none

/-- The extractor `is >> p` ([fs.path.io]/2): `is >> quoted(tmp); p = tmp`,
where the string is interpreted in the native format. -/
def extractPath (os : PathOS) (input : List Char) : Option (GenPath × List Char) :=
  readQuoted input |>.map (fun p => (os.generic_of p.1, p.2))

/-- Reading the body of an output by `quoted` recovers the string: `acc`
is the (reversed) prefix already read. -/
theorem readQuotedBody_quotedOut (r : List Char) :
    ∀ (s : List Char) (acc : List Char),
      readQuoted.readQuotedBody (GenPath.quotedBody s ++ '"' :: r) acc = some (s.reverse ++ acc, r) := by
  intro s acc
  induction s generalizing acc with
  | nil =>
    simp only [GenPath.quotedBody, List.flatMap_nil, List.nil_append, List.singleton_append]
    rw [readQuoted.readQuotedBody.eq_2, if_pos rfl]
    simp
  | cons c cs ih =>
    rw [GenPath.quotedBody_cons, List.append_assoc]
    by_cases hc : (c == '"' || c == '\\') = true
    · rw [if_pos hc]
      simp only [List.cons_append, List.nil_append]
      rw [readQuoted.readQuotedBody.eq_2, if_neg (by simp), if_pos rfl, readQuoted.readEscaped.eq_1]
      rw [ih (c :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · have hc1 : c ≠ '"' := by
        intro h
        rw [h] at hc
        simp at hc
      have hc2 : c ≠ '\\' := by
        intro h
        rw [h] at hc
        simp at hc
      rw [if_neg hc]
      simp only [List.singleton_append]
      rw [readQuoted.readQuotedBody.eq_2, if_neg hc1, if_neg hc2]
      rw [ih (c :: acc)]
      simp [List.reverse_cons, List.append_assoc]

/-- The quoted output of a string reads back as that string. -/
theorem quotedOut_append (s r : List Char) :
    GenPath.quotedOut s ++ r = '"' :: (GenPath.quotedBody s ++ '"' :: r) := by
  simp [GenPath.quotedOut]

theorem readQuoted_quotedOut (s r : List Char) : readQuoted (GenPath.quotedOut s ++ r) = some (s, r) := by
  rw [quotedOut_append, readQuoted.eq_2, if_pos rfl, readQuotedBody_quotedOut r s []]
  simp

/-- Insertion then extraction round-trips a well-formed path whose native
format pathname converts back to the path ([fs.path.io]/1-2). -/
theorem extract_insertPath (os : PathOS) (g : GenPath)
    (hconv : os.generic_of (os.native_of g) = g) :
    os.extractPath (os.insertPath g []) = some (g, []) := by
  simp only [insertPath, extractPath]
  rw [List.nil_append, show GenPath.quotedOut (os.native_of g) = GenPath.quotedOut (os.native_of g) ++ [] from
    (List.append_nil _).symm, readQuoted_quotedOut]
  simp [hconv]

/-- On POSIX the native format is the generic format, so the round-trip
holds for every well-formed path. -/
theorem posix_extract_insertPath {g : GenPath} (hw : g.Wf posix) :
    posix.extractPath (posix.insertPath g []) = some (g, []) :=
  extract_insertPath posix g (posix_parse_text hw)

/-! ## Non-member functions, [fs.path.nonmember] -/

/-- `operator==` ([fs.path.nonmember]/3): `lhs.compare(rhs) == 0`. -/
def pathEq (os : PathOS) (p q : GenPath)  : Bool := GenPath.compareG os p q == .eq

/-- `operator!=` ([fs.path.nonmember]/5). -/
def pathNe (os : PathOS) (p q : GenPath) : Bool := !os.pathEq p q

/-- `operator<` ([fs.path.nonmember]/6). -/
def pathLt (os : PathOS) (p q : GenPath)  : Bool := GenPath.compareG os p q == .lt

/-- `operator<=` ([fs.path.nonmember]/7). -/
def pathLe (os : PathOS) (p q : GenPath) : Bool := os.pathLt p q || os.pathEq p q

/-- `operator>` ([fs.path.nonmember]/8). -/
def pathGt (os : PathOS) (p q : GenPath)  : Bool := GenPath.compareG os p q == .gt

/-- `operator>=` ([fs.path.nonmember]/9). -/
def pathGe (os : PathOS) (p q : GenPath) : Bool := os.pathGt p q || os.pathEq p q

/-- `operator<=>` ([fs.path.nonmember]/4). -/
def pathCmp (os : PathOS) (p q : GenPath) : Ordering := GenPath.compareG os p q

/-- `operator<` is `compare() < 0`, `operator<=` is `compare() <= 0`, and so on. -/
theorem pathLe_iff (os : PathOS) (p q : GenPath) :
    os.pathLe p q = true ↔ GenPath.compareG os p q = .lt ∨ GenPath.compareG os p q = .eq := by
  simp [PathOS.pathLe, PathOS.pathLt, PathOS.pathEq]

/-- Exactly one of `<`, `==`, `>` holds ([fs.path.nonmember]/3-9). -/
theorem pathLt_or_eq_or_gt (os : PathOS) (p q : GenPath) :
    os.pathLt p q = true ∨ os.pathEq p q = true ∨ os.pathGt p q = true := by
  simp [PathOS.pathLt, PathOS.pathEq, PathOS.pathGt]
  cases GenPath.compareG os p q <;> simp

/-- `hash_value(p)` ([fs.path.nonmember]/2): a hash of the components that
determine path equality. -/
def hashValue (os : PathOS) (g : GenPath) : Nat :=
  mixNat (hash (os.native_of g.rootNamePath)).toNat
    (mixNat (if g.rootDir then 1 else 0) (hash (g.relElems)).toNat)
where
  /-- A mixing function combining two hash values. -/
  mixNat (a b : Nat) : Nat := (a * 1000003 + b) ^^^ (a >>> 3)

end PathOS

namespace PathOS



/-- Character comparison is `.eq` exactly for equal characters. -/
theorem cmpChar_eq_iff (a b : Char) : GenPath.cmpChar a b = .eq ↔ a = b := by
  simp only [GenPath.cmpChar]
  split
  · exact ⟨fun h => absurd h (by simp), fun h => by subst h; simp at ‹_›⟩
  · split
    · exact ⟨fun h => absurd h (by simp), fun h => by subst h; simp at ‹_›⟩
    · constructor
      · intro _
        have h1 := Nat.not_lt.mp ‹¬a.val < b.val›
        have h2 := Nat.not_lt.mp ‹¬b.val < a.val›
        exact Char.ext (UInt32.le_antisymm h2 h1)
      · intro h
        subst h
        rfl

/-- Lexicographic comparison is `.eq` exactly for equal lists, when the
element comparison is. -/
theorem lexCompareBy_eq_iff {α : Type _} {cmp : α → α → Ordering}
    (h : ∀ a b, cmp a b = .eq ↔ a = b) :
    ∀ a b : List α, GenPath.lexCompareBy cmp a b = .eq ↔ a = b := by
  intro a b
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [GenPath.lexCompareBy]
    | cons c cs => simp [GenPath.lexCompareBy]
  | cons x xs ih =>
    cases b with
    | nil => simp [GenPath.lexCompareBy]
    | cons y ys =>
      cases hc : cmp x y with
      | eq =>
        simp only [GenPath.lexCompareBy, hc]
        rw [ih ys, h x y |>.mp hc]
        simp
      | lt =>
        simp only [GenPath.lexCompareBy, hc]
        exact ⟨fun h => Ordering.noConfusion h, fun h2 => absurd ((h x y).mpr (List.cons.injEq .. |>.mp h2).1) (by rw [hc]; simp)⟩
      | gt =>
        simp only [GenPath.lexCompareBy, hc]
        exact ⟨fun h => Ordering.noConfusion h, fun h2 => absurd ((h x y).mpr (List.cons.injEq .. |>.mp h2).1) (by rw [hc]; simp)⟩

/-- `compare` returns `.eq` exactly when the root-names, root-directories and
relative paths agree ([fs.path.compare]/1). -/
theorem compareG_eq_iff (os : PathOS) (p q : GenPath) :
    GenPath.compareG os p q = .eq ↔
      os.native_of p.rootNamePath = os.native_of q.rootNamePath ∧ p.rootDir = q.rootDir ∧
        p.relElems = q.relElems := by
  simp only [GenPath.compareG]
  by_cases hc : GenPath.lexCompare (os.native_of p.rootNamePath) (os.native_of q.rootNamePath) = .eq
  · rw [if_neg (by simp [hc])]
    have hnative := (lexCompareBy_eq_iff (fun a b => cmpChar_eq_iff a b) _ _).mp hc
    have hrel : GenPath.lexCompareBy GenPath.lexCompare p.relElems q.relElems = .eq ↔
        p.relElems = q.relElems :=
      lexCompareBy_eq_iff (cmp := GenPath.lexCompare)
        (fun a b => lexCompareBy_eq_iff (cmp := GenPath.cmpChar) (fun c d => cmpChar_eq_iff c d) a b) _ _
    cases hp : p.rootDir with
    | true =>
      cases hq : q.rootDir with
      | true =>
        simp only [Bool.not_true, Bool.false_and, ite_false, Bool.true_and, ite_true]
        rw [if_neg (by simp), if_neg (by simp), propext hrel]
        exact ⟨fun h => And.intro hnative (And.intro trivial h), fun h => h.2.2⟩
      | false =>
        simp only [Bool.not_true, Bool.false_and, ite_false, Bool.true_and, ite_true, Bool.not_false]
        rw [if_neg (by simp)]
        exact ⟨fun h => Ordering.noConfusion h, fun ⟨_, h2, _⟩ => absurd h2 (by simp)⟩
    | false =>
      cases hq : q.rootDir with
      | true =>
        simp only [Bool.not_true, Bool.false_and, ite_false, Bool.true_and, ite_true, Bool.not_false]
        exact ⟨fun h => Ordering.noConfusion h, fun ⟨_, h2, _⟩ => absurd h2 (by simp)⟩
      | false =>
        simp only [Bool.not_true, Bool.false_and, ite_false, Bool.true_and, ite_true,
          Bool.not_false, Bool.true_and]
        rw [if_neg (by simp), if_neg (by simp), propext hrel]
        exact ⟨fun h => And.intro hnative (And.intro trivial h), fun h => h.2.2⟩

  · rw [if_pos hc]
    exact ⟨fun h => absurd h hc, fun h =>
      absurd ((lexCompareBy_eq_iff (fun a b => cmpChar_eq_iff a b) _ _).mpr h.1) hc⟩

/-- Equal paths have equal hash values ([fs.path.nonmember]/2). -/
theorem hashValue_eq (os : PathOS) {p q : GenPath} (h : os.pathEq p q = true) :
    os.hashValue p = os.hashValue q := by
  have hc : GenPath.compareG os p q = .eq := by
    simp only [pathEq, beq_iff_eq] at h
    exact h
  obtain ⟨h1, h2, h3⟩ := compareG_eq_iff os p q |>.mp hc
  simp only [hashValue, h1, h2, h3]

/-! ## Hash support, [fs.path.hash] -/

/-- The specialization of `std::hash<path>` calls `hash_value` ([fs.path.hash]/1). -/
def stdHash (os : PathOS) (g : GenPath) : Nat := os.hashValue g





/-- `std::hash` agrees with `hash_value`. -/
theorem stdHash_eq (os : PathOS) (g : GenPath) : os.stdHash g = os.hashValue g := rfl

/-! ## Formatting support, [fs.path.fmtr] -/

/-- Alignment of a formatted string ([format.string.align]). -/
inductive FormatAlign where
  /-- `left`. -/
  | left
  /-- `right`. -/
  | right
  /-- `center` (`^`). -/
  | center
  deriving Repr, DecidableEq

/-- `path-format-spec` ([fs.path.fmtr.funcs]/1):
`opt(fill-and-align) opt(width) opt(?) opt(g)`. -/
structure PathFormatSpec where
  /-- The fill character (a space when `fill-and-align` is absent). -/
  fill : Char := ' '
  /-- The alignment (left, the default for strings, when absent). -/
  align : Option FormatAlign := none
  /-- The minimum width. -/
  width : Nat := 0
  /-- The `?` option: format as an escaped string. -/
  debug : Bool := false
  /-- The `g` option: use the generic format. -/
  generic : Bool := false

/-- Parse a `path-format-spec` from the beginning of a format string
([fs.path.fmtr.funcs]/3); returns the spec and the remaining input, or `none`
if the input is not a valid spec. -/
def parsePathSpec : List Char → Option (PathFormatSpec × List Char)
  | [] => some ({}, [])
  | '<' :: rest => parseAlign rest .left
  | '>' :: rest => parseAlign rest .right
  | '^' :: rest => parseAlign rest .center
  | c :: '<' :: rest => parseAlignFill rest .left c
  | c :: '>' :: rest => parseAlignFill rest .right c
  | c :: '^' :: rest => parseAlignFill rest .center c
  | c :: rest =>
      if c.isDigit then
        match parseWidth (c :: rest) 0 with
        | some (w, rest') => parseDebug rest' {} |>.map (fun p => ({ p.1 with width := w }, p.2))
        | none => none
      else if c = '?' then
        parseDebug rest { debug := true } |>.map (fun p => ({ p.1 with debug := true }, p.2))
      else if c = 'g' then some ({ generic := true }, rest)
      else none
where
  /-- After a `fill-and-align`, continue with the width and the options. -/
  parseAlign (rest : List Char) (a : FormatAlign) : Option (PathFormatSpec × List Char) :=
    (parseWidth rest 0).bind (fun (w, r) =>
      parseDebug r {} |>.map (fun p => ({ p.1 with align := some a, width := w }, p.2)))
  parseAlignFill (rest : List Char) (a : FormatAlign) (c : Char) : Option (PathFormatSpec × List Char) :=
    parseAlign rest a |>.map (fun p => ({ p.1 with fill := c }, p.2))
  /-- Read a decimal width. -/
  parseWidth (input : List Char) (acc : Nat) : Option (Nat × List Char) :=
    match input with
    | c :: rest => if c.isDigit then parseWidth rest (acc * 10 + (c.toNat - '0'.toNat)) else some (acc, input)
    | [] => some (acc, [])
  /-- Read the optional `?` and `g` options. -/
  parseDebug (input : List Char) (spec : PathFormatSpec) : Option (PathFormatSpec × List Char) :=
    match input with
    | '?' :: rest =>
        if spec.debug then none else
          parseDebug rest { spec with debug := true } |>.map (fun p => ({ p.1 with debug := true }, p.2))
    | 'g' :: rest =>
        if spec.generic then none else
          parseDebug rest { spec with generic := true } |>.map (fun p => ({ p.1 with generic := true }, p.2))
    | _ => some (spec, input)

/-- `set_debug_format()` ([fs.path.fmtr.funcs]/2). -/
def PathFormatSpec.setDebugFormat (s : PathFormatSpec) : PathFormatSpec := { s with debug := true }

/-- The escaped form of a character ([format.string.escaped]). -/
def escapeChar (c : Char) : List Char :=
  match c with
  | '"' => ['\\', '"']
  | '\\' => ['\\', '\\']
  | '\n' => ['\\', 'n']
  | '\t' => ['\\', 't']
  | '\r' => ['\\', 'r']
  | c => if c.toNat < 0x20 then ['\\', 'x'] ++ Nat.toDigits 16 c.toNat else [c]

/-- An escaped string ([format.string.escaped]): the characters of the string,
escaped, surrounded by double quotes. -/
def escapedString (s : List Char) : List Char :=
  ['"'] ++ s.flatMap escapeChar ++ ['"']


/-- Format a path according to a `path-format-spec` ([fs.path.fmtr.funcs]/4):
the native (or generic) format pathname, escaped when the `?` option is
present, padded to the width. -/
def formatPath (os : PathOS) (spec : PathFormatSpec) (g : GenPath) : List Char :=
  let s := if spec.generic then GenPath.text g else os.native_of g
  let body := if spec.debug then escapedString s else s
  let pad := if spec.width ≤ body.length then [] else List.replicate (spec.width - body.length) spec.fill
  match spec.align with
  | some FormatAlign.right => pad ++ body
  | some FormatAlign.center => List.replicate (pad.length / 2) spec.fill ++ body ++ List.replicate (pad.length - pad.length / 2) spec.fill
  | _ => body ++ pad

/-- `set_debug_format()` makes the output escaped ([fs.path.fmtr.funcs]/2). -/
theorem formatPath_setDebugFormat (os : PathOS) (spec : PathFormatSpec) (g : GenPath) :
    os.formatPath spec.setDebugFormat g = os.formatPath { spec with debug := true } g := rfl

end PathOS

namespace GenPath

/-- Without options, the formatter writes the native format pathname. -/
theorem formatPath_default (os : PathOS) (g : GenPath) : os.formatPath {} g = os.native_of g := by
  simp [PathOS.formatPath]

end GenPath

/-! ## Examples ([fs.path.gen]/1-2, [fs.path.fmtr]) -/

namespace ExamplesPOSIX

open GenPath

/-- `path("foo/./bar/..").lexically_normal() == "foo/"` ([fs.path.gen]/1). -/
example : (posix.parse "foo/./bar/..".toList).lexicallyNormal.text = "foo/".toList := by
  decide

/-- `path("foo/.///bar/../").lexically_normal() == "foo/"` ([fs.path.gen]/1). -/
example : (posix.parse "foo/.///bar/../".toList).lexicallyNormal.text = "foo/".toList := by
  decide

/-- `path("foo/..").lexically_normal() == "."` (step 8). -/
example : (posix.parse "foo/..".toList).lexicallyNormal.text = ".".toList := by
  decide

/-- `path("/a/d").lexically_relative("/a/b/c") == "../../d"` ([fs.path.gen]/2). -/
example :
    (posix.lexicallyRelative (posix.parse "/a/d".toList) (posix.parse "/a/b/c".toList)).text =
      "../../d".toList := by
  decide

/-- `path("/a/b/c").lexically_relative("/a/d") == "../b/c"` ([fs.path.gen]/2). -/
example :
    (posix.lexicallyRelative (posix.parse "/a/b/c".toList) (posix.parse "/a/d".toList)).text =
      "../b/c".toList := by
  decide

/-- `path("a/b/c").lexically_relative("a") == "b/c"` ([fs.path.gen]/2). -/
example :
    (posix.lexicallyRelative (posix.parse "a/b/c".toList) (posix.parse "a".toList)).text =
      "b/c".toList := by
  decide

/-- `path("a/b/c").lexically_relative("a/b/c/x/y") == "../.."` ([fs.path.gen]/2). -/
example :
    (posix.lexicallyRelative (posix.parse "a/b/c".toList) (posix.parse "a/b/c/x/y".toList)).text =
      "../..".toList := by
  decide

/-- `path("a/b/c").lexically_relative("a/b/c") == "."` ([fs.path.gen]/2). -/
example :
    (posix.lexicallyRelative (posix.parse "a/b/c".toList) (posix.parse "a/b/c".toList)).text =
      ".".toList := by
  decide

/-- `path("a/b").lexically_relative("c/d") == "../../a/b"` ([fs.path.gen]/2). -/
example :
    (posix.lexicallyRelative (posix.parse "a/b".toList) (posix.parse "c/d".toList)).text =
      "../../a/b".toList := by
  decide

/-- `path("a/b").lexically_relative("/c/d")` is empty: the base has a root
directory and the path does not ([fs.path.gen]/2). -/
example :
    (posix.lexicallyRelative (posix.parse "a/b".toList) (posix.parse "/c/d".toList)).isEmpty = true := by
  decide

/-- `lexically_proximate` returns the path itself in that case. -/
example :
    (posix.lexicallyProximate (posix.parse "a/b".toList) (posix.parse "/c/d".toList)).text = "a/b".toList := by
  decide

/-- Iterating `path("/a/b/")` visits `/`, `a`, `b` and the empty element. -/
example : (posix.parse "/a/b/".toList).elems = ["/", "a", "b", ""].map String.toList := by
  decide

/-- The inserter quotes the pathname. -/
example : posix.insertPath (posix.parse "/a/b".toList) [] = "\"/a/b\"".toList := by
  decide

/-- The extractor reads it back. -/
example : posix.extractPath "\"/a/b\" x".toList = some (posix.parse "/a/b".toList, " x".toList) := by
  decide

/-- `path("a/b") == path("a/b")` and `path("a") < path("b")`. -/
example : posix.pathEq (posix.parse "a/b".toList) (posix.parse "a/b".toList) = true := by
  decide

example : posix.pathLt (posix.parse "a".toList) (posix.parse "b".toList) = true := by
  decide

/-- Formatting with the `?` option escapes the path. -/
example : posix.formatPath { debug := true } (posix.parse "/a\"b".toList) = "\"/a\\\"b\"".toList := by
  decide

/-- Formatting with the `g` option uses the generic format. -/
example : posix.formatPath { generic := true } (posix.parse "/a/b".toList) = "/a/b".toList := by
  decide

end ExamplesPOSIX

end CppStd.Iostreams.Part09

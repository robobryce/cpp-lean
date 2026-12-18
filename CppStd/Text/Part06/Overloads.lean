import CppStd.Text.Part06.Replace

/-!
# Overloads of the algorithms ([re.alg.match]/5–8, [re.alg.search]/5–8,
# [re.alg.replace]/3–6)

Each overload is specified by delegating to the iterator form on the
corresponding sequence. A null-terminated array of `charT` is modeled as a
list followed by the terminator `NUL`; the `basic_string` and `const charT*`
forms both denote the list of characters before the terminator.
-/

namespace CppStd.Text.Part06

open Matcher

variable {charT : Type} {M : Matcher charT}

/-- The characters of a null-terminated array `str`: those before the first
`NUL`. -/
def ntLength [DecidableEq charT] (NUL : charT) (str : List charT) : Nat :=
  (str.takeWhile (fun c => !(c == NUL))).length

/-- The characters before the terminator are a prefix of the array. -/
theorem takeWhile_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.takeWhile_cons]
    split
    · simp only [List.length_cons]; omega
    · simp

theorem ntLength_le [DecidableEq charT] (NUL : charT) (l : List charT) :
    ntLength NUL l ≤ l.length := takeWhile_length_le _ l

/-- A C string contains no `NUL` before its terminator. -/
def CString (NUL : charT) (cs : List charT) : Prop := NUL ∉ cs

/-- [re.alg.match]/6, /8: `str + char_traits<charT>::length(str)` is the end of
the characters before the terminator. -/
theorem takeWhile_cstring [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs) :
    (cs ++ [NUL]).takeWhile (fun c => !(c == NUL)) = cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    have hne : c ≠ NUL := fun hc => h (List.mem_cons.mpr (Or.inl hc.symm))
    rw [if_pos (by simp [hne]), ih (fun hc => h (List.mem_cons_of_mem _ hc))]

theorem ntLength_of_cstring [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs) :
    ntLength NUL (cs ++ [NUL]) = cs.length := by
  simp only [ntLength, takeWhile_cstring h]

/-- The `[str, str + length(str))` range of a C string is its character list. -/
theorem cstring_take' [DecidableEq charT] {NUL : charT} {cs : List charT} :
    (cs ++ [NUL]).take cs.length = cs := by
  rw [List.take_append]
  simp

theorem cstring_take [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs) :
    (cs ++ [NUL]).take (ntLength NUL (cs ++ [NUL])) = cs := by
  rw [ntLength_of_cstring h, cstring_take']

/-! ## `regex_match` overloads -/

/-- [re.alg.match]/6, /8: `regex_match(str, str + length(str), m, e, flags)`
and `regex_match(s, m, e, flags)` on the C string `cs ++ [NUL]`. -/
def regexMatchStr [DecidableEq charT] (NUL : charT) (M : Matcher charT) (cs : List charT)
    (e : M.Regex) (flags : MatchFlagType) : Outcome (Option MatchResults) :=
  regexMatch M e flags ((cs ++ [NUL]).take (ntLength NUL (cs ++ [NUL])))

/-- The C-string form is the iterator form on the characters before `NUL`. -/
theorem regexMatchStr_eq [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs)
    (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType) :
    regexMatchStr NUL M cs e flags = regexMatch M e flags cs := by
  simp only [regexMatchStr, cstring_take h]

/-- [re.alg.match]/7, /9: `regex_match(s.begin(), s.end(), m, e, flags)` and
`regex_match(s, e, flags)`: the `basic_string` forms denote the whole string. -/
def regexMatchString (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    Outcome (Option MatchResults) :=
  regexMatch M e flags s

/-- [re.alg.match]/7: the `basic_string` and `const charT*` forms agree on a
C string: both are the iterator form on its characters. -/
theorem regexMatchString_eq_str [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs)
    (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType) :
    regexMatchString M cs e flags = regexMatchStr NUL M cs e flags :=
  (regexMatchStr_eq h M e flags).symm

/-- [re.alg.match]/5: `regex_match(first, last, e, flags)` behaves as if a
`match_results` object `what` were constructed and `regex_match(first, last,
what, e, flags)` returned its result. -/
def regexMatchNoM (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    Outcome Bool :=
  (regexMatch M e flags s).map Option.isSome

/-- [re.alg.match]/5: the no-`m` form returns `true` exactly when some `what`
receives a match. -/
theorem regexMatchNoM_true (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    regexMatchNoM M s e flags = .ok true ↔ ∃ what, regexMatch M e flags s = .ok (some what) := by
  simp only [regexMatchNoM]
  cases h : regexMatch M e flags s with
  | error err => simp [h]
  | ok o =>
    cases o with
    | none => simp [h]
    | some w => simp [h]

/-- [re.alg.match]/5: the no-`m` form returns `false` exactly when the
iterator form finds no match. -/
theorem regexMatchNoM_false (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    regexMatchNoM M s e flags = .ok false ↔ regexMatch M e flags s = .ok none := by
  simp only [regexMatchNoM]
  cases h : regexMatch M e flags s with
  | error err => simp [h]
  | ok o =>
    cases o with
    | none => simp [h]
    | some w => simp [h]

/-- [re.alg.match]/5: the no-`m` form throws exactly when the iterator form
does. -/
theorem regexMatchNoM_error (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType)
    (err : RegexError) :
    regexMatchNoM M s e flags = .error err ↔ regexMatch M e flags s = .error err := by
  simp only [regexMatchNoM]
  cases h : regexMatch M e flags s with
  | error e' => simp [h]
  | ok o => simp [h]

/-! ## `regex_search` overloads -/

/-- [re.alg.search]/6, /8: `regex_search(str, str + length(str), m, e, flags)`
and `regex_search(s, m, e, flags)` on the C string `cs ++ [NUL]`. -/
def regexSearchStr [DecidableEq charT] (NUL : charT) (M : Matcher charT) (cs : List charT)
    (e : M.Regex) (flags : MatchFlagType) : Outcome (Option MatchResults) :=
  regexSearch M e flags ((cs ++ [NUL]).take (ntLength NUL (cs ++ [NUL]))) 0

/-- The C-string form is the iterator form on the characters before `NUL`. -/
theorem regexSearchStr_eq [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs)
    (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType) :
    regexSearchStr NUL M cs e flags = regexSearch M e flags cs 0 := by
  simp only [regexSearchStr, cstring_take h]

/-- [re.alg.search]/7: `regex_search(s.begin(), s.end(), m, e, flags)`. -/
def regexSearchString (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    Outcome (Option MatchResults) :=
  regexSearch M e flags s 0

/-- [re.alg.search]/7: the `basic_string` and `const charT*` forms agree on a
C string. -/
theorem regexSearchString_eq_str [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs)
    (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType) :
    regexSearchString M cs e flags = regexSearchStr NUL M cs e flags :=
  (regexSearchStr_eq h M e flags).symm

/-- [re.alg.search]/5: `regex_search(first, last, e, flags)` behaves as if a
`match_results` object `what` were constructed and the `m` form were called. -/
def regexSearchNoM (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    Outcome Bool :=
  (regexSearch M e flags s 0).map Option.isSome

theorem regexSearchNoM_true (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    regexSearchNoM M s e flags = .ok true ↔ ∃ what, regexSearch M e flags s 0 = .ok (some what) := by
  simp only [regexSearchNoM]
  cases h : regexSearch M e flags s 0 with
  | error err => simp [h]
  | ok o =>
    cases o with
    | none => simp [h]
    | some w => simp [h]

theorem regexSearchNoM_false (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType) :
    regexSearchNoM M s e flags = .ok false ↔ regexSearch M e flags s 0 = .ok none := by
  simp only [regexSearchNoM]
  cases h : regexSearch M e flags s 0 with
  | error err => simp [h]
  | ok o =>
    cases o with
    | none => simp [h]
    | some w => simp [h]

theorem regexSearchNoM_error (M : Matcher charT) (s : List charT) (e : M.Regex) (flags : MatchFlagType)
    (err : RegexError) :
    regexSearchNoM M s e flags = .error err ↔ regexSearch M e flags s 0 = .error err := by
  simp only [regexSearchNoM]
  cases h : regexSearch M e flags s 0 with
  | error e' => simp [h]
  | ok o => simp [h]

/-! ## `regex_replace` overloads -/

/-- [re.alg.replace]/3, /4, /6: `regex_replace(s, e, fmt, flags)` constructs
`result` and calls the output-iterator form on `[s, s + length(s))`, the
characters of the C string `cs ++ [NUL]` before the terminator. -/
def regexReplaceStr [DecidableEq charT] (NUL : charT) (F : Formatter charT) (cs : List charT)
    (ptr : RegexPtr charT M) (fmt : List charT) (flags : MatchFlagType) : List charT :=
  regexReplaceOut F ((cs ++ [NUL]).take (ntLength NUL (cs ++ [NUL]))) 0
    (ntLength NUL (cs ++ [NUL])) ptr fmt flags (Nat.zero_le _) (by
    rw [List.length_take]
    exact (Nat.le_min ..).mpr ⟨Nat.le_refl _, ntLength_le NUL _⟩)

/-- [re.alg.replace]/4–6: the C-string forms return the same `result` as the
iterator form on the characters before `NUL`. -/
theorem regexReplaceStr_eq [DecidableEq charT] {NUL : charT} {cs : List charT} (h : CString NUL cs)
    (F : Formatter charT) (ptr : RegexPtr charT M) (fmt : List charT) (flags : MatchFlagType) :
    regexReplaceStr NUL F cs ptr fmt flags =
      regexReplace F cs 0 cs.length ptr fmt flags (Nat.zero_le _) (Nat.le_refl _) := by
  simp only [regexReplaceStr, ntLength_of_cstring h, cstring_take', regexReplace]

end CppStd.Text.Part06

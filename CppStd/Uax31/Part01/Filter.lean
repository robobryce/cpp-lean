import CppStd.Uax31.Part01.Eqn

/-!
# [uaxid.filter] R6 Filtered normalized identifiers

UAX31-R6 requires a precise specification of any characters excluded from
normalization; this document makes no such exclusions ([uaxid.filter]/2).
-/

namespace CppStd.Uax31.Part01

/-- Characters excluded from normalization (UAX31-R6): a decidable set, so
that a specification of the exclusions is precise. -/
abbrev NormalizationExclusions := Char → Bool

/-- Auxiliary function for `filteredNormalize`: `acc` is the pending run of
non-excluded characters in reverse order, `s` the rest of the input. -/
def filteredNormalizeAux (E : NormalizationExclusions) (nfc : List Char → List Char) :
    List Char → List Char → List Char
  | acc, [] => nfc acc.reverse
  | acc, c :: cs =>
      if E c then nfc acc.reverse ++ c :: filteredNormalizeAux E nfc [] cs
      else filteredNormalizeAux E nfc (c :: acc) cs
  termination_by _ s => s.length
  decreasing_by all_goals (rw [List.length_cons]; omega)

/-- Normalization with excluded characters: each maximal run of characters
that are not excluded is normalized as a whole, and excluded characters are
passed through unchanged. -/
def filteredNormalize (E : NormalizationExclusions) (N : Normalization) (s : List Char) :
    List Char := filteredNormalizeAux E N.nfc [] s

/-- If no character of the input is excluded, the whole input forms one run. -/
theorem filteredNormalizeAux_all {E : NormalizationExclusions} {nfc : List Char → List Char}
    {s : List Char} (h : ∀ c ∈ s, E c = false) (acc : List Char) :
    filteredNormalizeAux E nfc acc s = nfc (acc.reverse ++ s) := by
  induction s generalizing acc with
  | nil => simp only [filteredNormalizeAux, List.append_nil]
  | cons c cs ih =>
    simp only [filteredNormalizeAux, h c List.mem_cons_self]
    simp only [Bool.false_eq_true, ite_false]
    rw [ih (fun d hd => h d (List.mem_cons_of_mem c hd)) (c :: acc)]
    rw [List.reverse_cons, List.append_assoc]
    rfl

/-- [uaxid.filter]/2: this document makes no exclusions from normalization,
and its normalization is unfiltered Normalization Form C. -/
def cppExclusions : NormalizationExclusions := fun _ => false

/-- With no exclusions, the filtered normalization is the unfiltered one. -/
theorem filteredNormalize_noExclusions (N : Normalization) (s : List Char) :
    filteredNormalize cppExclusions N s = N.nfc s := by
  simp only [filteredNormalize]
  exact filteredNormalizeAux_all (fun c _ => rfl) []

/-- An excluded character is passed through unchanged. -/
theorem filteredNormalize_excluded (E : NormalizationExclusions) (N : Normalization)
    (c : Char) (h : E c = true) : filteredNormalize E N [c] = [c] := by
  unfold filteredNormalize filteredNormalizeAux
  simp only [h, ite_true, N.nfc_nil, List.reverse_nil]
  unfold filteredNormalizeAux
  simp only [N.nfc_nil, List.reverse_nil, List.nil_append]

/-- [uaxid.filter]/2: for C++, being in filtered normal form is being in NFC. -/
theorem filteredNormalize_cpp_iff (N : Normalization) (s : List Char) :
    filteredNormalize cppExclusions N s = s ↔ InNFC N s := by
  rw [filteredNormalize_noExclusions]
  rfl

/-- UAX31-R6: identifiers containing no excluded character must be in the
(normalized) filtered form. -/
def R6Requirement (E : NormalizationExclusions) (N : Normalization) (ids : List (List Char)) :
    CppStd.Requirement where
  holds := ∀ s ∈ ids, (∀ c ∈ s, E c = false) → filteredNormalize E N s = s
  onViolation := .illFormed

/-- For C++ the requirement of R6 is the requirement that identifiers are in
NFC ([uaxid.eqn]/2, [lex.name]/1). -/
theorem r6Requirement_cpp (N : Normalization) (ids : List (List Char)) :
    (R6Requirement cppExclusions N ids).holds ↔ ∀ s ∈ ids, InNFC N s := by
  constructor
  · intro h s hs; exact (filteredNormalize_cpp_iff N s).mp (h s hs (fun c _ => rfl))
  · intro h s hs _; exact (filteredNormalize_cpp_iff N s).mpr (h s hs)

/-! ## Exclusions would weaken the requirement -/

/-- A toy normalization for illustration: every `x` is normalized to `y`. -/
def demoNormalization : Normalization where
  nfc := fun s => s.map (fun c => if c == 'x' then 'y' else c)
  idempotent := by
    intro s
    simp only [List.map_map]
    congr 1
    funext c
    simp only [Function.comp_apply]
    by_cases h : (c == 'x') = true
    · simp [h]
    · simp [h]
  nfc_nil := rfl

/-- Excluding `x` from normalization admits `"x"` although it is not in
normal form; C++ makes no such exclusion. -/
example : ¬ InNFC demoNormalization ['x'] := by
  intro h
  rw [InNFC] at h
  exact absurd h (by decide)

example : filteredNormalize (fun c => c == 'x') demoNormalization ['x'] = ['x'] := by
  exact filteredNormalize_excluded _ _ _ rfl

end CppStd.Uax31.Part01

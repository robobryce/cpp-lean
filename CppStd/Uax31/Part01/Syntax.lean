import CppStd.Uax31.Part01.General

/-!
# [uaxid.def.general] R1 Default identifiers — general

UAX #31's default identifier syntax (UAX31-D1) is
`<Identifier> := <Start> <Continue>* (<Medial> <Continue>+)*`.
C++ applies the Mathematical Compatibility Notation profile and adds `_`
to the start characters ([uaxid.def.general]/1); the result is the
`identifier` grammar of [lex.name] ([uaxid.def.general]/2).
-/

namespace CppStd.Uax31.Part01

/-! ## The UAX #31 syntax as a recognizer -/

/-- A profile of the UAX #31 default identifier syntax: the lexical classes
`<Start>`, `<Continue>` and `<Medial>` as predicates on translation
characters ([uaxid.def.general]/1, UAX31-D1). -/
structure Uax31Syntax where
  /-- `<Start>` characters. -/
  start : Char → Bool
  /-- `<Continue>` characters. -/
  cont : Char → Bool
  /-- `<Medial>` characters permitted between continue characters. -/
  medial : Char → Bool
  deriving Inhabited

/-- Position in `<Start> <Continue>* (<Medial> <Continue>+)*`. -/
inductive Stage where
  /-- At the beginning: a `<Start>` is required. -/
  | needStart
  /-- Inside a run of `<Continue>` characters; the identifier may end here. -/
  | inContinue
  /-- Just after a `<Medial>`: at least one `<Continue>` is required. -/
  | needContinue
  deriving Repr, DecidableEq, Inhabited

/-- The recognizer for `<Start> <Continue>* (<Medial> <Continue>+)*`,
starting in the given stage. A character with both the `<Continue>` and
`<Medial>` properties is read as a continue character; this is complete
(see `acceptsFrom_inContinue_iff`). -/
def Uax31Syntax.acceptsFrom (P : Uax31Syntax) : Stage → List Char → Bool
  | .needStart, c :: cs => P.start c && P.acceptsFrom .inContinue cs
  | .needStart, [] => false
  | .inContinue, [] => true
  | .inContinue, c :: cs =>
      if P.cont c then P.acceptsFrom .inContinue cs
      else if P.medial c then P.acceptsFrom .needContinue cs
      else false
  | .needContinue, c :: cs => P.cont c && P.acceptsFrom .inContinue cs
  | .needContinue, [] => false

/-- Whether a string matches the syntax `<Start> <Continue>* (<Medial>
<Continue>+)*`, i.e. qualifies as an identifier under the profile. -/
def Uax31Syntax.accepts (P : Uax31Syntax) (s : List Char) : Bool :=
  P.acceptsFrom .needStart s

/-- The part of the syntax after the start character,
`<Continue>* (<Medial> <Continue>+)*`, as an inductive relation. -/
inductive Uax31Syntax.Tail (P : Uax31Syntax) : List Char → Prop where
  | nil : P.Tail []
  /-- `<Continue>` followed by a tail. -/
  | cont {c : Char} {cs : List Char} : P.cont c = true → P.Tail cs → P.Tail (c :: cs)
  /-- `<Medial>`, then a `<Continue>`, then the rest (a tail, since the
  `(<Medial> <Continue>+)*` part may repeat). -/
  | med {m c : Char} {cs : List Char} : P.medial m = true → P.cont c = true →
      P.Tail cs → P.Tail (m :: c :: cs)

/-- A tail can drop its first character. -/
theorem Tail.cons_inv {P : Uax31Syntax} {c : Char} {cs : List Char} (h : P.Tail (c :: cs)) :
    P.Tail cs := by
  cases h with
  | cont _ h' => exact h'
  | med _ hd h' => exact .cont hd h'

/-- Equation for the `inContinue` stage: a continue character is consumed. -/
theorem acceptsFrom_cont {P : Uax31Syntax} {c : Char} {cs : List Char}
    (hc : P.cont c = true) :
    P.acceptsFrom .inContinue (c :: cs) = P.acceptsFrom .inContinue cs := by
  simp [Uax31Syntax.acceptsFrom, hc]

/-- Equation for the `inContinue` stage: a character that is not a continue
character but a medial character leads to the `needContinue` stage. -/
theorem acceptsFrom_medial {P : Uax31Syntax} {c : Char} {cs : List Char}
    (hc : ¬ P.cont c = true) (hm : P.medial c = true) :
    P.acceptsFrom .inContinue (c :: cs) = P.acceptsFrom .needContinue cs := by
  simp [Uax31Syntax.acceptsFrom, hc, hm]

/-- Equation for the `inContinue` stage: a character of neither kind ends the
match unsuccessfully. -/
theorem acceptsFrom_stuck {P : Uax31Syntax} {c : Char} {cs : List Char}
    (hc : ¬ P.cont c = true) (hm : ¬ P.medial c = true) :
    P.acceptsFrom .inContinue (c :: cs) = false := by
  simp [Uax31Syntax.acceptsFrom, hc, hm]

theorem acceptsFrom_needContinue_cons (P : Uax31Syntax) (c : Char) (cs : List Char) :
    P.acceptsFrom .needContinue (c :: cs) = (P.cont c && P.acceptsFrom .inContinue cs) := rfl

theorem acceptsFrom_needContinue_nil (P : Uax31Syntax) :
    P.acceptsFrom .needContinue [] = false := rfl

/-- Soundness of the recognizer: whatever it accepts in the `inContinue`
stage is a tail. -/
theorem acceptsFrom_inContinue_sound (P : Uax31Syntax) (s : List Char) :
    P.acceptsFrom .inContinue s = true → P.Tail s := by
  induction s with
  | nil => intro _; exact .nil
  | cons c cs ih =>
    intro h
    by_cases hc : P.cont c = true
    · rw [acceptsFrom_cont hc] at h; exact .cont hc (ih h)
    · by_cases hm : P.medial c = true
      · rw [acceptsFrom_medial hc hm] at h
        cases cs with
        | nil => rw [acceptsFrom_needContinue_nil] at h; exact absurd h (by decide)
        | cons d ds =>
          rw [acceptsFrom_needContinue_cons] at h
          simp only [Bool.and_eq_true] at h
          have hdd : P.acceptsFrom .inContinue (d :: ds) = true := by
            rw [acceptsFrom_cont h.1]; exact h.2
          exact .med hm h.1 (Tail.cons_inv (ih hdd))
      · rw [acceptsFrom_stuck hc hm] at h; exact absurd h (by decide)

/-- Completeness of the recognizer: every tail is accepted in the
`inContinue` stage. -/
theorem acceptsFrom_inContinue_complete {P : Uax31Syntax} {cs : List Char} (h : P.Tail cs) :
    P.acceptsFrom .inContinue cs = true := by
  induction h with
  | nil => rfl
  | cont hc _ ih => rw [acceptsFrom_cont hc]; exact ih
  | @med m c rest hm hd _ ih =>
    by_cases hcm : P.cont m = true
    · rw [acceptsFrom_cont hcm, acceptsFrom_cont hd]; exact ih
    · rw [acceptsFrom_medial hcm hm, acceptsFrom_needContinue_cons, hd]
      simp only [Bool.true_and]; exact ih

/-- `acceptsFrom .inContinue s` decides `Tail s`. -/
theorem acceptsFrom_inContinue_iff (P : Uax31Syntax) (s : List Char) :
    P.acceptsFrom .inContinue s = true ↔ P.Tail s :=
  ⟨acceptsFrom_inContinue_sound P s, acceptsFrom_inContinue_complete⟩

theorem acceptsFrom_nil (P : Uax31Syntax) : P.accepts [] = false := rfl

/-- The recognizer decides the syntax: a string matches iff it is a `<Start>`
character followed by a tail. -/
theorem accepts_iff (P : Uax31Syntax) (s : List Char) :
    P.accepts s = true ↔ ∃ c cs, s = c :: cs ∧ P.start c = true ∧ P.Tail cs := by
  cases s with
  | nil =>
    refine ⟨fun h => ?_, fun ⟨c, cs, h, _, _⟩ => ?_⟩
    · rw [acceptsFrom_nil] at h; exact absurd h (by decide)
    · exact absurd h.symm (List.cons_ne_nil c cs)
  | cons c cs =>
    simp only [Uax31Syntax.accepts, Uax31Syntax.acceptsFrom, Bool.and_eq_true]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨c, cs, rfl, h₁, (acceptsFrom_inContinue_iff P cs).mp h₂⟩,
      fun ⟨_, _, rfl, h₁, h₂⟩ => ⟨h₁, (acceptsFrom_inContinue_iff P cs).mpr h₂⟩⟩

/-! ## Profiles with an empty medial class -/

/-- The syntax `<Start> <Continue>*`: a start character followed by any
number of continue characters (the first `outputblock` of
[uaxid.def.general]/1 and the `<Identifier>` production of its second one). -/
def simpleSyntax (start cont : Char → Bool) : List Char → Bool
  | [] => false
  | c :: cs => start c && cs.all cont

theorem tail_iff_allContinue {P : Uax31Syntax} (hm : ∀ c, P.medial c = false)
    {cs : List Char} : P.Tail cs ↔ cs.all P.cont = true := by
  induction cs with
  | nil => exact ⟨fun _ => rfl, fun _ => .nil⟩
  | cons c cs ih =>
    constructor
    · intro h
      match h with
      | .cont hc h' => simp only [List.all_cons, hc, ih.mp h', Bool.and_self]
      | .med hm' _ _ => exact absurd hm' (by simp [hm _])
    · intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact .cont h.1 (ih.mpr h.2)

/-- If the `<Medial>` class is empty, `(<Medial> <Continue>+)*` derives the
empty string only, and the UAX #31 syntax reduces to `<Start> <Continue>*`
([uaxid.def.general]/1, first outputblock). -/
theorem accepts_eq_simpleSyntax {P : Uax31Syntax} (hm : ∀ c, P.medial c = false)
    (s : List Char) : P.accepts s = simpleSyntax P.start P.cont s := by
  cases s with
  | nil => rfl
  | cons c cs =>
    have e₁ := acceptsFrom_inContinue_iff P cs
    rw [tail_iff_allContinue hm] at e₁
    simp only [Uax31Syntax.accepts, Uax31Syntax.acceptsFrom, simpleSyntax]
    cases hh : cs.all P.cont with
    | false =>
      cases hg : P.acceptsFrom .inContinue cs with
      | true => exact absurd (e₁.mp hg) (by rw [hh]; exact fun h => Bool.false_ne_true h)
      | false => rfl
    | true =>
      cases hg : P.acceptsFrom .inContinue cs with
      | true => rfl
      | false => exact absurd (e₁.mpr hh) (by rw [hg]; exact fun h => Bool.false_ne_true h)

/-! ## Monotonicity -/

/-- `Tail` is monotone in the `<Continue>` and `<Medial>` classes. -/
theorem tail_mono {P Q : Uax31Syntax} (hc : ∀ c, P.cont c = true → Q.cont c = true)
    (hm : ∀ c, P.medial c = true → Q.medial c = true) {cs : List Char} (h : P.Tail cs) :
    Q.Tail cs := by
  induction h with
  | nil => exact .nil
  | cont hc' h' ih => exact .cont (hc _ hc') ih
  | med hm' hd h' ih => exact .med (hm _ hm') (hc _ hd) ih

/-- If every class of `Q` contains the corresponding class of `P`, every
identifier under `P` is an identifier under `Q`. -/
theorem accepts_mono {P Q : Uax31Syntax} (hs : ∀ c, P.start c = true → Q.start c = true)
    (hc : ∀ c, P.cont c = true → Q.cont c = true)
    (hm : ∀ c, P.medial c = true → Q.medial c = true) {s : List Char}
    (h : P.accepts s = true) : Q.accepts s = true := by
  obtain ⟨c, cs, rfl, hc', htail⟩ := (accepts_iff P s).mp h
  exact (accepts_iff Q _).mpr
    ⟨c, cs, rfl, hs _ hc', tail_mono hc hm htail⟩

/-- Two profiles with the same `<Start>`, `<Continue>` and `<Medial>` classes
accept the same strings. -/
theorem accepts_congr {P Q : Uax31Syntax} (hs : ∀ c, P.start c = Q.start c)
    (hc : ∀ c, P.cont c = Q.cont c) (hm : ∀ c, P.medial c = Q.medial c)
    (s : List Char) : P.accepts s = Q.accepts s := by
  have hs₁ : ∀ c, P.start c = true → Q.start c = true := fun c h => by rw [← hs c]; exact h
  have hc₁ : ∀ c, P.cont c = true → Q.cont c = true := fun c h => by rw [← hc c]; exact h
  have hm₁ : ∀ c, P.medial c = true → Q.medial c = true := fun c h => by rw [← hm c]; exact h
  have hs' : ∀ c, Q.start c = true → P.start c = true := fun c h => by rw [hs c]; exact h
  have hc' : ∀ c, Q.cont c = true → P.cont c = true := fun c h => by rw [hc c]; exact h
  have hm' : ∀ c, Q.medial c = true → P.medial c = true := fun c h => by rw [hm c]; exact h
  cases hP : P.accepts s with
  | true => rw [accepts_mono hs₁ hc₁ hm₁ hP]
  | false =>
    cases hQ : Q.accepts s with
    | true =>
      rw [accepts_mono hs' hc' hm' hQ] at hP
      exact absurd hP (by decide)
    | false => rfl

/-! ## The C++ profile -/

/-- The Mathematical Compatibility Notation profile of UAX #31 (section 7.1):
`ID_Compat_Math_Start` is added to `<Start>` and `ID_Compat_Math_Continue` to
`<Continue>`; `<Medial>` stays empty ([uaxid.def.general]/1). -/
def mathCompatProfile (U : UnicodeProperties) : Uax31Syntax where
  start := fun c => U.xidStart c || U.idCompatMathStart c
  cont := fun c => U.xidStart c || U.idCompatMathStart c || U.xidContinue c || U.idCompatMathContinue c
  medial := fun _ => false

theorem mathCompatProfile_medial (U : UnicodeProperties) (c : Char) :
    (mathCompatProfile U).medial c = false := rfl

/-- The identifier syntax of C++ in the form of UAX #31: the Mathematical
Compatibility Notation profile with the character U+005F LOW LINE `_` added to
`<Start>` and `<Medial>` empty ([uaxid.def.general]/1):
`<Start> := XID_Start + ID_Compat_Math_Start + _`,
`<Continue> := <Start> + XID_Continue + ID_Compat_Math_Continue`. -/
def cppProfile (U : UnicodeProperties) : Uax31Syntax where
  start := fun c => U.xidStart c || U.idCompatMathStart c || c == '_'
  cont := fun c =>
    U.xidStart c || U.idCompatMathStart c || c == '_' || U.xidContinue c || U.idCompatMathContinue c
  medial := fun _ => false

/-- `P` with the character `c` added to `<Start>`, and hence to `<Continue>`
when `<Continue>` includes `<Start>`. -/
def Uax31Syntax.addStart (P : Uax31Syntax) (c : Char) : Uax31Syntax where
  start := fun d => P.start d || d == c
  cont := fun d => P.start d || d == c || P.cont d
  medial := P.medial

/-- The C++ profile is the Mathematical Compatibility Notation profile with
`_` added to `<Start>`. -/
@[ext]
theorem Uax31Syntax.ext (a b : Uax31Syntax) (h₁ : ∀ c, a.start c = b.start c)
    (h₂ : ∀ c, a.cont c = b.cont c) (h₃ : ∀ c, a.medial c = b.medial c) : a = b := by
  cases a; cases b; simp only [Uax31Syntax.mk.injEq]; exact ⟨funext h₁, funext h₂, funext h₃⟩

theorem cppProfile_eq (U : UnicodeProperties) :
    cppProfile U = (mathCompatProfile U).addStart '_' := by
  have h₁ : ∀ c, (cppProfile U).start c = ((mathCompatProfile U).addStart '_').start c := by
    intro c
    simp only [cppProfile, Uax31Syntax.addStart, mathCompatProfile]
  have h₂ : ∀ c, (cppProfile U).cont c = ((mathCompatProfile U).addStart '_').cont c := by
    intro c
    simp only [cppProfile, Uax31Syntax.addStart, mathCompatProfile]
    cases U.xidStart c <;> cases U.idCompatMathStart c <;> cases U.xidContinue c <;>
      cases U.idCompatMathContinue c <;> cases c == '_' <;> simp
  exact Uax31Syntax.ext _ _ h₁ h₂ (fun c => rfl)

/-- [uaxid.def.general]/1: `<Continue>` includes `<Start>`, so a start
character may also appear after the first character. -/
theorem cppProfile_start_subset_cont (U : UnicodeProperties) (c : Char)
    (h : (cppProfile U).start c = true) : (cppProfile U).cont c = true := by
  simp only [cppProfile, Bool.or_eq_true] at h ⊢
  exact Or.inl (Or.inl h)

/-- [uaxid.def.general]/1: the `<Medial>` set is empty. -/
theorem cppProfile_medial (U : UnicodeProperties) (c : Char) :
    (cppProfile U).medial c = false := rfl

/-- [uaxid.def.general]/1: "we add the character U+005F LOW LINE `_` to the set
of permitted `<Start>` characters". -/
theorem cppProfile_underscore_start (U : UnicodeProperties) :
    (cppProfile U).start '_' = true := by
  simp only [cppProfile]
  cases U.xidStart '_' <;> cases U.idCompatMathStart '_' <;> simp

/-- [uaxid.def.general]/1: a code point can occur in a C++ identifier iff it is
a `<Continue>` character. -/
theorem cppProfile_allows_iff_cont (U : UnicodeProperties) (c : Char) :
    ((cppProfile U).start c || (cppProfile U).cont c) = (cppProfile U).cont c := by
  simp only [cppProfile]
  cases U.xidStart c <;> cases U.idCompatMathStart c <;> cases U.xidContinue c <;>
    cases U.idCompatMathContinue c <;> cases c == '_' <;> simp

/-! ## Relation to the identifier grammar of [lex.name] -/

theorem bool_or_rotate (n x u : Bool) (h₁ : n = true → x || u = true)
    (h₂ : u = true → n = true) : (x || u) = (n || x) := by
  cases n <;> cases x <;> cases u <;> simp_all

theorem bool_or_five (p u x mc d n : Bool) (h₁ : n = true → p || u = true)
    (h₂ : d = true → x || mc = true) (h₃ : p = true → x || mc = true)
    (h₄ : u = true → n = true) : ((p || u) || x || mc) = (d || n || (x || mc)) := by
  cases p <;> cases u <;> cases x <;> cases mc <;> cases d <;> cases n <;> simp_all

/-- `nondigit` is an ASCII letter or the underscore. -/
theorem isNondigit_iff (c : Char) :
    CppStd.Lex.isNondigit c = true ↔
      (('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_') = true := by
  simp [CppStd.Lex.isNondigit]

/-- Facts of the Unicode Character Database under which the UAX #31 profile of
[uaxid.def.general]/1 and the `identifier` grammar of [lex.name] describe the
same strings. They are properties of the Unicode data (UAX #44; UAX #31,
section 7.1: `ID_Compat_Math_Continue` comprises `ID_Compat_Math_Start`), not
of this document. -/
structure UnicodeFacts (U : UnicodeProperties) : Prop where
  /-- ASCII letters have `XID_Start` or `ID_Compat_Math_Start`. -/
  letters_start : ∀ c, (('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')) = true →
    (U.xidStart c || U.idCompatMathStart c) = true
  /-- ASCII digits have `XID_Continue` or `ID_Compat_Math_Continue`. -/
  digits_continue : ∀ c, CppStd.Lex.isDigit c = true →
    (U.xidContinue c || U.idCompatMathContinue c) = true
  /-- Every start character of the Mathematical Compatibility Notation
  profile is a continue character. -/
  math_start_continue : ∀ c, (U.xidStart c || U.idCompatMathStart c) = true →
    (U.xidContinue c || U.idCompatMathContinue c) = true

theorem isNondigit_underscore : CppStd.Lex.isNondigit '_' = true := by decide

theorem isNondigit_letters_or_underscore (c : Char) (h : CppStd.Lex.isNondigit c = true) :
    ((('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')) = true ∨ c = '_') := by
  rw [isNondigit_iff] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl (by rw [Bool.or_eq_true]; exact h)
  · exact Or.inr h

/-- The `<Start>` class of the C++ profile is the `identifier-start` class of
[lex.name]: `nondigit` or a character with `XID_Start` or `ID_Compat_Math_Start`. -/
theorem cppProfile_start_eq_lex (U : UnicodeProperties) (F : UnicodeFacts U)
    (U' : CppStd.Lex.UnicodeData)
    (hS : ∀ c, U'.idStart c = (U.xidStart c || U.idCompatMathStart c)) (c : Char) :
    (cppProfile U).start c = (CppStd.Lex.isNondigit c || U'.idStart c) := by
  simp only [cppProfile, hS c]
  have p₁ : CppStd.Lex.isNondigit c = true →
      (U.xidStart c || U.idCompatMathStart c || c == '_') = true := by
    intro h
    rcases isNondigit_letters_or_underscore c h with h' | h'
    · rw [F.letters_start c h']; rfl
    · subst h'; simp
  have p₂ : (c == '_') = true → CppStd.Lex.isNondigit c = true := by
    intro h
    rw [show c = '_' from (beq_iff_eq.mp h)]
    exact isNondigit_underscore
  exact bool_or_rotate (CppStd.Lex.isNondigit c) (U.xidStart c || U.idCompatMathStart c)
    (c == '_') p₁ p₂

/-- The `<Continue>` class of the C++ profile is the `identifier-continue`
class of [lex.name]: `digit`, `nondigit`, or a character with `XID_Continue`
or `ID_Compat_Math_Continue`. -/
theorem cppProfile_cont_eq_lex (U : UnicodeProperties) (F : UnicodeFacts U)
    (U' : CppStd.Lex.UnicodeData)
    (hC : ∀ c, U'.idContinue c = (U.xidContinue c || U.idCompatMathContinue c))
    (c : Char) :
    (cppProfile U).cont c =
      (CppStd.Lex.isDigit c || CppStd.Lex.isNondigit c || U'.idContinue c) := by
  simp only [cppProfile, hC c]
  have p₁ : CppStd.Lex.isNondigit c = true →
      ((U.xidStart c || U.idCompatMathStart c) || c == '_') = true := by
    intro h
    rcases isNondigit_letters_or_underscore c h with h' | h'
    · rw [F.letters_start c h']; rfl
    · subst h'; simp
  have p₂ : (c == '_') = true → CppStd.Lex.isNondigit c = true := by
    intro h
    rw [show c = '_' from (beq_iff_eq.mp h)]
    exact isNondigit_underscore
  exact bool_or_five (U.xidStart c || U.idCompatMathStart c) (c == '_') (U.xidContinue c)
    (U.idCompatMathContinue c) (CppStd.Lex.isDigit c) (CppStd.Lex.isNondigit c) p₁ (fun h => F.digits_continue c h)
    (fun h => F.math_start_continue c h) p₂

/-- [uaxid.def.general]/2: the UAX #31 profile of [uaxid.def.general]/1 accepts
exactly the strings that are `identifier`s of the [lex.name] grammar
(`identifier-start` followed by `identifier-continue`s). -/
theorem cppProfile_accepts_eq_isIdentifierSyntax (U : UnicodeProperties) (F : UnicodeFacts U)
    (U' : CppStd.Lex.UnicodeData)
    (hS : ∀ c, U'.idStart c = (U.xidStart c || U.idCompatMathStart c))
    (hC : ∀ c, U'.idContinue c = (U.xidContinue c || U.idCompatMathContinue c))
    (s : List Char) :
    (cppProfile U).accepts s = CppStd.Lex.isIdentifierSyntax U' s := by
  rw [accepts_eq_simpleSyntax (cppProfile_medial U)]
  cases s with
  | nil => rfl
  | cons c cs =>
    simp only [simpleSyntax, CppStd.Lex.isIdentifierSyntax]
    rw [cppProfile_start_eq_lex U F U' hS,
      CppStd.Lex.isIdentifierStart, show cs.all (cppProfile U).cont = cs.all (CppStd.Lex.isIdentifierContinue U') from
        List.all_congr_pointwise (fun c => cppProfile_cont_eq_lex U F U' hC c) cs]

/-- [uaxid.def.general]/2, stated with the [lex.name] data derived from the
Unicode properties. -/
theorem cppProfile_accepts_eq_isIdentifierSyntax' (U : UnicodeProperties) (F : UnicodeFacts U)
    (named : String → Option Char) (isControl : Char → Bool) (isNFC : List Char → Bool)
    (s : List Char) :
    (cppProfile U).accepts s =
      CppStd.Lex.isIdentifierSyntax (U.toLex named isControl isNFC) s :=
  cppProfile_accepts_eq_isIdentifierSyntax U F _ (toLex_idStart U named isControl isNFC)
    (toLex_idContinue U named isControl isNFC) s

/-- `demoUnicode` has the properties of `UnicodeFacts`. -/
theorem demoUnicode_facts : UnicodeFacts demoUnicode := by
  refine ⟨?_, ?_, ?_⟩
  · intro c h
    simp only [Bool.or_eq_true] at h
    simp only [demoUnicode]
    rcases h with h | h
    · rw [h]; simp
    · rw [h]; simp
  · intro c h
    simp only [CppStd.Lex.isDigit] at h
    simp only [demoUnicode]
    rw [h]; simp
  · intro c h
    simp only [demoUnicode, Bool.or_eq_true] at h ⊢
    refine h.elim (fun h₁ => h₁.elim (fun h₂ => h₂.elim (fun hA => ?_) (fun hB => ?_))
      (fun hβ => ?_)) (fun hm => ?_)
    · simp [hA]
    · simp [hB]
    · exact Or.inl (Or.inr hβ)
    · exact Or.inr hm

-- Checks of the profile against [uaxid.def.general]/1 with `demoUnicode`.
#guard (cppProfile demoUnicode).accepts "abc".toList = true
#guard (cppProfile demoUnicode).accepts "_x1".toList = true
#guard (cppProfile demoUnicode).accepts "β_∂".toList = true
#guard (cppProfile demoUnicode).accepts "∂x".toList = true
#guard (cppProfile demoUnicode).accepts "1x".toList = false
#guard (cppProfile demoUnicode).accepts "a#b".toList = false
#guard (cppProfile demoUnicode).accepts "".toList = false
#guard (cppProfile demoUnicode).accepts "a b".toList = false

end CppStd.Uax31.Part01

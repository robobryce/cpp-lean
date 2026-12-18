import CppStd.Grammar

/-!
# Grammar facts used by Annex D

A derived word is non-empty when every alternative of every rule involved
ends in a symbol that can only derive non-empty words. Used by [depr.oct] to
separate the literal `0` from the other unprefixed octal literals.
-/

namespace CppStd.Future.Part01

open CppStd.Grammar

/-- Symbols that can only derive non-empty words: terminals, and
nonterminals of the set `N` (whose rules satisfy the hypothesis of
`Derives_nonempty`). Optional symbols and prose descriptions do not
qualify, since they may derive the empty word. -/
def NonemptySym (N : String → Bool) : Sym → Bool
  | .t _ => true
  | .nt n => N n
  | .opt _ => false
  | .prose _ => false

/-- A sequence of symbols whose last symbol is non-empty-deriving for `N`. -/
def EndsNonempty (N : String → Bool) : List Sym → Bool
  | [] => false
  | [s] => NonemptySym N s
  | _ :: ss' => EndsNonempty N ss'

/-- The nonterminals of the octal-digit rules. -/
def octalN (n : String) : Bool := n ∈ ["octal-digit", "octal-digit-sequence"]

/-- The octal-digit rules of the draft's grammar satisfy the hypothesis of
`Derives_nonempty`: every alternative ends in a terminal or in
`octal-digit`. -/
theorem octalRules_nonempty (r : Rule) (hr : r ∈ [rule_lex_32, rule_lex_36]) :
    ∀ alt ∈ r.alts, EndsNonempty octalN alt = true := by
  rcases List.mem_cons.1 hr with rfl | h36
  · intro alt h
    have h32 : rule_lex_32.alts = (["0", "1", "2", "3", "4", "5", "6", "7"] : List String).map
      (fun s => [.t s]) := rfl
    rw [h32] at h
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 h
    exact rfl
  · rcases List.mem_singleton.1 h36 with rfl
    intro alt h
    rcases List.mem_cons.1 h with rfl | h
    · exact rfl
    · rcases List.mem_singleton.1 h with rfl
      exact rfl

/-- The shape of the hypothesis of `Derives_nonempty` for a grammar `g`. -/
def RulesEndNonempty (g : Grammar) (N : String → Bool) : Prop :=
  ∀ r ∈ g, N r.name = true → ∀ alt ∈ r.alts, EndsNonempty N alt = true

/-- Motive for the symbol half of the mutual induction. -/
def NeMotiveSym (N : String → Bool) (s : Sym) (w : List String) : Prop :=
  NonemptySym N s = true → w ≠ []

/-- Motive for the sequence half of the mutual induction. -/
def NeMotiveSeq (N : String → Bool) (ss : List Sym) (w : List String) : Prop :=
  EndsNonempty N ss = true → w ≠ []

/-- The common case functions of the mutual induction on derivations, for
the cases of `DerivesSeq` (`nil`, `cons`) and of `Derives` (`t`, `optNone`,
`optSome`, `prose`, `nt`); the `nt` case hands the last-symbol property of
the alternative to the sequence motive. -/
theorem neSeqCases {g : Grammar} {interp : String → List String → Prop} {N : String → Bool}
    (_hN : RulesEndNonempty g N) :
    NeMotiveSeq N [] [] ∧
    (∀ {s ss w ws}, Derives g interp s w → DerivesSeq g interp ss ws →
      NeMotiveSym N s w → NeMotiveSeq N ss ws → NeMotiveSeq N (s :: ss) (w ++ ws)) := by
  refine ⟨?_, fun {s ss w ws} hd hrest ih1 ih2 => ?_⟩
  · intro hs'; simp [EndsNonempty] at hs'
  · intro hs'
    cases ss with
    | nil =>
        cases hrest with
        | nil =>
            have hs'' : NonemptySym N s = true := hs'
            intro heq
            rw [List.append_nil] at heq
            exact ih1 hs'' heq
    | cons _ tail =>
        simp only [EndsNonempty] at hs'
        intro heq
        have hne := ih2 hs'
        exact hne (List.eq_nil_of_append_eq_nil heq).2

/-- A symbol that is non-empty-deriving for `N` derives a non-empty word,
provided every rule of `N` has alternatives ending in non-empty-deriving
symbols. -/
theorem Derives_nonempty {g : Grammar} {interp : String → List String → Prop} (N : String → Bool)
    (hN : RulesEndNonempty g N)
    {s : Sym} {w : List String} (hs : NonemptySym N s = true) (h : Derives g interp s w) : w ≠ [] :=
  (Derives.rec
    (motive_1 := fun s w _ => NeMotiveSym N s w)
    (motive_2 := fun ss w _ => NeMotiveSeq N ss w)
    (t := fun _ _ => by simp)
    (optNone := fun _ hs => Bool.noConfusion hs)
    (optSome := fun _ _ hs => Bool.noConfusion hs)
    (prose := fun _ hs => Bool.noConfusion hs)
    (nt := fun {n r alt w} hmem hname halt hseq ih => by
      intro hs
      have hs' : N n = true := hs
      rw [← hname] at hs'
      exact ih (hN r hmem hs' alt halt))
    (neSeqCases (interp := interp) hN).1
    (fun {s ss w ws} hd hrest ih1 ih2 => (neSeqCases (interp := interp) hN).2 hd hrest ih1 ih2)) h hs

/-- A sequence whose last symbol is non-empty-deriving derives a non-empty
word (same mutual induction, eliminating a sequence derivation). -/
theorem DerivesSeq_nonempty {g : Grammar} {interp : String → List String → Prop} (N : String → Bool)
    (hN : RulesEndNonempty g N)
    {ss : List Sym} {w : List String}
    (hs : EndsNonempty N ss = true) (h : DerivesSeq g interp ss w) :
    w ≠ [] :=
  (DerivesSeq.rec
    (motive_1 := fun s w _ => NeMotiveSym N s w)
    (motive_2 := fun ss w _ => NeMotiveSeq N ss w)
    (t := fun _ _ => by simp)
    (optNone := fun _ hs => Bool.noConfusion hs)
    (optSome := fun _ _ hs => Bool.noConfusion hs)
    (prose := fun _ hs => Bool.noConfusion hs)
    (nt := fun {n r alt w} hmem hname halt hseq ih => by
      intro hs
      have hs' : N n = true := hs
      rw [← hname] at hs'
      exact ih (hN r hmem hs' alt halt))
    (neSeqCases (interp := interp) hN).1
    (fun {s ss w ws} hd hrest ih1 ih2 => (neSeqCases (interp := interp) hN).2 hd hrest ih1 ih2)) h hs

end CppStd.Future.Part01

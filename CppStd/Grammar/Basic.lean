/-!
# Context-free grammars as used by the C++ working draft ([syntax])

The draft writes syntax as productions over *terminals* (constant-width text),
*nonterminals* (italic names), optional symbols (subscript "opt") and, in a few
places, an English description of a set of characters or tokens.
-/

namespace CppStd.Grammar

/-- A symbol on the right-hand side of a production. -/
inductive Sym where
  /-- Terminal: literal spelling. -/
  | t (spelling : String)
  /-- Nonterminal, by its name in the draft. -/
  | nt (name : String)
  /-- `X opt` [syntax]/2: either `X` or nothing. -/
  | opt (s : Sym)
  /-- A set of terminals described in English in the draft; its meaning is
  given separately by the clause that owns the rule. -/
  | prose (description : String)
  deriving Repr, DecidableEq, Inhabited

/-- One `nonterminal: alt₁ | alt₂ | …` definition, with the stable label of
the subclause that defines it. -/
structure Rule where
  name : String
  label : String
  alts : List (List Sym)
  deriving Repr, DecidableEq, Inhabited

/-- Nonterminals mentioned by a symbol. -/
def Sym.nts : Sym → List String
  | .t _ => []
  | .nt n => [n]
  | .opt s => s.nts
  | .prose _ => []

def Rule.nts (r : Rule) : List String :=
  r.alts.flatMap (·.flatMap Sym.nts)

/-- A grammar is a list of rules. -/
abbrev Grammar := List Rule

def Grammar.find? (g : Grammar) (n : String) : Option Rule :=
  List.find? (·.name == n) g

/-- Nonterminals used but not defined by any rule. -/
def Grammar.undefined (g : Grammar) : List String :=
  ((g.flatMap Rule.nts).filter fun n => (g.find? n).isNone).eraseDups

/-- Names defined by more than one rule. -/
def Grammar.duplicates (g : Grammar) : List String :=
  let names := g.map (·.name)
  (names.filter fun n => names.count n > 1).eraseDups

section Derivation
variable (g : Grammar) (interp : String → List String → Prop)

mutual
/-- `Derives g interp s w`: the symbol `s` derives the terminal word `w`
(a list of terminal spellings). `interp d w` gives the meaning of a prose
description `d`. This is the "generates" relation of [syntax]. -/
inductive Derives : Sym → List String → Prop where
  | t (s : String) : Derives (.t s) [s]
  | optNone (s : Sym) : Derives (.opt s) []
  | optSome {s : Sym} {w} : Derives s w → Derives (.opt s) w
  | prose {d w} : interp d w → Derives (.prose d) w
  | nt {n : String} {r : Rule} {alt : List Sym} {w : List String} :
      r ∈ g → r.name = n → alt ∈ r.alts → DerivesSeq alt w → Derives (.nt n) w
/-- A sequence of symbols derives the concatenation of what each derives. -/
inductive DerivesSeq : List Sym → List String → Prop where
  | nil : DerivesSeq [] []
  | cons {s ss w ws} : Derives s w → DerivesSeq ss ws → DerivesSeq (s :: ss) (w ++ ws)
end

/-- The language of a nonterminal. -/
def Language (n : String) : List String → Prop := Derives g interp (.nt n)

end Derivation

end CppStd.Grammar

import CppStd.Intro.Part01.Abstract

/-!
# [syntax]: syntax notation
-/

namespace CppStd.Intro.Part01

/-! ## Symbols -/

/-- A symbol of the syntax notation ([syntax] (1.1)): syntactic categories are
indicated by italic sans-serif type, and literal words and characters in
constant width type. -/
inductive Symbol where
  /-- A non-terminal: a syntactic category. -/
  | nonterminal (name : String)
  /-- A terminal: a literal word or character. -/
  | terminal (spelling : String)
  /-- An optional terminal or non-terminal, indicated by the subscript `opt`. -/
  | optional (s : Symbol)
  deriving Repr, DecidableEq, Inhabited

/-- `{ expression }`: an optional expression enclosed in braces. -/
def optionalExpressionExample : List Symbol :=
  [.terminal "{", .optional (.nonterminal "expression"), .terminal "}"]

-- the example has three symbols: `{`, `expression`-opt and `}`
#guard optionalExpressionExample.length == 3
-- the optional symbol is the non-terminal `expression`
#guard optionalExpressionExample.getD 1 default == Symbol.optional (Symbol.nonterminal "expression")

/-- An optional symbol is indicated by the subscript `opt`: it may be present
or absent. -/
def Symbol.optionalVariants (s : Symbol) : List (List Symbol) :=
  match s with
  | .optional t => [[], [t]]
  | _ => [[s]]

/-- The variants of an optional symbol are exactly its presence and absence. -/
theorem optionalVariants_optional (t : Symbol) :
    (Symbol.optional t).optionalVariants = [[], [t]] := rfl

/-- A non-optional symbol has a single variant: itself. -/
theorem optionalVariants_nonoptional {s : Symbol} (h : ∀ t, s ≠ Symbol.optional t) :
    s.optionalVariants = [[s]] := by
  cases s with
  | nonterminal _ => rfl
  | terminal _ => rfl
  | optional t => exact absurd rfl (h t)

/-- A symbol that is not optional occurs in every variant. -/
theorem mem_optionalVariants_of_not_optional {s : Symbol} (h : ∀ t, s ≠ Symbol.optional t) :
    [s] ∈ s.optionalVariants := by rw [optionalVariants_nonoptional h]; exact List.mem_cons_self

/-! ## Alternatives -/

/-- A production of the grammar: a syntactic category and its alternatives,
listed on separate lines except in the few cases where a long set of
alternatives is marked by the phrase ``one of''. -/
structure Production where
  /-- The left-hand side: a syntactic category. -/
  lhs : String
  /-- The alternatives, one per line. -/
  alternatives : List (List Symbol)
  /-- Whether the alternatives are marked ``one of''. -/
  oneOf : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The example production of [syntax] (1.1): a compound statement with an
optional expression-statement. -/
def compoundStatementExample : Production :=
  { lhs := "compound-statement", alternatives :=
      [[.terminal "{", .optional (.nonterminal "statement-seq"), .terminal "}"]], oneOf := false }

-- one alternative, listed on its own line
#guard compoundStatementExample.alternatives.length == 1

/-- ``one of'' is used for a long set of alternatives: each alternative is a
single terminal. -/
def oneOfProductionExample : Production :=
  { lhs := "digit", alternatives := (List.range 10).map (fun d => [.terminal (toString d)]), oneOf := true }

#guard oneOfProductionExample.alternatives.length == 10
#guard oneOfProductionExample.oneOf == true

/-- If the text of an alternative is too long to fit on a line, the text is
continued on subsequent lines indented from the first one; the continuation
belongs to the same alternative. -/
def Production.joinContinuations : List String → List String
  | [] => []
  | l :: ls => joinAux l ls
where
  /-- `cur` is the line being accumulated. -/
  joinAux (cur : String) : List String → List String
    | [] => [cur]
    | l :: ls =>
      if l.toList.head? == some ' ' then joinAux (cur ++ " " ++ l) ls
      else cur :: joinAux l ls

-- a continuation line (indented) is joined to the previous line
#guard Production.joinContinuations ["{", "  statement-seq", "}"] == ["{   statement-seq", "}"]
-- lines that are not indented start new alternatives
#guard Production.joinContinuations ["{", "}"] == ["{", "}"]

/-! ## Names for syntactic categories -/

/-- The kinds of names for syntactic categories ([syntax] (1.2)). -/
inductive CategoryKind where
  /-- `X-name`: a use of an identifier in a context that determines its
  meaning (e.g., `class-name`, `typedef-name`). -/
  | name
  /-- `X-id`: an identifier with no context-dependent meaning (e.g.,
  `qualified-id`). -/
  | id
  /-- `X-seq`: one or more `X`s without intervening delimiters (e.g.,
  `declaration-seq`). -/
  | seq
  /-- `X-list`: one or more `X`s separated by intervening commas (e.g.,
  `identifier-list`). -/
  | list
  /-- Any other category name. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The kind of a category name according to the naming rules. -/
def categoryKind (category : String) : CategoryKind :=
  if category.endsWith "-name" then .name
  else if category.endsWith "-id" then .id
  else if category.endsWith "-seq" then .seq
  else if category.endsWith "-list" then .list
  else .other

#guard categoryKind "class-name" == CategoryKind.name
#guard categoryKind "typedef-name" == CategoryKind.name
#guard categoryKind "qualified-id" == CategoryKind.id
#guard categoryKind "declaration-seq" == CategoryKind.seq
#guard categoryKind "identifier-list" == CategoryKind.list
#guard categoryKind "expression" == CategoryKind.other

/-- The category `X` of which an `X-kind` name is composed. -/
def baseCategory (category : String) : String :=
  String.ofList (category.toList.take (category.length - baseCategory.suffixLength category))
where
  suffixLength (category : String) : Nat :=
    match categoryKind category with
    | .name => 5
    | .id => 3
    | .seq => 4
    | .list => 5
    | .other => 0

#guard baseCategory "class-name" == "class"
#guard baseCategory "declaration-seq" == "declaration"
#guard baseCategory "identifier-list" == "identifier"

/-- `X-seq` is one or more `X`s without intervening delimiters. -/
def seqExpansion (x : String) : List (List Symbol) :=
  [[.nonterminal x], [.nonterminal x, .nonterminal (x ++ "-seq")]]

/-- `X-list` is one or more `X`s separated by intervening commas. -/
def listExpansion (x : String) : List (List Symbol) :=
  [[.nonterminal x], [.nonterminal x, .terminal ",", .nonterminal (x ++ "-list")]]

/-- A sequence expansion consists of `X` followed by nothing or by `X-seq`. -/
theorem mem_seqExpansion (x : String) (a : List Symbol) :
    a ∈ seqExpansion x ↔ a = [.nonterminal x] ∨ a = [.nonterminal x, .nonterminal (x ++ "-seq")] := by
  simp [seqExpansion]

/-- A list expansion consists of `X` followed by nothing or by `, X-list`. -/
theorem mem_listExpansion (x : String) (a : List Symbol) :
    a ∈ listExpansion x ↔ a = [.nonterminal x] ∨
      a = [.nonterminal x, .terminal ",", .nonterminal (x ++ "-list")] := by
  simp [listExpansion]

/-- Every alternative of a sequence expansion starts with `X`. -/
theorem head_seqExpansion (x : String) {a : List Symbol} (h : a ∈ seqExpansion x) :
    ∃ rest, a = .nonterminal x :: rest := by
  rcases (mem_seqExpansion x a).1 h with rfl | rfl
  · exact ⟨[], rfl⟩
  · exact ⟨[.nonterminal (x ++ "-seq")], rfl⟩

/-- Every alternative of a list expansion starts with `X`. -/
theorem head_listExpansion (x : String) {a : List Symbol} (h : a ∈ listExpansion x) :
    ∃ rest, a = .nonterminal x :: rest := by
  rcases (mem_listExpansion x a).1 h with rfl | rfl
  · exact ⟨[], rfl⟩
  · exact ⟨[.terminal ",", .nonterminal (x ++ "-list")], rfl⟩

/-- Only the list expansion contains the comma delimiter. -/
theorem not_mem_comma_seqExpansion (x : String) {a : List Symbol} (h : a ∈ seqExpansion x) :
    Symbol.terminal "," ∉ a := by
  rcases (mem_seqExpansion x a).1 h with rfl | rfl <;> simp

/-- The list expansion contains the comma delimiter in its second alternative. -/
theorem mem_comma_listExpansion (x : String) : Symbol.terminal "," ∈ (listExpansion x)[1]! := by
  simp [listExpansion]

/-- The category name and the base category relate as expected for the
examples of [syntax] (1.2). -/
theorem baseCategory_seq (x : String) (h : categoryKind (x ++ "-seq") = .seq) :
    baseCategory (x ++ "-seq") = x := by
  simp only [baseCategory, baseCategory.suffixLength, h, String.length_append, String.toList_append,
    List.take_append, show "-seq".length = 4 from rfl, Nat.add_sub_cancel, Nat.sub_self,
    List.take_zero, List.append_nil]
  rw [← String.length_toList, List.take_length, Nat.sub_self, List.take_zero, List.append_nil,
    String.ofList_toList]

end CppStd.Intro.Part01

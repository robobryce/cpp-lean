import CppStd.Limits.Part01.Limits
import CppStd.Lex.Phases
import CppStd.Lex.Token

/-!
# [implimits]/1 — measuring the quantities

For the quantities of [implimits]/1 whose structure can be expressed with the
shared vocabulary (`CppStd.QualType` for declarators, character sequences for
identifiers and lines), and for those that are a nesting depth or a count with
an exclusion rule, this file gives executable measuring functions over minimal
models of the program constructs involved.
-/

namespace CppStd.Limits.Part01

open CppStd.Lex

/-- Maximum of a list of natural numbers, 0 for the empty list. -/
def maxOf : List Nat → Nat
  | [] => 0
  | n :: ns => max n (maxOf ns)

theorem maxOf_le (l : List Nat) (k : Nat) (h : ∀ n ∈ l, n ≤ k) : maxOf l ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons n ns ih =>
    simp only [maxOf]
    exact (Nat.max_le ..).2 ⟨h n (List.Mem.head _),
      ih fun m hm => h m (List.mem_cons_of_mem n hm)⟩

theorem le_maxOf (l : List Nat) (n : Nat) (h : n ∈ l) : n ≤ maxOf l := by
  induction l with
  | nil => cases h
  | cons m ms ih =>
    simp only [maxOf]
    cases List.mem_cons.mp h with
    | inl e => rw [e]; exact Nat.le_max_left m (maxOf ms)
    | inr hm => exact Nat.le_trans (ih hm) (Nat.le_max_right m (maxOf ms))

/-! ### Declarators modifying a type -/

/-- Number of pointer [dcl.ptr], pointer-to-member [dcl.mptr], array
[dcl.array] and function [dcl.fct] declarators modifying a type in a
declaration: one per declarator-forming type constructor, counted along the
"returned/pointed-to" chain; cv-qualifiers and the parameter types of a
function declarator belong to other declarations and do not count. -/
def declaratorDepth : QualType → Nat
  | .mk _ (.pointer p) => 1 + declaratorDepth p
  | .mk _ (.memberPointer _ m) => 1 + declaratorDepth m
  | .mk _ (.array e _) => 1 + declaratorDepth e
  | .mk _ (.function r _ _ _ _ _) => 1 + declaratorDepth r
  | _ => 0

/-- An unqualified fundamental type has no declarator modifying it. -/
theorem declaratorDepth_fundamental (f : Fundamental) :
    declaratorDepth (.unqual (.fundamental f)) = 0 := by
  cases f <;> rfl

/-- `pointersTo n t`: the type of an object declared with `n` pointer
declarators over `t` (`T *`, `T **`, ...). -/
def pointersTo : Nat → QualType → QualType
  | 0, t => t
  | n + 1, t => .mk {} (.pointer (pointersTo n t))

/-- Pointer declarators stack: `T**` has depth two. -/
theorem declaratorDepth_pointersTo (t : QualType) (n : Nat) :
    declaratorDepth (pointersTo n t) = n + declaratorDepth t := by
  induction n with
  | zero => simp [pointersTo]
  | succ n ih =>
    simp only [pointersTo, declaratorDepth, ih]
    omega

/-- Parameters of one function definition [dcl.fct.def.general]: the number
of parameters in the function's type. -/
def parameterCount (t : QualType) : Nat :=
  match t.ty with
  | .function _ ps _ _ _ _ => ps.length
  | _ => 0

/-! ### Control structure nesting and case labels -/

/-- Minimal statement model for the quantities that count the nesting of
control structures and the case labels of a `switch`. -/
inductive Stmt where
  /-- Any statement that is neither a compound statement nor a control
  structure: expression-statement, declaration-statement, jump, `try`, ... -/
  | other
  /-- Compound statement `{ body }` [stmt.block]. -/
  | compound (body : List Stmt)
  /-- Iteration control structure (`while`, `do`, `for`) with its substatements
  [stmt.iter]. -/
  | iteration (body : List Stmt)
  /-- Selection control structure other than `switch` (`if`, `constexpr if`)
  with its substatements [stmt.select]. -/
  | selection (body : List Stmt)
  /-- `switch` statement [stmt.switch] with its body. -/
  | switch (body : List Stmt)
  /-- A statement preceded by `numCases` `case` labels. -/
  | labeled (numCases : Nat) (s : Stmt)

/-- Nesting levels of compound statements, iteration control structures and
selection control structures in a statement: a control structure containing
other control structures nests them one level deeper. -/
def controlDepth : Stmt → Nat
  | .other => 0
  | .compound body => 1 + maxOf (body.map controlDepth)
  | .iteration body => 1 + maxOf (body.map controlDepth)
  | .selection body => 1 + maxOf (body.map controlDepth)
  | .switch body => 1 + maxOf (body.map controlDepth)
  | .labeled _ s => controlDepth s

/-- `other` is at nesting level zero and a compound statement around it at
level one. -/
theorem controlDepth_compound (body : List Stmt) :
    controlDepth (.compound body) = 1 + maxOf (body.map controlDepth) := by
  simp [controlDepth]

/-- Nesting increases by one per enclosing control structure. -/
def wrapInCompound : Nat → Stmt → Stmt
  | 0, s => s
  | n + 1, s => .compound [wrapInCompound n s]

theorem controlDepth_wrapInCompound (n : Nat) (s : Stmt) :
    controlDepth (wrapInCompound n s) = n + controlDepth s := by
  induction n with
  | zero => simp [wrapInCompound]
  | succ n ih => simp [wrapInCompound, controlDepth, ih, maxOf]; omega

/-! Case labels of the `switch` statement `s` ([stmt.switch]), excluding
those of any nested `switch` statements: nested switches contribute zero. -/
mutual
  def caseLabelsOf : Stmt → Nat
    | .switch body => countCases body
    | _ => 0

  /-- Case labels among a statement sequence. -/
  def countCases : List Stmt → Nat
    | [] => 0
    | s :: rest => countCasesStmt s + countCases rest

  /-- Case labels of a statement: its own `case` labels plus those of the
  statements it contains, except that it does not enter a nested `switch`. -/
  def countCasesStmt : Stmt → Nat
    | .labeled n s => n + countCasesStmt s
    | .compound body | .iteration body | .selection body => countCases body
    | .switch _ | .other => 0
end

/- A `switch` with labels in nested compound statements, labels preceding a
nested `switch`, and labels inside it: the labels inside the nested `switch`
(7) are excluded, all others count. -/
#guard caseLabelsOf (.switch
    [ .labeled 3 (.compound [ .labeled 1 .other ]),
      .labeled 5 (.switch [ .labeled 7 .other ]),
      .labeled 2 .other ]) = 3 + 1 + 5 + 2

/-- A statement that is not a `switch` has no case labels of its own. -/
theorem caseLabelsOf_not_switch (s : Stmt) (h : ∀ b, s ≠ .switch b) :
    caseLabelsOf s = 0 := by
  cases s with
  | switch b => exact absurd rfl (h b)
  | other | compound _ | iteration _ | selection _ => rfl
  | labeled n s => rfl


/-! ### Parenthesized expressions -/

/-- Minimal expression model for the nesting of parenthesized expressions. -/
inductive Expr where
  /-- An operand without parentheses. -/
  | leaf
  /-- Parenthesized expression `(e)` [expr.prim.paren]. -/
  | paren (e : Expr)
  /-- Unary operator application. -/
  | unary (a : Expr)
  /-- Binary operator application. -/
  | binary (a b : Expr)
  /-- Function call with arguments [expr.call]. -/
  | call (f : Expr) (args : List Expr)

/-- Nesting levels of parenthesized expressions within a full-expression. -/
def parenDepth : Expr → Nat
  | .leaf => 0
  | .paren e => 1 + parenDepth e
  | .unary a => parenDepth a
  | .binary a b => max (parenDepth a) (parenDepth b)
  | .call f args => max (parenDepth f) (maxOf (args.map parenDepth))

/- `((x))` has nesting level two; parentheses in different operands do not
nest. -/
#guard parenDepth (.paren (.paren .leaf)) = 2
#guard parenDepth (.binary (.paren .leaf) (.paren .leaf)) = 1
#guard parenDepth (.call .leaf [.paren .leaf, .leaf]) = 1

/-! ### Conditional inclusion -/

/-- Minimal model of conditional inclusion [cpp.cond]: a `#if`/`#elif`/.../
`#endif` group controls zero or more groups of lines. -/
inductive CondInclude where
  /-- A preprocessing line outside any controlled group. -/
  | text
  /-- One conditional-inclusion group with its controlled parts. -/
  | group (parts : List CondInclude)

/-- Nesting levels of conditional inclusion: one per enclosing group. -/
def condIncludeDepth : CondInclude → Nat
  | .text => 0
  | .group parts => 1 + maxOf (parts.map condIncludeDepth)

#guard condIncludeDepth (.group [.group [.text], .text]) = 2
#guard condIncludeDepth (.group [.group [.group []]]) = 3

/-- A group that encloses no other group is at nesting level one. -/
theorem condIncludeDepth_group (parts : List CondInclude)
    (h : ∀ p ∈ parts, condIncludeDepth p = 0) : condIncludeDepth (.group parts) = 1 := by
  have h0 : maxOf (parts.map condIncludeDepth) = 0 :=
    Nat.le_antisymm (maxOf_le _ 0 fun n hn => by
      simp only [List.mem_map] at hn
      obtain ⟨p, hp, rfl⟩ := hn
      rw [h p hp]; exact Nat.zero_le _) (Nat.zero_le _)
  simp only [condIncludeDepth, h0]

/-! ### Characters in identifiers, lines and string literals -/

/-- Number of characters in an identifier [lex.name] or macro name
[cpp.replace]. -/
def identifierChars (s : List TChar) : Nat := s.length

/-- Every keyword [lex.key] fits within the potential minimum for the number
of characters in an internal identifier. -/
theorem keywords_fit : ∀ k ∈ CppStd.Lex.keywords,
    identifierChars k.toList ≤ potentialMinimum .internalIdentifierChars := by
  decide

/-- The longest of a list of identifiers. -/
def longestIdentifier (ids : List (List TChar)) : Nat := maxOf (ids.map identifierChars)

theorem longestIdentifier_le (ids : List (List TChar)) (k : Nat)
    (h : ∀ s ∈ ids, s.length ≤ k) : longestIdentifier ids ≤ k :=
  maxOf_le _ k fun n hn => by
    simp only [List.mem_map] at hn
    obtain ⟨s, hs, rfl⟩ := hn
    exact h s hs

/-- Split a character sequence into the parts between new-line characters
(the logical source lines of a file after translation phase 2 [lex.phases]); a
final new-line does not start a further line. -/
def logicalLines : List TChar → List (List TChar)
  | [] => []
  | '\n' :: cs => [] :: logicalLines cs
  | c :: cs =>
      match logicalLines cs with
      | [] => [[c]]
      | l :: ls => (c :: l) :: ls

#guard logicalLines "ab\ncd\n".toList = ["ab".toList, "cd".toList]
#guard logicalLines "ab\ncd".toList = ["ab".toList, "cd".toList]
#guard (logicalLines "".toList).isEmpty = true

/-- Number of characters in the longest logical source line of a file after
translation phase 2 (splicing applied). -/
def maxLogicalLineChars (file : List TChar) : Nat :=
  maxOf ((logicalLines (CppStd.Lex.phase2 file)).map (·.length))

/- Splicing a line keeps it one logical source line. -/
#guard maxLogicalLineChars "ab\\\ncd\n".toList = 4
#guard maxLogicalLineChars "ab\ncd\n".toList = 2
#guard maxLogicalLineChars "".toList = 0
#guard maxLogicalLineChars "abc".toList = 3

/-- Concatenation of adjacent string literals (translation phase 6, see
[lex.string]). -/
def concatenate (parts : List (List TChar)) : List TChar := parts.flatten

/-- Number of characters in a `string-literal` after concatenation. -/
def stringLiteralChars (parts : List (List TChar)) : Nat := (concatenate parts).length

theorem stringLiteralChars_eq (parts : List (List TChar)) :
    stringLiteralChars parts = (parts.map (·.length)).sum := by
  simp [stringLiteralChars, concatenate, List.length_flatten]

#guard stringLiteralChars ["ab".toList, "c".toList] = 3
#guard stringLiteralChars [] = 0

/-- The concatenation of the parts is at most as long as the sum... in fact
equal; and each part alone fits if the concatenation fits. -/
theorem stringLiteralChars_ge_part (parts : List (List TChar)) (p : List TChar)
    (hp : p ∈ parts) : p.length ≤ stringLiteralChars parts := by
  rw [stringLiteralChars_eq]
  induction parts with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    cases hp with
    | inl e => rw [← e]; simp
    | inr h => simpa using Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-! ### Plain counts -/

/-- Number of items of a finite list: the measure for the quantities of
[implimits]/1 that count things declared, defined, registered or evaluated
together (block-scope identifiers, structured bindings, macro identifiers,
arguments, lambda-captures, enumerators, data members, base classes, ...). -/
def countOf (l : List α) : Nat := l.length

/-- Example: the potential minimum for `placeholders` is ten, so ten
placeholders are supported by an implementation at the potential minimum. -/
example : ImplementationLimits.atPotentialMinimum.Supports .placeholders
    (countOf (List.replicate 10 ())) := by
  simp only [countOf, List.length_replicate, ImplementationLimits.atPotentialMinimum,
    ImplementationLimits.Supports, Limit.supports]
  decide

end CppStd.Limits.Part01

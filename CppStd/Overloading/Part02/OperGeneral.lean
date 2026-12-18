/-
Copyright (c) 2026 The C++ Standards Committee Formalization Contributors.
SPDX-License-Identifier: MIT

[over.oper.general]: the grammar of the `operator` nonterminal, the
multi-token operators, the operators that cannot be overloaded, explicit calls
of operator functions, default arguments, which operators can be given a new
meaning, inheritance of operator functions and the subclauses that own
`operator new`/`operator delete`/`co_await`.
-/
import CppStd.Overloading.Part02.Oper

namespace CppStd.Overloading.Part02

/-! ## Search in a list -/

/-- The first element of a list satisfying `p`. -/
def findFirst? {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else findFirst? p xs

/-- An element returned by `findFirst?` satisfies the predicate. -/
theorem findFirst?_some {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α},
    findFirst? p l = some x → p x = true
  | [] => fun h => nomatch h
  | y :: ys => fun h => by
      unfold findFirst? at h
      split at h
      · rename_i hnd
        exact Option.some.inj h ▸ hnd
      · exact findFirst?_some h

/-- An element returned by `findFirst?` is a member of the list. -/
theorem findFirst?_mem {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α},
    findFirst? p l = some x → x ∈ l
  | [] => fun h => nomatch h
  | y :: ys => fun h => by
      unfold findFirst? at h
      split at h
      · rename_i hnd
        rw [Option.some.inj h]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (findFirst?_mem h)

/-- The first element satisfying `p` is `x` if `x` satisfies `p` and no other
member of the list does. -/
theorem findFirst?_eq_some {α : Type} {p : α → Bool} {x : α} (hx : p x = true) : ∀ {l : List α},
    x ∈ l → (∀ y ∈ l, p y = true → y = x) → findFirst? p l = some x
  | [] => fun h _ => nomatch h
  | z :: zs => fun hm hu => by
      unfold findFirst?
      split
      · rename_i hnd
        rw [hu z List.mem_cons_self hnd]
      · rename_i hnd
        refine findFirst?_eq_some hx ?_ (fun y hy => hu y (List.mem_cons_of_mem _ hy))
        rcases List.mem_cons.1 hm with h | h
        · exfalso
          apply hnd
          exact h ▸ hx
        · exact h

/-! ## The grammar of `operator` ([over.oper.general]/1) -/

/-- An operator function for examples: a non-template function. -/
def exOpFn (op : Operator) (ps : List QualType) (obj : Option QualType) (r : QualType) : OperatorFunction :=
  ⟨op, ps, obj, r, false, .function⟩

/-- Every operator of the grammar production `operator`, in the draft's
order. -/
def Operator.all : List Operator :=
  [.new, .delete, .newArray, .deleteArray, .co_await, .call, .subscript, .arrow, .arrowStar,
    .compl, .not, .plus, .minus, .star, .slash, .percent, .caret, .amp,
    .pipe, .assign, .plusAssign, .minusAssign, .starAssign, .slashAssign, .percentAssign,
    .caretAssign, .ampAssign, .pipeAssign, .eqEq, .notEq, .less, .greater, .lessEq, .greaterEq,
    .spaceship, .ampAmp, .pipePipe, .shl, .shr, .shlAssign, .shrAssign, .incr, .decr, .comma]

/-- Every operator is in `Operator.all`. -/
theorem Operator.all_mem (o : Operator) : o ∈ Operator.all := by
  cases o <;> decide

/-- No operator appears twice in the grammar. -/
theorem Operator.all_nodup : Operator.all.Nodup := by
  decide

/-- Different operators have different spellings: the alternatives of the
grammar are in one-to-one correspondence with the operators. -/
theorem Operator.spelling_inj (a b : Operator) (h : a.spelling = b.spelling) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [Operator.spelling] at h

/-- The spellings of all operators, in the grammar's order. -/
def operatorSpellings : List String := Operator.all.map Operator.spelling

/-- The spellings of the operators, spelled as one word each. -/
theorem operatorSpellings_eq : operatorSpellings =
  ["new", "delete", "new[]", "delete[]", "co_await", "()", "[]", "->", "->*",
    "~", "!", "+", "-", "*", "/", "%", "^", "&",
    "|", "=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "==", "!=", "<", ">", "<=", ">=",
    "<=>", "&&", "||", "<<", ">>", "<<=", ">>=", "++", "--", ","] := by
  rfl

/-- The production has 44 operators. -/
theorem operatorSpellings_length : operatorSpellings.length = 44 := by decide
theorem Operator.all_length : Operator.all.length = 44 := by decide

/-- The operator denoted by a spelling; `none` if the string is not the
spelling of an operator. -/
def Operator.ofSpelling (s : String) : Option Operator :=
  findFirst? (fun x => decide (x.spelling = s)) Operator.all

/-- Every spelling is parsed back to its operator. -/
theorem Operator.ofSpelling_spelling (o : Operator) : Operator.ofSpelling o.spelling = some o := by
  unfold Operator.ofSpelling
  refine findFirst?_eq_some (p := fun x => decide (x.spelling = o.spelling)) (x := o)
    (decide_eq_true rfl) (Operator.all_mem o) ?_
  intro y _ hy
  exact Operator.spelling_inj y o (of_decide_eq_true hy)

/-- An operator parsed from a string is spelled by that string. -/
theorem Operator.spelling_ofSpelling {s : String} {o : Operator}
    (h : Operator.ofSpelling s = some o) : o.spelling = s := by
  unfold Operator.ofSpelling at h
  exact of_decide_eq_true (findFirst?_some (p := fun x : Operator => decide (x.spelling = s)) h)

/-- Every spelling of an operator denotes it. -/
theorem Operator.ofSpelling_isSome {s : String} (h : s ∈ operatorSpellings) :
    ∃ o, Operator.ofSpelling s = some o := by
  unfold operatorSpellings at h
  rcases List.mem_map.1 h with ⟨o, ho, hs⟩
  exact ⟨o, hs ▸ Operator.ofSpelling_spelling o⟩

/-- A string that is not the spelling of an operator denotes no operator. -/
theorem Operator.ofSpelling_eq_none {s : String} (h : s ∉ operatorSpellings) :
    Operator.ofSpelling s = none := by
  rcases Option.eq_none_or_eq_some (Operator.ofSpelling s) with h' | ⟨o, h'⟩
  · exact h'
  · exact absurd (List.mem_map.2 ⟨o, Operator.all_mem o, Operator.spelling_ofSpelling h'⟩) h

/-! ## The alternatives of the production; multi-token operators ([over.oper.general]/2, note) -/

/-- The tokens forming the spelling of an operator: `new[]`, `delete[]`,
`()` and `[]` are formed from more than one token, every other operator is
one token. -/
def Operator.tokens : Operator → List String
  | newArray => ["new", "[", "]"]
  | deleteArray => ["delete", "[", "]"]
  | call => ["(", ")"]
  | subscript => ["[", "]"]
  | o => [o.spelling]

/-- Concatenation of a list of tokens. -/
def concatTokens : List String → String
  | [] => ""
  | t :: ts => t ++ concatTokens ts

/-- The tokens of a list of operators, in order. -/
def flatTokens : List Operator → List String
  | [] => []
  | o :: os => o.tokens ++ flatTokens os

/-- The spelling of an operator is the concatenation of its tokens. -/
theorem Operator.spelling_eq_tokens_join (o : Operator) : o.spelling = concatTokens o.tokens := by
  cases o <;> first | rfl | decide

/-- The alternatives of the grammar production `operator`: the spellings of
the operators, in the draft's order. -/
def operatorGrammar : List String :=
  ["new", "delete", "new[]", "delete[]", "co_await", "()", "[]", "->", "->*",
    "~", "!", "+", "-", "*", "/", "%", "^", "&",
    "|", "=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "==", "!=", "<", ">", "<=", ">=",
    "<=>", "&&", "||", "<<", ">>", "<<=", ">>=", "++", "--", ","]

/-- The grammar production `operator` consists of the spellings of all
operators, in order. -/
theorem operatorGrammar_eq : operatorGrammar = operatorSpellings := by
  decide

/-- The production has 44 alternatives. -/
theorem operatorGrammar_length : operatorGrammar.length = 44 := by decide

/-- The alternatives of the production that are formed from more than one
token: `new[]`, `delete[]`, `()` and `[]`. -/
theorem operatorGrammar_multiToken :
    operatorGrammar.filter (fun s =>
      ((Operator.ofSpelling s).map (fun o => decide (o.tokens.length > 1))).getD false)
      == ["new[]", "delete[]", "()", "[]"] := by
  decide

/-- The operators formed from more than one token. -/
def Operator.multiToken : List Operator := [.newArray, .deleteArray, .call, .subscript]

/-- An operator is formed from more than one token iff it is one of
`new[]`, `delete[]`, `()` and `[]`. -/
theorem Operator.tokens_length_gt_one_iff (o : Operator) :
    o.tokens.length > 1 ↔ o ∈ Operator.multiToken := by
  cases o <;> first | (simp [Operator.tokens, Operator.multiToken]) | decide

/-- The latter two multi-token operators are the function call ([expr.call])
and subscripting ([expr.sub]) operators. -/
def Operator.expressionClause : Operator → Option String
  | call => some "expr.call"
  | subscript => some "expr.sub"
  | _ => none

#guard operatorSpellings.map Operator.ofSpelling == Operator.all.map some
#guard Operator.tokens .newArray == ["new", "[", "]"]
#guard Operator.tokens .call == ["(", ")"]
#guard Operator.tokens .plus == ["+"]
#guard Operator.multiToken.all (fun o => o.tokens.length == 2 ∨ o.tokens.length == 3)
#guard Operator.expressionClause .call == some "expr.call"
#guard Operator.expressionClause .subscript == some "expr.sub"
#guard Operator.expressionClause .plus == none
#guard Operator.spelling .comma == ","
#guard (exOpFn .comma [.unqual (.fundamental .int), .unqual (.fundamental .int)] none default).arityOK

/-! ## Operators that cannot be overloaded ([over.oper.general]/3, /4) -/

/-- Operators that have both a unary and a binary form; both can be
overloaded ([over.oper.general]/3). -/
theorem Operator.unaryAndBinary_iff (o : Operator) : o.unaryAndBinary ↔ o ∈
    [Operator.plus, Operator.minus, Operator.star, Operator.amp] := by
  cases o <;> decide

/-- The operators that cannot be overloaded ([over.oper.general]/4), together
with the preprocessing symbols `#` and `##`. -/
inductive NonOverloadableOperator where
  /-- Member access `.`. -/
  | dot
  /-- Pointer-to-member access `.*`. -/
  | dotStar
  /-- Scope resolution `::`. -/
  | scope
  /-- Conditional `?:`. -/
  | conditional
  /-- Stringize `#` ([cpp.stringize]). -/
  | stringize
  /-- Concatenation `##` ([cpp.concat]). -/
  | concat
  deriving DecidableEq, Repr

/-- Spelling of an operator that cannot be overloaded. -/
def NonOverloadableOperator.spelling : NonOverloadableOperator → String
  | dot => "." | dotStar => ".*" | scope => "::" | conditional => "?:"
  | stringize => "#" | concat => "##"

/-- No operator of the grammar is one of the operators that cannot be
overloaded. -/
theorem NonOverloadableOperator.not_spelling (n : NonOverloadableOperator) (o : Operator) :
    o.spelling ≠ n.spelling := by
  cases o <;> cases n <;> decide

-- None of these spellings is an alternative of the grammar production.
#guard Operator.ofSpelling "." = none
#guard Operator.ofSpelling ".*" = none
#guard Operator.ofSpelling "::" = none
#guard Operator.ofSpelling "?:" = none
#guard Operator.ofSpelling "#" = none
#guard Operator.ofSpelling "##" = none
#guard Operator.ofSpelling "<=>" == some Operator.spaceship
#guard Operator.ofSpelling "()" == some Operator.call
#guard Operator.ofSpelling "->*" == some Operator.arrowStar
#guard Operator.ofSpelling "," == some Operator.comma
#guard Operator.ofSpelling "new" == some Operator.new
#guard Operator.ofSpelling "co_await" == some Operator.co_await
/-! ## Explicit calls of operator functions ([over.oper.general]/5) -/

/-- Operators spelled with a keyword: the operator-function-id is written
`operator new`, etc. -/
def Operator.keyword : Operator → Bool
  | new | delete | newArray | deleteArray | co_await => true
  | _ => false

/-- The name of an operator function used in a function call: `a.operator+(b)`
and `operator new(sizeof(int)*n)`. -/
def OperatorFunctionId.callSyntaxName (id : OperatorFunctionId) : String :=
  if id.op.keyword then "operator " ++ id.op.spelling else "operator" ++ id.op.spelling

#guard OperatorFunctionId.callSyntaxName ⟨.plus⟩ == "operator+"
#guard OperatorFunctionId.callSyntaxName ⟨.new⟩ == "operator new"
#guard OperatorFunctionId.callSyntaxName ⟨.deleteArray⟩ == "operator delete[]"
-- The explicit call `a.operator+(b)` names the operator function that is a
-- candidate for `a + b`.
#guard ((binaryCandidates .plus [exOpFn .plus [.unqual (.class_ ⟨1⟩)] (some (.unqual (.class_ ⟨1⟩)))
  (.unqual (.class_ ⟨1⟩))] []).map (fun c => c.fn.map (fun f => OperatorFunctionId.callSyntaxName ⟨f.op⟩)))
  == [some "operator+"]

/-! ## Default arguments ([over.oper.general]/6) -/

/-- A declaration of an operator function, with the properties of the
declaration itself that [over.oper.general] constrains. -/
structure OperatorFunctionDecl where
  /-- The operator function declared. -/
  fn : OperatorFunction
  /-- Number of parameters (counting the implicit object parameter) declared
  with a default argument. -/
  defaultArgs : Nat
  deriving DecidableEq

/-- [over.oper.general]/6: an operator function cannot have default arguments,
except where explicitly stated. -/
def OperatorFunctionDecl.noDefaultArguments (d : OperatorFunctionDecl) : Bool :=
  d.defaultArgs == 0

/-- [over.oper.general]/10, /11: the attributes and restrictions of the rest of
[over.oper] do not apply to the allocation and deallocation functions
([basic.stc.dynamic]) and to `co_await` ([expr.await]). -/
def Operator.restrictionsApply (o : Operator) : Bool := o.describedElsewhere.isNone

theorem Operator.restrictionsApply_iff (o : Operator) :
    o.restrictionsApply ↔ o.describedElsewhere = none := by
  unfold Operator.restrictionsApply
  cases o.describedElsewhere <;> simp

/-- [over.oper.general]/1, /6, /7, /8: a declaration whose declarator-id is an
operator-function-id declares a function, a function template or an explicit
instantiation or specialization; an operator function has no default arguments,
has the arity of its operator and at least one class or enumeration parameter —
unless the operator is owned by another subclause. -/
def OperatorFunctionDecl.conforms (d : OperatorFunctionDecl) : Bool :=
  (d.fn.declKind == .function || d.fn.declKind == .functionTemplate || d.fn.declKind == .explicitInstantiation
      || d.fn.declKind == .explicitSpecialization)
    && (!d.fn.op.restrictionsApply ||
      (d.noDefaultArguments && d.fn.arityOK && d.fn.wellFormed))

/-- For an operator owned by another subclause, only the kind of declaration is
constrained here. -/
theorem OperatorFunctionDecl.conforms_of_describedElsewhere {d : OperatorFunctionDecl}
    (h : d.fn.op.describedElsewhere ≠ none) :
    d.conforms = (d.fn.declKind == .function || d.fn.declKind == .functionTemplate
      || d.fn.declKind == .explicitInstantiation || d.fn.declKind == .explicitSpecialization) := by
  unfold OperatorFunctionDecl.conforms
  have hr : d.fn.op.restrictionsApply = false := by
    cases hr : d.fn.op.restrictionsApply with
    | true => exact absurd ((Operator.restrictionsApply_iff _).1 hr) h
    | false => rfl
  rw [hr]
  simp

/-- An operator function of this subclause with default arguments does not
conform. -/
theorem OperatorFunctionDecl.not_conforms_of_defaultArgs {d : OperatorFunctionDecl}
    (h : d.fn.op.restrictionsApply = true) (hd : d.defaultArgs ≠ 0) : d.conforms = false := by
  unfold OperatorFunctionDecl.conforms
  rw [h]
  have h0 : (d.defaultArgs == 0) = false := by
    cases h0 : d.defaultArgs == 0 with
    | true => exact absurd (beq_iff_eq.1 h0) hd
    | false => rfl
  simp only [OperatorFunctionDecl.noDefaultArguments, Bool.not_true, Bool.false_or, h0,
    Bool.and_false, Bool.false_and]

-- `void* operator new(std::size_t);` has no class or enumeration parameter, but
-- the restriction does not apply to it.
#guard !(exOpFn .new [size_t] none (.unqual (.pointer (.unqual (.fundamental .void))))).wellFormed
#guard (⟨exOpFn .new [size_t] none (.unqual (.pointer (.unqual (.fundamental .void)))), 0⟩ :
    OperatorFunctionDecl).conforms
-- ... and a defaulted parameter of `operator new` is not this subclause's concern.
#guard (⟨exOpFn .new [size_t] none (.unqual (.pointer (.unqual (.fundamental .void)))), 1⟩ :
    OperatorFunctionDecl).conforms
-- `T operator+(T, int = 0);` violates [over.oper.general]/6 ...
#guard !(⟨exOpFn .plus [.unqual (.class_ ⟨1⟩), .unqual (.fundamental .int)] none (.unqual (.class_ ⟨1⟩)), 1⟩ :
    OperatorFunctionDecl).conforms
-- ... while `T operator+(T, int);` conforms.
#guard (⟨exOpFn .plus [.unqual (.class_ ⟨1⟩), .unqual (.fundamental .int)] none (.unqual (.class_ ⟨1⟩)), 0⟩ :
    OperatorFunctionDecl).conforms
-- `co_await` is described completely in [expr.await].
#guard Operator.restrictionsApply .co_await == false
#guard Operator.restrictionsApply .plus == true

/-! ## Operators with a predefined meaning; inheritance ([over.oper.general]/7) -/

/-- The operators `=`, unary `&` and `,` have a predefined meaning for every
type; the meaning of `=`, unary `&` and `,` can be changed for class types, and
that of unary `&` and `,` for enumeration types, by operator functions. -/
def Operator.meaningChangeableFor : Operator → Bool
  | assign => true
  | amp => true
  | comma => true
  | _ => false

/-- The type kinds whose meaning of these operators can be changed. -/
inductive MeaningChangeable where
  | classType | enumType
  deriving DecidableEq

/-- [over.oper.general]/7: for which kinds of types the meaning of the
operator can be changed by an operator function. -/
def Operator.changeableFor : Operator → MeaningChangeable → Bool
  | assign, _ => true
  | amp, _ => true
  | comma, _ => true
  | _, _ => false

/-- A class type or an enumeration type (possibly through a reference). -/
def MeaningChangeable.type : MeaningChangeable → CppType
  | classType => .class_ ⟨1⟩
  | enumType => .enum ⟨2⟩

-- An operator function can give `,` a new meaning for a class type and unary `&`
-- for an enumeration type, but not for a fundamental type.
#guard (exOpFn .comma [.unqual (MeaningChangeable.type .classType), .unqual (MeaningChangeable.type .classType)] none
    (.unqual (MeaningChangeable.type .classType))).wellFormed
#guard (exOpFn .amp [] (some (.unqual (.reference .lvalue (.mk CV.none (MeaningChangeable.type .enumType)))))
    (.unqual (.pointer (.unqual (MeaningChangeable.type .enumType))))).wellFormed
#guard !(exOpFn .comma [.unqual (.fundamental .int), .unqual (.fundamental .int)] none
    (.unqual (.fundamental .int))).wellFormed
-- `operator=` for a class type is a simple assignment operator function and
-- shall be a non-static member function ([over.assign]/1).
#guard (exOpFn .assign [.unqual (MeaningChangeable.type .classType)]
    (some (.unqual (.reference .lvalue (.mk CV.none (MeaningChangeable.type .classType)))))
    (.unqual (.reference .lvalue (.mk CV.none (MeaningChangeable.type .classType))))).wellFormed
#guard (exOpFn .assign [.unqual (MeaningChangeable.type .classType)]
    (some (.unqual (.reference .lvalue (.mk CV.none (MeaningChangeable.type .classType)))))
    (.unqual (.reference .lvalue (.mk CV.none (MeaningChangeable.type .classType))))).arityOK

/-- Operator functions are inherited in the same manner as other base class
functions: a candidate search over the functions of a class and those of its
bases treats both alike. -/
theorem OperCandidate.ofFunctions_append (op : Operator) (own inherited : List OperatorFunction) :
    OperCandidate.ofFunctions op (own ++ inherited)
      = OperCandidate.ofFunctions op own ++ OperCandidate.ofFunctions op inherited := by
  simp [OperCandidate.ofFunctions]

/-- In particular, inherited operator functions are candidates exactly when
declared ones are. -/
theorem OperCandidate.mem_ofFunctions_append {op : Operator} {f : OperatorFunction}
    {own inherited : List OperatorFunction} (hf : f.op = op) :
    ⟨some f, f.allParams, false, false⟩ ∈ OperCandidate.ofFunctions op (own ++ inherited)
      ↔ f ∈ own ++ inherited := by
  rw [OperCandidate.ofFunctions_append]
  simp only [OperCandidate.ofFunctions, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨g, hg, heq⟩ | ⟨g, hg, heq⟩)
    · injection heq with h1 _ _ _
      rw [Option.some.inj h1] at hg
      exact Or.inl hg.1
    · injection heq with h1 _ _ _
      rw [Option.some.inj h1] at hg
      exact Or.inr hg.1
  · intro h
    have hfo : f.op = op := hf
    rcases h with h | h
    · exact Or.inl ⟨f, ⟨h, beq_iff_eq.2 hfo⟩, rfl⟩
    · exact Or.inr ⟨f, ⟨h, beq_iff_eq.2 hfo⟩, rfl⟩

/-! ## Predefined identities and lvalue operands ([over.oper.general]/9, note) -/

/-- Operators that, applied to fundamental types, require an lvalue operand
([expr.ass], [expr.pre.incr], [expr.unary.op]). -/
def Operator.fundamentalOperandIsLvalue : Operator → Bool
  | assign | plusAssign | minusAssign | starAssign | slashAssign | percentAssign | caretAssign
  | ampAssign | pipeAssign | shlAssign | shrAssign | incr | decr | amp => true
  | _ => false

/-- Whether an operator function may take its operands by value: yes, since
neither the well-formedness nor the arity rule constrains the parameter types
to be references. -/
theorem OperatorFunction.wellFormed_indep_of_reference (op : Operator) (ps : List QualType)
    (obj : Option QualType) (r : QualType) :
    (⟨op, ps, obj, r, false, .function⟩ : OperatorFunction).wellFormed
      = (ps.any (isClassOrEnum ·.ty) || obj.any (isClassOrEnum ·.ty)) := by
  rfl

/-- The identity `++a` ≡ `a += 1`, which holds for fundamental types, need
not hold for operator functions: the two functions are unrelated. -/
def OperatorFunction.identitiesHold {α : Type} (incr : α → α) (plusAssign : α → α → α)
    (one : α) : Prop := ∀ a, incr a = plusAssign a one

/-- There are operator functions `operator++` and `operator+=` for which the
predefined identity fails. -/
theorem OperatorFunction.identities_need_not_hold :
    ∃ (incr : Bool → Bool) (plusAssign : Bool → Bool → Bool),
      ¬ OperatorFunction.identitiesHold incr plusAssign true := by
  refine ⟨fun a => !a, fun a _ => a, ?_⟩
  intro h
  have h := h false
  exact absurd h (by decide)

-- `T operator+=(T, T)` (operands by value) is a well-formed operator function ...
#guard (exOpFn .plusAssign [.unqual (.class_ ⟨1⟩), .unqual (.class_ ⟨1⟩)] none (.unqual (.class_ ⟨1⟩))).wellFormed
#guard (exOpFn .plusAssign [.unqual (.class_ ⟨1⟩), .unqual (.class_ ⟨1⟩)] none (.unqual (.class_ ⟨1⟩))).arityOK
-- ... although `+=` requires an lvalue left operand for fundamental types.
#guard Operator.fundamentalOperandIsLvalue .plusAssign
#guard !Operator.fundamentalOperandIsLvalue .plus

end CppStd.Overloading.Part02

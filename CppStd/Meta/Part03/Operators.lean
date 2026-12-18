import CppStd.Core

/-!
# [meta.reflection.operators] Operator representations

The enumeration `std::meta::operators`, Table [meta.reflection.operators],
and the functions `operator_of`, `symbol_of` and `u8symbol_of`.
-/

namespace CppStd.Meta.Part03

/-! ## Character encodings and string views -/

/-- The two encodings that [meta.syn]/5 and [meta.reflection.names] speak of:
the ordinary literal encoding and UTF-8 ([lex.charset], [lex.string]). A
sequence of translation characters is either encodable or not. -/
structure Encoding where
  /-- Encode in the ordinary literal encoding; `none` if not representable. -/
  toOrdinary : List Char → Option (List Char)
  /-- Encode in UTF-8; `none` if not representable. -/
  toUtf8 : List Char → Option (List Char)
  /-- A sequence of basic (ASCII) characters encodes to itself in the ordinary
  literal encoding ([lex.charset]/1, [lex.string]). -/
  asciiOrdinary : ∀ cs : List Char, cs.all (fun c => c.toNat < 128) →
      toOrdinary cs = some cs
  /-- A sequence of ASCII characters encodes to itself in UTF-8. -/
  asciiUtf8 : ∀ cs : List Char, cs.all (fun c => c.toNat < 128) →
      toUtf8 cs = some cs

/-- Model of a `string_view` or `u8string_view` as returned by the functions
of this clause ([meta.syn]/5): a view of `size` characters followed by a
terminator at `data()[size]`. -/
structure StringView where
  /-- The elements `V.data()[0, V.size())`. -/
  elements : List Char
  /-- The character `V.data()[V.size()]`. -/
  terminator : Char := '\x00'
  deriving Repr, DecidableEq, Inhabited

/-- `V.size()`. -/
def StringView.size (v : StringView) : Nat := v.elements.length

/-- [meta.syn]/5, first sentence: `V.data()[V.size()]` equals `'\x00'`. -/
def StringView.NullTerminated (v : StringView) : Prop := v.terminator = '\x00'

/-- A view of a sequence of characters, null-terminated. -/
def StringView.ofChars (cs : List Char) : StringView := ⟨cs, '\x00'⟩

instance : Coe (List Char) StringView := ⟨StringView.ofChars⟩

theorem StringView.nullTerminated_ofChars (cs : List Char) :
    (StringView.ofChars cs).NullTerminated := rfl

/-! ## The enumeration `operators` -/

/-- Enumeration class `std::meta::operators` ([meta.reflection.operators]/1):
constants identifying the operators that can be overloaded. -/
inductive Operators where
  | op_new | op_delete | op_array_new | op_array_delete | op_co_await
  | op_parentheses | op_square_brackets | op_arrow | op_arrow_star | op_tilde
  | op_exclamation | op_plus | op_minus | op_star | op_slash | op_percent
  | op_caret | op_ampersand | op_equals | op_pipe | op_plus_equals
  | op_minus_equals | op_star_equals | op_slash_equals | op_percent_equals
  | op_caret_equals | op_ampersand_equals | op_pipe_equals | op_equals_equals
  | op_exclamation_equals | op_less | op_greater | op_less_equals
  | op_greater_equals | op_spaceship | op_ampersand_ampersand | op_pipe_pipe
  | op_less_less | op_greater_greater | op_less_less_equals
  | op_greater_greater_equals | op_plus_plus | op_minus_minus | op_comma
  deriving Repr, DecidableEq, Inhabited

/-- The enumerators, in the order of Table [meta.reflection.operators]. -/
def operatorsAll : List Operators :=
  [.op_new, .op_delete, .op_array_new, .op_array_delete, .op_co_await,
   .op_parentheses, .op_square_brackets, .op_arrow, .op_arrow_star, .op_tilde,
   .op_exclamation, .op_plus, .op_minus, .op_star, .op_slash, .op_percent,
   .op_caret, .op_ampersand, .op_equals, .op_pipe, .op_plus_equals,
   .op_minus_equals, .op_star_equals, .op_slash_equals, .op_percent_equals,
   .op_caret_equals, .op_ampersand_equals, .op_pipe_equals, .op_equals_equals,
   .op_exclamation_equals, .op_less, .op_greater, .op_less_equals,
   .op_greater_equals, .op_spaceship, .op_ampersand_ampersand, .op_pipe_pipe,
   .op_less_less, .op_greater_greater, .op_less_less_equals,
   .op_greater_greater_equals, .op_plus_plus, .op_minus_minus, .op_comma]

/-- [meta.reflection.operators]/1: "The values of the constants are distinct",
and every enumerator is listed in the table. -/
theorem operatorsAll_nodup : operatorsAll.Nodup := by decide

theorem operatorsAll_mem (op : Operators) : op ∈ operatorsAll := by
  cases op <;> decide

/-- One row of Table [meta.reflection.operators]: the constant, the
corresponding `operator-function-id`, and the operator symbol name. -/
structure OperatorRow where
  /-- The enumerator. -/
  constant : Operators
  /-- The `operator-function-id`, e.g. `operator new`. -/
  functionId : String
  /-- The operator symbol name, e.g. `new`. -/
  symbol : String
  deriving Repr, DecidableEq

/-- The `operator-function-id` corresponding to each constant: the second
column of Table [meta.reflection.operators]. -/
def operatorFunctionId : Operators → String
  | .op_new => "operator new" | .op_delete => "operator delete"
  | .op_array_new => "operator new[]" | .op_array_delete => "operator delete[]"
  | .op_co_await => "operator co_await" | .op_parentheses => "operator()"
  | .op_square_brackets => "operator[]" | .op_arrow => "operator->"
  | .op_arrow_star => "operator->*" | .op_tilde => "operator~"
  | .op_exclamation => "operator!" | .op_plus => "operator+"
  | .op_minus => "operator-" | .op_star => "operator*"
  | .op_slash => "operator/" | .op_percent => "operator%"
  | .op_caret => "operator^" | .op_ampersand => "operator&"
  | .op_equals => "operator=" | .op_pipe => "operator|"
  | .op_plus_equals => "operator+=" | .op_minus_equals => "operator-="
  | .op_star_equals => "operator*=" | .op_slash_equals => "operator/="
  | .op_percent_equals => "operator%=" | .op_caret_equals => "operator^="
  | .op_ampersand_equals => "operator&=" | .op_pipe_equals => "operator|="
  | .op_equals_equals => "operator==" | .op_exclamation_equals => "operator!="
  | .op_less => "operator<" | .op_greater => "operator>"
  | .op_less_equals => "operator<=" | .op_greater_equals => "operator>="
  | .op_spaceship => "operator<=>" | .op_ampersand_ampersand => "operator&&"
  | .op_pipe_pipe => "operator||" | .op_less_less => "operator<<"
  | .op_greater_greater => "operator>>" | .op_less_less_equals => "operator<<="
  | .op_greater_greater_equals => "operator>>=" | .op_plus_plus => "operator++"
  | .op_minus_minus => "operator--" | .op_comma => "operator,"

/-- The operator symbol name corresponding to each constant: the third column
of Table [meta.reflection.operators]. -/
def operatorSymbol : Operators → String
  | .op_new => "new" | .op_delete => "delete" | .op_array_new => "new[]"
  | .op_array_delete => "delete[]" | .op_co_await => "co_await"
  | .op_parentheses => "()" | .op_square_brackets => "[]"
  | .op_arrow => "->" | .op_arrow_star => "->*" | .op_tilde => "~"
  | .op_exclamation => "!" | .op_plus => "+" | .op_minus => "-"
  | .op_star => "*" | .op_slash => "/" | .op_percent => "%"
  | .op_caret => "^" | .op_ampersand => "&" | .op_equals => "="
  | .op_pipe => "|" | .op_plus_equals => "+=" | .op_minus_equals => "-="
  | .op_star_equals => "*=" | .op_slash_equals => "/=" | .op_percent_equals => "%="
  | .op_caret_equals => "^=" | .op_ampersand_equals => "&="
  | .op_pipe_equals => "|=" | .op_equals_equals => "=="
  | .op_exclamation_equals => "!=" | .op_less => "<" | .op_greater => ">"
  | .op_less_equals => "<=" | .op_greater_equals => ">=" | .op_spaceship => "<=>"
  | .op_ampersand_ampersand => "&&" | .op_pipe_pipe => "||"
  | .op_less_less => "<<" | .op_greater_greater => ">>"
  | .op_less_less_equals => "<<=" | .op_greater_greater_equals => ">>="
  | .op_plus_plus => "++" | .op_minus_minus => "--" | .op_comma => ","

/-- The row of an enumerator. -/
def operatorRow (op : Operators) : OperatorRow :=
  ⟨op, operatorFunctionId op, operatorSymbol op⟩

/-- Table [meta.reflection.operators], one row per enumerator in order. -/
def operatorTable : List OperatorRow := operatorsAll.map operatorRow

/-- The table has one row per enumerator, in the enumerator's order. -/
theorem operatorTable_constants : operatorTable.map (·.constant) = operatorsAll := by
  decide

/-- [meta.reflection.operators]/1: "The values of the constants are distinct"
(hence the rows are distinct), and every enumerator is listed in the table. -/
theorem operatorTable_nodup : operatorTable.Nodup := by decide

/-- Lookup of an enumerator by operator symbol; used to derive that the
symbol column of the table has no duplicates. -/
def operatorOfSymbol (name : String) : Option Operators :=
  operatorsAll.find? (fun op => operatorSymbol op == name)

theorem operatorOfSymbol_of_operator (op : Operators) :
    operatorOfSymbol (operatorSymbol op) = some op := by
  cases op <;> decide

/-- Every operator symbol name of the table is ASCII. -/
theorem operatorSymbol_ascii (op : Operators) :
    (operatorSymbol op).toList.all (fun c => c.toNat < 128) := by
  cases op <;> decide

/-! ## `operator_of`, `symbol_of`, `u8symbol_of` -/

/-- `operator_of(info r)` ([meta.reflection.operators]/2): the enumerator whose
corresponding `operator-function-id` is the unqualified name of the entity
represented by `r`. `none` means that `r` is not an operator function or an
operator function template, in which case the function throws
`meta::exception`. -/
def operatorOfName (name : String) : Option Operators :=
  operatorsAll.find? (fun op => operatorFunctionId op == name)

/-- For an operator function or operator function template, `operator_of`
does not throw and yields the enumerator of its `operator-function-id`. -/
theorem operatorOfName_of_operator (op : Operators) :
    operatorOfName (operatorFunctionId op) = some op := by
  cases op <;> decide

/-- [meta.reflection.operators]/1: distinct constants have distinct
`operator-function-id`s. -/
theorem operatorFunctionId_inj (op₁ op₂ : Operators) :
    operatorFunctionId op₁ = operatorFunctionId op₂ → op₁ = op₂ := by
  intro h
  have e₁ := operatorOfName_of_operator op₁
  have e₂ := operatorOfName_of_operator op₂
  rw [h] at e₁
  exact Option.some.inj (e₂.symm.trans e₁).symm

/-- [meta.reflection.operators]/1: distinct constants have distinct symbol
names. -/
theorem operatorSymbol_inj (op₁ op₂ : Operators) :
    operatorSymbol op₁ = operatorSymbol op₂ → op₁ = op₂ := by
  intro h
  have e₁ := operatorOfSymbol_of_operator op₁
  have e₂ := operatorOfSymbol_of_operator op₂
  rw [h] at e₁
  exact Option.some.inj (e₂.symm.trans e₁).symm

/-- The enumerator is determined by the name: `operator_of` is a function. -/
theorem operatorOfName_inj {n : String} {op₁ op₂ : Operators}
    (h₁ : operatorOfName n = some op₁) (h₂ : operatorOfName n = some op₂) :
    op₁ = op₂ := by
  simp only [operatorOfName] at h₁ h₂
  have p₁ := List.find?_some h₁
  have p₂ := List.find?_some h₂
  simp only [beq_iff_eq] at p₁ p₂
  exact operatorFunctionId_inj _ _ (p₁.trans p₂.symm)

/-- Every `operator-function-id` of the table begins with the token
`operator`. -/
theorem operatorFunctionId_prefix (op : Operators) :
    (operatorFunctionId op).toList.take 8 = "operator".toList := by
  cases op <;> decide

/-- `operator_of` throws `meta::exception` for every name that is not the
`operator-function-id` of an operator: `r` is then not an operator function
or operator function template. -/
theorem operatorOfName_none_of_ne (s : String) (h : ∀ op, operatorFunctionId op ≠ s) :
    operatorOfName s = none := by
  rw [operatorOfName, List.find?_eq_none]
  intro op _
  simp only [beq_iff_eq]
  exact h op

/-- Example: an ordinary identifier does not name an operator function. -/
example : operatorOfName "f" = none := by decide

/-- `symbol_of(op)` ([meta.reflection.operators]/3): the operator symbol name
encoded with the ordinary literal encoding. -/
def symbolOf (E : Encoding) (op : Operators) : StringView :=
  StringView.ofChars ((E.toOrdinary (operatorSymbol op).toList).getD [])

/-- `u8symbol_of(op)` ([meta.reflection.operators]/3): the operator symbol
name encoded with UTF-8. -/
def u8symbolOf (E : Encoding) (op : Operators) : StringView :=
  StringView.ofChars ((E.toUtf8 (operatorSymbol op).toList).getD [])

/-- The symbol names are ASCII, so both encodings reproduce them exactly. -/
theorem symbolOf_eq (E : Encoding) (op : Operators) :
    symbolOf E op = StringView.ofChars (operatorSymbol op).toList := by
  simp only [symbolOf, E.asciiOrdinary _ (operatorSymbol_ascii op), Option.getD_some]

theorem u8symbolOf_eq (E : Encoding) (op : Operators) :
    u8symbolOf E op = StringView.ofChars (operatorSymbol op).toList := by
  simp only [u8symbolOf, E.asciiUtf8 _ (operatorSymbol_ascii op), Option.getD_some]

/-- [meta.syn]/5: the returned views are null-terminated. -/
theorem symbolOf_nullTerminated (E : Encoding) (op : Operators) :
    (symbolOf E op).NullTerminated := by
  rw [symbolOf_eq]; exact StringView.nullTerminated_ofChars _

/-- UTF-8 and the ordinary literal encoding agree on operator symbols. -/
theorem u8symbolOf_eq_symbolOf (E : Encoding) (op : Operators) :
    u8symbolOf E op = symbolOf E op := by
  rw [symbolOf_eq, u8symbolOf_eq]

/-- [meta.reflection.operators]/3, `Throws`: a value of the enumeration's
underlying type that does not correspond to one of the enumerators has no
symbol; `symbol_of` throws `meta::exception` for it. The underlying value is
modelled by the position in `operatorsAll`. -/
def symbolOfValue (E : Encoding) (n : Nat) : Option StringView :=
  (operatorsAll[n]?).map (symbolOf E)

/-- Values corresponding to an enumerator do not throw. -/
theorem symbolOfValue_enum (E : Encoding) (op : Operators) :
    symbolOfValue E (operatorsAll.idxOf op) = some (symbolOf E op) := by
  have h := List.idxOf_lt_length_of_mem (operatorsAll_mem op)
  simp only [symbolOfValue, List.getElem?_eq_getElem h, List.getElem_idxOf h, Option.map_some]

/-! ### Examples from Table [meta.reflection.operators] -/

#guard operatorSymbol .op_new == "new"
#guard operatorFunctionId .op_array_delete == "operator delete[]"
#guard operatorSymbol .op_parentheses == "()"
#guard operatorSymbol .op_tilde == "~"
#guard operatorFunctionId .op_caret == "operator^"
#guard operatorSymbol .op_spaceship == "<=>"
#guard operatorFunctionId .op_comma == "operator,"
#guard operatorsAll.length == 44

end CppStd.Meta.Part03

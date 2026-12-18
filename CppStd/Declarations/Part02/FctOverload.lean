import CppStd.Declarations.Part02.FctDeprecation

/-!
# [dcl.fct]/14 and /21–/22: overloading and convenient return-type syntax

The note on function overloading (/14), the note that typedefs and
trailing-return-types are convenient for complex return types (/21), checked on
`fpif`, and the note that a trailing-return-type avoids writing the operand
types of `+` before the declarator-id (/22), checked on `add`.
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.fct]/14: function overloading -/

/-- Equality of the parts of a function type: every component is compared. -/
instance : BEq FunctionTypeParts where
  beq a b := a.ret == b.ret && a.params == b.params && a.variadic == b.variadic &&
    a.cv == b.cv && a.ref == b.ref && a.noexcept == b.noexcept

/-- `functionTypesCompatible` ([dcl.fct]/12) is componentwise equality. -/
theorem functionTypesCompatible_eq_beq (f g : FunctionTypeParts) :
    functionTypesCompatible f g = (f == g) := by
  simp [functionTypesCompatible] <;> rfl

/-- A function declared in a scope: its name, its host scope and its type. -/
structure ScopedFunction where
  /-- Name of the function. -/
  name : String
  /-- Host scope ([basic.scope.scope]). -/
  scope : Nat
  /-- The parts of the function type ([dcl.fct]/12). -/
  type : FunctionTypeParts
  deriving Repr, Inhabited

/-- Equality of scoped functions. -/
instance : BEq ScopedFunction where
  beq a b := a.name == b.name && a.scope == b.scope && a.type == b.type

/-- Two function declarations denote the same function if the parts of their
function types other than the return type agree ([over.load]/1: the
parameter-type-list, cv-qualifiers and ref-qualifier distinguish overloads;
the return type does not). -/
def sameFunctionIgnoringReturn (a b : FunctionTypeParts) : Bool :=
  a.params == b.params && a.variadic == b.variadic && a.cv == b.cv && a.ref == b.ref &&
    a.noexcept == b.noexcept

/-- What a second declaration of a name in a scope does, relative to a
previous one. -/
inductive DeclarationRelation where
  /-- Denotes the same function: a redeclaration (a definition would redefine
  the first, which is ill-formed). -/
  | sameFunction
  /-- Denotes a different function: an overload. -/
  | overload
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct]/14, [over.load]/1: a later declaration in the same scope is an
overload of an earlier one exactly when their function types differ in a
component other than the return type. -/
def relationOf (earlier later : ScopedFunction) : DeclarationRelation :=
  if sameFunctionIgnoringReturn earlier.type later.type then .sameFunction else .overload

/-- [dcl.fct]/14: all declarations with `name` in scope `s`; a single name
used for several different functions in a single scope is function overloading. -/
def declarationsOf (decls : List ScopedFunction) (scope : Nat) (name : String) : List ScopedFunction :=
  decls.filter (fun f => f.name == name && f.scope == scope)

/-- The functions denoted by a list of declarations: redeclarations of the same
function are merged, keeping the first declaration. -/
def distinctFunctions : List ScopedFunction → List ScopedFunction
  | [] => []
  | f :: rest =>
      if (distinctFunctions rest).any (fun g => sameFunctionIgnoringReturn g.type f.type) then
        distinctFunctions rest else f :: distinctFunctions rest

/-- The functions denoted by `name` in scope `s`: its overload set. -/
def overloadsOf (decls : List ScopedFunction) (scope : Nat) (name : String) : List ScopedFunction :=
  distinctFunctions (declarationsOf decls scope name)

/-- A name is overloaded in a scope if it denotes more than one function there. -/
def isOverloaded (decls : List ScopedFunction) (scope : Nat) (name : String) : Bool :=
  (overloadsOf decls scope name).length > 1

/-- In a well-formed overload set no two members denote the same function. -/
def overloadSet_wf (fs : List ScopedFunction) : Bool :=
  fs.all (fun f => fs.all (fun g => f == g || sameFunctionIgnoringReturn f.type g.type == false))

/-- A well-formed overload set consists of pairwise different parameter-type-lists
(together with cv/ref qualifiers and noexcept). -/
theorem overloadSet_wf_iff_types_differ (fs : List ScopedFunction) :
    overloadSet_wf fs = true ↔
      ∀ f ∈ fs, ∀ g ∈ fs, (f == g) = false → sameFunctionIgnoringReturn f.type g.type = false := by
  simp only [overloadSet_wf, List.all_eq_true]
  constructor
  · intro h f hf g hg hne
    have h2 := (h f hf) g hg
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact absurd h2 (by simpa using hne)
    · simpa using h2
  · intro h f hf g hg
    simp only [Bool.or_eq_true]
    by_cases hfg : (f == g) = true
    · exact Or.inl hfg
    · exact Or.inr (by simpa using h f hf g hg (by simpa using hfg))

/-- Overload resolution selects among the overloads of a name; the viable
overloads are those whose parameter count matches the number of supplied
arguments ([over.match.viable], ignoring default arguments here). -/
def viableOverloads (decls : List ScopedFunction) (scope : Nat) (name : String) (argc : Nat) :
    List ScopedFunction :=
  (overloadsOf decls scope name).filter (fun f => f.type.params.length == argc && !f.type.variadic)

/-- A call is ambiguous if two or more overloads are viable ([over.match.best]). -/
def callAmbiguous (decls : List ScopedFunction) (scope : Nat) (name : String) (argc : Nat) : Bool :=
  (viableOverloads decls scope name argc).length > 1

/-- Every viable overload is a member of the overload set. -/
theorem viableOverloads_subset (decls : List ScopedFunction) (scope : Nat) (name : String) (argc : Nat) :
    ∀ f ∈ viableOverloads decls scope name argc, f ∈ overloadsOf decls scope name := by
  intro f hf
  exact (List.mem_filter.mp hf).1

/-- Every function in a list of distinct functions is a member of the original
list. -/
theorem distinctFunctions_subset (l : List ScopedFunction) :
    ∀ f ∈ distinctFunctions l, f ∈ l := by
  induction l with
  | nil => intro f hf; simp [distinctFunctions] at hf
  | cons a rest ih =>
      intro f hf
      simp only [distinctFunctions] at hf
      by_cases h : (distinctFunctions rest).any (fun g => sameFunctionIgnoringReturn g.type a.type) = true
      · simp only [h, ite_true] at hf
        exact List.mem_cons_of_mem _ (ih f hf)
      · simp only [h] at hf
        rcases List.mem_cons.mp hf with h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih f h)

/-- Every overload of a name is declared with that name in that scope. -/
theorem overloadsOf_subset (decls : List ScopedFunction) (scope : Nat) (name : String) :
    ∀ f ∈ overloadsOf decls scope name, f ∈ declarationsOf decls scope name :=
  distinctFunctions_subset _

namespace Ex

/-- `char*` -/
def oCharP : QualType := .unqual (.pointer (.unqual (.fundamental .char)))
/-- `const char*` -/
def oCCharP : QualType := .unqual (.pointer (.mk CV.c (.fundamental .char)))
/-- `char (*)[2]` -/
def oCharPA2 : QualType := .unqual (.pointer (.unqual (.array (.unqual (.fundamental .char)) (some 2))))
/-- `int(*)(int)` -/
def oIntFunP : QualType :=
  .unqual (.pointer (.unqual (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .int)] false {} none false)))

/-- The declarations of the example of [dcl.fct]/5 in the global scope, in
order: `f(char*)` #1, `f(char[])`, `f(const char*)`, `f(char *const)`,
`g(char(*)[2])` #2, `g(char[3][2])`, `g(char[3][3])`, `h(int x(const int))` #3,
`h(int (*)(int))`. -/
def decls5 : List ScopedFunction :=
  [{ name := "f", scope := 0, type := ⟨.unqual (.fundamental .void), [oCharP], false, {}, none, false⟩ },
   { name := "f", scope := 0, type := ⟨.unqual (.fundamental .void), [adjustParamType (.unqual (.array (.unqual (.fundamental .char)) none))], false, {}, none, false⟩ },
   { name := "f", scope := 0, type := ⟨.unqual (.fundamental .void), [oCCharP], false, {}, none, false⟩ },
   { name := "f", scope := 0, type := ⟨.unqual (.fundamental .void), [adjustParamType (.mk CV.c (CppType.pointer (.unqual (.fundamental .char))))], false, {}, none, false⟩ },
   { name := "g", scope := 0, type := ⟨.unqual (.fundamental .void), [oCharPA2], false, {}, none, false⟩ },
   { name := "g", scope := 0, type := ⟨.unqual (.fundamental .void), [adjustParamType (.unqual (.array (.unqual (.array (.unqual (.fundamental .char)) (some 2))) (some 3)))], false, {}, none, false⟩ },
   { name := "g", scope := 0, type := ⟨.unqual (.fundamental .void), [adjustParamType (.unqual (.array (.unqual (.array (.unqual (.fundamental .char)) (some 3))) (some 3)))], false, {}, none, false⟩ },
   { name := "h", scope := 0, type := ⟨.unqual (.fundamental .void), [adjustParamType (.unqual (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .int)] false {} none false))], false, {}, none, false⟩ },
   { name := "h", scope := 0, type := ⟨.unqual (.fundamental .void), [oIntFunP], false, {}, none, false⟩ }]

/-- `void f(char[]) {}` defines `#1` and `void f(char *const) {}` is an error:
each denotes the same function as `#1`. -/
example : relationOf decls5[0]! decls5[1]! = .sameFunction ∧
    relationOf decls5[0]! decls5[3]! = .sameFunction := by decide

/-- `void f(const char*) {}` is another overload: `f` is overloaded. -/
example : relationOf decls5[0]! decls5[2]! = .overload ∧ isOverloaded decls5 0 "f" := by decide

/-- `void g(char[3][2]) {}` defines `#2`; `void g(char[3][3]) {}` is another
overload. -/
example : relationOf decls5[4]! decls5[5]! = .sameFunction ∧
    relationOf decls5[4]! decls5[6]! = .overload ∧ isOverloaded decls5 0 "g" := by decide

/-- `void h(int (*)(int)) {}` defines `#3`: `h` is not overloaded. -/
example : relationOf decls5[7]! decls5[8]! = .sameFunction ∧ isOverloaded decls5 0 "h" = false := by
  decide

/-- `f` has four declarations but exactly two overloads, both with one
parameter; a call `f(ptr)` has two viable overloads, the best is chosen by
[over.match.best]. -/
example : (declarationsOf decls5 0 "f").length = 4 ∧ (overloadsOf decls5 0 "f").length = 2 ∧
    (viableOverloads decls5 0 "f" 1).length = 2 ∧ callAmbiguous decls5 0 "f" 1 := by decide

/-- `h` has one overload; a call `h(pf)` has one viable candidate. -/
example : (viableOverloads decls5 0 "h" 1).length = 1 ∧ callAmbiguous decls5 0 "h" 1 = false := by
  decide

/-- The overload sets of the example are well-formed: every pair of distinct
members has different parameter types. -/
example : overloadSet_wf (overloadsOf decls5 0 "f") ∧ overloadSet_wf (overloadsOf decls5 0 "g") := by
  decide

/-- Declarations in different scopes do not form an overload set. -/
example :
    (overloadsOf
      [{ name := "f", scope := 0, type := ⟨.unqual (.fundamental .void), [], false, {}, none, false⟩ },
       { name := "f", scope := 1, type := ⟨.unqual (.fundamental .void), [], false, {}, none, false⟩ }]
      0 "f").length = 1 := by decide

/-- Two declarations that differ only in the return type denote the same
function (ill-formed redeclaration), not overloads. -/
example : relationOf ⟨"f", 0, ⟨.unqual (.fundamental .int), [oCharP], false, {}, none, false⟩⟩
    ⟨"f", 0, ⟨.unqual (.fundamental .void), [oCharP], false, {}, none, false⟩⟩ = .sameFunction := by
  decide

end Ex

/-! ## [dcl.fct]/21: typedefs and trailing-return-types -/

/-- Number of operators (pointer, function, array, parentheses) that enclose
the declarator-id of a declarator: a measure of how complex the declarator
is to read. -/
def Declarator.operatorCount : Declarator → Nat
  | .id _ _ _ => 0
  | .paren d => 1 + operatorCount d
  | .array d _ _ => 1 + operatorCount d
  | .function d .. => 1 + operatorCount d
  | .op _ d => 1 + operatorCount d

namespace Ex

/-- `int` -/
def eInt' : QualType := .unqual (.fundamental .int)
/-- `typedef int IFUNC(int);` -/
def IFUNC : QualType :=
  .unqual (.function (.unqual (.fundamental .int)) [.unqual (.fundamental .int)] false {} none false)

/-- Stands for the single type-specifier `auto` that `T` must be when a
trailing-return-type is present; its identity is irrelevant to the result. -/
def placeholderT : QualType := .unqual (.fundamental .int)

/-- The declarator of `(*fpif(int))(int)`: a function of `(int)` returning a
pointer to a function of `(int)` returning `int`. -/
def fpifDirect : Declarator :=
  .function
    (.paren (.op (.star {} []) (.function (.id "fpif" false []) (.params [{ type := eInt' }]) {} none false [] none)))
    (.params [{ type := eInt' }]) {} none false [] none

/-- `IFUNC* fpif(int)` : the same function declared with a typedef. -/
def fpifTypedef : Declarator :=
  .op (.star {} []) (.function (.id "fpif" false []) (.params [{ type := eInt' }]) {} none false [] none)

/-- `auto fpif(int) -> int(*)(int)` : the same function with a
trailing-return-type; `T` is `auto`. -/
def fpifTrailing : Declarator :=
  .function (.id "fpif" false []) (.params [{ type := eInt' }]) {} none false [] (some (.unqual (.pointer IFUNC)))

/-- The type denoted by `fpif`. -/
def fpifType : QualType :=
  .unqual (.function (.unqual (.pointer IFUNC)) [.unqual (.fundamental .int)] false {} none false)

/-- All three declarations denote the same type ([dcl.fct]/1, [dcl.fct]/10]). -/
theorem fpif_three_forms_same_type :
    (typeOf fpifDirect eInt' == fpifType) ∧ (typeOf fpifTypedef IFUNC == fpifType) ∧
      (typeOf fpifTrailing placeholderT == fpifType) := by
  decide

/-- The trailing-return-type form satisfies the rule that `T` is `auto`, and
its return type is taken from the trailing-return-type. -/
example : (returnTypeSource (some (.unqual (.pointer IFUNC))) false placeholderT).returnType ==
    some (.unqual (.pointer IFUNC)) := by decide

/-- The typedef and the trailing-return-type forms are more convenient: fewer
operators enclose the declarator-id than in `(*fpif(int))(int)`. -/
example : fpifDirect.operatorCount = 4 ∧ fpifTypedef.operatorCount = 2 ∧ fpifTrailing.operatorCount = 1 ∧
    fpifTrailing.operatorCount < fpifTypedef.operatorCount ∧ fpifTypedef.operatorCount < fpifDirect.operatorCount := by
  decide

end Ex

/-! ## [dcl.fct]/22: `decltype(t + u)` versus `decltype((*(T*)0) + (*(U*)0))` -/

/-- The fragment of expressions the note needs: a named operand, the literal
`0`, a cast, indirection and `+`. -/
inductive NoteExpr where
  /-- Id-expression. -/
  | name (n : String)
  /-- The literal `0`. -/
  | zero
  /-- C-style cast to a type. -/
  | cast (target : QualType) (e : NoteExpr)
  /-- Unary `*`. -/
  | deref (e : NoteExpr)
  /-- Binary `+`. -/
  | plus (l r : NoteExpr)
  deriving Repr, BEq, Inhabited

/-- Number of expression nodes: a measure of how complicated the operand of
`decltype` is. -/
def NoteExpr.nodeCount : NoteExpr → Nat
  | .name _ | .zero => 1
  | .cast _ e | .deref e => 1 + e.nodeCount
  | .plus l r => 1 + l.nodeCount + r.nodeCount

/-- The type of a binary `+` on operands of the given types; owned by
[over.built] and [expr.add]. -/
abbrev BinaryPlusResult := QualType → QualType → Option QualType

/-- A minimal static type checker for the expression fragment: `cast` yields
its target type, `*` requires a pointer and yields its pointee, `+` uses the
parameter for the built-in or overloaded result. -/
def NoteExpr.typeOf (env : List (String × QualType)) (plus : BinaryPlusResult) : NoteExpr → Option QualType
  | .name n => env.lookup n
  | .zero => some (.unqual (.fundamental .int))
  | .cast t _ => some t
  | .deref e => (typeOf env plus e).bind (fun t => match t.ty with
    | .pointer p => some p
    | .array p _ => some p
    | _ => none)
  | .plus l r => (typeOf env plus l).bind (fun a => (typeOf env plus r).bind (fun b => plus a b))

/-- `T` and `U` as class types for the example. -/
def TTy : QualType := .unqual (.class_ ⟨1⟩)
/-- `U` -/
def UTy : QualType := .unqual (.class_ ⟨2⟩)

/-- The parameters `T t, U u`. -/
def addEnv : List (String × QualType) := [("t", TTy), ("u", UTy)]

/-- The operand of `decltype` in `auto add(T t, U u) -> decltype(t + u)`. -/
def addTrailingOperand : NoteExpr := .plus (.name "t") (.name "u")

/-- The operand of `decltype` in `decltype((*(T*)0) + (*(U*)0)) add(T t, U u)`. -/
def addPrefixOperand : NoteExpr :=
  .plus (.deref (.cast (.unqual (.pointer TTy)) .zero)) (.deref (.cast (.unqual (.pointer UTy)) .zero))

/-- [dcl.fct]/22: the two declarations of `add` have the same return type: the
type of `t + u`, where `t` has type `T` and `u` has type `U`; the prefix form
obtains that type from `(*(T*)0)` and `(*(U*)0)`, which are lvalues of type
`T` and `U`. -/
theorem add_return_types_agree (plus : BinaryPlusResult) :
    addTrailingOperand.typeOf addEnv plus = addPrefixOperand.typeOf addEnv plus := rfl

/-- The prefix form is more complicated: seven expression nodes instead of
three, and the types `T` and `U` must be written out before the declarator-id. -/
example : addTrailingOperand.nodeCount = 3 ∧ addPrefixOperand.nodeCount = 7 := by decide

/-- With `+` yielding `int`, the trailing form's operand has type `int` from
the names of the parameters alone. -/
example : addTrailingOperand.typeOf [("t", .unqual (.fundamental .int)), ("u", .unqual (.fundamental .int))]
    (fun _ _ => some (.unqual (.fundamental .int))) = some (.unqual (.fundamental .int)) := rfl

/-- The trailing-return-type form of `add` is a function template with
template parameters `T`, `U` and a return type taken from the trailing return
type; no placeholder occurs in the parameter types, so no type-parameter is
invented. -/
example : (inventedTypeParameters [{ type := TTy, name := some "t" }, { type := UTy, name := some "u" }]).isEmpty = true := by
  decide

example : (returnTypeSource (some (.unqual (.fundamental .int))) false placeholderT).returnType =
    some (.unqual (.fundamental .int)) := rfl

end CppStd.Declarations.Part02

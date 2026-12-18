import CppStd.Ifndr.Part01.Model

/-! # [ifndr.basic]: Basics -/

namespace CppStd.Ifndr.Part01

/-! ## [basic.link.consistent.types] -/

/-- The kinds an entity can be declared with in [basic.link]/13. -/
inductive EntityKind where
  | function | object | type | namespace | template | aliasTemplate | concept
  deriving Repr, DecidableEq, Inhabited

/-- A declaration carrying what [basic.link]/13 compares. -/
structure LinkageDecl extends Decl where
  kind : EntityKind := .function
  /-- Type after all adjustments ([basic.link]/13), spelled as a token sequence. -/
  type : String := ""
  /-- Token sequence of the `template-head`, for templates. -/
  templateHead : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- [basic.link]/13: two declarations of the same entity declare it
consistently: same kind, and for functions, objects and templates the same
(equivalent) type and template-head. -/
def consistentDeclarations (d₁ d₂ : LinkageDecl) : Bool :=
  match d₁.kind, d₂.kind with
  | .function, .function => d₁.type == d₂.type
  | .object, .object => d₁.type == d₂.type
  | .template, .template => d₁.type == d₂.type && d₁.templateHead == d₂.templateHead
  | .aliasTemplate, .aliasTemplate => d₁.type == d₂.type && d₁.templateHead == d₂.templateHead
  | .type, .type => true
  | .namespace, .namespace => true
  | .concept, .concept => true
  | _, _ => false

/-- [ifndr.basic]/1 [basic.link.consistent.types]: the program contains
declarations of the same entity with different kinds (or types, template
heads) that are not reachable from one another. -/
def consistentTypesViolation (P : Program LinkageDecl) : Bool :=
  P.anyPair fun d₁ d₂ => P.unreachablePair d₁ d₂ && !consistentDeclarations d₁ d₂

/-- [basic.link.consistent.types]: ill-formed, no diagnostic required. -/
def consistentTypesRule (P : Program LinkageDecl) : Requirement :=
  noDiagRule (consistentTypesViolation P)

/-- Example [ifndr.basic]/2: the interfaces of `M` and `N` disagree about
`g`, `h` and `j`. -/
def consistentTypesExample : Program LinkageDecl :=
  Program.mkSimple
    [ { module := "M", isInterface := true, endPos := 100 },
      { module := "N", isInterface := true, endPos := 100 },
      .plain 100 ] LinkageDecl.toDecl
    ([ { entity := 1, kind := .function, type := "void()", unit := 0, pos := 0 },
       { entity := 2, kind := .function, type := "void()", unit := 0, pos := 1 },
       { entity := 3, kind := .template, type := "int", templateHead := ["typename", "T"], unit := 0, pos := 2 },
       { entity := 1, kind := .function, type := "int", unit := 1, pos := 0 },
       { entity := 2, kind := .namespace, unit := 1, pos := 1 },
       { entity := 3, kind := .template, type := "int", templateHead := ["int", "X"], unit := 1, pos := 2 } ] :
      List LinkageDecl)
    (imports := [(2, 0), (2, 1)])

#guard consistentTypesViolation consistentTypesExample = true
#guard consistentTypesExample.mutuallyReachable
    (consistentTypesExample.decls[0]!) (consistentTypesExample.decls[3]!) = false
#guard consistentTypesExample.reachD ⟨2, 100⟩ (consistentTypesExample.decls[0]!) = true
#guard consistentTypesExample.reachD ⟨2, 100⟩ (consistentTypesExample.decls[3]!) = true
#guard !consistentDeclarations (consistentTypesExample.decls[0]!) (consistentTypesExample.decls[3]!) = true
#guard !consistentDeclarations (consistentTypesExample.decls[1]!) (consistentTypesExample.decls[4]!) = true
#guard !consistentDeclarations (consistentTypesExample.decls[2]!) (consistentTypesExample.decls[5]!) = true
#guard consistentDeclarations (consistentTypesExample.decls[0]!) (consistentTypesExample.decls[1]!) = true

/-- If the declarations are in one translation unit, one is reachable from
the other and the entry does not apply. -/
def consistentTypesSameUnit : Program LinkageDecl :=
  twoUnitProgram LinkageDecl.toDecl
    ([ { entity := 1, kind := .function, type := "void()", unit := 0, pos := 0 },
       { entity := 1, kind := .object, unit := 0, pos := 1 } ] : List LinkageDecl)

#guard consistentTypesViolation consistentTypesSameUnit = false

/-! ## [basic.def.odr.minimum.one.def] -/

/-- [ifndr.basic]/3 [basic.def.odr.minimum.one.def]: a function or variable
is odr-used outside of a discarded statement and no definition of it exists
in the program. -/
def odrUsedWithoutDefinition (P : Program D) : Bool :=
  P.uses.any fun x =>
    !x.discarded && !P.decls.any fun d => (P.toDecl d).entity == x.entity && (P.toDecl d).isDefinition

/-- [basic.def.odr.minimum.one.def]: ill-formed, no diagnostic required. -/
def minimumOneDefRule (P : Program D) : Requirement := noDiagRule (odrUsedWithoutDefinition P)

/-- `odrUsedWithoutDefinition` holds exactly when some entity is odr-used
outside a discarded statement and has no definition. -/
theorem odrUsedWithoutDefinition_true_iff (P : Program D) :
    odrUsedWithoutDefinition P = true ↔
      ∃ x ∈ P.uses, x.discarded = false ∧
        ¬ ∃ d ∈ P.decls, (P.toDecl d).entity = x.entity ∧ (P.toDecl d).isDefinition = true := by
  rw [odrUsedWithoutDefinition, List.any_eq_true]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    refine ⟨x, hx, ?_, ?_⟩
    · simpa using h1
    · rintro ⟨d, hd, he, hf⟩
      have he' : ((P.toDecl d).entity == x.entity) = true := by simp [he]
      have ht : (P.decls.any fun d => (P.toDecl d).entity == x.entity && (P.toDecl d).isDefinition) = true :=
        List.any_eq_true.mpr ⟨d, hd, by simp [he', hf]⟩
      simp only [ht] at h2
      simp at h2
  · rintro ⟨x, hx, hd, hnodef⟩
    refine ⟨x, hx, ?_, ?_⟩
    · simp [hd]
    · rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro ht
      have ht' := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true] at ht'
      rcases ht' with ⟨d, hd', he, hf⟩
      simp only [beq_iff_eq] at he
      exact hnodef ⟨d, hd', he, hf⟩

/-- [basic.def.odr.minimum.one.def]: the program satisfies the rule exactly
when every odr-use outside a discarded statement has some definition of the
used entity in the program. -/
theorem odrUsedWithoutDefinition_iff (P : Program D) :
    odrUsedWithoutDefinition P = false ↔
      ∀ x ∈ P.uses, x.discarded = true ∨ ∃ d ∈ P.decls, (P.toDecl d).entity = x.entity ∧ (P.toDecl d).isDefinition = true := by
  simp only [Bool.eq_false_iff, Ne, odrUsedWithoutDefinition_true_iff]
  constructor
  · intro h x hx
    rcases Decidable.em (x.discarded = true) with hd | hd
    · exact Or.inl hd
    · right
      rcases Decidable.em (∃ d ∈ P.decls, (P.toDecl d).entity = x.entity ∧ (P.toDecl d).isDefinition = true) with
        hex | hex
      · exact hex
      · exact absurd ⟨x, hx, by simpa using hd, hex⟩ h
  · intro h ⟨x, hx, hd, hnodef⟩
    rcases h x hx with hd' | ⟨d, hd', he, hf⟩
    · rw [hd'] at hd
      simp at hd
    · exact hnodef ⟨d, hd', he, hf⟩

/-- Example [ifndr.basic]/4: `g` is odr-used but only declared. -/
def minimumOneDefExample : Program Decl :=
  twoUnitProgram id
    ([ { entity := 7, unit := 0, pos := 1 } ] : List Decl)
    [{ entity := 7, point := ⟨0, 2⟩ }]

#guard odrUsedWithoutDefinition minimumOneDefExample = true
#guard odrUsedWithoutDefinition { minimumOneDefExample with decls := [{ entity := 7, unit := 0, pos := 1, isDefinition := true }]} = false
#guard odrUsedWithoutDefinition { minimumOneDefExample with uses := [{ entity := 7, point := ⟨0, 2⟩, discarded := true }]} = false

/-! ## [basic.def.odr.injected.match] -/

/-- A declaration of a definable item ([basic.def.odr]/2). -/
structure DefinableDecl extends Decl where
  /-- Whether the definition is an injected declaration ([expr.const.reflect]). -/
  injected : Bool := false
  /-- Characteristic sequence of an injected declaration. -/
  characteristicSequence : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/2: two definitions of a definable item, one by injected
declaration `X`, match if the other is also an injected declaration with the
same characteristic sequence as `X`. -/
def injectedDefinitionsMatch (d₁ d₂ : DefinableDecl) : Bool :=
  d₂.injected && d₁.characteristicSequence == d₂.characteristicSequence

/-- [ifndr.basic]/5 [basic.def.odr.injected.match]: a definable item is
defined by an injected declaration in one translation unit and by a
non-matching definition in a different translation unit, and no diagnostic
is required because the item is not attached to a named module or neither
definition is reachable from the other. -/
def injectedMatchViolation (P : Program DefinableDecl) : Bool :=
  P.anyPair fun d₁ d₂ =>
    d₁.injected && d₁.isDefinition && d₂.isDefinition && P.diffUnits d₁ d₂ &&
      !injectedDefinitionsMatch d₁ d₂ && P.noDiagnosticCondition d₁ d₂

/-- [basic.def.odr.injected.match]: ill-formed, no diagnostic required. -/
def injectedMatchRule (P : Program DefinableDecl) : Requirement := noDiagRule (injectedMatchViolation P)

/-- Example [ifndr.basic]/6. -/
def injectedMatchExample : Program DefinableDecl :=
  twoUnitProgram DefinableDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, isDefinition := true, injected := true, characteristicSequence := ["struct", "S", "{}"] },
       { entity := 1, unit := 1, pos := 0, isDefinition := true } ] : List DefinableDecl)

#guard injectedMatchViolation injectedMatchExample = true
#guard injectedMatchViolation { injectedMatchExample with decls := [injectedMatchExample.decls[0]!, { injectedMatchExample.decls[1]! with injected := true, characteristicSequence := ["struct", "S", "{}"] }]} = false

/-! ## [basic.def.odr.maximum.one.def] -/

/-- A declaration of a definable item carrying the properties the
one-definition rule of [basic.def.odr]/5–7 needs. -/
structure OdrDecl extends DefinableDecl where
  /-- Whether the item is a function or a variable. -/
  functionOrVariable : Bool := true
  /-- `inline` ([dcl.inline]). -/
  inline : Bool := false
  /-- Whether the item is a template or a member of a template. -/
  templated : Bool := false
  /-- Token sequence of the definition ([basic.def.odr]/6). -/
  tokens : List String := []
  /-- Corresponding names in the definition and the entities they denote
  ([basic.def.odr]/6). -/
  names : List (String × Nat) := []
  /-- Entities of closure types defined within default arguments in the
  definition ([basic.def.odr]/7). -/
  closureTypes : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/5: a non-inline non-templated function or variable. -/
def nonInlineNonTemplatedFunctionOrVariable (d : OdrDecl) : Bool :=
  d.functionOrVariable && !d.inline && !d.templated

/-- [ifndr.basic]/7 [basic.def.odr.maximum.one.def]: a non-inline
non-templated function or variable has definitions in different translation
units, neither being an injected declaration, and no diagnostic is required. -/
def maximumOneDefViolation (P : Program OdrDecl) : Bool :=
  P.anyPair fun d₁ d₂ =>
    d₁.isDefinition && d₂.isDefinition && !d₁.injected && !d₂.injected &&
      nonInlineNonTemplatedFunctionOrVariable d₁ && nonInlineNonTemplatedFunctionOrVariable d₂ &&
      P.diffUnits d₁ d₂ && P.noDiagnosticCondition d₁ d₂

/-- [basic.def.odr.maximum.one.def]: ill-formed, no diagnostic required. -/
def maximumOneDefRule (P : Program OdrDecl) : Requirement := noDiagRule (maximumOneDefViolation P)

/-- Example [ifndr.basic]/8: three module units of `M`. -/
def maximumOneDefExample : Program OdrDecl :=
  Program.mkSimple
    [ { module := "M", isInterface := true, partition := some "A", endPos := 100 },
      { module := "M", isInterface := true, partition := some "B", endPos := 100 },
      { module := "M", isInterface := true, exports := ["A"], endPos := 100 } ] (fun d : OdrDecl => d.toDefinableDecl.toDecl)
    ([ { entity := 1, module := some "M", unit := 0, pos := 0, isDefinition := true, tokens := ["void", "f", "(", ")", "{", "}"] },
       { entity := 2, module := some "M", unit := 0, pos := 1, isDefinition := true, tokens := ["void", "g", "(", ")", "{", "}"] },
       { entity := 1, module := some "M", unit := 1, pos := 0, isDefinition := true, tokens := ["void", "f", "(", ")", "{", "}"] },
       { entity := 2, module := some "M", unit := 2, pos := 0 } ] : List OdrDecl)
    (imports := [(2, 0)])

#guard maximumOneDefViolation maximumOneDefExample = true
-- `#2` is reachable from the declaration of `g` in the primary interface unit
#guard maximumOneDefExample.reachableAt (maximumOneDefExample.decls[1]!) (maximumOneDefExample.decls[3]!) = true
#guard maximumOneDefExample.noDiagnosticCondition (maximumOneDefExample.decls[1]!) (maximumOneDefExample.decls[3]!) = false
-- even if that declaration were a definition, the ODR would require a diagnostic, not IFNDR
#guard maximumOneDefViolation { maximumOneDefExample with decls := [maximumOneDefExample.decls[0]!, maximumOneDefExample.decls[1]!, maximumOneDefExample.decls[2]!, { maximumOneDefExample.decls[3]! with isDefinition := true }]} = true
#guard maximumOneDefViolation { maximumOneDefExample with decls := [maximumOneDefExample.decls[1]!, { maximumOneDefExample.decls[3]! with isDefinition := true }]} = false
#guard maximumOneDefViolation { maximumOneDefExample with decls := [{ maximumOneDefExample.decls[0]! with inline := true }, maximumOneDefExample.decls[2]!]} = false

/-! ## [basic.def.odr.definition.matches] -/

/-- [basic.def.odr]/6–7: the requirements on definitions in different
translation units of a definable item that is not covered by
[basic.def.odr]/5: same token sequence (closures by the tokens of their
lambda-expression), corresponding names denote the same entity, closure types
in default arguments are the same. -/
def odrDefinitionsMatch (d₁ d₂ : OdrDecl) : Bool :=
  d₁.tokens == d₂.tokens && d₁.names == d₂.names && d₁.closureTypes == d₂.closureTypes

/-- [ifndr.basic]/9 [basic.def.odr.definition.matches]: a definable item
that is not a non-inline non-templated function or variable and is not defined
by an injected declaration has definitions in different translation units
that do not match, and no diagnostic is required. -/
def definitionMatchesViolation (P : Program OdrDecl) : Bool :=
  P.anyPair fun d₁ d₂ =>
    d₁.isDefinition && d₂.isDefinition && !d₁.injected && !d₂.injected &&
      !nonInlineNonTemplatedFunctionOrVariable d₁ && !nonInlineNonTemplatedFunctionOrVariable d₂ &&
      P.diffUnits d₁ d₂ && !odrDefinitionsMatch d₁ d₂ && P.noDiagnosticCondition d₁ d₂

/-- [basic.def.odr.definition.matches]: ill-formed, no diagnostic required. -/
def definitionMatchesRule (P : Program OdrDecl) : Requirement := noDiagRule (definitionMatchesViolation P)

/-- Example [ifndr.basic]/10: `f` matches; `g`, `h` and `j` do not. -/
def definitionMatchesExample : Program OdrDecl :=
  twoUnitProgram (fun d : OdrDecl => d.toDefinableDecl.toDecl)
    ([ { entity := 1, unit := 0, pos := 0, isDefinition := true, inline := true, tokens := ["inline", "void", "f", "(", ")", "{", "}"] },
       { entity := 2, unit := 0, pos := 1, isDefinition := true, inline := true, tokens := ["inline", "void", "g", "(", ")", "{", "}"] },
       { entity := 3, unit := 0, pos := 2, isDefinition := true, inline := true, tokens := ["inline", "void", "h", "(", "bool", "cond", ",", "void", "(", "*", "p", ")", "(", ")", "=", "[", "]", "{", "}", ")", "{", "if", "(", "cond", ")", "h", "(", "false", ")", ";", "}"], closureTypes := [11] },
       { entity := 4, unit := 0, pos := 3, isDefinition := true, inline := true, tokens := ["inline", "void", "j", "(", ")", "{", "++", "i", ";", "}"], names := [("i", 5)] },
       { entity := 1, unit := 1, pos := 0, isDefinition := true, inline := true, tokens := ["inline", "void", "f", "(", ")", "{", "}"] },
       { entity := 2, unit := 1, pos := 1, isDefinition := true, inline := true, tokens := ["inline", "void", "g", "(", ")", "{", ";", "}"] },
       { entity := 3, unit := 1, pos := 2, isDefinition := true, inline := true, tokens := ["inline", "void", "h", "(", "bool", "cond", ",", "void", "(", "*", "p", ")", "(", ")", "=", "[", "]", "{", "}", ")", "{", "if", "(", "cond", ")", "h", "(", "false", ")", ";", "}"], closureTypes := [12] },
       { entity := 4, unit := 1, pos := 3, isDefinition := true, inline := true, tokens := ["inline", "void", "j", "(", ")", "{", "++", "i", ";", "}"], names := [("i", 6)] } ] :
      List OdrDecl)

#guard definitionMatchesViolation definitionMatchesExample = true
#guard odrDefinitionsMatch (definitionMatchesExample.decls[0]!) (definitionMatchesExample.decls[4]!) = true
#guard odrDefinitionsMatch (definitionMatchesExample.decls[1]!) (definitionMatchesExample.decls[5]!) = false
#guard odrDefinitionsMatch (definitionMatchesExample.decls[2]!) (definitionMatchesExample.decls[6]!) = false
#guard odrDefinitionsMatch (definitionMatchesExample.decls[3]!) (definitionMatchesExample.decls[7]!) = false

/-! ## [basic.def.odr.unnamed.enum.same.type] -/

/-- An unnamed enumeration definition ([dcl.enum]). -/
structure EnumDef extends Decl where
  /-- The scope in which the definition appears. -/
  scope : Nat := 0
  /-- Name of the first enumerator. -/
  firstEnumerator : Option String := none
  /-- Typedef name for linkage purposes ([dcl.enum]/7). -/
  typedefNameForLinkage : Option String := none
  /-- Identity of the enumeration type. -/
  enumType : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.basic]/11 [basic.def.odr.unnamed.enum.same.type]: two unnamed
enumeration definitions in the same scope, with the same first enumerator
name, without typedef names for linkage purposes, that are both reachable
from some point yet denote different enumeration types. -/
def unnamedEnumSameTypeViolation (P : Program EnumDef) : Bool :=
  P.anyPair fun d₁ d₂ =>
    d₁.isDefinition && d₂.isDefinition && d₁.scope == d₂.scope && d₁.firstEnumerator.isSome &&
      d₁.firstEnumerator == d₂.firstEnumerator && d₁.typedefNameForLinkage.isNone &&
      d₂.typedefNameForLinkage.isNone && d₁.enumType ≠ d₂.enumType && P.commonReachable d₁ d₂

/-- [basic.def.odr.unnamed.enum.same.type]: ill-formed, no diagnostic
required. -/
def unnamedEnumSameTypeRule (P : Program EnumDef) : Requirement :=
  noDiagRule (unnamedEnumSameTypeViolation P)

/-- Example [ifndr.basic]/12: `"a.h"`, `"b.h"` and `"main.cpp"`. -/
def unnamedEnumExample : Program EnumDef :=
  Program.mkSimple [.plain 100, .plain 100, .plain 100] EnumDef.toDecl
    ([ { entity := 1, unit := 0, pos := 0, isDefinition := true, firstEnumerator := some "a", enumType := 1 },
       { entity := 2, unit := 1, pos := 0, isDefinition := true, firstEnumerator := some "a", enumType := 2 } ] :
      List EnumDef)
    (imports := [(2, 0), (2, 1)])

#guard unnamedEnumSameTypeViolation unnamedEnumExample = true
#guard unnamedEnumExample.commonReachable (unnamedEnumExample.decls[0]!) (unnamedEnumExample.decls[1]!) = true
#guard unnamedEnumSameTypeViolation { unnamedEnumExample with decls := [{ unnamedEnumExample.decls[0]! with typedefNameForLinkage := some "E" }, { unnamedEnumExample.decls[1]! with typedefNameForLinkage := some "E" }]} = false
#guard unnamedEnumSameTypeViolation { unnamedEnumExample with decls := [{ unnamedEnumExample.decls[0]! with firstEnumerator := some "z" }, unnamedEnumExample.decls[1]!]} = false
/-- The example without the imports of `"main.cpp"`: the definitions are never
both reachable from a point. -/
def unnamedEnumNoImports : Program EnumDef :=
  Program.mkSimple [.plain 100, .plain 100, .plain 100] EnumDef.toDecl unnamedEnumExample.decls

#guard unnamedEnumSameTypeViolation unnamedEnumNoImports = false

/-! ## [basic.contract.vastart.contract.predicate] -/

/-- Expression forms needed for [basic.contract.vastart.contract.predicate]. -/
inductive Expr where
  /-- Integer literal. -/
  | int (n : Int)
  /-- Boolean literal. -/
  | bool (b : Bool)
  /-- Name. -/
  | ref (name : String)
  /-- Function call. -/
  | call (callee : String) (args : List Expr)
  /-- Parenthesized expression. -/
  | paren (e : Expr)
  /-- Cast to a type. -/
  | cast (ty : String) (e : Expr)
  /-- Comma expression. -/
  | comma (e₁ e₂ : Expr)
  /-- Binary operator. -/
  | binop (op : String) (e₁ e₂ : Expr)
  deriving Repr, Inhabited

/-- Immediate subexpressions. -/
def Expr.subexpressions : Expr → List Expr
  | Expr.int _ | Expr.bool _ | Expr.ref _ => []
  | Expr.call _ args => args
  | Expr.paren e => [e]
  | Expr.cast _ e => [e]
  | Expr.comma e₁ e₂ => [e₁, e₂]
  | Expr.binop _ e₁ e₂ => [e₁, e₂]

/-- Whether an expression is an invocation of `va_start`. -/
def Expr.isVaStart : Expr → Bool
  | Expr.call "va_start" _ => true
  | _ => false

/- `anyVaStart`: whether some expression of a list invokes `va_start`.
`Expr.containsVaStart` ([ifndr.basic]/13 [basic.contract.vastart.contract.predicate]):
whether an invocation of `va_start` is a (proper or improper) subexpression of
`predicate`. -/
mutual
def anyVaStart : List Expr → Bool
  | [] => false
  | e :: es => Expr.containsVaStart e || anyVaStart es

def Expr.containsVaStart : Expr → Bool
  | Expr.call "va_start" _ => true
  | Expr.call _ args => anyVaStart args
  | Expr.paren e => Expr.containsVaStart e
  | Expr.cast _ e => Expr.containsVaStart e
  | Expr.comma e₁ e₂ => Expr.containsVaStart e₁ || Expr.containsVaStart e₂
  | Expr.binop _ e₁ e₂ => Expr.containsVaStart e₁ || Expr.containsVaStart e₂
  | Expr.int _ | Expr.bool _ | Expr.ref _ => false
end

/-- [basic.contract.vastart.contract.predicate]: the predicate of a contract
assertion in the program invokes `va_start`. -/
def vastartPredicateViolation (predicates : List Expr) : Bool :=
  predicates.any Expr.containsVaStart

/-- [basic.contract.vastart.contract.predicate]: ill-formed, no diagnostic
required. -/
def vastartPredicateRule (predicates : List Expr) : Requirement :=
  noDiagRule (vastartPredicateViolation predicates)

/-- `anyVaStart` holds exactly when some expression of the list contains an
invocation of `va_start`. -/
theorem anyVaStart_iff (l : List Expr) :
    anyVaStart l = true ↔ ∃ s ∈ l, s.containsVaStart = true := by
  induction l with
  | nil => simp [anyVaStart]
  | cons e es ih =>
    constructor
    · intro h
      simp only [anyVaStart, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨e, by simp, h⟩
      · rcases ih.mp h with ⟨s, hs, h⟩
        exact ⟨s, List.mem_cons_of_mem _ hs, h⟩
    · rintro ⟨s, hs, h⟩
      simp only [anyVaStart, Bool.or_eq_true]
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl h
      · exact Or.inr (ih.mpr ⟨s, hs, h⟩)

/-- `containsVaStart` holds exactly when the expression invokes `va_start`
itself or one of its immediate subexpressions contains one. -/
theorem Expr.containsVaStart_iff (e : Expr) :
    e.containsVaStart = true ↔ e.isVaStart = true ∨ ∃ s ∈ e.subexpressions, s.containsVaStart = true := by
  cases e with
  | int _ | bool _ | ref _ => simp [Expr.containsVaStart, Expr.isVaStart, Expr.subexpressions]
  | call callee args =>
    by_cases hc : callee = "va_start"
    · subst hc
      simp [Expr.containsVaStart, Expr.isVaStart, Expr.subexpressions]
    · have hv : (Expr.call callee args).isVaStart = false := by simp [Expr.isVaStart, hc]
      have hc' : Expr.containsVaStart (Expr.call callee args) = anyVaStart args := by
        simp [Expr.containsVaStart, hc]
      rw [hv]
      simp only [Bool.false_eq_true, Bool.false_or, false_or, hc', Expr.subexpressions, hc]
      exact anyVaStart_iff args
  | paren e | cast _ e =>
    simp [Expr.containsVaStart, Expr.isVaStart, Expr.subexpressions]
  | comma e₁ e₂ | binop _ e₁ e₂ =>
    simp [Expr.containsVaStart, Expr.isVaStart, Expr.subexpressions]

/-- Example [ifndr.basic]/14. -/
def vastartExamplePredicate : Expr :=
  Expr.paren (Expr.comma (Expr.call "va_start" [Expr.cast "decltype(args)" (Expr.ref "args")]) (Expr.bool true))

#guard vastartExamplePredicate.containsVaStart = true
#guard vastartPredicateViolation [vastartExamplePredicate] = true
#guard (Expr.binop ">" (Expr.ref "x") (Expr.int 0)).containsVaStart = false
#guard (Expr.call "f" [Expr.ref "va_start"]).containsVaStart = false
#guard (Expr.call "f" [vastartExamplePredicate]).containsVaStart = true

/-! ## [basic.contract.handler.replacing.nonreplaceable] -/

/-- Language linkage ([dcl.link]). -/
inductive LangLinkage where
  | c | cpp | none
  deriving Repr, DecidableEq, Inhabited

/-- A declaration of a function that could be a replacement function
([dcl.fct.def.replace]). -/
structure ReplacementDecl extends Decl where
  name : String := ""
  inline : Bool := false
  languageLinkage : LangLinkage := .cpp
  returnType : String := "void"
  parameterTypes : List String := []
  /-- `noexcept` specifier, if any: whether the exception specification is
  (potentially) throwing. -/
  noexcept : Option Bool := none
  deriving Repr, DecidableEq, Inhabited

/-- The implementation-defined part of [basic.contract.handler]: whether the
contract-violation handler is replaceable. -/
structure ContractHandlerImpl where
  replaceable : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Whether a declaration is a declaration of the contract-violation
handler (`handle_contract_violation`, [dcl.fct.def.replace], [contracts.syn]). -/
def isContractViolationHandlerDecl (d : ReplacementDecl) : Bool :=
  d.name == "handle_contract_violation"

/-- [ifndr.basic]/15 [basic.contract.handler.replacing.nonreplaceable]: on a
platform where the contract-violation handler is not replaceable, a
declaration that could be such a replacement function. -/
def nonreplaceableHandlerViolation (I : ContractHandlerImpl) (P : Program ReplacementDecl) : Bool :=
  !I.replaceable && P.decls.any isContractViolationHandlerDecl

/-- [basic.contract.handler.replacing.nonreplaceable]: ill-formed, no
diagnostic required. -/
def nonreplaceableHandlerRule (I : ContractHandlerImpl) (P : Program ReplacementDecl) : Requirement :=
  noDiagRule (nonreplaceableHandlerViolation I P)

/-- Example [ifndr.basic]/16. -/
def nonreplaceableHandlerExample : Program ReplacementDecl :=
  twoUnitProgram ReplacementDecl.toDecl
    ([ { name := "handle_contract_violation", unit := 0, pos := 0, parameterTypes := ["const contract_violation&"] } ] :
      List ReplacementDecl)

#guard nonreplaceableHandlerViolation { replaceable := false } nonreplaceableHandlerExample = true
#guard nonreplaceableHandlerViolation { replaceable := true } nonreplaceableHandlerExample = false

/-! ## [class.member.lookup.name.refers.diff.decl] -/

/-- A member of a class, as seen by name lookup ([class.member.lookup]). -/
structure Member where
  /-- Name. -/
  name : String := ""
  /-- Position of the member's declaration within the class body. -/
  pos : Nat := 0
  /-- Entity the member denotes. -/
  entity : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Result of a member lookup: a member of the class itself or a member
found in a base class. -/
inductive LookupResult where
  /-- A member of the class itself. -/
  | own (m : Member)
  /-- A member inherited from a base class. -/
  | inherited (entity : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [class.member.lookup]/2: the result of searching for name `N` in class
`S` at position `p` of its body. Only members declared prior to `p` are
found; if none is, the name is looked up in the bases. In a complete-class
context every member is considered declared. -/
def memberLookup (members : List Member) (bases : List Member) (complete : Bool) (p : Nat) (N : String) :
    Option LookupResult :=
  match members.find? (fun m => m.name == N && (complete || m.pos ≤ p)) with
  | some m => some (.own m)
  | none => (bases.find? fun m => m.name == N).map fun m => .inherited m.entity

/-- [ifndr.basic]/17 [class.member.lookup.name.refers.diff.decl]: a name `N`
used in class `S` at position `p` refers to a different declaration when
resolved in its context than when re-evaluated in the completed scope of
`S`. -/
def memberLookupDiffers (members : List Member) (bases : List Member) (uses : List (String × Nat)) : Bool :=
  uses.any fun (N, p) =>
    memberLookup members bases false p N != memberLookup members bases true p N

/-- [class.member.lookup.name.refers.diff.decl]: ill-formed, no diagnostic
required. -/
def memberLookupRule (members : List Member) (bases : List Member) (uses : List (String × Nat)) : Requirement :=
  noDiagRule (memberLookupDiffers members bases uses)

/-- Example [ifndr.basic]/18, first part: `bar::foo` hides `struct foo`. -/
def barMembers : List Member :=
  [{ name := "m_foo", pos := 0, entity := 1 }, { name := "foo", pos := 2, entity := 2 }]

/-- `struct foo` is visible outside `bar`. -/
def fooOutside : List Member := [{ name := "foo", pos := 0, entity := 3 }]

#guard memberLookup barMembers fooOutside false 0 "foo" = some (.inherited 3)
#guard memberLookup barMembers fooOutside true 0 "foo" = some (.own { name := "foo", pos := 2, entity := 2 })
#guard memberLookupDiffers barMembers fooOutside [("foo", 0), ("foo", 1), ("m_foo", 3)] = true
#guard memberLookupDiffers barMembers fooOutside [("foo", 3)] = false

/-- Example [ifndr.basic]/18, second part: `D::f` declared after its use. -/
def dMembers : List Member := [{ name := "g", pos := 0, entity := 1 }, { name := "f", pos := 2, entity := 2 }]
/-- `B::f`, introduced by `using B::f`. -/
def bMembers : List Member := [{ name := "f", pos := 0, entity := 3 }]

#guard memberLookup dMembers bMembers false 1 "f" = some (.inherited 3)
#guard memberLookup dMembers bMembers true 1 "f" = some (.own { name := "f", pos := 2, entity := 2 })
#guard memberLookupDiffers dMembers bMembers [("f", 1)] = true

end CppStd.Ifndr.Part01

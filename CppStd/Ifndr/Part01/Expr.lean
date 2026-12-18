import CppStd.Ifndr.Part01.Model

/-! # [ifndr.expr]: Expressions -/

namespace CppStd.Ifndr.Part01

/-! ## [expr.prim.req.always.sub.fail] -/

/-- A `requirement` ([expr.prim.req]) whose validity, for a given template
argument, is decided by substitution. -/
structure TemplateRequirement (A : Type) where
  /-- Whether substituting the template argument yields a valid type or
  expression; `false` is a substitution failure. -/
  valid : A → Bool

/-- The type of `new decltype((void)T{})` ([expr.new]/1): `(void)T{}` is a
`void` expression for every `T`. -/
def newVoidExprType (T : CppType) : CppType := .fundamental .void

/-- [expr.new]/1: the allocated type shall be a complete object type; it
shall not be `void`. -/
def newIsValid (T : CppType) : Bool := !(newVoidExprType T).isVoid

/-- The `requires`-clause requirement of the example. -/
def newVoidRequirement : TemplateRequirement CppType := ⟨newIsValid⟩

/-- [ifndr.expr]/1 [expr.prim.req.always.sub.fail]: the substitution of
template arguments into a requirement would always result in a substitution
failure. -/
def alwaysSubstitutionFailure {A : Type} (r : TemplateRequirement A) : Prop := ∀ a, r.valid a = false

def exprPrimReqViolation {A : Type} (reqs : List (TemplateRequirement A)) : Prop :=
  ∃ r ∈ reqs, alwaysSubstitutionFailure r

/-- [expr.prim.req.always.sub.fail]: ill-formed; no diagnostic required. -/
def exprPrimReqRule {A : Type} (reqs : List (TemplateRequirement A)) : Requirement :=
  noDiagRuleP (exprPrimReqViolation reqs)

/-- Example [ifndr.expr]/2: the requirement always fails. -/
example : alwaysSubstitutionFailure newVoidRequirement := by
  intro T
  simp [newVoidRequirement, newIsValid, newVoidExprType, CppType.isVoid]

/-- Example [ifndr.expr]/2. -/
example : exprPrimReqViolation [newVoidRequirement] :=
  ⟨newVoidRequirement, List.mem_singleton.2 rfl, by intro T; simp [newVoidRequirement, newIsValid, newVoidExprType, CppType.isVoid]⟩

/-- A requirement that holds for `int` does not always fail. -/
example : ¬ alwaysSubstitutionFailure (⟨fun _ => true⟩ : TemplateRequirement CppType) := by
  intro h
  have := h (.fundamental .int)
  simp at this

/-! ## [expr.const.const.immediate.var.def] -/

/-- A declaration of a variable that declares or refers to an immediate
object ([expr.const]). -/
structure ImmediateDecl extends Decl where
  /-- Whether the variable is an immediate object (or refers to one). -/
  immediate : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- An odr-use with its context. -/
structure ContextUse extends Use where
  /-- Whether the use appears in an immediate function context. -/
  immediateContext : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.expr]/3–4 [expr.const.const.immediate.var.def]: an immediate
variable is odr-used outside an immediate function context, the odr-use is
not reachable from the defining declaration of the variable, and the defining
declaration is not reachable from the odr-use. -/
def immediateVarViolation (P : Program ImmediateDecl) (uses : List ContextUse) : Bool :=
  uses.any fun u =>
    !u.immediateContext &&
      P.decls.any fun d =>
        d.immediate && d.isDefinition && (P.toDecl d).entity == u.entity &&
          !P.reachPoint (P.toDecl d).point u.point && !P.reachPoint u.point (P.toDecl d).point

/-- [expr.const.const.immediate.var.def]: ill-formed; no diagnostic
required. -/
def immediateVarRule (P : Program ImmediateDecl) (uses : List ContextUse) : Requirement :=
  noDiagRule (immediateVarViolation P uses)

/-- Example [ifndr.expr]/4: `s` is defined in translation unit 1 and
odr-used in translation unit 2. -/
def immediateVarExample : Program ImmediateDecl :=
  twoUnitProgram ImmediateDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, isDefinition := true, immediate := true } ] : List ImmediateDecl)

#guard immediateVarViolation immediateVarExample [{ entity := 1, point := ⟨1, 1⟩ }] = true
#guard immediateVarViolation immediateVarExample [{ entity := 1, point := ⟨1, 1⟩, immediateContext := true }] = false
#guard immediateVarViolation immediateVarExample [{ entity := 1, point := ⟨0, 1⟩ }] = false
#guard immediateVarViolation immediateVarExample [{ entity := 1, point := ⟨1, 1⟩, discarded := true }] = true

end CppStd.Ifndr.Part01

import CppStd.Expressions.Part05.Const.Core

/-!
# [expr.const.reflect] Reflection
-/

namespace CppStd.Expressions.Part05

/-- Entities are identified by natural numbers. -/
abbrev Entity := Nat

/-- A value in a characteristic sequence (e.g. a reflection or an integer). -/
abbrev CharValue := Nat

/-- Program points, in translation-unit order. -/
abbrev Point := Nat

/-- [expr.const.reflect]/1: an injected declaration has an associated
synthesized point, which follows the last non-synthesized program point in
the translation unit containing that declaration, and an associated
characteristic sequence of values. -/
structure InjectedDeclaration where
  /-- The entity defined. -/
  entity : Entity
  /-- The translation unit containing the declaration. -/
  translationUnit : Nat
  /-- The last non-synthesized program point in that translation unit; the
  synthesized point follows it. -/
  lastNonSynthesizedPoint : Point
  /-- The characteristic sequence. -/
  characteristic : List CharValue
  deriving Repr, DecidableEq, Inhabited

/-- The synthesized point associated with an injected declaration. -/
def InjectedDeclaration.synthesizedPoint (d : InjectedDeclaration) : Point :=
  d.lastNonSynthesizedPoint + 1

/-- [expr.const.reflect]/1 note: special rules concerning reachability apply
to synthesized points ([module.reach]); the program is ill-formed if
injected declarations with different characteristic sequences define the
same entity in different translation units ([basic.def.odr]). -/
def odrConsistent (decls : List InjectedDeclaration) : Bool :=
  decls.all fun d₁ => decls.all fun d₂ =>
    !(d₁.entity == d₂.entity && d₁.translationUnit != d₂.translationUnit) || d₁.characteristic == d₂.characteristic

/-- The requirement from [expr.const.reflect]/1: violation is ill-formed. -/
def odrRequirement (decls : List InjectedDeclaration) : Requirement :=
  ⟨odrConsistent decls = true, .illFormed⟩

/-- Same entity, same characteristic sequence, different translation units: OK. -/
example : (odrRequirement [⟨0, 0, 10, [1, 2]⟩, ⟨0, 1, 20, [1, 2]⟩]).holds := by
  unfold odrRequirement odrConsistent
  decide
/-- Same entity, different characteristic sequences: ill-formed. -/
example : ¬(odrRequirement [⟨0, 0, 10, [1, 2]⟩, ⟨0, 1, 20, [1, 3]⟩]).holds := by
  unfold odrRequirement odrConsistent
  decide
/-- Same translation unit: the ODR rule does not apply here. -/
example : (odrRequirement [⟨0, 0, 10, [1]⟩, ⟨0, 0, 11, [2]⟩]).holds := by
  unfold odrRequirement odrConsistent
  decide

/-- Names beginning with an underscore followed by another underscore or an
uppercase letter are reserved to the implementation ([lex.name]). -/
def isReservedName (n : String) : Bool :=
  match n.toList with
  | '_' :: '_' :: _ => true
  | '_' :: c :: _ => 'A' ≤ c && c ≤ 'Z'
  | _ => false

/-- `_A` and `__x` are reserved; `_x` and `x` are not. -/
example : isReservedName "_A" = true := by decide
example : isReservedName "__x" = true := by decide
example : isReservedName "_x" = false := by decide
example : isReservedName "x" = false := by decide

/-- [expr.const.reflect]/2: a member of an entity defined by an injected
declaration shall not have a name reserved to the implementation; no
diagnostic is required. -/
def reservedNameRequirement' (memberNames : List String) : Requirement :=
  ⟨!(memberNames.any isReservedName) = true, .illFormedNDR⟩

/-- A violation of [expr.const.reflect]/2 is ill-formed, no diagnostic
required. -/
example : (reservedNameRequirement' ["x", "__impl_detail"]).onViolation = .illFormedNDR := by decide

/-- Scopes, modelled as sets of program points they enclose; a scope is
identified by a natural number. -/
abbrev ScopeId := Nat

/-- [expr.const.reflect]/3: let `C` be a consteval-block-declaration whose
evaluation produces an injected declaration for an entity `E`. The program
is ill-formed if `C` is enclosed by a scope associated with `E`, or if,
letting `P` be a point whose immediate scope is that to which `E` belongs,
there is a function parameter scope or class scope that encloses exactly one
of `C` or `P`. -/
structure InjectionContext where
  /-- Scope associated with the entity `E`. -/
  scopeOfE : ScopeId
  /-- Scopes enclosing the consteval block `C`. -/
  enclosingC : List ScopeId
  /-- Scopes enclosing the point `P`. -/
  enclosingP : List ScopeId
  /-- Function parameter scopes and class scopes. -/
  fnOrClassScopes : List ScopeId
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.reflect]/3: whether the injection is well-formed. -/
def injectionWellFormed (ctx : InjectionContext) : Bool :=
  !(ctx.scopeOfE ∈ ctx.enclosingC) &&
    !(ctx.fnOrClassScopes.any fun s => (s ∈ ctx.enclosingC) != (s ∈ ctx.enclosingP))

/-- The requirement: violation is ill-formed. -/
def injectionRequirement (ctx : InjectionContext) : Requirement :=
  ⟨injectionWellFormed ctx = true, .illFormed⟩

/-- [expr.const.reflect]/4 example: `S0`'s consteval block is enclosed by
the scope of `S0` — error. -/
example : ¬(injectionRequirement ⟨0, [0], [99], [0]⟩).holds := by
  unfold injectionRequirement injectionWellFormed
  decide

/-- `struct S1; consteval { ... }` at namespace scope: OK. -/
example : (injectionRequirement ⟨5, [99], [99], []⟩).holds := by
  unfold injectionRequirement injectionWellFormed
  decide

/-- `tfn2<^^S3>()`: the function parameter scope of `tfn2` encloses the
consteval block but not `S3` — error. -/
example : ¬(injectionRequirement ⟨5, [99, 7], [99], [7]⟩).holds := by
  unfold injectionRequirement injectionWellFormed
  decide

/-- `TCls<void>::sfn()`: the requires-clause lambda encloses the consteval
block but not `S4` — error. -/
example : ¬(injectionRequirement ⟨5, [99, 3, 7], [99, 3], [7]⟩).holds := by
  unfold injectionRequirement injectionWellFormed
  decide

/-- Nested consteval blocks: block #2 defining `S8` inside block #1 which
encloses both — OK. -/
example : (injectionRequirement ⟨8, [99, 1, 2], [99, 1, 2], [1, 2]⟩).holds := by
  unfold injectionRequirement injectionWellFormed
  decide

/-! ## Point of evaluation and evaluation context ([expr.const.reflect]/5) -/

/-- [expr.const.reflect]/5: the point of evaluation of `E` during an
evaluation `V` of `E` as a core constant expression. -/
inductive PointOfEvaluation where
  /-- `E` is a potentially-evaluated subexpression of a default member
  initializer `I` evaluated as an immediate subexpression of a (possibly
  aggregate) initialization: the point of evaluation of that
  initialization. -/
  | defaultMemberInitializer (initPoint : Point)
  /-- `E` is a potentially-evaluated subexpression of a default argument `A`
  evaluated as an immediate subexpression of a function call: the point of
  evaluation of that function call. -/
  | defaultArgument (callPoint : Point)
  /-- Otherwise: the point at which `E` appears. -/
  | appearsAt (p : Point)
  deriving Repr, DecidableEq, Inhabited

/-- The program point. -/
def PointOfEvaluation.point : PointOfEvaluation → Point
  | .defaultMemberInitializer p => p
  | .defaultArgument p => p
  | .appearsAt p => p

/-- An immediate invocation in a default member initializer used by an
aggregate initialization at point `P` has point of evaluation `P`. -/
example : (PointOfEvaluation.defaultMemberInitializer 42).point = 42 := by decide

/-- [expr.const.reflect]/5: during an evaluation `V` of `E` as a core
constant expression, the evaluation context of an evaluation `X` during `V`
is the set `C` of program points: if `X` occurs during the evaluation `Y`
of a manifestly constant-evaluated expression where `Y` occurs during `V`,
`C` is the evaluation context of `X` during `Y`; otherwise `C` contains the
point of evaluation of `E` during `V` and each synthesized point in the
instantiation context thereof, and each synthesized point corresponding to
an injected declaration produced by any evaluation executed during `V` that
is sequenced before `X`. -/
def evaluationContext (inManifestlyConstantEvaluated : Option (List Point))
    (pointOfE : Point) (synthesizedOfInstantiationContext : List Point)
    (injectedBeforeX : List Point) : List Point :=
  match inManifestlyConstantEvaluated with
  | some C => C
  | none => pointOfE :: synthesizedOfInstantiationContext ++ injectedBeforeX

/-- Outside a manifestly constant-evaluated expression the context contains
the point of evaluation and the synthesized points of injected declarations
produced before `X`. -/
example : evaluationContext none 10 [1] [50] = [10, 1, 50] := by decide
/-- Nothing produced before `X`: no synthesized point. -/
example : evaluationContext none 10 [] [] = [10] := by decide
/-- Inside a manifestly constant-evaluated expression `Y`, the context is
that of `Y`. -/
example : evaluationContext (some [77]) 10 [1] [50] = [77] := by decide

/-- [expr.const.reflect]/5 example: during each evaluation of
`std::meta::is_complete_type(^^S)` at #1, executed during the evaluation of
`f(1) != 2`, the evaluation context contains `Q` but not the synthesized
point associated with the injected declaration of `S`; the synthesized point
is in the evaluation context of the call at #2 during the evaluation of
`f(0)`. -/
def qPoint : Point := 100
def synthesizedPointOfS : Point := 200

/-- At #1, the definition of `S` has not yet been produced: not in context. -/
example : ¬(synthesizedPointOfS ∈ evaluationContext none qPoint [] []) := by decide
/-- At #2, during `f(0)`, the injected declaration was produced before #2. -/
example : synthesizedPointOfS ∈ evaluationContext none qPoint [] [synthesizedPointOfS] := by decide

/-- [expr.const.reflect]/5 note: the evaluation context determines the
behavior of certain functions used for reflection ([meta.reflection]). -/
def isCompleteTypeDependsOnContext (ctx : List Point) : Bool := synthesizedPointOfS ∈ ctx

example : isCompleteTypeDependsOnContext (evaluationContext none qPoint [] []) = false := by decide
example : isCompleteTypeDependsOnContext (evaluationContext none qPoint [] [synthesizedPointOfS]) = true := by
  decide

end CppStd.Expressions.Part05

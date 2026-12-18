/-
Copyright (c) 2026, Elijah GRACIOUS
SPDX-License-Identifier: CC-BY-NC-SA-4.0
-/
/-
# [meta.reflection.scope] ([meta.reflection.scope])

Source: working draft, [meta.reflection.scope], paragraphs 1–16.

| pnum | content | captured by |
|------|---------|-------------|
| 1 | functions retrieve where they are invoked | module docstring |
| 2 | none is an addressable function ([namespace.std]) | `Program.currentFunction_isEntity` |
| 3 | `eval-point(P)` | `Point.evalPoint` |
| 4 | `ctx-scope(S)` | `Scope.ctxScope` |
| 5 | `CURRENT-SCOPE(P)` | `Point.currentScope` |
| 6–9 | `current_function` | `Program.currentFunction` |
| 10–13 | `current_class` | `Program.currentClass` |
| 14–16 | `current_namespace` | `Program.currentNamespace` |
| 21 | value-dependence of all three | `Point.valueDependent` |

(The working draft numbers these paragraphs continuously within the
subclause; the table gives the content of each.)

-/

import CppStd.Meta.Part03.Names

namespace CppStd.Meta.Part03

/-! ## `eval-point` -/

/-- The innermost scope enclosing `s` that is not a block scope. -/
def Scope.innermostNonBlockScope (s : Scope) : Scope :=
  match s.innermostNonBlockScope? with
  | some t => t
  | none => s

/-- Whether every scope intervening between `p` and the function parameter
scope of `d` is a block scope or a function parameter scope or lambda scope
introduced by a `consteval-block-declaration`. -/
def Scope.interveningConstevalScopes : Scope → Bool
  | .block p | .constevalBlock p => p.interveningConstevalScopes
  | .function _ _ (.constevalBlock _) | .lambda _ _ _ (.constevalBlock _) => true
  | _ => false

/-- The outermost enclosing `consteval-block-declaration` scope of `s`:
the outermost enclosing scope introducing a `consteval-block-declaration`
such that all intervening scopes are block, function parameter or lambda scopes
(the scope inhabited by that declaration); `s` itself if there is none. -/
def Scope.outermostConstevalBlock (outer : Scope) : Scope → Scope
  | .constevalBlock q => outermostConstevalBlock q q
  | .block q | .function _ _ q | .lambda _ _ _ q => outermostConstevalBlock outer q
  | _ => outer

/-- The innermost enclosing scope that is not a template parameter scope. -/
def Scope.skipTemplateParamScopes : Scope → Scope
  | .templateParam q => skipTemplateParamScopes q
  | s => s

/-- [meta.reflection.scope]/3: `eval-point(P)`, the program point whose
context an invocation at `P` uses:

* a default member initializer: the point of the aggregate initialization
  using it, a point whose immediate scope is the class scope of the class
  whose member it initializes (inherited constructor), or a point whose
  immediate scope is the function parameter scope of the constructor
  definition using it;
* a default argument: the point of the invocation using the default argument;
* before the locus of, or within the trailing requires-clause of, a
  declaration whose function parameter scope is the immediate scope: a point
  whose immediate scope is the innermost enclosing scope that is not a
  template parameter scope;
* within the trailing return type or requires-clause of a lambda: the point
  of the lambda's introducer;
* within a `consteval-block-declaration`: a point whose immediate scope is
  the scope inhabited by the outermost enclosing `consteval-block-declaration`;
* otherwise `P` itself. -/
def Point.evalPoint (p : Point) : Point :=
  match p.use with
  | .inDefaultMemberInitializer (.aggregateInitialization site) => site
  | .inDefaultMemberInitializer (.inheritedConstructor cls) =>
      p.inScope (.class_ cls false p.scope)
  | .inDefaultMemberInitializer (.constructorDefinition fn) =>
      p.inScope (.function fn false p.scope)
  | .inDefaultArgument site => site
  | .inDeclaration _ =>
      p.inScope (p.scope.skipTemplateParamScopes).innermostNonBlockScope
  | .inLambda introducer _ => introducer
  | .inConstevalBlock =>
      p.inScope (Scope.outermostConstevalBlock p.scope p.scope).innermostNonBlockScope
  | .plain => p


/-- [meta.reflection.scope]/3: if no special case applies, `eval-point(P)` is `P`. -/
theorem Point.evalPoint_plain (p : Point) (h : p.use = .plain) : p.evalPoint = p := by
  simp only [Point.evalPoint, h]

/-- [meta.reflection.scope]/3: within a default argument, `eval-point(P)` is the
point of the invocation using the default argument. -/
theorem Point.evalPoint_defaultArgument (p : Point) (site : Point)
    (h : p.use = .inDefaultArgument site) : p.evalPoint = site := by
  simp only [Point.evalPoint, h]

/-- [meta.reflection.scope]/3: within the trailing return type or
requires-clause of a lambda, `eval-point(P)` is the point of the introducer. -/
theorem Point.evalPoint_lambda (p : Point) (introducer : Point) (b : Bool)
    (h : p.use = .inLambda introducer b) : p.evalPoint = introducer := by
  simp only [Point.evalPoint, h]

/-- [meta.reflection.scope]/3: within a default member initializer used by an
aggregate initialization, `eval-point(P)` is the point of that initialization. -/
theorem Point.evalPoint_aggregate (p : Point) (site : Point)
    (h : p.use = .inDefaultMemberInitializer (.aggregateInitialization site)) :
    p.evalPoint = site := by
  simp only [Point.evalPoint, h]

/-- [meta.reflection.scope]/3: a point produced by `eval-point` has the same
facts about the evaluation context (complete types, reachable declarations) as
the original point, unless it is a wholly different point. -/
theorem Point.evalPoint_inScope_facts (p : Point) (fn : EntityId)
    (h : p.use = .inDefaultMemberInitializer (.constructorDefinition fn)) :
    (p.evalPoint).complete = p.complete ∧ (p.evalPoint).reachableDecls = p.reachableDecls ∧
      (p.evalPoint).reachableEntities = p.reachableEntities := by
  cases p with
  | mk scope use c e d r =>
      simp only [Point.evalPoint, h, Point.inScope]
      refine ⟨rfl, rfl, rfl⟩

/-! ## `ctx-scope` and `CURRENT-SCOPE` -/

/-- [meta.reflection.scope]/4: `ctx-scope(S)`:

* a class scope or namespace scope: `S`;
* a function parameter scope introduced by the declaration of a function: `S`;
* a lambda scope: the function parameter scope of the call operator of the
  closure type;
* otherwise `ctx-scope(S')` where `S'` is the parent scope of `S`. -/
def Scope.ctxScope : Scope → Scope
  | .global => .global
  | .namespace id p => .namespace id p
  | .class_ id t p => .class_ id t p
  | .function id t p => .function id t p
  | .lambda _ callOp _ p => .function callOp false p
  | .block p | .constevalBlock p | .templateParam p => ctxScope p

/-- [meta.reflection.scope]/5: `CURRENT-SCOPE(P)`, a reflection of the function,
class or namespace whose corresponding scope is `ctx-scope` of the immediate
scope of `eval-point(P)`; `none` if that scope corresponds to no entity, in
which case the functions of this subclause throw `meta::exception`. -/
def Point.currentScope? (p : Point) : Option Reflection :=
  match p.evalPoint.scope.ctxScope.entity? with
  | some id => some (.entity id)
  | none => none

/-- [meta.reflection.scope]/4: `ctx-scope` of a class or namespace scope is the
scope itself. -/
theorem Scope.ctxScope_class (id : EntityId) (t : Bool) (p : Scope) :
    ctxScope (.class_ id t p) = .class_ id t p := by simp only [Scope.ctxScope]

theorem Scope.ctxScope_namespace (id : EntityId) (p : Scope) :
    ctxScope (.namespace id p) = .namespace id p := rfl

/-- [meta.reflection.scope]/4: `ctx-scope` of a lambda scope is the function
parameter scope of the call operator. -/
theorem Scope.ctxScope_lambda (closure callOp : EntityId) (i : Point) (p : Scope) :
    ctxScope (.lambda closure callOp i p) = .function callOp false p := rfl

/-- [meta.reflection.scope]/4: `ctx-scope` of the global namespace is itself. -/
theorem Scope.ctxScope_global : ctxScope .global = .global := rfl

/-- [meta.reflection.scope]/4: `ctx-scope` of a block or template parameter
scope is `ctx-scope` of its parent. -/
theorem Scope.ctxScope_block (p : Scope) : ctxScope (.block p) = ctxScope p := rfl

theorem Scope.ctxScope_templateParam (p : Scope) : ctxScope (.templateParam p) = ctxScope p := rfl

/-- [meta.reflection.scope]/5: `CURRENT-SCOPE(P)` of a point in the function
parameter scope of a function is that function. -/
theorem Point.currentScope?_function (p : Point) (fn : EntityId) (t : Bool) (s : Scope)
    (h : p.evalPoint.scope = .function fn t s) : p.currentScope? = some (.entity fn) := by
  simp only [Point.currentScope?, h, Scope.ctxScope, Scope.entity?]

/-- [meta.reflection.scope]/5: `CURRENT-SCOPE(P)` of a point in a class scope is
that class. -/
theorem Point.currentScope?_class (p : Point) (cls : EntityId) (t : Bool) (s : Scope)
    (h : p.evalPoint.scope = .class_ cls t s) : p.currentScope? = some (.entity cls) := by
  simp only [Point.currentScope?, h, Scope.ctxScope, Scope.entity?]

/-! ## `current_function`, `current_class`, `current_namespace` -/

/-- [meta.reflection.scope]/6,10,14: an invocation at `p` is value-dependent if
`eval-point(p)` is enclosed by a scope corresponding to a templated entity. -/
def Point.valueDependent (p : Point) : Bool := p.evalPoint.scope.inTemplatedEntity

/-- [meta.reflection.scope]/6–10: `current_function()` returns
`CURRENT-SCOPE(P)` and throws `meta::exception` unless it represents a function. -/
def Program.currentFunction (P : Program) (p : Point) : Option Reflection :=
  match p.currentScope? with
  | some S => if P.isFunction S then some S else none
  | none => none

/-- Whether `r` represents a class or union type ([basic.compound]). -/
def Program.isClass (P : Program) (r : Reflection) : Bool :=
  match P.dealiasedType? r with
  | some (.mk _ (.class_ _)) => true
  | _ => false

/-- Whether `r` represents a non-static member function ([class.mfct]). -/
def Program.isMemberFunction (P : Program) (r : Reflection) : Bool :=
  match P.representedEntity? r with
  | some (.function f) => !f.isStaticMember
  | _ => false

/-- [meta.reflection.scope]/11–15: `current_class()` returns `CURRENT-SCOPE(P)` if
it represents a class, otherwise `parent_of(CURRENT-SCOPE(P))`; it throws
`meta::exception` unless `CURRENT-SCOPE(P)` represents a class or a member
function. -/
def Program.currentClass (P : Program) (p : Point) : Option Reflection :=
  match p.currentScope? with
  | some S =>
      if P.isClass S then some S
      else if P.isMemberFunction S then P.parentOf S
      else none
  | none => none

/-- The innermost enclosing namespace of a scope, or the global namespace. -/
def Scope.innermostNamespace? : Scope → Option EntityId
  | .namespace id _ => some id
  | .global => none
  | .class_ _ _ p | .function _ _ p | .lambda _ _ _ p | .constevalBlock p | .block p
  | .templateParam p => p.innermostNamespace?

/-- [meta.reflection.scope]/16–20: `current_namespace()` returns `CURRENT-SCOPE(P)`
if it represents a namespace, otherwise a reflection of the nearest enclosing
namespace of the entity represented by `CURRENT-SCOPE(P)`; `none` if there is
no such entity. -/
def Program.currentNamespace (P : Program) (p : Point) : Option Reflection :=
  match p.currentScope? with
  | some S =>
      if P.isNamespace S then some S
      else match P.representedEntity? S with
        | some e => match e.declaredScope.innermostNamespace? with
          | some n => some (.entity n)
          | none => some (.entity P.global)
        | none => none
  | none => none

/-- [meta.reflection.scope]/6,10,14: an invocation at a point in a function
parameter scope of a templated entity is value-dependent. -/
theorem Point.valueDependent_templatedFunction (p : Point) (fn : EntityId) (s : Scope)
    (h : p.use = .plain) : (p.inScope (.function fn true s)).valueDependent = true := by
  cases p with
  | mk scope use c e d r =>
      simp only [Point.valueDependent, Point.evalPoint,  Point.inScope, Point.scope, Point.use,
        Scope.inTemplatedEntity]
      simp only [Bool.true_or]

/-- [meta.reflection.scope]/6,10,14: an invocation at a point of a plain,
non-templated context is not value-dependent. -/
theorem Point.valueDependent_global (p : Point) (h : p.use = .plain)
    (hs : p.scope = .global) : p.valueDependent = false := by
  simp only [Point.valueDependent, Point.evalPoint, h, hs, Scope.inTemplatedEntity]

/-- [meta.reflection.scope]/10: `current_function` throws unless `CURRENT-SCOPE(P)`
represents a function. -/
theorem Program.currentFunction_none (P : Program) (p : Point)
    (h : ∀ S, p.currentScope? = some S → P.isFunction S = false) :
    P.currentFunction p = none := by
  cases hs : p.currentScope? with
  | none => simp [Program.currentFunction, hs]
  | some S => simp [Program.currentFunction, hs, h S hs]

/-- [meta.reflection.scope]/9: `current_function` returns `CURRENT-SCOPE(P)` when it
represents a function. -/
theorem Program.currentFunction_of_function (P : Program) (p : Point) (S : Reflection)
    (h : p.currentScope? = some S) (hf : P.isFunction S = true) :
    P.currentFunction p = some S := by
  simp [Program.currentFunction, h, hf]

/-- [meta.reflection.scope]/12: `current_class` returns `parent_of(S)` when `S`
represents a member function. -/
theorem Program.currentClass_memberFunction (P : Program) (p : Point)
    (S : Reflection) (h : p.currentScope? = some S) (hc : P.isClass S = false)
    (hm : P.isMemberFunction S = true) :
    P.currentClass p = P.parentOf S := by
  simp [Program.currentClass, h, hc, hm]

/-- [meta.reflection.scope]/15: `current_namespace` returns `CURRENT-SCOPE(P)` when
it represents a namespace. -/
theorem Program.currentNamespace_of_namespace (P : Program) (p : Point) (S : Reflection)
    (h : p.currentScope? = some S) (hn : P.isNamespace S = true) :
    P.currentNamespace p = some S := by
  simp [Program.currentNamespace, h, hn]

/-- [meta.reflection.scope]/13: `current_class` throws unless `CURRENT-SCOPE(P)`
represents a class or a member function. -/
theorem Program.currentClass_none (P : Program) (p : Point)
    (h : ∀ S, p.currentScope? = some S → P.isClass S = false ∧ P.isMemberFunction S = false) :
    P.currentClass p = none := by
  cases hs : p.currentScope? with
  | none => simp [Program.currentClass, hs]
  | some S =>
      obtain ⟨h1, h2⟩ := h S hs
      simp [Program.currentClass, hs, h1, h2]

/-- [meta.reflection.scope]/5: `CURRENT-SCOPE(P)` is a reflection of an entity
(function, class or namespace). -/
theorem Point.currentScope?_isEntity (p : Point) :
    ∀ S, p.currentScope? = some S → ∃ id, S = .entity id := by
  intro S h
  cases he : p.evalPoint.scope.ctxScope.entity? with
  | none => simp only [Point.currentScope?, he] at h; cases h
  | some id =>
      simp only [Point.currentScope?, he] at h
      cases h
      exact ⟨id, rfl⟩

/-- [meta.reflection.scope]/2: none of the functions of this subclause is an
addressable function ([namespace.std]): an invocation is a model function that
yields a reflection of the entity of `CURRENT-SCOPE(P)`, never an entity of
its own. -/
theorem Program.currentFunction_isEntity (P : Program) (p : Point) :
    ∀ S, P.currentFunction p = some S → ∃ id, S = .entity id ∧ P.isFunction S = true := by
  intro S h
  rw [Program.currentFunction] at h
  cases hs : p.currentScope? with
  | none => simp only [hs] at h; cases h
  | some T =>
      simp only [hs] at h
      have h2 : (if P.isFunction T = true then some T else none) = some S := h
      obtain ⟨id, hid⟩ := Point.currentScope?_isEntity p T hs
      subst hid
      split at h2
      · cases h2
        exact ⟨id, rfl, ‹P.isFunction (Reflection.entity id) = true›⟩
      · cases h2

end CppStd.Meta.Part03

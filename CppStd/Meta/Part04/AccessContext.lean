import CppStd.Meta.Part04.Common

/-!
# [meta.reflection.access.context] Access control context
-/

namespace CppStd.Meta.Part04

open Info

/-- The reflection of a scope: the global namespace, a namespace, a class or
a function ([basic.scope.scope]). -/
def Scope.toInfo : Scope → Info
  | .global => ⟨globalNamespace⟩
  | .ns id => ⟨.namespace id⟩
  | .cls c => ⟨.type (.unqual (.class_ c))⟩
  | .func f => ⟨.function f none .nonMember default⟩
  | .funcParam f => ⟨.function f none .nonMember default⟩

/-- [meta.reflection.access.context]/1: a reflection representing a
namespace, class or function — the entities from which queries pertaining to
access rules may be performed — or the null reflection (no scope). -/
def representsScopeEntity (r : Info) : Bool :=
  r.isNull || r.isNamespace || r.isFunction || r.classId?.isSome

/-- [meta.reflection.access.context]/2: `std::meta::access_context` has an
associated scope and designating class. -/
structure AccessContext where
  /-- The associated scope. -/
  scope : Info
  /-- The designating class ([class.access.base]), or the null reflection. -/
  designatingClass : Info
  deriving DecidableEq

instance : Inhabited AccessContext := ⟨⟨null, null⟩⟩

namespace AccessContext

/-- The scope and designating class represent what
[meta.reflection.access.context]/1 says they may represent. -/
def WellFormed (ac : AccessContext) : Prop :=
  representsScopeEntity ac.scope ∧ (ac.designatingClass.isNull ∨ ac.designatingClass.classId?.isSome)

/-- Every access context whose scope is the null reflection and whose
designating class is the null reflection is well-formed. -/
theorem wellFormed_null : WellFormed ⟨null, null⟩ := by
  constructor
  · simp [representsScopeEntity, Info.isNull, Info.construct, Info.null]
  · simp [Info.isNull, Info.null, Info.construct]

/-- [meta.reflection.access.context]/4 `scope()`: the associated scope. -/
def scopeOf (ac : AccessContext) : Info := ac.scope

/-- [meta.reflection.access.context]/4 `designating_class()`: the designating
class. -/
def designatingClassOf (ac : AccessContext) : Info := ac.designatingClass

/-- [meta.reflection.access.context]/3: a value of type `access_context` is
consteval-only if either its scope or its designating class is
consteval-only. -/
def isConstevalOnly (ac : AccessContext) : Bool :=
  ac.scope.isConstevalOnly || ac.designatingClass.isConstevalOnly

/-- An access context is consteval-only exactly when it is not the `unchecked`
context (both components null). -/
theorem isConstevalOnly_iff (ac : AccessContext) : isConstevalOnly ac = true ↔ ac ≠ ⟨null, null⟩ := by
  cases ac with
  | mk s d =>
    cases s with
    | mk s =>
      cases d with
      | mk d =>
        cases s with
        | null =>
          cases d with
          | null => simp [isConstevalOnly, Info.isConstevalOnly, Info.construct, Info.null]
          | _ => simp [isConstevalOnly, Info.isConstevalOnly, Info.construct, Info.null]
        | _ => simp [isConstevalOnly, Info.isConstevalOnly, Info.construct, Info.null]

/-- [meta.reflection.access.context]/3: two values of type `access_context`
are template-argument-equivalent ([temp.type]) if their scopes and their
designating classes are. -/
def templateArgumentEquiv (m : Model) (ac₁ ac₂ : AccessContext) : Prop :=
  m.tae ac₁.scope ac₂.scope ∧ m.tae ac₁.designatingClass ac₂.designatingClass

theorem templateArgumentEquiv_refl (m : Model) (ac : AccessContext) :
    templateArgumentEquiv m ac ac := ⟨m.tae_refl _, m.tae_refl _⟩

theorem templateArgumentEquiv_symm (m : Model) (h : templateArgumentEquiv m ac₁ ac₂) :
    templateArgumentEquiv m ac₂ ac₁ := ⟨m.tae_symm _ _ h.1, m.tae_symm _ _ h.2⟩

theorem templateArgumentEquiv_trans (m : Model) (h₁ : templateArgumentEquiv m ac₁ ac₂)
    (h₂ : templateArgumentEquiv m ac₂ ac₃) : templateArgumentEquiv m ac₁ ac₃ :=
  ⟨m.tae_trans _ _ _ h₁.1 h₂.1, m.tae_trans _ _ _ h₁.2 h₂.2⟩

/-- Equal access contexts are template-argument-equivalent. -/
theorem templateArgumentEquiv_of_eq (m : Model) (ac₁ ac₂ : AccessContext) (h : ac₁ = ac₂) :
    templateArgumentEquiv m ac₁ ac₂ := by
  subst h; exact templateArgumentEquiv_refl m ac₁

/-- [meta.reflection.access.context]/5 `access_context::current()`: the
designating class is the null reflection and the scope is
`CURRENT-SCOPE(P)` — the innermost enclosing scope ([basic.scope.scope]) of
the point `P` at which the invocation lexically appears. -/
def current (P : Point) : AccessContext where
  scope := P.scope.toInfo
  designatingClass := null

@[simp] theorem current_designatingClass (P : Point) : (current P).designatingClass = null := rfl

@[simp] theorem current_scope (P : Point) : (current P).scope = P.scope.toInfo := rfl

/-- [meta.reflection.access.context]/5: `current()` is never consteval-only
when the point is in the global scope, and its scope always represents a
scope entity. -/
theorem current_wellFormed (P : Point) : WellFormed (current P) := by
  rcases P with ⟨tu, pos, scope⟩
  constructor
  · cases scope with
    | global =>
        simp [current_scope, Scope.toInfo, representsScopeEntity, Info.isNamespace, Info.isNull,
          Info.construct, globalNamespace]
    | ns _ =>
        simp [current_scope, Scope.toInfo, representsScopeEntity, Info.isNamespace, Info.isNull,
          Info.construct]
    | cls _ =>
        simp only [current_scope, Scope.toInfo, representsScopeEntity, Info.classId?, Info.dealias,
          Info.construct, Construct.classId?, Info.isNull, Info.isNamespace, Info.isFunction]
        exact Bool.or_true _
    | func _ =>
        simp [current_scope, Scope.toInfo, representsScopeEntity, Info.isFunction, Info.isNull,
          Info.construct]
    | funcParam _ =>
        simp [current_scope, Scope.toInfo, representsScopeEntity, Info.isFunction, Info.isNull,
          Info.construct]
  · simp [current_designatingClass, Info.isNull, Info.null, Info.construct]

/-- [meta.reflection.access.context]/5 Remarks: an invocation of `current`
at a program point `P` is value-dependent ([temp.dep.constexpr]) if the
evaluation point of `P` is enclosed by a scope corresponding to a templated
entity. The evaluation point of the invocation is `P` itself. -/
def currentValueDependent (m : Model) (P : Point) : Bool := m.enclosedByTemplatedEntity P

/-- [meta.reflection.access.context]/6 `access_context::unprivileged()`: the
designating class is the null reflection and the scope is the global
namespace. -/
def unprivileged : AccessContext where
  scope := ⟨globalNamespace⟩
  designatingClass := null

@[simp] theorem unprivileged_scope : unprivileged.scope = ⟨globalNamespace⟩ := rfl
@[simp] theorem unprivileged_designatingClass : unprivileged.designatingClass = null := rfl

/-- [meta.reflection.access.context]/7 `access_context::unchecked()`: the
designating class and the scope are both the null reflection. -/
def unchecked : AccessContext := ⟨null, null⟩

@[simp] theorem unchecked_scope : unchecked.scope = null := rfl
@[simp] theorem unchecked_designatingClass : unchecked.designatingClass = null := rfl

/-- `unchecked` is not consteval-only; `unprivileged` is. -/
theorem unchecked_not_constevalOnly : isConstevalOnly unchecked = false := by
  simp [isConstevalOnly, unchecked, Info.isConstevalOnly, Info.null, Info.construct]

theorem unprivileged_constevalOnly : isConstevalOnly unprivileged = true := by
  simp [isConstevalOnly, unprivileged, Info.isConstevalOnly, Info.null, Info.construct, globalNamespace]

/-- [meta.reflection.access.context]/8 `ac.via(cls)`: an access context whose
scope is `this->scope()` and whose designating class is `cls`. Throws
`meta::exception` unless `cls` is either the null reflection or a
reflection of a complete class type. -/
def via (m : Model) (ec : EvalContext) (ac : AccessContext) (cls : Info) :
    MetaResult AccessContext :=
  MetaResult.guardProp (cls.isNull = true ∨ m.completeClassFromSomePoint ec cls = true)
    { scope := ac.scope, designatingClass := cls }

theorem via_ok (m : Model) (ec : EvalContext) (ac : AccessContext) (cls : Info)
    (h : cls.isNull = true ∨ m.completeClassFromSomePoint ec cls = true) :
    via m ec ac cls = .ok { scope := ac.scope, designatingClass := cls } := by
  simp [via, h, MetaResult.guardProp_ok]

theorem via_throws (m : Model) (ec : EvalContext) (ac : AccessContext) (cls : Info)
    (h : ¬(cls.isNull = true ∨ m.completeClassFromSomePoint ec cls = true)) :
    via m ec ac cls = .throwsMetaException := by
  simp [via, h, MetaResult.guardProp_false]

/-- A null designating class is accepted by `via`. -/
theorem via_null (m : Model) (ec : EvalContext) (ac : AccessContext) :
    via m ec ac null = .ok { scope := ac.scope, designatingClass := null } := by
  simp [via, Info.isNull, Info.null, Info.construct, MetaResult.guardProp_ok]

/-- `via` keeps the scope and never makes a null designating class out of a
class. -/
theorem via_scope (m : Model) (ec : EvalContext) (ac : AccessContext) (cls : Info)
    (h : cls.isNull = true ∨ m.completeClassFromSomePoint ec cls = true) :
    ((via m ec ac cls).map AccessContext.scope) = .ok ac.scope := by
  rw [via_ok m ec ac cls h]; rfl

end AccessContext

/-! ## Example of [meta.reflection.access.context]/5 -/

/- The example of [meta.reflection.access.context]/5: within namespace `NS`,
`access_context::current().scope()` represents `NS`; within class `B`, it
represents `B`. -/
#guard (AccessContext.current { tu := 0, pos := 0, scope := .ns ⟨7⟩ }).scope == (⟨Construct.namespace ⟨7⟩⟩ : Info)
#guard representsScopeEntity (AccessContext.current { tu := 0, pos := 0, scope := .ns ⟨7⟩ }).scope

/- The default argument of `Agg::eq` and the member initializer of `Agg::s`
are both complete-class contexts of `Agg`, so both `current()` invocations
yield the same scope. -/
#guard (AccessContext.current { tu := 0, pos := 1, scope := .cls ⟨3⟩ }).scope == (AccessContext.current { tu := 0, pos := 2, scope := .cls ⟨3⟩ }).scope

/- A default argument of `B`'s constructor inherited from `A` has the scope
`A`, where it lexically appears. -/
#guard (AccessContext.current { tu := 0, pos := 3, scope := .cls ⟨1⟩ }).scope != (AccessContext.current { tu := 0, pos := 4, scope := .cls ⟨2⟩ }).scope

end CppStd.Meta.Part04

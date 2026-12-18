import CppStd.Classes.Part04.Basic
import CppStd.Classes.Part04.Default
import CppStd.Classes.Part04.Example
import CppStd.Classes.Part04.Eq
import CppStd.Classes.Part04.Spaceship
import CppStd.Classes.Part04.Secondary

/-!
# [class.compare] Comparisons

Draft `source/classes.tex`, lines 6582–6944: [class.compare],
[class.compare.default], [class.eq], [class.spaceship],
[class.compare.secondary].

* `Classes.Part04/Basic.lean` — operators, class shape, operands, the interface to
  overload resolution, *usable* expressions ([class.compare.default]/2, /3),
  the expanded list of subobjects ([class.compare.default]/5).
* `Classes.Part04/Default.lean` — [class.compare.default]/1, /4 and return type
  deduction.
* `Classes.Part04/Eq.lean` — [class.eq].
* `Classes.Part04/Spaceship.lean` — [class.spaceship].
* `Classes.Part04/Secondary.lean` — [class.compare.secondary].
* `Classes.Part04/Example.lean` — a concrete `Semantics` for the draft's examples.

This file combines the subclauses into the status of one defaulted
comparison operator function.
-/

namespace CppStd.Classes.Part04

/-- [class.compare]: outcome of a defaulted comparison operator function
declaration: ill-formed, or well-formed and either defined as deleted
([dcl.fct.def.delete]) or implicitly defined. -/
inductive DefaultedStatus where
  | illFormed
  | deleted
  | defined
  deriving Repr, DecidableEq

/-- [class.compare.default]/1, [class.eq]/1, [class.spaceship]/2–3,
[class.compare.secondary]/2: the declaration rules for a defaulted comparison
operator function for a class with shape `C`: the rules of
[class.compare.default]/1, and the return type rule of the subclause for its
operator. -/
def DefaultedComparison.declarationConformance (S : Semantics) (C : ClassInfo)
    (d : DefaultedComparison) : Conformance :=
  if d.conformance = .wellFormed then
    match d.op with
    | .eq => eqReturnConformance d.declaredReturn
    | .spaceship =>
      spaceshipReturnConformance S d.id C
        (paramObjectCV (d.allParams.headD default)) d.declaredReturn
    | _ => secondaryReturnConformance d.declaredReturn
  else .illFormed

/-- [class.compare.default]/2, [class.eq]/2, [class.spaceship]/4,
[class.compare.secondary]/3: whether a well-formed defaulted comparison
operator function for a class with shape `C` is defined as deleted. The
parameters `x` and `y` are lvalues of type `C` with the cv-qualification of
the parameter types. -/
def DefaultedComparison.isDeleted (S : Semantics) (C : ClassInfo) (cls : EntityId)
    (d : DefaultedComparison) : Bool :=
  let objCV := paramObjectCV (d.allParams.headD default)
  match d.op with
  | .eq => defaultedEqDeleted S d.id C objCV
  | .spaceship =>
    match spaceshipReturnType S d.id C objCV d.declaredReturn with
    | some ret => defaultedSpaceshipDeleted S d.id C objCV ret
    | none => false
  | op =>
    let x : Operand := { type := .mk objCV (.class_ cls), category := .lvalue }
    secondaryDeleted S d.id op x x

/-- [class.compare]: the status of a defaulted comparison operator function,
given the shapes of classes. -/
def DefaultedComparison.status (S : Semantics) (classes : EntityId → Option ClassInfo)
    (d : DefaultedComparison) : DefaultedStatus :=
  match d.classFor with
  | none => .illFormed
  | some cls =>
    match classes cls with
    | none => .illFormed
    | some C =>
      if d.declarationConformance S C = .wellFormed then
        if d.isDeleted S C cls then .deleted else .defined
      else .illFormed

/-- [class.compare.default]/1: a function with a status other than
ill-formed is a non-template defaulted comparison operator function for a
unique class. -/
theorem DefaultedComparison.status_ne_illFormed (S : Semantics)
    (classes : EntityId → Option ClassInfo) (d : DefaultedComparison)
    (h : d.status S classes ≠ .illFormed) :
    d.isTemplate = false ∧ ∃ C, d.isDefaultedFor C = true ∧
      ∀ C', d.isDefaultedFor C' = true → C' = C := by
  unfold status at h
  split at h
  · exact absurd rfl h
  · rename_i cls hcls
    split at h
    · exact absurd rfl h
    · split at h
      · rename_i hconf
        unfold declarationConformance at hconf
        split at hconf
        · rename_i hwf
          have := d.conformance_wellFormed hwf
          exact ⟨this.1, cls, d.classFor_spec hcls,
            fun C' hC' => d.isDefaultedFor_unique hC' (d.classFor_spec hcls)⟩
        · cases hconf
      · exact absurd rfl h

section Examples

private def D : EntityId := ⟨1⟩
private def tConstRefD : QualType := .unqual (.reference .lvalue (.mk .c (.class_ D)))
private def classes : EntityId → Option ClassInfo
  | ⟨1⟩ => some { bases := [], members := [{ type := .unqual (.fundamental .int) }] }
  | ⟨2⟩ => some { bases := [], members := [{ type := .unqual (.class_ ⟨50⟩) }] }
  | _ => none
private def sem : Semantics := exampleSemantics fun _ _ _ _ => .noViable

-- [class.eq]/4: `struct D { int i; friend bool operator==(const D& x, const D& y) = default; };` OK
#guard (DefaultedComparison.status sem classes
  { id := ⟨100⟩, op := .eq, params := [tConstRefD, tConstRefD], friendOf := [D],
    definedInClass := some D, completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = .defined

-- [class.eq]/4: `struct E { struct N {} n; auto* operator==(const E&) const = default; };` error
#guard (DefaultedComparison.status sem classes
  { id := ⟨101⟩, op := .eq,
    params := [.unqual (.reference .lvalue (.mk .c (.class_ ⟨2⟩)))],
    memberOf := some { cls := ⟨2⟩, cv := .c },
    definedInClass := some ⟨2⟩, completeAtDefinition := fun _ => false,
    declaredReturn := .placeholder (.pointer .auto) }) = .illFormed
-- with `bool` instead of `auto*` it is well-formed but deleted (`n == n` is not usable)
#guard (DefaultedComparison.status sem classes
  { id := ⟨101⟩, op := .eq,
    params := [.unqual (.reference .lvalue (.mk .c (.class_ ⟨2⟩)))],
    memberOf := some { cls := ⟨2⟩, cv := .c },
    definedInClass := some ⟨2⟩, completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = .deleted
-- `auto operator<=>(const D&) const = default;` for `struct D { int i; }`
#guard (DefaultedComparison.status sem classes
  { id := ⟨102⟩, op := .spaceship, params := [tConstRefD],
    memberOf := some { cls := D, cv := .c },
    definedInClass := some D, completeAtDefinition := fun _ => false,
    declaredReturn := .placeholder .auto }) = .defined

end Examples

end CppStd.Classes.Part04

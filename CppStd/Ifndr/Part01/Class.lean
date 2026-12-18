import CppStd.Ifndr.Part01.Model

/-! # [ifndr.class]: Classes -/

namespace CppStd.Ifndr.Part01

/-! ## [class.base.init.delegate.itself] -/

/-- A constructor of a class ([class.ctor], [class.base.init]): a delegating
constructor names the constructor it delegates to. -/
structure Ctor where
  /-- Identity of the constructor. -/
  id : Nat := 0
  /-- The constructor it delegates to, if it is a delegating constructor. -/
  delegatesTo : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- Follows the delegation relation from the target of `c` for at most
`fuel` steps; `true` if it reaches `c` again. -/
def delegatesBackTo (ctors : List Ctor) (c : Ctor) : Bool :=
  let rec go (fuel : Nat) (current : Option Nat) (start : Nat) : Bool :=
    match fuel, current with
    | 0, _ => false
    | k + 1, none => false
    | k + 1, some id =>
      if id == start then true
      else
        match (ctors.find? fun c => c.id == id).bind (·.delegatesTo) with
        | none => false
        | some n => go k (some n) start
  go (ctors.length + 1) c.delegatesTo c.id

/-- [ifndr.class]/1 [class.base.init.delegate.itself]: a constructor
delegates to itself directly or indirectly. -/
def delegationCycleViolation (ctors : List Ctor) : Bool := ctors.any (delegatesBackTo ctors)

/-- [class.base.init.delegate.itself]: the program is ill-formed, no
diagnostic required. -/
def delegationCycleRule (ctors : List Ctor) : Requirement := noDiagRule (delegationCycleViolation ctors)

/-- A direct self-delegation is a cycle. -/
theorem delegatesBackTo_self (c : Ctor) (ctors : List Ctor) (h : c.delegatesTo == some c.id) :
    delegatesBackTo ctors c = true := by
  simp only [beq_iff_eq, Option.some.injEq] at h
  simp only [delegatesBackTo, h]
  cases ctors <;> simp [delegatesBackTo.go]

/-- A constructor that does not delegate does not form a cycle. -/
theorem delegatesBackTo_none (c : Ctor) (ctors : List Ctor) (h : c.delegatesTo = none) :
    delegatesBackTo ctors c = false := by
  simp only [delegatesBackTo, h]
  cases ctors <;> simp [delegatesBackTo.go]

/-- Example [ifndr.class]/2. -/
def delegationExample : List Ctor :=
  [ { id := 1 }, { id := 2, delegatesTo := some 1 }, { id := 3, delegatesTo := some 4 }, { id := 4, delegatesTo := some 3 } ]

#guard delegationCycleViolation delegationExample = true
#guard (delegationExample.map (delegatesBackTo delegationExample)) = [false, false, true, true]
#guard delegationCycleViolation [ { id := 1 }, { id := 2, delegatesTo := some 1 }, { id := 3, delegatesTo := some 4 }, { id := 4, delegatesTo := some 1 } ] = false
#guard delegationCycleViolation [ { id := 1, delegatesTo := some 1 } ] = true
#guard delegationCycleViolation [ { id := 1, delegatesTo := some 2 }, { id := 2, delegatesTo := some 3 }, { id := 3, delegatesTo := some 1 } ] = true

/-! ## [class.virtual.pure.or.defined] -/

/-- A declaration of a virtual member function ([class.virtual], [class.abstract]). -/
structure VirtualDecl extends Decl where
  virtual : Bool := false
  /-- Whether the function is pure (`= 0`). -/
  pure : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.class]/3 [class.virtual.pure.or.defined]: a virtual function that
is not pure has no definition. -/
def virtualUndefinedViolation (P : Program VirtualDecl) : Bool :=
  P.decls.any fun d =>
    d.virtual && !d.pure && !P.decls.any fun d' => (P.toDecl d').entity == (P.toDecl d).entity && (P.toDecl d').isDefinition

/-- [class.virtual.pure.or.defined]: the program is ill-formed, no diagnostic
required. -/
def virtualUndefinedRule (P : Program VirtualDecl) : Requirement := noDiagRule (virtualUndefinedViolation P)

/-- Example [ifndr.class]/4. -/
def virtualUndefinedExample : Program VirtualDecl :=
  twoUnitProgram VirtualDecl.toDecl
    ([ { entity := 1, unit := 0, pos := 0, virtual := true } ] : List VirtualDecl)

#guard virtualUndefinedViolation virtualUndefinedExample = true
#guard virtualUndefinedViolation { virtualUndefinedExample with decls := [{ virtualUndefinedExample.decls[0]! with pure := true }] } = false
#guard virtualUndefinedViolation { virtualUndefinedExample with decls := [virtualUndefinedExample.decls[0]!, { virtualUndefinedExample.decls[0]! with unit := 1, pos := 0, isDefinition := true }] } = false

end CppStd.Ifndr.Part01

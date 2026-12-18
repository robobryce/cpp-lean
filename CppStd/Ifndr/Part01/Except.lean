import CppStd.Ifndr.Part01.Model

/-! # [ifndr.except]: Exception handling -/

namespace CppStd.Ifndr.Part01

/-- An explicit instantiation of a function template with an exception
specification ([except.spec]). -/
structure ExplInstSpec where
  /-- The function instantiated. -/
  entity : Nat := 0
  /-- Translation unit containing the explicit instantiation. -/
  unit : Tu := 0
  /-- The `noexcept-specifier` of the instantiation: `some b` for
  `noexcept(b)`, `none` for an implicit specification. -/
  noexceptSpec : Option Bool := none
  deriving Repr, DecidableEq, Inhabited

/-- The declaration record of an explicit instantiation. -/
def ExplInstSpec.toDecl (s : ExplInstSpec) : Decl := { entity := s.entity, unit := s.unit }

/-- [ifndr.except]/1 [except.spec.mismatched.explicit.instantiation]: an
explicit instantiation in one translation unit contains a `noexcept-specifier`
that is not the same as that of a declaration of the same function in
another translation unit. -/
def exceptMismatchViolation (P : Program ExplInstSpec) : Bool :=
  P.decls.zipIdx.any fun (a, i) =>
    P.decls.zipIdx.any fun (b, j) =>
      !(i == j) && (P.toDecl a).entity == (P.toDecl b).entity && (P.toDecl a).unit != (P.toDecl b).unit &&
        a.noexceptSpec.isSome && b.noexceptSpec.isSome && a.noexceptSpec != b.noexceptSpec

/-- [except.spec.mismatched.explicit.instantiation]: ill-formed, no
diagnostic required. -/
def exceptMismatchRule (P : Program ExplInstSpec) : Requirement := noDiagRule (exceptMismatchViolation P)

/-- Example [ifndr.except]/2: `template void f(int) noexcept;` in translation
unit \#1 and `extern template void f(int) noexcept(false);` in \#2. -/
def exceptMismatchExample : Program ExplInstSpec :=
  twoUnitProgram (fun s : ExplInstSpec => s.toDecl)
    [ { entity := 1, unit := 0, noexceptSpec := some true }, { entity := 1, unit := 1, noexceptSpec := some false } ]

#guard exceptMismatchViolation exceptMismatchExample = true
#guard exceptMismatchViolation { exceptMismatchExample with
    decls := [{ entity := 1, unit := 0, noexceptSpec := some true },
      { entity := 1, unit := 1, noexceptSpec := some true }] } = false
#guard exceptMismatchViolation { exceptMismatchExample with
    decls := [{ entity := 1, unit := 0, noexceptSpec := some true }, { entity := 1, unit := 1 }] } = false
#guard exceptMismatchViolation { exceptMismatchExample with
    decls := [{ entity := 1, unit := 0, noexceptSpec := some true }, { entity := 2, unit := 1, noexceptSpec := some false }] } = false
#guard exceptMismatchViolation { exceptMismatchExample with
    decls := [{ entity := 1, unit := 0, noexceptSpec := some true },
      { entity := 1, unit := 0, noexceptSpec := some false }] } = false

end CppStd.Ifndr.Part01

import CppStd.Ifndr.Part01.Model
import CppStd.Ifndr.Part01.Overload

/-! # [ifndr.temp]: Template resolution and hypothetical instantiation. -/

namespace CppStd.Ifndr.Part01

/-! ## [temp.res.general.no.valid.*]: "no valid specialization" -/

/-- What a construct is part of, for the "no valid specialization" rules. -/
inductive ConstructContext where
  /-- The body of a templated entity ([temp.res.general]/3). -/
  | templatedEntity (instantiated : Bool)
  /-- A substatement of a `constexpr if` statement ([stmt.if]). -/
  | constexprIf (instantiated : Bool)
  /-- The body of an expansion statement ([stmt.expand]). -/
  | expansionStatement (instantiated : Bool)
  /-- A default template argument ([temp.deduct]). -/
  | defaultTemplateArgument (used : Bool)
  /-- The specialization of an alias template ([temp.alias]). -/
  | aliasTemplate (named : Bool)
  /-- An atomic constraint ([temp.constr.atomic]). -/
  | atomicConstraint (checked : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- A construct within a template ([temp.res.general]/3): whether some
valid specialization of it exists, and whether it is instantiated. -/
structure Construct where
  /-- The construct, as a syntax tree identifier. -/
  id : Nat := 0
  /-- Whether a valid specialization can be generated, ignoring failing
  `static_assert-declaration`s. -/
  hasValidSpec : Bool := true
  /-- The kind of template construct this is part of. -/
  context : ConstructContext := .templatedEntity false
  deriving Repr, DecidableEq, Inhabited

/-- [temp.res.general]/3: a templated entity must have a valid specialization,
as must a substatement of a `constexpr if` statement within one, provided the
innermost enclosing template is instantiated. -/
def noValidSpecViolation (c : Construct) : Bool :=
  !c.hasValidSpec &&
    match c.context with
    | .templatedEntity inst => inst
    | .constexprIf inst => inst
    | _ => false

/-- [ifndr.temp]/17 [temp.res.general.no.valid.specialization]: ill-formed,
no diagnostic required. -/
def noValidSpecRule (c : Construct) : Requirement := noDiagRule (noValidSpecViolation c)

/-- [ifndr.temp]/19 [temp.res.general.no.valid.expansion]: no valid
specialization for the body of an expansion statement that is never
instantiated. -/
def noValidExpansionViolation (c : Construct) : Bool :=
  !c.hasValidSpec && c.context == .expansionStatement false

/-- [temp.res.general.no.valid.expansion]: ill-formed, no diagnostic
required. -/
def noValidExpansionRule (c : Construct) : Requirement := noDiagRule (noValidExpansionViolation c)

/-- [ifndr.temp]/21 [temp.res.general.no.valid.default.arg]: no valid
specialization for a default template argument that is never used. -/
def noValidDefaultArgViolation (c : Construct) : Bool :=
  !c.hasValidSpec && c.context == .defaultTemplateArgument false

/-- [temp.res.general.no.valid.default.arg]: ill-formed, no diagnostic
required. -/
def noValidDefaultArgRule (c : Construct) : Requirement := noDiagRule (noValidDefaultArgViolation c)

/-- [ifndr.temp]/23 [temp.res.general.no.valid.alias]: no specialization of an
alias template is valid and none is named in the program. -/
def noValidAliasViolation (c : Construct) : Bool :=
  !c.hasValidSpec && c.context == .aliasTemplate false

/-- [temp.res.general.no.valid.alias]: ill-formed, no diagnostic required. -/
def noValidAliasRule (c : Construct) : Requirement := noDiagRule (noValidAliasViolation c)

/-- [ifndr.temp]/25 [temp.res.general.no.valid.constraint.check]: an atomic
constraint can never be checked without being ill-formed and is never
checked. -/
def noValidConstraintViolation (c : Construct) : Bool :=
  !c.hasValidSpec && c.context == .atomicConstraint false

/-- [temp.res.general.no.valid.constraint.check]: ill-formed, no diagnostic
required. -/
def noValidConstraintRule (c : Construct) : Requirement :=
  noDiagRule (noValidConstraintViolation c)

/-- Example [ifndr.temp]/18: `T& r[1];` is never valid. -/
def noValidSpecExample : Construct := { id := 1, hasValidSpec := false, context := .templatedEntity true }

#guard noValidSpecViolation noValidSpecExample = true
#guard noValidSpecViolation { noValidSpecExample with context := .templatedEntity false } = false
#guard noValidSpecViolation { noValidSpecExample with hasValidSpec := true } = false
#guard noValidExpansionViolation { noValidSpecExample with context := .expansionStatement false } = true
#guard noValidExpansionViolation { noValidSpecExample with context := .expansionStatement true } = false
#guard noValidSpecViolation { noValidSpecExample with context := .constexprIf true } = true
#guard noValidSpecViolation { noValidSpecExample with context := .constexprIf false } = false
#guard noValidDefaultArgViolation { noValidSpecExample with context := .defaultTemplateArgument false } = true
#guard noValidDefaultArgViolation { noValidSpecExample with context := .defaultTemplateArgument true } = false
#guard noValidAliasViolation { noValidSpecExample with context := .aliasTemplate false } = true
#guard noValidAliasViolation { noValidSpecExample with context := .aliasTemplate true } = false
#guard noValidConstraintViolation { noValidSpecExample with context := .atomicConstraint false } = true
#guard noValidConstraintViolation { noValidSpecExample with context := .atomicConstraint true } = false

/-! ## [temp.res.general.variadic.empty.pack] -/

/-- A variadic template ([temp.variadic]). -/
structure VariadicTemplate where
  /-- Number of template parameters before the pack. -/
  params : Nat := 0
  /-- Whether a specialization is valid, given the length of the pack. -/
  valid : Nat → Bool := fun _ => true
  /-- Whether the specialization is valid only for an empty pack. -/
  nonDependent : Bool := true
  deriving Inhabited

/-- [temp.res.general]/... : every valid specialization of the template
requires an empty pack. -/
def requiresEmptyPack (t : VariadicTemplate) : Bool :=
  (List.range 8).all fun n => !(t.valid n) || n == 0

/-- [ifndr.temp]/27 [temp.res.general.variadic.empty.pack]: every valid
specialization of a variadic template requires an empty template parameter
pack. -/
def emptyPackViolation (t : VariadicTemplate) : Bool := requiresEmptyPack t

/-- [temp.res.general.variadic.empty.pack]: ill-formed, no diagnostic
required. -/
def emptyPackRule (t : VariadicTemplate) : Requirement := noDiagRule (emptyPackViolation t)

/-- Example [ifndr.temp]/28: `void operator++(int, T...);`. -/
def emptyPackExample : VariadicTemplate := { valid := fun n => n == 0 }

#guard emptyPackViolation emptyPackExample = true
#guard emptyPackViolation { valid := fun _ => true } = false
#guard emptyPackViolation { valid := fun n => n == 1 } = false

/-! ## [temp.res.general.hypothetical.ill.formed] -/

/-- A construct inside a templated entity. -/
structure Hypothetical where
  /-- The construct, as a syntax tree identifier. -/
  id : Nat := 0
  /-- Whether the construct depends on a template parameter. -/
  depends : Bool := true
  /-- Whether the construct is ill-formed for a given template argument
  (`none`: no argument). -/
  illFormed : Option Nat → Bool := fun _ => false
  /-- Whether the construct is a failing `static_assert-declaration`. -/
  staticAssert : Bool := false
  /-- The meaning of the construct immediately after the definition. -/
  meaningHere : Nat := 0
  /-- The meaning of the construct in an instantiation. -/
  meaningInInst : Nat := 0
  deriving Inhabited

/-- [ifndr.temp]/29 [temp.res.general.hypothetical.ill.formed]: a templated
entity would be ill-formed because of a construct that does not depend on a
template parameter (other than a failing `static_assert-declaration`). -/
def hypotheticalIllFormedViolation (c : Hypothetical) : Bool :=
  !c.depends && !c.staticAssert && c.illFormed none

/-- [temp.res.general.hypothetical.ill.formed]: ill-formed, no diagnostic
required. -/
def hypotheticalIllFormedRule (c : Hypothetical) : Requirement :=
  noDiagRule (hypotheticalIllFormedViolation c)

/-- [ifndr.temp]/31 [temp.res.general.hypothetical.different.meaning]: a
construct that does not depend on a template parameter would be interpreted
differently immediately after the definition than in an instantiation. -/
def hypotheticalDiffMeaningViolation (c : Hypothetical) : Bool :=
  !c.depends && c.meaningHere != c.meaningInInst

/-- [temp.res.general.hypothetical.different.meaning]: ill-formed, no
diagnostic required. -/
def hypotheticalDiffMeaningRule (c : Hypothetical) : Requirement :=
  noDiagRule (hypotheticalDiffMeaningViolation c)

/-- Example [ifndr.temp]/30: `int* p = 1;`. -/
def hypotheticalExample : Hypothetical := { id := 3, depends := false, illFormed := fun _ => true }

/-- Example [ifndr.temp]/32: `h(p);` calls `h(void*)` here and `h(B*)` in
`f<int>`. -/
def hypotheticalDiffMeaningExample : Hypothetical :=
  { id := 4, depends := false, meaningHere := 1, meaningInInst := 2 }

#guard hypotheticalIllFormedViolation hypotheticalExample = true
#guard hypotheticalIllFormedViolation { hypotheticalExample with depends := true } = false
#guard hypotheticalIllFormedViolation { hypotheticalExample with staticAssert := true } = false
#guard hypotheticalDiffMeaningViolation hypotheticalDiffMeaningExample = true
#guard hypotheticalDiffMeaningViolation { hypotheticalDiffMeaningExample with meaningInInst := 1 } = false
#guard hypotheticalDiffMeaningViolation { hypotheticalDiffMeaningExample with depends := true } = false

/-! ## [temp.res.general.default.but.not.found] -/

/-- A declaration of a function with default arguments that is reachable from
a point but not found by name lookup ([temp.point]). -/
structure FoundDecl where
  /-- The function signature as declared. -/
  sig : FunSig := {}
  /-- Whether the declaration is reachable from the point of instantiation. -/
  reachable : Bool := false
  /-- Whether the declaration is found by lookup for the specialization. -/
  found : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Overload resolution over the declarations found by lookup. -/
def foundResolution (ds : List FoundDecl) (args : List ArgType) : Resolution :=
  resolve ((ds.filter fun d => d.found).map (·.sig)) args

/-- Overload resolution over the declarations reachable from the point of
instantiation. -/
def reachableResolution (ds : List FoundDecl) (args : List ArgType) : Resolution :=
  resolve ((ds.filter fun d => d.reachable).map (·.sig)) args

/-- [ifndr.temp]/15 [temp.res.general.default.but.not.found]: the validity or
meaning of the program would be changed by considering a default argument
introduced in a declaration that is reachable from the point of instantiation
but not found by lookup. -/
def defaultNotFoundViolation (ds : List FoundDecl) (args : List ArgType) : Bool :=
  foundResolution ds args != reachableResolution ds args

/-- [temp.res.general.default.but.not.found]: ill-formed, no diagnostic
required. -/
def defaultNotFoundRule (ds : List FoundDecl) (args : List ArgType) : Requirement :=
  noDiagRule (defaultNotFoundViolation ds args)

/-- Example [ifndr.temp]/16: `#3` is reachable but not found; lookup for
`g<int>` selects `#1`, instantiation selects `#3`. -/
def defaultNotFoundExample : List FoundDecl :=
  [ { sig := { id := 1, params := [.long] }, reachable := true, found := true },
    { sig := { id := 2, params := [.int, .int] }, reachable := true, found := true },
    { sig := { id := 3, params := [.int, .int], defaults := 1 }, reachable := true, found := false } ]

#guard foundResolution defaultNotFoundExample [.int] = .ok { id := 1, params := [.long] }
#guard reachableResolution defaultNotFoundExample [.int] = .ok { id := 3, params := [.int, .int], defaults := 1 }
#guard defaultNotFoundViolation defaultNotFoundExample [.int] = true
#guard defaultNotFoundViolation (defaultNotFoundExample.map fun d => { d with found := true }) [.int] = false
#guard defaultNotFoundViolation defaultNotFoundExample [.long] = false

end CppStd.Ifndr.Part01

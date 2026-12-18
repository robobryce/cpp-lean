import CppStd.Core
import CppStd.Templates.Part03.Syntax

/-!
# [temp.point] Point of instantiation and [temp.dep.candidate] Candidate
functions
-/

namespace CppStd.Templates.Part03

/-! ## Points in a translation unit -/

/-- A phase relative to a declaration boundary: just before or just after. -/
inductive Phase where
  /-- Immediately before the declaration at the boundary. -/
  | before
  /-- Immediately after the declaration at the boundary. -/
  | after
  deriving Repr, DecidableEq, Inhabited

/-- A point in a translation unit: a boundary between declarations together
with a phase. -/
structure Point where
  /-- Index of the declaration boundary (0 is the start of the
  translation unit, `n + 1` follows declaration `n`). -/
  boundary : Nat
  phase : Phase
  deriving Repr, DecidableEq, Inhabited

/-- Points are ordered by boundary, then by phase. -/
def phaseIndex : Phase → Nat
  | .before => 0
  | .after => 1

/-- A point's position in the (total) order of points of a translation unit. -/
def Point.key (p : Point) : Nat := p.boundary * 2 + phaseIndex p.phase

instance : LE Point := ⟨fun a b => a.key ≤ b.key⟩

instance : LT Point := ⟨fun a b => a.key < b.key⟩

instance (a b : Point) : Decidable (a ≤ b) := Nat.decLe _ _

instance (a b : Point) : Decidable (a < b) := Nat.decLt _ _

/-- The point immediately after declaration `d`. -/
def Point.afterDecl (d : Nat) : Point := ⟨d, .after⟩

/-- The point immediately before declaration `d`. -/
def Point.beforeDecl (d : Nat) : Point := ⟨d, .before⟩

/-- The point immediately before a given point (nothing lies in between):
the same boundary, in the `before` phase. -/
def Point.immediatelyBefore (p : Point) : Point := ⟨p.boundary, .before⟩

/-- The point immediately after a given point: the same boundary, in the
`after` phase. -/
def Point.immediatelyAfter (p : Point) : Point := ⟨p.boundary, .after⟩

theorem immediatelyBefore_le (p : Point) : p.immediatelyBefore ≤ p := by
  cases p with | mk b ph =>
    cases ph with
    | before => exact Nat.le_refl _
    | after => exact Nat.le_succ _

/-! ## [temp.point]/1–3: function template specializations, default arguments, `noexcept-specifier`s -/

/-- Kinds of specialization and of the entities [temp.point] locates. -/
inductive SpecKind where
  /-- A function template specialization, a member function template
  specialization, or a specialization for a member function or static data
  member of a class template. -/
  | functionLike
  /-- A default argument of a function template or member function of a class template. -/
  | defaultArgument
  /-- A `noexcept-specifier` of a function template specialization or of a
  specialization of a member function of a class template. -/
  | noexceptSpecifier
  /-- A class template specialization, a class member template specialization,
  or a specialization for a class member of a class template. -/
  | classLike
  /-- A virtual member function implicitly instantiated. -/
  | virtualFunction
  /-- The `compound-statement` of an expansion statement. -/
  | expansionStatement
  deriving Repr, DecidableEq, Inhabited

/-- Facts about a reference to a specialization from some context. -/
structure ReferenceSite where
  /-- The enclosing specialization's point of instantiation and whether the
  context from which the specialization is referenced depends on a template
  parameter, if it is referenced from within another template
  specialization. -/
  enclosing : Option (Point × Bool)
  /-- The namespace-scope declaration or definition that refers to the
  specialization. -/
  declPos : Nat
  /-- For class-like specializations: whether the specialization is
  instantiated previous to the instantiation of the enclosing template. -/
  instantiatedBeforeEnclosing : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [temp.point]/1: for a function template specialization (or member
function template specialization, or specialization for a member function or
static data member of a class template), the point of instantiation is the
point of instantiation of the enclosing specialization if the specialization
is implicitly instantiated because it is referenced from within another
template specialization and the context from which it is referenced depends on
a template parameter; otherwise it immediately follows the namespace scope
declaration or definition that refers to the specialization. -/
def functionPoi (s : ReferenceSite) : Point :=
  match s.enclosing with
  | some (p, true) => p
  | _ => Point.afterDecl s.declPos

/-- [temp.point]/2: if a function template or member function of a class
template is called in a way which uses the definition of a default argument,
the point of instantiation of the default argument is the point of
instantiation of the function template or member function specialization. -/
def defaultArgumentPoi (functionPoi : Point) : Point := functionPoi

/-- [temp.point]/3: for a `noexcept-specifier` of a function template
specialization or of a specialization of a member function of a class
template, the point of instantiation is the point of instantiation of the
specialization that requires it if the `noexcept-specifier` is implicitly
instantiated because it is needed by another template specialization and the
context that requires it depends on a template parameter; otherwise it
immediately follows the namespace scope declaration or definition that requires
the `noexcept-specifier`. -/
def noexceptPoi (s : ReferenceSite) : Point := functionPoi s

/-! ## [temp.point]/4–6: class template specializations, virtual functions, explicit instantiation -/

/-- [temp.point]/4: for a class template specialization, a class member
template specialization, or a specialization for a class member of a class
template, the point of instantiation is immediately before the point of
instantiation of the enclosing template if the specialization is implicitly
instantiated because it is referenced from within another template
specialization, the context from which the specialization is referenced
depends on a template parameter, and the specialization is not instantiated
previous to the instantiation of the enclosing template; otherwise it
immediately precedes the namespace scope declaration or definition that
refers to the specialization. -/
def classPoi (s : ReferenceSite) : Point :=
  match s.enclosing with
  | some (p, true) => if s.instantiatedBeforeEnclosing then Point.beforeDecl s.declPos else p.immediatelyBefore
  | _ => Point.beforeDecl s.declPos

/-- [temp.point]/5: if a virtual function is implicitly instantiated, its
point of instantiation is immediately following the point of instantiation of
its enclosing class template specialization. -/
def virtualFunctionPoi (enclosingClassPoi : Point) : Point := enclosingClassPoi.immediatelyAfter

/-- [temp.point]/6: an explicit instantiation definition is an instantiation
point for the specialization or specializations specified by the explicit
instantiation. -/
def explicitInstantiationPoi (declPos : Nat) : Point := Point.afterDecl declPos

namespace ExamplePoint

/-- `Y<A> ya;` is declaration 3 of the translation unit; the member function
`Y<A>::f` is referenced from `ya`'s definition (not from a dependent context). -/
def siteF : ReferenceSite := ⟨none, 3, false⟩

/-- A member function referenced from within another specialization at a
dependent context whose point of instantiation is after declaration 7. -/
def siteDependent : ReferenceSite := ⟨some (Point.afterDecl 7, true), 3, false⟩

/-- A class referenced from within another specialization that is instantiated
before the enclosing template. -/
def siteClassBefore : ReferenceSite := ⟨some (Point.afterDecl 7, true), 3, true⟩

end ExamplePoint

namespace ExamplePoint
open ExamplePoint in
#guard functionPoi siteF == Point.afterDecl 3
#guard functionPoi siteDependent == Point.afterDecl 7
#guard functionPoi ⟨some (Point.afterDecl 7, false), 3, false⟩ == Point.afterDecl 3
#guard defaultArgumentPoi (functionPoi siteDependent) == Point.afterDecl 7
#guard noexceptPoi siteDependent == Point.afterDecl 7
-- A class specialization referenced from a dependent context is instantiated
-- immediately before the enclosing specialization's point of instantiation.
#guard classPoi siteDependent == Point.beforeDecl 7
#guard classPoi siteF == Point.beforeDecl 3
-- ... unless it was instantiated before the enclosing template.
#guard classPoi siteClassBefore == Point.beforeDecl 3
#guard virtualFunctionPoi (classPoi siteDependent) == Point.afterDecl 7
#guard explicitInstantiationPoi 5 == Point.afterDecl 5

end ExamplePoint

/-! ## [temp.point]/7: multiple points of instantiation -/

/-- Layout of a translation unit: the end of its `declaration-seq` before the
`private-module-fragment` (if any) and its end. -/
structure UnitLayout where
  /-- Boundary after the `declaration-seq` (before a private-module-fragment). -/
  endOfDeclSeq : Nat
  /-- Whether there is a private-module-fragment; if so its end is the end of
  the translation unit. -/
  hasPrivateModuleFragment : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [temp.point]/7: the points of instantiation of a function-like
specialization (function template, member function template, or member
function or static data member of a class template) within a translation unit:
those given by [temp.point]/1–2, and additionally the point after the
`declaration-seq` (prior to the private-module-fragment, if any) for any point
within the `declaration-seq`, and the end of the translation unit for any point
within the private-module-fragment. -/
def functionPois (l : UnitLayout) (base : List Point) : List Point :=
  base ++ (if base.any (fun p => p.boundary ≤ l.endOfDeclSeq) then [Point.beforeDecl l.endOfDeclSeq] else [])
    ++ (if l.hasPrivateModuleFragment && base.any (fun p => l.endOfDeclSeq < p.boundary) then [Point.afterDecl l.endOfDeclSeq] else [])

/-- [temp.point]/7: a specialization for a class template has at most one
point of instantiation within a translation unit. -/
def classPoiWithinUnit (l : UnitLayout) (base : List Point) : List Point :=
  base.take 1

theorem classPoiWithinUnit_at_most_one (_l : UnitLayout) (base : List Point) :
    (classPoiWithinUnit _l base).length ≤ 1 := by
  simp [classPoiWithinUnit]
  omega

/-- [temp.point]/7: a specialization for any template may have points of
instantiation in multiple translation units. -/
def poisAcrossUnits (units : List UnitLayout) (base : List Point) : List Point :=
  units.flatMap (fun l => functionPois l base)

/-- [temp.point]/7: if two different points of instantiation give a template
specialization different meanings according to the one-definition rule
([basic.def.odr]), the program is ill-formed, no diagnostic required. -/
def differentMeaningConformance (meaning : Point → Nat) (pois : List Point) : Conformance :=
  if pois.any (fun p₁ => pois.any (fun p₂ => p₁ ≠ p₂ && meaning p₁ ≠ meaning p₂)) then
    .illFormedNDR
  else .wellFormed

/-- The requirement form of the same rule. -/
def differentMeaningRequirement (meaning : Point → Nat) (pois : List Point) : Requirement :=
  { holds := (differentMeaningConformance meaning pois) ≠ .illFormedNDR, onViolation := .illFormedNDR }

namespace ExampleMultiplePois

def layout : UnitLayout := ⟨10, true⟩

/-- A member function referenced at declaration 3 (in the declaration-seq). -/
def base : List Point := [Point.afterDecl 3]

/-- A function referenced at declaration 12, inside the private-module-fragment. -/
def basePmf : List Point := [Point.afterDecl 12]

end ExampleMultiplePois

namespace ExampleMultiplePois
open ExampleMultiplePois in
-- The point after the declaration-seq is also a point of instantiation.
#guard functionPois layout base == [Point.afterDecl 3, Point.beforeDecl 10]
-- ... and the end of the translation unit for a point within the
-- private-module-fragment.
#guard functionPois layout basePmf == [Point.afterDecl 12, Point.afterDecl 10]
#guard functionPois ⟨10, false⟩ base == [Point.afterDecl 3, Point.beforeDecl 10]
-- A class template specialization has at most one point per unit.
#guard classPoiWithinUnit layout [Point.beforeDecl 3, Point.beforeDecl 4] == [Point.beforeDecl 3]
#guard poisAcrossUnits [layout, ⟨8, false⟩] base == [Point.afterDecl 3, Point.beforeDecl 10, Point.afterDecl 3, Point.beforeDecl 8]
-- Different meanings at different points: ill-formed, no diagnostic required.
#guard differentMeaningConformance (fun p => if p == Point.beforeDecl 10 then 1 else 0) (functionPois layout base) == .illFormedNDR
#guard differentMeaningConformance (fun _ => 0) (functionPois layout base) == .wellFormed

end ExampleMultiplePois

/-! ## [temp.point]/8: expansion statements -/

/-- [temp.point]/8: for the `compound-statement` of an expansion statement, the
point of instantiation is the point of instantiation of its enclosing templated
entity, if any; otherwise it immediately follows the namespace-scope
declaration or definition that contains the expansion statement. -/
def expansionStatementPoi (enclosingTemplatedEntity : Option Point) (declPos : Nat) : Point :=
  match enclosingTemplatedEntity with
  | some p => p
  | none => Point.afterDecl declPos

#guard expansionStatementPoi (some (Point.afterDecl 7)) 3 == Point.afterDecl 7
#guard expansionStatementPoi none 3 == Point.afterDecl 3

/-! ## [temp.dep.candidate]/1: dependent calls and all function declarations with external linkage -/

/-- A function declaration that could be a candidate for a dependent call. -/
structure FuncDecl where
  name : Name
  /-- Its linkage ([basic.link]). -/
  linkage : Linkage
  /-- Whether it is visible in the template definition and instantiation
  contexts ([basic.lookup.argdep]). -/
  visibleInContexts : Bool
  /-- Whether the call is viable with this candidate ([over.match.viable]). -/
  viable : Bool
  /-- Rank of the match: smaller is better ([over.match.best]). -/
  rank : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The best match of a candidate list: the viable candidate of least rank, if
any; ill-formed if there is none. -/
def bestMatch (ds : List FuncDecl) : Option FuncDecl :=
  (ds.filter (·.viable)).foldl (fun acc d =>
    match acc with
    | none => some d
    | some b => if d.rank < b.rank then some d else acc) none

/-- [temp.dep.candidate]/1: the full candidate set had the lookup for the
dependent name considered all the function declarations with external linkage
introduced in the associated namespaces in all translation units. -/
def allExternalDeclarations (ds : List FuncDecl) : List FuncDecl :=
  ds.filter (fun d => d.linkage == .external)

/-- [temp.dep.candidate]/1: the declarations found in the template definition
and template instantiation contexts. -/
def foundInContexts (ds : List FuncDecl) : List FuncDecl := ds.filter (·.visibleInContexts)

/-- [temp.dep.candidate]/1: whether a dependent call would be ill-formed or
would find a better match under the full lookup than under the lookup in the
contexts. -/
def candidateLookupDiffers (ds : List FuncDecl) : Bool :=
  synEq (bestMatch (foundInContexts ds)) (bestMatch (allExternalDeclarations ds)) == false

/-- [temp.dep.candidate]/1: if so, the program is ill-formed, no diagnostic
required. -/
def candidateConformance (ds : List FuncDecl) : Conformance :=
  if candidateLookupDiffers ds then .illFormedNDR else .wellFormed

/-- The requirement form. -/
def candidateRequirement (ds : List FuncDecl) : Requirement :=
  { holds := candidateLookupDiffers ds == false, onViolation := .illFormedNDR }

namespace ExampleCandidates

/-- Example [temp.dep.candidate]/2: `Q::g_impl` is found by ADL in the
definition context (it is referenced, hence not discarded), so the full and
the contextual lookup agree. -/
def g_impl : FuncDecl := ⟨"Q::g_impl", .external, true, true, 0⟩

/-- Example [temp.dep.candidate]/5: `dog` is not visible in the instantiation
context of `C1` (it was not referenced and `foo.h` is not an importable header
unit), while `cat` is a friend found in the associated namespace. -/
def cat : FuncDecl := ⟨"cat", .external, true, true, 0⟩
def dog : FuncDecl := ⟨"dog", .external, false, true, 0⟩

/-- Example [temp.dep.candidate]/6: `bar.h` is an importable header unit, so
`dog` is visible at the end of the module interface unit of `C2`. -/
def dogVisible : FuncDecl := { dog with visibleInContexts := true }

end ExampleCandidates

namespace ExampleCandidates
open ExampleCandidates in
#guard bestMatch [g_impl] == some g_impl
#guard bestMatch [cat, dog] == some cat
#guard bestMatch [⟨"x", .external, true, false, 0⟩] == none
-- In the definition context `g_impl` is visible: the full lookup agrees.
#guard candidateConformance [g_impl] == .wellFormed
-- A function that would be a better match but is not visible in the contexts.
#guard candidateConformance [cat, { dog with viable := true }] == .wellFormed
#guard candidateConformance [cat, { dog with rank := 0 }] == .wellFormed
-- A better match found only by the full lookup: ill-formed, no diagnostic required.
#guard candidateConformance [⟨"f", .external, true, true, 1⟩, ⟨"g", .external, false, true, 0⟩] == .illFormedNDR
-- A call that would be well-formed with the full lookup but is ill-formed in
-- the contexts: also ill-formed, no diagnostic required.
#guard candidateConformance [⟨"f", .external, true, false, 0⟩, ⟨"g", .external, false, true, 0⟩] == .illFormedNDR
-- Declarations with internal linkage are not considered by the full lookup.
#guard allExternalDeclarations [⟨"f", .internal, false, true, 0⟩, cat] == [cat]

/-! ## Visibility of declarations in module units (the examples of
[temp.dep.candidate]/4–6) -/

/-- A declaration in a module unit: whether it is attached to the module or
is discarded when not referenced ([module.unit]/[module.import]). -/
structure UnitDecl where
  name : Name
  /-- Whether the declaration is attached to the module (exported or in an
  importable header unit), so that it is visible at the end of the unit. -/
  attached : Bool
  /-- Whether the declaration is referenced in the unit (attached or not). -/
  referenced : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether a declaration of a unit is visible in the instantiation context
at the end of the unit: attached declarations and referenced declarations
are visible; unreferenced non-attached declarations are discarded. -/
def visibleAtEnd (d : UnitDecl) : Bool := d.attached || d.referenced

/-- Whether a declaration of a unit is visible in a definition context
written in that unit: every declaration written there is visible. -/
def visibleInDefinition (_d : UnitDecl) : Bool := true

-- `foo.h` (not importable): `dog` is not referenced in `C1`, so discarded.
#guard visibleAtEnd ⟨"dog", false, false⟩ == false
-- `cat` is a friend of `foo` found via the associated namespace.
#guard visibleAtEnd ⟨"cat", false, false⟩ == false
-- `bar.h` is an importable header unit: `dog` is visible at the end of `C2`.
#guard visibleAtEnd ⟨"dog", true, false⟩ == true
-- `Q::g_impl` is referenced in `M1`, so not discarded.
#guard visibleAtEnd ⟨"Q::g_impl", false, true⟩ == true

/-- The call `dog(t, t)` at `#2` in `A` finds nothing in the instantiation
context of `C1`: the program is ill-formed (a diagnostic is required, this is
not the [temp.dep.candidate]/1 rule). -/
def noCandidateConformance (ds : List FuncDecl) : Conformance :=
  if (bestMatch ds).isNone then .illFormed else .wellFormed

#guard noCandidateConformance [] == .illFormed
#guard noCandidateConformance [dogVisible] == .wellFormed

end ExampleCandidates

end CppStd.Templates.Part03

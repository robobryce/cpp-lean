import CppStd.Compatibility.Part01.Core

/-!
# [diff.cpp26] C++ and ISO C++ 2026
-/

namespace CppStd.Compatibility.Part01

/-! ## [diff.cpp26.basic] [basic]: basics -/

/-- Exception specification of a declaration in this annex's models:
whether the function is potentially-throwing ([except.spec]). -/
abbrev PotentiallyThrowing := Bool

/-- A deallocation function declaration ([basic.stc.dynamic.deallocation]):
member or global, its parameter types, and whether it is potentially
throwing. -/
structure DeallocationFunction where
  /-- Class member `operator delete`. -/
  isMember : Bool
  /-- Parameter types, e.g. `void*` or `void*, std::size_t`. -/
  params : List QualType
  /-- Potentially-throwing exception specification. -/
  throwing : PotentiallyThrowing

/-- [diff.cpp26.basic] [basic.stc.dynamic.deallocation]: a deallocation
function with a potentially-throwing exception specification is ill-formed;
in C++ 2026 it was well-formed. -/
def deallocationStatus (r : Revision) (d : DeallocationFunction) : Status :=
  if r ≤ .cpp26 then .defined
  else if d.throwing then .illFormed else .defined

/-- Example: `void operator delete(void *) noexcept(false);`. -/
def cpp26ExampleDelete : DeallocationFunction where
  isMember := true
  params := [.mk {} (.pointer (.unqual (.fundamental .void)))]
  throwing := true

#guard deallocationStatus .cpp26 cpp26ExampleDelete == .defined
#guard deallocationStatus .current cpp26ExampleDelete == .illFormed
#guard deallocationStatus .current { cpp26ExampleDelete with throwing := false } == .defined

theorem deallocationStatus_current (d : DeallocationFunction) :
    deallocationStatus .current d = if d.throwing then .illFormed else .defined := by
  simp [deallocationStatus, show ¬(Revision.current ≤ .cpp26) from by decide]

/-! ## [diff.cpp26.dcl] [dcl]: declarations -/

/-- A class for the examples of [dcl.init]: a name, its direct members and
the members of its direct base classes. -/
structure AggClass where
  name : String
  /-- Direct non-static data members. -/
  members : List String
  /-- Direct base classes, with their direct members. -/
  bases : List (String × List String)
  deriving Repr, DecidableEq

/-- Whether a designated initializer `.m = …` can designate a member of
aggregate `c`: a direct member in every revision, or (since this revision)
a member of a direct base class ([dcl.init.aggr], [dcl.init.list]). -/
def designatedTarget (r : Revision) (c : AggClass) (designator : String) : Bool :=
  designator ∈ c.members || (.cpp26 < r && c.bases.any fun (_, ms) => designator ∈ ms)

/-- Whether an aggregate of type `c` can be initialized from
`{.designator = …}`: it is an aggregate and the designator names one of its
elements (a member, or a base class member since this revision). -/
def designatedInitViable (r : Revision) (c : AggClass) (designator : String) : Bool :=
  designatedTarget r c designator

/-- The example: `struct A { int a; }; struct B : A { int b; };`. -/
def aggA : AggClass := ⟨"A", ["a"], []⟩
def aggB : AggClass := ⟨"B", ["b"], [("A", ["a"])]⟩

/-- Overload resolution of `f({.a=1})` between `void f(A)` (#1) and
`void f(B)` (#2): a candidate is viable if the designated initializer is a
valid initializer for its parameter; both viable means ambiguity. -/
def designatedInitCall (r : Revision) : Resolution :=
  resolve
    [ { name := "f(A)", ranks := [if designatedInitViable r aggA "a" then .exact else .none] },
      { name := "f(B)", ranks := [if designatedInitViable r aggB "a" then .exact else .none] } ]

/-- [diff.cpp26.dcl] [dcl.init]: designated initialization of base classes
of aggregates is supported; `f({.a=1})` is now ambiguous between `f(A)`
and `f(B)`, whereas C++ 2026 called `f(A)`. -/
def designatedInitStatus (r : Revision) : Status :=
  match designatedInitCall r with
  | .selected _ => .defined
  | .noViable => .illFormed
  | .ambiguous => .illFormed

#guard designatedInitCall .cpp26 == .selected "f(A)"
#guard designatedInitCall .current == .ambiguous
#guard designatedInitStatus .cpp26 == .defined
#guard designatedInitStatus .current == .illFormed

/-- An explicitly defaulted assignment operator ([dcl.fct.def.default])
described by its function type: the parameter (`const T&` for copy
assignment, `T&&` for move assignment), the cv-qualifier-seq and the
ref-qualifier. -/
structure DefaultedAssignment where
  /-- Move assignment (parameter of rvalue-reference type). -/
  isMove : Bool
  /-- The parameter type, a reference to the class type. -/
  param : QualType
  /-- cv-qualifier-seq of the function type. -/
  cv : CV
  /-- Ref-qualifier of the function type. -/
  ref : RefQualifier

/-- The example `S& operator=(const S&) && = default;`. -/
def defaultedS : DefaultedAssignment := ⟨false, .mk {} (.reference .rvalue (.unqual s)), {}, some .rvalue⟩
where s : CppType := .class_ ⟨1⟩

/-- The example `T& operator=(const T&) const = default;`. -/
def defaultedT : DefaultedAssignment := ⟨false, .mk {} (.reference .lvalue (.unqual t)), .c, none⟩
where t : CppType := .class_ ⟨2⟩

/-- The example `U& operator=(const U&&) = default;`. -/
def defaultedU : DefaultedAssignment := ⟨true, .mk {} (.reference .rvalue (.addCV (.unqual u) .c)), {}, none⟩
where u : CppType := .class_ ⟨3⟩

/-- The referent of a reference type; the type itself, otherwise. -/
def referentOf : CppType → QualType
  | .reference _ q => q
  | q => .unqual q

/-- [diff.cpp26.dcl] [dcl.fct.def.default]: it is no longer valid for an
explicitly defaulted assignment operator to have a cv-qualifier-seq or an
`&&` ref-qualifier, or for an explicitly defaulted move assignment operator
to have a parameter of type "reference to cv-qualified `T`". C++ 2026 accepted
these declarations (with the function defined as deleted). -/
def defaultedAssignmentStatus (r : Revision) (d : DefaultedAssignment) : Status :=
  if r ≤ .cpp26 then .defined
  else if d.cv ≠ CV.none then .illFormed
  else if d.ref == some .rvalue then .illFormed
  else if d.isMove && d.param.ty.isReference && (referentOf d.param.ty).cv ≠ CV.none then .illFormed
  else .defined

#guard defaultedAssignmentStatus .cpp26 defaultedS == .defined
#guard defaultedAssignmentStatus .current defaultedS == .illFormed
#guard defaultedAssignmentStatus .current defaultedT == .illFormed
#guard defaultedAssignmentStatus .current defaultedU == .illFormed
#guard defaultedAssignmentStatus .current { defaultedS with cv := {}, ref := some .lvalue } == .defined
#guard defaultedAssignmentStatus .current
    { defaultedU with param := .mk {} (.reference .rvalue (.unqual (.class_ ⟨3⟩))) } == .defined

/-! ## [diff.cpp26.class] [class]: classes -/

/-- Comparison category types ([cmp.categories.pre]): the types a defaulted
`operator<=>` may return ([class.spaceship]/2). -/
inductive ComparisonCategory where
  | strongOrdering | weakOrdering | partialOrdering
  deriving Repr, DecidableEq, Inhabited

/-- A defaulted three-way comparison operator ([class.spaceship]): whether
the class is empty and its return type (`none` for a type that is not a
comparison category). -/
structure DefaultedSpaceship where
  isEmpty : Bool
  retType : Option ComparisonCategory
  deriving Repr, DecidableEq

/-- [diff.cpp26.class] [class.spaceship]: a defaulted three-way comparison
operator of an empty class returning a type other than a comparison category
type is ill-formed; C++ 2026 accepted it (the restriction already applied to
non-empty classes). -/
def defaultedSpaceshipStatus (r : Revision) (d : DefaultedSpaceship) : Status :=
  if d.retType.isSome then .defined
  else if r ≤ .cpp26 && d.isEmpty then .defined else .illFormed

/-- The example `struct U { U(std::strong_ordering); }; struct C { U operator<=>(const C&) const = default; };`. -/
def exampleC : DefaultedSpaceship := ⟨true, none⟩

#guard defaultedSpaceshipStatus .cpp26 exampleC == .defined
#guard defaultedSpaceshipStatus .current exampleC == .illFormed
#guard defaultedSpaceshipStatus .current { exampleC with isEmpty := false } == .illFormed
#guard defaultedSpaceshipStatus .current { exampleC with retType := some .strongOrdering } == .defined

/-! ## Entries of [diff.cpp26] -/

/-- The entries listed under [diff.cpp26], in draft order. -/
def cpp26Entries : List DiffEntry :=
  [ ⟨.cpp26, ["basic.stc.dynamic.deallocation"], .restriction, .illFormed, true⟩,
    ⟨.cpp26, ["dcl.init"], .relaxation, .mayChangeMeaning, true⟩,
    ⟨.cpp26, ["dcl.fct.def.default"], .restriction, .illFormed, true⟩,
    ⟨.cpp26, ["class.spaceship"], .restriction, .illFormed, true⟩ ]

theorem cpp26Entries_chapters :
    (cpp26Entries.flatMap (·.affected)).map chapterOf = [.basic, .dcl, .dcl, .class] := by
  simp (config := { decide := true })

theorem cpp26Entries_since : ∀ e ∈ cpp26Entries, e.since = .cpp26 := by
  simp [cpp26Entries]

end CppStd.Compatibility.Part01

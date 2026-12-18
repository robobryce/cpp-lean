import CppStd.Templates.Part04.Inst

/-!
# [temp.inst]/17: the point of instantiation of a template specialization

The note of [temp.inst]/17 defers to [temp.point] for the point of
instantiation of a template specialization. This file gives the minimal local
definition of that notion which the implicit instantiations of [temp.inst]
need, and ties it to the instantiations this subclause requires, to the
contexts in which default arguments and separately instantiated constructs are
instantiated (/14, /16) and to the recursion of /18.
-/

namespace CppStd.Templates.Part04

/-! ## [temp.point] as used here: the reference that fixes the point -/

/-- [temp.point]/1, /4: the reference that triggers the implicit
instantiation of a specialization. Either the specialization is implicitly
instantiated because it is referenced from within another template
specialization in a context that depends on a template parameter — then the
point of instantiation of the enclosing specialization is what matters — or
the point of instantiation is fixed by the namespace scope declaration or
definition that refers to the specialization. -/
inductive ReferenceSite where
  /-- The namespace scope *declaration* or *definition* that refers to the
  specialization, at its position. -/
  | referringDeclaration (pos : Loc)
  /-- The reference is made from within another template specialization, in a
  context that depends on a template parameter; `enclosingPoint` is the
  point of instantiation of the enclosing specialization. -/
  | withinEnclosing (enclosingPoint : Loc)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.point]/1, /4, /5, /7: the kinds of specialization [temp.point]
distinguishes. -/
inductive PointKind where
  /-- A function template specialization, a member function template
  specialization, or a specialization for a member function or static data
  member of a class template ([temp.point]/1, /7). -/
  | functionLike
  /-- A class template specialization, a class member template
  specialization, or a specialization for a class member of a class template
  ([temp.point]/4, /7). -/
  | classLike
  deriving Repr, DecidableEq, Inhabited

/-- [temp.point]/1, /4, /5, /7: a point of instantiation of a specialization
within a translation unit, described by its position relative to the points
[temp.point] names. -/
inductive PointPlacement where
  /-- Immediately follows the namespace scope declaration or definition that
  refers to the specialization ([temp.point]/1). -/
  | afterReferringDeclaration
  /-- Immediately precedes the namespace scope declaration or definition that
  refers to the specialization ([temp.point]/4). -/
  | beforeReferringDeclaration
  /-- Is the point of instantiation of the enclosing specialization
  ([temp.point]/1). -/
  | atEnclosing
  /-- Immediately precedes the point of instantiation of the enclosing
  template ([temp.point]/4). -/
  | beforeEnclosing
  /-- Immediately follows the point of instantiation of the enclosing class
  template specialization ([temp.point]/5). -/
  | afterEnclosing
  /-- The point after the *declaration-seq* of the *translation-unit* (before
  the *private-module-fragment*, if any), or the end of the translation unit
  when the other point of instantiation lies in the *private-module-fragment*
  ([temp.point]/7). -/
  | afterDeclarationSeq
  deriving Repr, DecidableEq, Inhabited

/-- [temp.point]/1, /4: the point of instantiation determined by the
reference that triggers the instantiation of a specialization that is not a
virtual function. `previouslyInstantiated` tells whether the specialization is
instantiated previous to the instantiation of the enclosing template
([temp.point]/4, third bullet); if so, in the dependent case, the reference
causes no instantiation: there is no new point of instantiation. -/
def triggeringPoint (k : PointKind) (site : ReferenceSite) (previouslyInstantiated : Bool) :
    Option PointPlacement :=
  match k, site with
  | .functionLike, .withinEnclosing _ => some .atEnclosing
  | .functionLike, .referringDeclaration _ => some .afterReferringDeclaration
  | .classLike, .withinEnclosing _ =>
    if previouslyInstantiated then none else some .beforeEnclosing
  | .classLike, .referringDeclaration _ => some .beforeReferringDeclaration

/-- [temp.point]/7: the points of instantiation of a specialization within a
translation unit. A specialization for a function template, a member function
template, or a member function or static data member of a class template may
have multiple points of instantiation: the point determined by the reference
lies within the *declaration-seq* of the *translation-unit* or within its
*private-module-fragment*, and the point after the *declaration-seq* (the end
of the translation unit, respectively) is also a point of instantiation. A
specialization for a class template has at most one point of instantiation
within a translation unit. -/
def pointsOfInstantiation (k : PointKind) (site : ReferenceSite)
    (previouslyInstantiated : Bool) : List PointPlacement :=
  match triggeringPoint k site previouslyInstantiated with
  | none => []
  | some p =>
    match k with
    | .functionLike => [p, .afterDeclarationSeq]
    | .classLike => [p]

/-- [temp.point]/5: if a virtual function is implicitly instantiated, its
point of instantiation is immediately following the point of instantiation of
its enclosing class template specialization, whatever the context of the
reference. -/
def virtualMemberFunctionPoint : PointPlacement := .afterEnclosing

/-! ## The facts of [temp.point] the instantiations of [temp.inst] rely on -/

/-- [temp.point]/1: a member function or static data member of a class
template specialization that is instantiated because it is referenced from
within the specialization, in a context depending on a template parameter,
is instantiated at the point of instantiation of the enclosing
specialization. -/
theorem triggeringPoint_functionLike_withinEnclosing (e : Loc) :
    triggeringPoint .functionLike (.withinEnclosing e) true = some .atEnclosing ∧
    triggeringPoint .functionLike (.withinEnclosing e) false = some .atEnclosing := ⟨rfl, rfl⟩

/-- [temp.point]/1: otherwise, the point of instantiation of a function
template specialization (or member function or static data member of a class
template) immediately follows the namespace scope declaration or definition
that refers to it. -/
theorem triggeringPoint_functionLike_referringDeclaration (d : Loc) :
    triggeringPoint .functionLike (.referringDeclaration d) false = some .afterReferringDeclaration :=
  rfl

/-- [temp.point]/4: a class template specialization (or class member or class
member template specialization) referenced from within another template
specialization in a dependent context, and not instantiated previous to the
instantiation of the enclosing template, is instantiated immediately before
the point of instantiation of the enclosing template. -/
theorem triggeringPoint_classLike_withinEnclosing (e : Loc) :
    triggeringPoint .classLike (.withinEnclosing e) false = some .beforeEnclosing := rfl

/-- [temp.point]/4, third bullet: a class member already instantiated before
the instantiation of the enclosing template is not instantiated again at
the reference from within the enclosing template: no point of instantiation
arises from that reference. -/
theorem triggeringPoint_classLike_previouslyInstantiated (e : Loc) :
    triggeringPoint .classLike (.withinEnclosing e) true = none := rfl

/-- [temp.point]/4: otherwise, the point of instantiation of a class template
specialization immediately precedes the namespace scope declaration or
definition that refers to it. -/
theorem triggeringPoint_classLike_referringDeclaration (d : Loc) :
    triggeringPoint .classLike (.referringDeclaration d) true = some .beforeReferringDeclaration ∧
    triggeringPoint .classLike (.referringDeclaration d) false = some .beforeReferringDeclaration :=
  ⟨rfl, rfl⟩

/-- [temp.point]/7: a specialization for a class template has at most one
point of instantiation within a translation unit. -/
theorem pointsOfInstantiation_classLike_atMostOne (site : ReferenceSite) (prev : Bool) :
    (pointsOfInstantiation .classLike site prev).length ≤ 1 := by
  cases prev <;> cases site <;> simp [pointsOfInstantiation, triggeringPoint] <;> omega

/-- [temp.point]/7: a specialization for a function template, a member
function template, or a member function or static data member of a class
template has the point after the *declaration-seq* of the translation unit
(the end of the translation unit) as a point of instantiation, in addition to
the point determined by the reference. -/
theorem pointsOfInstantiation_functionLike_eq (site : ReferenceSite) (prev : Bool) :
    pointsOfInstantiation .functionLike site prev =
      [(triggeringPoint .functionLike site prev).getD .afterReferringDeclaration,
        .afterDeclarationSeq] := by
  cases site <;> simp [pointsOfInstantiation, triggeringPoint]

/-- [temp.point]/7: a function-like specialization has two points of
instantiation in the translation unit, whatever the site of the reference. -/
theorem pointsOfInstantiation_functionLike_length (site : ReferenceSite) (prev : Bool) :
    (pointsOfInstantiation .functionLike site prev).length = 2 := by
  rw [pointsOfInstantiation_functionLike_eq]; rfl

/-- [temp.point]/7: the end-of-translation-unit point is a point of
instantiation of every function-like specialization. -/
theorem afterDeclarationSeq_of_functionLike (site : ReferenceSite) (prev : Bool) :
    PointPlacement.afterDeclarationSeq ∈ pointsOfInstantiation .functionLike site prev := by
  rw [pointsOfInstantiation_functionLike_eq]; simp

/-- [temp.point]/1, /4: the point determined by a reference from a namespace
scope declaration is on the side of the declaration appropriate to the kind:
after it for functions and static data members, before it for classes. -/
theorem triggeringPoint_referringDeclaration_side (k : PointKind) (d : Loc) :
    (triggeringPoint k (.referringDeclaration d) false).isSome = true ∧
    (∀ p ∈ triggeringPoint k (.referringDeclaration d) false,
      (k = .functionLike ∧ p = .afterReferringDeclaration) ∨
        (k = .classLike ∧ p = .beforeReferringDeclaration)) := by
  cases k <;> simp [triggeringPoint]

/-- [temp.point]/1, /4: a reference from within an enclosing specialization
never places a class after its enclosing template, nor a function before the
enclosing specialization: class members are instantiated immediately before
the enclosing template's point of instantiation, member functions and static
data members at the enclosing specialization's point of instantiation. -/
theorem triggeringPoint_withinEnclosing_side (k : PointKind) (e : Loc) :
    ∀ p ∈ triggeringPoint k (.withinEnclosing e) false,
      (k = .functionLike ∧ p = .atEnclosing) ∨ (k = .classLike ∧ p = .beforeEnclosing) := by
  cases k <;> simp [triggeringPoint]

/-! ## [temp.inst]/17: the points of instantiation of the instantiations a use requires -/

/-- [temp.point]/1, /4 as used by [temp.inst]/2, /4: a class template
specialization is class-like; a member function of a class template
specialization is function-like. -/
def ZInst.pointKind : ZInst → PointKind
  | .class_ _ => .classLike
  | .member _ _ => .functionLike

/-- [temp.inst]/17: the points of instantiation, within the translation unit
of the use, of the implicit instantiations that the uses require
([temp.inst]/2, /4, /5, /7): every required instantiation has a point of
instantiation ([temp.point]), and a use contributes no point for an
instantiation it does not require. -/
def requiredInstantiationPoints (uses : List (ZUse × ReferenceSite)) (previouslyInstantiated : Bool) :
    List (ZInst × PointPlacement) :=
  uses.flatMap fun (u, site) =>
    (ZUse.references u).flatMap fun (z, k, c) =>
      if implicitlyInstantiated k false c then
        (pointsOfInstantiation z.pointKind site previouslyInstantiated).map fun p => (z, p)
      else []

/-- [temp.inst]/17: a use contributes points of instantiation only for the
instantiations it requires, and only points of instantiation of that
specialization. -/
theorem mem_requiredInstantiationPoints (uses : List (ZUse × ReferenceSite)) (prev : Bool)
    (z : ZInst) (p : PointPlacement) :
    (z, p) ∈ requiredInstantiationPoints uses prev ↔
      ∃ u site, (u, site) ∈ uses ∧ ∃ k c, (z, k, c) ∈ ZUse.references u ∧
        implicitlyInstantiated k false c = true ∧ p ∈ pointsOfInstantiation z.pointKind site prev := by
  constructor
  · intro h
    rw [requiredInstantiationPoints, List.mem_flatMap] at h
    obtain ⟨⟨u, site⟩, hu, hm⟩ := h
    rw [List.mem_flatMap] at hm
    obtain ⟨⟨z', k, c⟩, hz', hsome⟩ := hm
    simp only [] at hsome
    by_cases htrig : implicitlyInstantiated k false c = true
    · rw [htrig, ite_eq_left rfl] at hsome
      rw [List.mem_map] at hsome
      obtain ⟨p', hmem, heq⟩ := hsome
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨u, site, hu, k, c, hz', htrig, hmem⟩
    · rw [ite_eq_right htrig] at hsome
      exact absurd hsome (by simp)
  · rintro ⟨u, site, hu, k, c, hz', htrig, hp⟩
    rw [requiredInstantiationPoints, List.mem_flatMap]
    refine ⟨⟨u, site⟩, hu, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨⟨z, k, c⟩, hz', ?_⟩
    simp only []
    rw [htrig, ite_eq_left rfl, List.mem_map]
    exact ⟨p, hp, rfl⟩

/-- [temp.inst]/6 example with [temp.inst]/17: `Z<int> a; Z<char>* p;
Z<double>* q; p->g();` at namespace scope. `Z<int>` and `Z<char>` each have a
single point of instantiation, immediately before the declarations referring
to them; `Z<char>::g` has two: immediately after the referring declaration and
after the *declaration-seq* of the translation unit. Nothing makes a point of
instantiation for `Z<double>` or `Z<char>::f`. -/
example :
    let z (t : Ty) : SpecId := ⟨⟨0⟩, [.type t]⟩
    let uses : List (ZUse × ReferenceSite) :=
      [(.object (z .int), .referringDeclaration ⟨0, 1⟩),
        (.pointer (z .char), .referringDeclaration ⟨0, 2⟩),
        (.pointer (z .double), .referringDeclaration ⟨0, 3⟩),
        (.memberCall (z .char) "g", .referringDeclaration ⟨0, 4⟩)]
    requiredInstantiationPoints uses false =
      [(ZInst.class_ (z .int), .beforeReferringDeclaration),
        (ZInst.class_ (z .char), .beforeReferringDeclaration),
        (ZInst.member (z .char) "g", .afterReferringDeclaration),
        (ZInst.member (z .char) "g", .afterDeclarationSeq)] := by decide

/-- [temp.inst]/17: the specialization `Z<double>`, merely named through a
pointer, gets no point of instantiation from that use. -/
example :
    let z (t : Ty) : SpecId := ⟨⟨0⟩, [.type t]⟩
    (ZInst.class_ (z .double), .beforeReferringDeclaration) ∉
      requiredInstantiationPoints
        [(.pointer (z .double), .referringDeclaration ⟨0, 3⟩)] false := by decide

/-- [temp.inst]/18 example with [temp.inst]/17: within `X<T>`, the member
`X<T*> a;` refers to `X<T*>` from inside a template specialization in a
context depending on a template parameter, so `X<T*>` is instantiated
immediately before the point of instantiation of `X<T>`: the recursion of the
example proceeds backwards through the points of instantiation. Once
`X<T*>` has been instantiated, a further such reference causes no
instantiation. -/
example :
    pointsOfInstantiation .classLike (.withinEnclosing ⟨0, 7⟩) false = [.beforeEnclosing] ∧
    pointsOfInstantiation .classLike (.withinEnclosing ⟨0, 7⟩) true = [] := by decide

/-- [temp.point]/2 and [temp.inst]/14, /16: the point at which a default
argument, or another separately instantiated construct, is instantiated is
the point of instantiation of the function template or member function
specialization that requires it. -/
theorem constructInstantiationContext_point {Scope Access} (f : FunctionSpecInfo Scope Access)
    (pointOfInstantiation : Loc) (defaultArgDefinitionScope : Scope) :
    (defaultArgumentInstantiationContext f pointOfInstantiation defaultArgDefinitionScope).point
      = pointOfInstantiation ∧
    (separateConstructInstantiationContext f pointOfInstantiation).point = pointOfInstantiation :=
  ⟨rfl, rfl⟩

end CppStd.Templates.Part04

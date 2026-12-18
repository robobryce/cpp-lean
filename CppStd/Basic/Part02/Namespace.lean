import CppStd.Basic.Part02.Member

/-!
# [namespace.qual] and [basic.lookup.udir]: qualified lookup in namespaces
-/

namespace CppStd.Basic.Part02

/-! ## [basic.lookup.udir]/1: namespace names only -/

/-- [basic.lookup.udir]/1: in a `using-directive` or a `namespace-alias-definition`,
during the lookup for a `namespace-name` or for a name in a
`nested-name-specifier`, only namespace names are considered. -/
def namespaceNamesOnly : DeclKind → Bool
  | .namespace_ => true
  | _ => false

/-- The lookup result of such a restricted lookup. -/
def namespaceOnlyLookup (ds : List Decl) : List Decl := applyRestriction namespaceNamesOnly false ds

/-! ## [namespace.def]: the inline namespace set -/

namespace Program

/-- The elements of the inline namespace set of the namespace `N` ([namespace.def]):
the inline namespaces nested (directly or indirectly, through inline namespaces)
in `N`. -/
def inlineNamespaceSetAux (p : Program) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, cur =>
    cur :: ((p.nestedNamespaces cur).filter fun c => (p.scope c).ns.isInline).flatMap
      (p.inlineNamespaceSetAux fuel)

/-- The inline namespace set of `N`, including `N` itself. -/
def inlineNamespaceSet (p : Program) (N : Nat) : List Nat :=
  N :: ((p.nestedNamespaces N).filter fun c => (p.scope c).ns.isInline).flatMap
      (p.inlineNamespaceSetAux (p.scopes.length + 1))

/-- The `using-directive`s of a namespace scope that precede the point `P`. -/
def usingDirectivesPreceding (p : Program) (P : Point) (N : Nat) : List UsingDirective :=
  ((p.scope N).ns.usingDirectives).filter (·.locus < P)

/-- The `using-directive`s preceding `P` that inhabit `N` or an element of
`N`'s inline namespace set ([namespace.qual]/1). -/
def usingDirectivesOf (p : Program) (P : Point) (N : Nat) : List UsingDirective :=
  (p.inlineNamespaceSet N).flatMap (p.usingDirectivesPreceding P)

end Program

/-! ## [namespace.qual]/1–4: Qualified name lookup in a namespace -/

namespace Program

/-- [namespace.qual]/1: the search in the scope of the namespace `N` itself,
which additionally searches every element of its inline namespace set. The
hiding rule of [basic.lookup.general]/4 is applied to this search alone. -/
def namespaceOwnSearch (p : Program) (tu : Nat) (P : Point) (N : Nat) (n : Name) : List Decl :=
  discardHiddenTypes ((p.inlineNamespaceSet N).flatMap fun M => p.singleSearch tu P M n)

/-- [namespace.qual]/1: qualified name lookup in a namespace `N`; if nothing is
found in `N` or its inline namespace set, the results are those of qualified
lookup in each namespace nominated by a `using-directive` that precedes the
point and inhabits `N` or an element of its inline namespace set. `visited`
is the chain of namespaces nominated so far; each is searched at most once
([namespace.qual]/3]). -/
def qualifiedNamespaceLookupAux (p : Program) (tu : Nat) (P : Point) (n : Name) : Nat → List Nat → Nat →
    List Decl
  | 0, _, _ => []
  | fuel + 1, visited, N =>
    let own := p.namespaceOwnSearch tu P N n
    if !own.isEmpty then own
    else
      (p.usingDirectivesOf P N).flatMap fun ud =>
        if visited.contains ud.nominated then [] else p.qualifiedNamespaceLookupAux tu P n fuel (N :: visited) ud.nominated

/-- Qualified name lookup in the namespace `N` from point `P`. -/
def qualifiedNamespaceLookup (p : Program) (tu : Nat) (P : Point) (N : Nat) (n : Name) : List Decl :=
  p.qualifiedNamespaceLookupAux tu P n (p.scopes.length + 1) [] N

-- [namespace.qual]/4: class and enumeration declarations found in one
-- namespace are not discarded because of declarations found in other searches.
theorem qualifiedNamespaceLookup_noCrossHiding (p : Program) (tu : Nat) (P : Point) (N : Nat) (n : Name)
    (d : Decl) (hd : d ∈ p.namespaceOwnSearch tu P N n) :
    d ∈ p.qualifiedNamespaceLookup tu P N n := by
  cases hown : p.namespaceOwnSearch tu P N n with
  | nil => rw [hown] at hd; exact absurd hd (by simp)
  | cons _ _ =>
    rw [hown] at hd
    simp only [qualifiedNamespaceLookup, qualifiedNamespaceLookupAux, hown, Bool.not_eq_true',
      List.isEmpty_cons, ite_true]
    exact hd

end Program

/-! ### Checks -/

namespace NamespaceChecks

/-- `int x;` at global scope. -/
def x : Decl := Decl.mkSimple 1 0 (.ordinary "x") .variable_ 1

/-- Namespace scopes `Y = 1`, `Z = 2`, `A = 3`, `B = 4`, `AB = 5` in the global namespace `0`. -/
def ns (id : Nat) (uds : List Nat := []) : Scope :=
  { id := id, kind := .namespace, parent := some 0, ns := { usingDirectives := uds.map (⟨·, 0⟩) } }

/-- The program of the example of [namespace.qual]/1. -/
def prog : Program :=
  {
    scopes := { id := 0, kind := .namespace } :: [ns 1, ns 2, ns 3 [1], ns 4 [2], ns 5 [3, 4]],
    units := [{ id := 0 }],
    decls :=
      [Decl.mkSimple 10 1 (.ordinary "f") .function 10, Decl.mkSimple 11 1 (.ordinary "h") .function 11,
        Decl.mkSimple 12 2 (.ordinary "h") .function 12,
        Decl.mkSimple 13 3 (.ordinary "f") .function 13, Decl.mkSimple 14 3 (.ordinary "g") .function 14,
        Decl.mkSimple 15 3 (.ordinary "i") .variable_ 15,
        Decl.mkSimple 16 4 (.ordinary "f") .function 16, Decl.mkSimple 17 4 (.ordinary "i") .variable_ 17,
        Decl.mkSimple 18 5 (.ordinary "g") .function 18] }

#guard (prog.qualifiedNamespaceLookup 0 100 5 (.ordinary "g")).map (·.id) == [18]
#guard (prog.qualifiedNamespaceLookup 0 100 5 (.ordinary "f")).map (·.id) == [13, 16]
#guard (prog.qualifiedNamespaceLookup 0 100 5 (.ordinary "x")).map (·.id) == []
#guard (prog.qualifiedNamespaceLookup 0 100 5 (.ordinary "i")).map (·.id) == [15, 17]
#guard (prog.qualifiedNamespaceLookup 0 100 5 (.ordinary "h")).map (·.id) == [11, 12]
-- The using-directives precede the point of the lookup.
#guard (prog.qualifiedNamespaceLookup 0 100 3 (.ordinary "h")).map (·.id) == [11]
def progLate : Program :=
  { prog with scopes := prog.scopes.map fun s =>
    if s.id == 3 then { s with ns := { usingDirectives := [⟨1, 200⟩] } } else s }
#guard (progLate.qualifiedNamespaceLookup 0 100 3 (.ordinary "h")).map (·.id) == []

/-- The example of the [namespace.qual]/2 note: `BC::a` and `BD::a` find `A::a` twice. -/
def prog2 : Program :=
  {
    scopes := [{ id := 0, kind := .namespace }, ns 1, ns 2 [1], ns 3 [1], ns 4 [2, 3], ns 5 [2],
      { id := 6, kind := .namespace, parent := some 0 }],
    units := [{ id := 0 }],
    decls := [Decl.mkSimple 1 1 (.ordinary "a") .variable_ 1,
      { Decl.mkSimple 2 6 (.ordinary "a") .usingDeclarator 2 with names := [1] }] }
#guard (prog2.qualifiedNamespaceLookup 0 100 4 (.ordinary "a")).map (·.id) == [1, 1]
#guard (prog2.qualifiedNamespaceLookup 0 100 5 (.ordinary "a")).map (·.id) == [1]
#guard (LookupOutcome.ofDeclarations (prog2.qualifiedNamespaceLookup 0 100 4 (.ordinary "a"))).conformance =
  CppStd.Conformance.wellFormed

/-- The example of [namespace.qual]/3: two namespaces nominating each other are each searched once. -/
def prog3 : Program :=
  {
    scopes := [{ id := 0, kind := .namespace }, ns 1 [2], ns 2 [1]],
    units := [{ id := 0 }],
    decls := [Decl.mkSimple 1 1 (.ordinary "a") .variable_ 1, Decl.mkSimple 2 2 (.ordinary "b") .variable_ 2] }
#guard (prog3.qualifiedNamespaceLookup 0 100 1 (.ordinary "a")).map (·.id) == [1]
#guard (prog3.qualifiedNamespaceLookup 0 100 2 (.ordinary "a")).map (·.id) == [1]
#guard (prog3.qualifiedNamespaceLookup 0 100 1 (.ordinary "b")).map (·.id) == [2]
#guard (prog3.qualifiedNamespaceLookup 0 100 2 (.ordinary "b")).map (·.id) == [2]

/-- The example of [namespace.qual]/4: `C::x` is `A::x` of type `int`, `C::y` is ambiguous. -/
def structX : Decl := Decl.mkSimple 3 1 (.ordinary "x") .class_ 3
def intX : Decl := Decl.mkSimple 4 1 (.ordinary "x") .variable_ 4
def intY : Decl := Decl.mkSimple 5 1 (.ordinary "y") .variable_ 5
def structY : Decl := Decl.mkSimple 6 2 (.ordinary "y") .class_ 6
def prog4 : Program :=
  {
    scopes := [{ id := 0, kind := .namespace }, ns 1, ns 2, ns 3 [1, 2]],
    units := [{ id := 0 }],
    decls := [structX, intX, intY, structY] }
#guard (prog4.qualifiedNamespaceLookup 0 100 3 (.ordinary "x")).map (·.id) == [4]
#guard (prog4.qualifiedNamespaceLookup 0 100 3 (.ordinary "y")).map (·.id) == [5, 6]
#guard (LookupOutcome.ofDeclarations (prog4.qualifiedNamespaceLookup 0 100 3 (.ordinary "y"))).conformance =
  CppStd.Conformance.illFormed

/-- An inline namespace's members are found as if members of the enclosing namespace ([namespace.def], [namespace.qual]/1]). -/
def prog5 : Program :=
  {
    scopes := [{ id := 0, kind := .namespace },
      { id := 1, kind := .namespace, parent := some 0 },
      { id := 2, kind := .namespace, parent := some 1, ns := { isInline := true } },
      { id := 3, kind := .namespace, parent := some 2, ns := { isInline := true } },
      { id := 4, kind := .namespace, parent := some 3 }],
    units := [{ id := 0 }],
    decls := [Decl.mkSimple 1 2 (.ordinary "a") .variable_ 1, Decl.mkSimple 2 3 (.ordinary "b") .variable_ 2,
      Decl.mkSimple 3 4 (.ordinary "c") .variable_ 3] }
#guard prog5.inlineNamespaceSet 1 == [1, 2, 3]
#guard prog5.inlineNamespaceSet 3 == [3]
#guard (prog5.namespaceOwnSearch 0 100 1 (.ordinary "a")).map (·.id) == [1]
#guard (prog5.namespaceOwnSearch 0 100 1 (.ordinary "b")).map (·.id) == [2]
#guard (prog5.namespaceOwnSearch 0 100 1 (.ordinary "c")).map (·.id) == []
-- A `using-directive` in an inline namespace inhabits the enclosing namespace for [namespace.qual]/1.
def prog6 : Program :=
  { prog5 with
    scopes := prog5.scopes.map fun s =>
      if s.id == 2 then { s with ns := { isInline := true, usingDirectives := [⟨4, 0⟩] } } else s }
#guard (prog6.usingDirectivesOf 100 1).map (·.nominated) == [4]
#guard (prog6.qualifiedNamespaceLookup 0 100 1 (.ordinary "c")).map (·.id) == [3]

/-- [basic.lookup.udir]/1: a namespace-alias-definition or using-directive ignores non-namespace names. -/
def fdecl : Decl := Decl.mkSimple 7 0 (.ordinary "Y") .function 7
#guard (namespaceOnlyLookup [fdecl, { fdecl with kind := .namespace_ }]).map (·.id) == [7]
#guard (namespaceOnlyLookup [fdecl]).map (·.id) == []

end NamespaceChecks

end CppStd.Basic.Part02

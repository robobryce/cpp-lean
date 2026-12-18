import CppStd.Basic.Part02.Namespace

/-!
# [basic.lookup.unqual]: unqualified name lookup
-/

namespace CppStd.Basic.Part02

/-! ## [basic.lookup.unqual]/1: Active using-directives -/

/-- A `using-directive` together with the scope it inhabits. -/
structure ActiveUsingDirective where
  /-- Scope inhabiting the directive. -/
  scope : Nat
  /-- The directive. -/
  ud : UsingDirective
  deriving Repr, DecidableEq, Inhabited

namespace Program

/-- The `using-directive`s inhabiting `S` that precede `P`. -/
def ownUsingDirectivesPreceding (p : Program) (P : Point) (S : Nat) : List ActiveUsingDirective :=
  ((p.scope S).ns.usingDirectives).filter (·.locus < P) |>.map (⟨S, ·⟩)

/-- One step towards the active `using-directive`s of `S` at `P`: the directives
in `S` preceding `P`, and those preceding `P` inhabiting the scope of a
namespace nominated by an already active directive. -/
def activeUsingDirectivesStep (p : Program) (P : Point) (S : Nat) (active : List ActiveUsingDirective) :
    List ActiveUsingDirective :=
  let viaActive := active.flatMap fun a => p.ownUsingDirectivesPreceding P a.ud.nominated
  (active ++ p.ownUsingDirectivesPreceding P S ++ viaActive).eraseDups

/-- The fixed-point computation of the active directives, with `fuel` steps. -/
def activeUsingDirectivesAux (p : Program) (P : Point) (S : Nat) : Nat → List ActiveUsingDirective
  | 0 => []
  | fuel + 1 => p.activeUsingDirectivesStep P S (p.activeUsingDirectivesAux P S fuel)

/-- [basic.lookup.unqual]/1: a `using-directive` is *active* in a scope `S` at a
program point `P` if it precedes `P` and inhabits either `S` or the scope of a
namespace nominated by a `using-directive` that is active in `S` at `P`; the
least fixed point of the step, reached in at most as many steps as there are
`using-directive`s. -/
def activeUsingDirectives (p : Program) (P : Point) (S : Nat) : List ActiveUsingDirective :=
  p.activeUsingDirectivesAux P S
    (p.scopes.foldl (fun n s => n + s.ns.usingDirectives.length) 0 + 1)

/-- Whether the directive `ud` inhabiting `s` is active in `S` at `P`. -/
def usingDirectiveActive (p : Program) (P : Point) (S : Nat) (a : ActiveUsingDirective) : Bool :=
  (p.activeUsingDirectives P S).contains a

end Program

/-! ## [basic.lookup.unqual]/2, /3: Unqualified search -/

namespace Program

/-- A search in the scope `S` from the point of `ctx`: a member search if `S`
is a class scope, a single search otherwise ([class.member.lookup]/1). -/
def searchInScope (p : Program) (ctx : MemberContext) (S : Nat) (n : Name) : List Decl :=
  if (p.scope S).isClass then (p.memberSearch ctx S n).getD [] |>.map p.decl
  else if (p.scope S).isNamespace then p.namespaceOwnSearch ctx.tu ctx.point S n
  else p.singleSearch ctx.tu ctx.point S n

/-- [basic.lookup.unqual]/2: the results an unqualified search in `S` from
`ctx.point` (whose scope is `scopeAtP`) includes: the search in `S` and, for
every scope `U` containing `P` that is or is contained by `S`, each namespace
contained by `S` nominated by a `using-directive` active in `U` at `P`. -/
def unqualifiedSearchResults (p : Program) (ctx : MemberContext) (scopeAtP : Nat) (S : Nat) (n : Name) :
    List Decl :=
  let own := p.searchInScope ctx S n
  let containing := (p.scopeChain scopeAtP).filter fun U => U == S || p.scopeContains S U
  let nominated :=
    (containing.flatMap (p.activeUsingDirectives ctx.point)).map (·.ud.nominated) |>.filter (p.scopeContains S ·) |>.eraseDups
  own ++ nominated.flatMap (p.searchInScope ctx · n)

/-- [basic.lookup.unqual]/2: the unqualified search in `S`, continuing with the
parent scope of `S` when nothing is found. -/
def unqualifiedSearchAux (p : Program) (ctx : MemberContext) (scopeAtP : Nat) : Nat → Nat → Name → List Decl
  | 0, _, _ => []
  | fuel + 1, S, n =>
    let r := p.unqualifiedSearchResults ctx scopeAtP S n
    if !r.isEmpty then r
    else match (p.scope S).parent with
      | none => []
      | some t => p.unqualifiedSearchAux ctx scopeAtP fuel t n

/-- [basic.lookup.unqual]/2: the unqualified search in `S` from `ctx.point`. -/
def unqualifiedSearchIn (p : Program) (ctx : MemberContext) (scopeAtP : Nat) (S : Nat) (n : Name) : List Decl :=
  p.unqualifiedSearchAux ctx scopeAtP (p.scopes.length + 1) S n

/-- [basic.lookup.unqual]/3: unqualified name lookup from a program point
performs an unqualified search in its immediate scope. -/
def unqualifiedNameLookup (p : Program) (ctx : MemberContext) (scopeAtP : Nat) (n : Name) : List Decl :=
  p.unqualifiedSearchIn ctx scopeAtP scopeAtP n

end Program

/-! ## [basic.lookup.unqual]/4: Unqualified names -/

/-- Where a name appears, for the definition of an unqualified name. -/
inductive NameContext where
  /-- A name that is not preceded by a qualification or member access. -/
  | unqualified
  /-- The name immediately follows a `nested-name-specifier`. -/
  | afterNestedNameSpecifier
  /-- The name immediately follows `.` or `->` in a class-member-access-expression. -/
  | afterMemberAccess
  /-- The name follows the `template` keyword or `~`, possibly after those. -/
  | afterTemplateOrTilde (inner : NameContext)
  deriving Repr, DecidableEq, Inhabited

/-- [basic.lookup.unqual]/4: an unqualified name is a name that does not
immediately follow a `nested-name-specifier` or the `.` or `->` of a
class-member-access-expression, possibly after the `template` keyword or `~`. -/
def NameContext.isUnqualified : NameContext → Bool
  | .unqualified => true
  | .afterNestedNameSpecifier | .afterMemberAccess => false
  | .afterTemplateOrTilde inner => inner.isUnqualified

/-- [basic.lookup.unqual]/4: unless otherwise specified, an unqualified name
undergoes unqualified name lookup from the point where it appears; a qualified
name does not. -/
def NameContext.lookupKind (c : NameContext) : Option Point → Option Point :=
  if c.isUnqualified then id else fun _ => none

theorem NameContext.isUnqualified_of_inner (c : NameContext) :
    (NameContext.afterTemplateOrTilde c).isUnqualified = c.isUnqualified := by cases c <;> rfl

/-! ## [basic.lookup.unqual]/5: Component names of conversion-type-ids -/

/-- [basic.lookup.unqual]/5: an unqualified name that is a component name of a
`type-specifier` or `ptr-operator` of a `conversion-type-id` is looked up in
the same fashion as the `conversion-function-id` in which it appears (a search
in the scope of the class `objClass` of the object expression); if that finds
nothing, it undergoes unqualified name lookup. In each case only names that
denote types or templates whose specializations are types are considered. -/
def conversionTypeComponentLookup (p : Program) (ctx : MemberContext) (scopeAtP objClass : Nat) (n : Name) :
    List Decl :=
  let member := (p.memberSearch ctx objClass n).getD [] |>.map p.decl
  let r := if !member.isEmpty then member else p.unqualifiedNameLookup ctx scopeAtP n
  applyRestriction (fun _ => true) true r

/-- [basic.lookup.unqual]/6: in a friend declaration whose `declarator-id` is a
qualified-id designating a class or namespace `S`, lookup for an unqualified
name appearing after the `declarator-id` performs a search in the scope
associated with `S`; if that finds nothing, the name undergoes unqualified name lookup. -/
def friendDeclaratorLookup (p : Program) (ctx : MemberContext) (scopeAtP : Nat) (S : Nat) (n : Name) :
    List Decl :=
  let inS := p.searchInScope ctx S n
  if !inS.isEmpty then inS else p.unqualifiedNameLookup ctx scopeAtP n

/-! ### Checks -/

namespace UnqualChecks

def globalScope : Scope := { id := 0, kind := .namespace }

/-- The example of [basic.lookup.general]/... `f(s)` vs ADL is in [basic.lookup.argdep];
here: a block scope `1` in the global namespace `0`, with `using namespace N` (`N = 2`) at the global scope. -/
def prog : Program :=
  { scopes := [globalScope, { id := 1, kind := .block, parent := some 0 },
      { id := 2, kind := .namespace, parent := some 0 },
      { id := 3, kind := .namespace, parent := some 2 },
      { id := 4, kind := .namespace, parent := some 0, ns := { usingDirectives := [⟨2, 5⟩] } }],
    units := [{ id := 0 }],
    decls := [Decl.mkSimple 1 0 (.ordinary "a") .variable_ 1, Decl.mkSimple 2 2 (.ordinary "b") .variable_ 2,
      Decl.mkSimple 3 3 (.ordinary "c") .variable_ 3, Decl.mkSimple 4 1 (.ordinary "d") .variable_ 4] }
def ctx : MemberContext := { tu := 0, point := 100 }

-- No using-directive is active in the global scope at any point.
#guard prog.activeUsingDirectives 100 0 == []
-- The directive in `4` nominating `2` is active in `4` after its locus.
#guard (prog.activeUsingDirectives 100 4).map (·.ud.nominated) == [2]
#guard (prog.activeUsingDirectives 3 4) == []

/-- `using namespace N;` at global scope, with `N` itself containing `using namespace M;` (`M = 3`). -/
def prog2 : Program :=
  { prog with scopes := prog.scopes.map fun s =>
    if s.id == 0 then { s with ns := { usingDirectives := [⟨2, 10⟩] } }
    else if s.id == 2 then { s with ns := { usingDirectives := [⟨3, 1⟩] } } else s }
-- The directive in `N` is active in the global scope through the active directive nominating `N`.
#guard (prog2.activeUsingDirectives 100 0).map (·.scope) == [0, 2]
#guard (prog2.activeUsingDirectives 5 0).map (·.scope) == []
-- It is not active in the block scope: the directive inhabits neither.
#guard prog2.activeUsingDirectives 100 1 == []

-- Unqualified search from the block scope finds `d` there and `b` via the using-directive.
#guard (prog2.unqualifiedSearchIn ctx 1 0 (.ordinary "b")).map (·.id) == [2]
#guard (prog2.unqualifiedSearchIn ctx 1 0 (.ordinary "c")).map (·.id) == [3]
#guard (prog2.unqualifiedNameLookup ctx 1 (.ordinary "a")).map (·.id) == [1]
#guard (prog2.unqualifiedNameLookup ctx 1 (.ordinary "d")).map (·.id) == [4]
#guard (prog2.unqualifiedNameLookup ctx 1 (.ordinary "e")).map (·.id) == []

/-- The example of [basic.lookup.unqual]/6. -/
def alias (id s : Nat) (n : String) : Decl := Decl.mkSimple id s (.ordinary n) .typeAlias id
def fn (id s : Nat) (n : String) : Decl := Decl.mkSimple id s (.ordinary n) .function id

/-- Scopes: `A = 1` (with inline `N = 2`), `X0 = 3`, `W = 4`, `X = 5` (nested in `W`), `B = 6`, `Y = 7`. -/
def scopes : List Scope :=
  [globalScope, { id := 1, kind := .namespace, parent := some 0 },
    { id := 2, kind := .namespace, parent := some 1, ns := { isInline := true } },
    { id := 3, kind := .class_, parent := some 0, cls := some 3 },
    { id := 4, kind := .class_, parent := some 0, cls := some 4 },
    { id := 5, kind := .class_, parent := some 4, cls := some 5 },
    { id := 6, kind := .namespace, parent := some 0 },
    { id := 7, kind := .class_, parent := some 6, cls := some 7 }]

/-- `struct X : X0`. -/
def graph : ClassGraph := { bases := [(5, [⟨false, 3⟩])] }

/-- The declarations of the example. -/
def prog3 : Program :=
  { scopes := scopes, units := [{ id := 0 }], graph := graph,
    decls := [alias 1 0 "I", alias 2 0 "D", alias 3 0 "F", alias 4 2 "C", alias 5 1 "F",
      fn 6 1 "f", { fn 7 1 "f" with entity := ⟨7⟩, locus := 7 }, { fn 8 1 "f" with locus := 8 },
      { fn 9 1 "f" with locus := 9 }, alias 10 3 "F", alias 11 4 "D",
      fn 12 5 "g", { fn 13 5 "g" with locus := 13 }, { fn 14 5 "g" with locus := 14 },
      alias 15 6 "I", alias 16 6 "F"] }
def ctx3 : MemberContext := { tu := 0, point := 200, bases := graph.basesOf }

-- `friend void A::f(I);`: `I` is not declared in `A`, so it is found by unqualified lookup in `B`.
#guard (friendDeclaratorLookup prog3 ctx3 7 1 (.ordinary "I")).map (·.id) == [15]
-- `friend void A::f(D);`: found by unqualified lookup at global scope.
#guard (friendDeclaratorLookup prog3 ctx3 7 1 (.ordinary "D")).map (·.id) == [2]
-- `friend void A::f(C);`: `A::N::C` is found in `A` through its inline namespace.
#guard (friendDeclaratorLookup prog3 ctx3 7 1 (.ordinary "C")).map (·.id) == [4]
-- `friend void A::f(F);`: `A::F`.
#guard (friendDeclaratorLookup prog3 ctx3 7 1 (.ordinary "F")).map (·.id) == [5]
-- `friend void W::X::g(I);`: not in `X`; unqualified lookup finds `B::I`.
#guard (friendDeclaratorLookup prog3 ctx3 7 5 (.ordinary "I")).map (·.id) == [15]
-- `friend void W::X::g(D);`: not in `X` (nor in `X0`); unqualified lookup finds `::D`.
#guard (friendDeclaratorLookup prog3 ctx3 7 5 (.ordinary "D")).map (·.id) == [2]
-- `friend void W::X::g(F);`: `X0::F` is found in `X` through its base class.
#guard (friendDeclaratorLookup prog3 ctx3 7 5 (.ordinary "F")).map (·.id) == [10]

-- The example of [basic.lookup.unqual]/5].
def prog4 : Program :=
  { scopes := scopes.take 3, units := [{ id := 0 }], graph := graph,
    decls := [alias 1 0 "T1", alias 2 0 "T2", alias 3 0 "U1", alias 4 0 "U2", alias 5 1 "T", alias 6 1 "U"] }
-- `X().operator U T::*()` with `X = B`: `T` and `U` are found in the scope of `B`.
#guard (conversionTypeComponentLookup prog4 ctx3 0 1 (.ordinary "T")).map (·.id) == [5]
#guard (conversionTypeComponentLookup prog4 ctx3 0 1 (.ordinary "U")).map (·.id) == [6]
-- With a template parameter `T` in scope `0`, `decltype(T())` finds it by unqualified lookup.
def prog5 : Program :=
  { prog4 with decls := alias 9 0 "T" :: prog4.decls }
#guard (conversionTypeComponentLookup prog5 ctx3 0 1 (.ordinary "T")).map (·.id) == [5]
#guard (conversionTypeComponentLookup prog5 ctx3 0 0 (.ordinary "T")).map (·.id) == [9]
-- Only types are considered.
def prog6 : Program := { prog4 with decls := fn 9 0 "T" :: prog4.decls }
#guard (conversionTypeComponentLookup prog6 ctx3 0 0 (.ordinary "T")).map (·.id) == []

-- [basic.lookup.unqual]/4: unqualified names.
#guard NameContext.isUnqualified .unqualified
#guard !NameContext.isUnqualified .afterNestedNameSpecifier
#guard !NameContext.isUnqualified .afterMemberAccess
#guard NameContext.isUnqualified (NameContext.afterTemplateOrTilde .unqualified)
#guard !NameContext.isUnqualified (NameContext.afterTemplateOrTilde .afterMemberAccess)

end UnqualChecks

end CppStd.Basic.Part02

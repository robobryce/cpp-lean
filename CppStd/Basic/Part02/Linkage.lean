import CppStd.Basic.Part02.Model
import CppStd.Grammar

/-!
# [basic.link]/1–7: programs, translation units and the linkage of names
-/

namespace CppStd.Basic.Part02

/-! ## [basic.link]/1: Programs and translation units -/

/-- The two forms of `translation-unit` in the grammar of [basic.link]/1. -/
inductive TranslationUnitForm where
  /-- `declaration-seq_opt` -/
  | declarationsOnly (hasDeclarations : Bool)
  /-- `global-module-fragment_opt module-declaration declaration-seq_opt private-module-fragment_opt` -/
  | moduleUnit (hasGlobalModuleFragment : Bool) (hasDeclarations : Bool)
      (hasPrivateModuleFragment : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [basic.link]/1: a program consists of one or more translation units that are
translated and linked together. -/
def Program.isProgram (p : Program) : Bool := 0 < p.units.length

/-- [basic.link]/1: a translation unit consists of a sequence of declarations. -/
def Program.declarationsOf (p : Program) (u : TranslationUnit) : List Decl :=
  p.decls.filter (·.tu == u.id)

/-- The form of a translation unit: a unit attached to a named module has a
`module-declaration`; whether the optional parts are present is read off the
declarations it contains. -/
def TranslationUnitForm.ofProgram (p : Program) (u : TranslationUnit) : TranslationUnitForm :=
  let ds := p.declarationsOf u
  if u.module == 0 then .declarationsOnly (!ds.isEmpty)
  else
    .moduleUnit (ds.any (·.attrs.inGlobalModuleFragment)) (!ds.isEmpty)
      (ds.any (·.attrs.inPrivateModuleFragment))

-- The grammar of [basic.link]/1: `translation-unit` has the two alternatives
-- modelled by `TranslationUnitForm`.
#guard (CppStd.Grammar.rules.find? "translation-unit").map (·.alts) ==
  some [[.opt (.nt "declaration-seq")],
    [.opt (.nt "global-module-fragment"), .nt "module-declaration",
      .opt (.nt "declaration-seq"), .opt (.nt "private-module-fragment")]]

/-- A unit with a `module-declaration` always has the `moduleUnit` form. -/
theorem ofProgram_module (p : Program) (u : TranslationUnit) (h : u.module ≠ 0) :
    ∃ g d f, TranslationUnitForm.ofProgram p u = .moduleUnit g d f := by
  simp only [TranslationUnitForm.ofProgram, show (u.module == 0) = false from by simpa using h]
  exact ⟨_, _, _, rfl⟩

/-! ## [basic.link]/2–7: Linkage of names -/

/-- [basic.link]/2: a name has external, module, internal or no linkage. -/
def Linkage.isSome : Linkage → Bool
  | .none => false
  | _ => true

namespace Decl

/-- [basic.link]/3, first bullet: a variable, variable template, function or
function template explicitly declared `static`. -/
def isExplicitlyStaticFunctionOrVariable (d : Decl) : Bool :=
  d.kind.isFunction || d.kind.isVariable

/-- [basic.link]/3, first bullet. -/
def internalByStatic (d : Decl) : Bool := d.attrs.isStatic && d.isExplicitlyStaticFunctionOrVariable

/-- [basic.link]/3, third bullet: a data member of an anonymous union. -/
def internalByAnonymousUnion (d : Decl) : Bool := d.attrs.memberOfAnonymousUnion

/-- [basic.link]/4: a variable, function, named or typedef-named class or
enumeration, enumerator-named unnamed enumeration, or template whose name
can have external, module or internal linkage. -/
def hasLinkageEligibleKind (d : Decl) : Bool :=
  d.kind.isVariable || d.kind == .function || d.kind.isClassOrEnum || d.kind.isTemplate

/-- [basic.link]/4, second bullet: a function or function template declared in
a friend declaration for which a corresponding non-friend declaration is
reachable; `attrs.prior` is that declaration. -/
def friendWithReachableNonFriendDeclaration (d : Decl) : Bool :=
  d.attrs.friendOf.isSome && d.kind.isFunction && d.attrs.prior.isSome

end Decl

namespace Program

/-- Whether the declaration appears in the purview of a module interface unit
(outside the `private-module-fragment`) or of a module partition ([basic.link]/3). -/
def inModuleInterfacePortion (p : Program) (d : Decl) : Bool :=
  (p.unit d.tu).isInterface && !d.attrs.inPrivateModuleFragment

/-- [basic.link]/4: the linkage of a namespace: an unnamed namespace, or one
declared directly or indirectly within an unnamed namespace, has internal
linkage; every other namespace has external linkage. -/
def namespaceLinkage (p : Program) (s : Nat) : Linkage :=
  if (p.scopeChain s).any fun t => (p.scope t).ns.unnamed then .internal else .external

/-- Whether the enclosing namespace of a namespace-scope declaration has internal linkage. -/
def enclosingNamespaceHasInternalLinkage (p : Program) (d : Decl) : Bool :=
  p.namespaceLinkage d.scope == .internal

/-- [basic.link]/4, first bullet: a function or function template first declared
in a friend declaration that is a definition, where the enclosing class is
defined within an `export-declaration`. -/
def friendDefinitionInExportedClass (p : Program) (d : Decl) : Bool :=
  match d.attrs.friendOf with
  | none => false
  | some c =>
    d.kind.isFunction && d.attrs.isDefinition &&
      p.decls.any fun k => k.entity == ⟨c⟩ && k.kind == .class_ && k.attrs.isDefinition &&
        k.attrs.isExported

/-- Whether the declaration of `d` is attached to a named module and not exported. -/
def attachedNotExported (p : Program) (d : Decl) : Bool :=
  p.attachedToNamedModule d && !d.attrs.isExported

/-- The declaration of the same entity at namespace scope that `d` redeclares,
if any ([basic.link]/6, /7). -/
def priorNamespaceScopeDeclaration (p : Program) (d : Decl) : Option Decl :=
  d.attrs.prior.bind fun h => p.decl? h |>.filter (p.inhabitsNamespaceScope ·)

/-- The class whose friend `d` is declared as. -/
def friendClass (p : Program) (d : Decl) : Option Decl :=
  d.attrs.friendOf.bind fun c => p.decls.find? fun k => k.entity == ⟨c⟩ && k.kind == .class_

/-- [basic.link]/3, second bullet: a non-template variable of const non-volatile
type has internal linkage unless declared in the purview of a module interface
unit or partition, explicitly `extern`, `inline`, or previously declared
without internal linkage. -/
def internalByConst (p : Program) (linkage : Decl → Linkage) (d : Decl) : Bool :=
  d.kind == .variable_ && d.attrs.isConstNonVolatile &&
    !(p.inModuleInterfacePortion d || d.attrs.isExtern || d.attrs.isInline ||
      (match d.attrs.prior with
       | none => false
       | some h => linkage (p.decl h) != .internal))

/-- The linkage of the name declared by `d`, computed with `fuel` steps for
the chain of prior declarations ([basic.link]/3, /4, /7). -/
def nameLinkageAux (p : Program) : Nat → Decl → Linkage
  | 0, _ => .none
  | fuel + 1, d =>
    if !p.inhabitsNamespaceScope d then
      match p.priorNamespaceScopeDeclaration d with
      | some h => p.nameLinkageAux fuel h
      | none => .none
    else
      if d.internalByStatic || p.internalByConst (p.nameLinkageAux fuel) d || d.internalByAnonymousUnion then
        .internal
      else if !d.hasLinkageEligibleKind then .none
      else if p.friendDefinitionInExportedClass d then
        match p.friendClass d with
        | some k => p.nameLinkageAux fuel k
        | none => .none
      else if d.friendWithReachableNonFriendDeclaration then
        p.nameLinkageAux fuel (p.decl (d.attrs.prior.getD d.id))
      else if p.enclosingNamespaceHasInternalLinkage d then .internal
      else if p.attachedNotExported d then .module
      else .external

/-- [basic.link]/2–7: the linkage of the name a declaration introduces. -/
def nameLinkage (p : Program) (d : Decl) : Linkage :=
  p.nameLinkageAux (p.decls.length + 1) d

/-- [basic.link]/5: a member function, a static data member, a named class or
enumeration inhabiting a class scope, or an unnamed one with a typedef name for
linkage purposes, has the same linkage, if any, as the name of its class. -/
def memberLinkage (p : Program) (d : Decl) : Linkage :=
  match p.friendClass { d with attrs := { friendOf := (p.scope d.scope).cls } } with
  | some k => p.nameLinkage k
  | none => .none

/-- Whether [basic.link]/5 applies to `d`. -/
def isClassMemberWithClassLinkage (p : Program) (d : Decl) : Bool :=
  p.inhabitsClassScope d &&
    (d.kind.isFunction || d.kind.isVariable || d.kind.isClassOrEnum)

/-- [basic.link]/2 note: all declarations of an entity whose name has internal
linkage appear in the same translation unit, and all declarations of an entity
with module linkage are attached to the same module. -/
def linkageNoteHolds (p : Program) : Prop :=
  ∀ d ∈ p.decls, ∀ e ∈ p.decls, d.entity == e.entity →
    (p.nameLinkage d == .internal → d.tu == e.tu) ∧
    (p.nameLinkage d == .module → p.moduleOf d == p.moduleOf e)

end Program
/-! ### Checks -/

namespace LinkageChecks

/-- A program with a single unit attached to the global module and one namespace scope `0`. -/
def base : Program :=
  { scopes := [{ id := 0, kind := .namespace }], units := [{ id := 0 }], graph := {} }

/-- `static void f();` -/
def f : Decl :=
  { Decl.mkSimple 1 0 (.ordinary "f") .function 1 with attrs := { isStatic := true } }

/-- `static int i = 0;` (#1). -/
def i1 : Decl :=
  { Decl.mkSimple 2 0 (.ordinary "i") .variable_ 2 with
    attrs := { isStatic := true, isDefinition := true } }

/-- `extern "C" void h();`: external linkage with C language linkage. -/
def h : Decl := Decl.mkSimple 3 0 (.ordinary "h") .function 3

/-- `extern void g();` names `::g`, declared at global scope with external linkage. -/
def g : Decl := Decl.mkSimple 4 0 (.ordinary "g") .function 4

/-- `int i;` (#2) at block scope `1`: no linkage. -/
def i2 : Decl :=
  { Decl.mkSimple 5 1 (.ordinary "i") .variable_ 5 with attrs := { isDefinition := true } }

/-- `extern int i;` (#3) at block scope `2`, a redeclaration of #1. -/
def i3 : Decl :=
  { Decl.mkSimple 6 2 (.ordinary "i") .variable_ 6 with
    attrs := { isExtern := true, prior := some 2 }, entity := ⟨2⟩ }

/-- `extern void f();` inside `q`. -/
def fInner : Decl :=
  { f with scope := 1, locus := 10, attrs := { isExtern := true, prior := some 1 } }

/-- The program of the example of [basic.link]/6. -/
def exampleProgram : Program :=
  { base with
    scopes := [{ id := 0, kind := .namespace }, { id := 1, kind := .block, parent := some 0 },
      { id := 2, kind := .block, parent := some 1 }],
    decls := [f, i1, h, g, i2, i3, fInner] }

-- `extern void f();` inside `q` has internal linkage: it redeclares `f`.
#guard exampleProgram.nameLinkage fInner == .internal
-- `::g` has external linkage.
#guard exampleProgram.nameLinkage g == .external
-- `extern void h();` keeps the (external) linkage of `h`.
#guard exampleProgram.nameLinkage h == .external
-- #2 has no linkage.
#guard exampleProgram.nameLinkage i2 == .none
-- #3 redeclares #1 and receives internal linkage.
#guard exampleProgram.nameLinkage i3 == .internal
-- A block-scope declaration that is not a redeclaration has no linkage.
#guard exampleProgram.nameLinkage { i3 with attrs := { isExtern := true } } == .none

/-- A const non-volatile variable at namespace scope. -/
def constVar : Decl :=
  { Decl.mkSimple 7 0 (.ordinary "c") .variable_ 7 with
    attrs := { isConstNonVolatile := true } }

-- ... has internal linkage ([basic.link]/3, second bullet), unless declared `extern` ...
#guard exampleProgram.nameLinkage constVar == .internal
#guard exampleProgram.nameLinkage { constVar with attrs := { isConstNonVolatile := true, isExtern := true } } == .external
-- ... or `inline` ...
#guard exampleProgram.nameLinkage { constVar with attrs := { isConstNonVolatile := true, isInline := true } } == .external
-- ... or in the purview of a module interface unit ...
def interfaceConst : Program :=
  { base with units := [{ id := 0, module := 1, isInterface := true }], decls := [constVar] }
-- (it then has module linkage, being attached to a named module and not exported)
#guard interfaceConst.nameLinkage constVar == .module
#guard interfaceConst.nameLinkage
    { constVar with attrs := { isConstNonVolatile := true, inPrivateModuleFragment := true } } == .internal
-- ... or after a declaration without internal linkage (the `extern` declaration comes first).
def priorProgram : Program :=
  { base with decls := [{ constVar with attrs := { isExtern := true }, id := 8, entity := ⟨7⟩ },
    { constVar with attrs := { isConstNonVolatile := true, prior := some 8 } }] }
#guard priorProgram.nameLinkage (priorProgram.decl 7) == .external
-- `static` still gives internal linkage; so does membership of an anonymous union.
#guard exampleProgram.nameLinkage { constVar with attrs := { isConstNonVolatile := true, isStatic := true } } == .internal
#guard exampleProgram.nameLinkage
    { constVar with kind := .member, attrs := { isConstNonVolatile := true, memberOfAnonymousUnion := true } } == .internal
-- A variable template is not a variable for the second bullet ([basic.link]/3 note).
#guard exampleProgram.nameLinkage { constVar with kind := .variableTemplate } == .external

/-- An unnamed namespace has internal linkage and gives it to the entities
declared within ([basic.link]/4]). -/
def unnamedProgram : Program :=
  { base with
    scopes := [{ id := 0, kind := .namespace },
      { id := 1, kind := .namespace, parent := some 0, ns := { unnamed := true } },
      { id := 2, kind := .namespace, parent := some 1 }],
    decls := [Decl.mkSimple 1 2 (.ordinary "k") .function 1] }
#guard unnamedProgram.namespaceLinkage 0 == .external
#guard unnamedProgram.namespaceLinkage 1 == .internal
#guard unnamedProgram.namespaceLinkage 2 == .internal
#guard unnamedProgram.nameLinkage (unnamedProgram.decl 1) == .internal

/-- A declaration attached to a named module and not exported has module linkage. -/
def moduleProgram : Program :=
  { base with
    units := [{ id := 0, module := 1, isInterface := true }],
    decls := [g, { g with id := 5, attrs := { isExported := true } }] }
#guard moduleProgram.nameLinkage g == .module
#guard moduleProgram.nameLinkage { g with attrs := { isExported := true } } == .external

/-- A function first declared as a friend, defined there, in an exported class,
has the linkage of the class's name ([basic.link]/4]). -/
def friendProgram : Program :=
  { base with
    units := [{ id := 0, module := 1, isInterface := true }],
    decls :=
      [Decl.mkSimple 1 0 (.ordinary "C") .class_ 1,
        { Decl.mkSimple 2 0 (.ordinary "fr") .function 2 with
          attrs := { friendOf := some 1, isDefinition := true } },
        { Decl.mkSimple 3 0 (.ordinary "C") .class_ 1 with
          attrs := { isDefinition := true, isExported := true } }] }
#guard friendProgram.nameLinkage (friendProgram.decl 1) == .module
#guard friendProgram.nameLinkage (friendProgram.decl 2) == .module
-- Without the exported definition of the class, the friend gets module linkage itself.
#guard moduleProgram.nameLinkage
    { g with attrs := { friendOf := some 1, isDefinition := true } } == .module
-- A friend declaration with a reachable non-friend declaration takes the
-- linkage of that declaration ([basic.link]/4]).
#guard moduleProgram.nameLinkage
    { g with attrs := { friendOf := some 1, prior := some 4 }, entity := ⟨9⟩, id := 9 } == .module
#guard moduleProgram.nameLinkage
    { g with attrs := { friendOf := some 1, prior := some 5 }, entity := ⟨9⟩, id := 9 } == .external
-- A block-scope redeclaration of an exported declaration has external linkage.
#guard moduleProgram.nameLinkage
    { g with scope := 1, tu := 1, attrs := { isExtern := true, prior := some 5 } } == .external

/-- A class member has the linkage of its class ([basic.link]/5]). -/
def memberProgram : Program :=
  { base with
    scopes := [{ id := 0, kind := .namespace },
      { id := 1, kind := .class_, parent := some 0, cls := some 1 }],
    decls := [Decl.mkSimple 1 0 (.ordinary "C") .class_ 1,
      Decl.mkSimple 2 1 (.ordinary "m") .function 2,
      Decl.mkSimple 3 1 (.ordinary "Nested") .class_ 3] }
#guard memberProgram.nameLinkage (memberProgram.decl 1) == .external
#guard memberProgram.memberLinkage (memberProgram.decl 2) == .external
#guard memberProgram.memberLinkage (memberProgram.decl 3) == .external
-- A member's own name, looked at without [basic.link]/5, has no linkage ([basic.link]/7).
#guard memberProgram.nameLinkage (memberProgram.decl 2) == .none

/-- A static data member of a class in a named module has the class's module linkage. -/
def memberModuleProgram : Program :=
  { memberProgram with units := [{ id := 0, module := 1, isInterface := true }] }
#guard memberModuleProgram.memberLinkage (memberModuleProgram.decl 2) == .module

-- The example program satisfies the note of [basic.link]/2] (checked by evaluation).
example : Program.linkageNoteHolds exampleProgram := by
  unfold Program.linkageNoteHolds
  decide

end LinkageChecks

end CppStd.Basic.Part02

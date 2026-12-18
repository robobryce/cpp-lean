import CppStd.Basic.Part02.ArgDep

/-!
# [basic.lookup.qual.general] and [class.qual]: qualified name lookup
-/

namespace CppStd.Basic.Part02

/-! ## [basic.lookup.qual.general]/1: What may precede `::` -/

/-- What may be followed by `::`. -/
inductive QualifiedPrefix where
  /-- An `identifier`. -/
  | identifier (n : Name)
  /-- A `template-id`. -/
  | templateId (n : Name)
  /-- A `splice-scope-specifier`; dependent or not. -/
  | splice (dependent : Bool)
  /-- A `computed-type-specifier`. -/
  | computedTypeSpecifier
  deriving Repr, DecidableEq, Inhabited

/-- What the prefix designates. -/
inductive Designation where
  /-- A namespace. -/
  | namespace_ (id : Nat)
  /-- A class or class template. -/
  | class_ (id : Nat)
  /-- An enumeration. -/
  | enum (id : Nat)
  /-- A dependent type. -/
  | dependentType
  /-- Anything else (a function, a variable, a non-type template specialization, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [basic.lookup.qual.general]/1: lookup of an `identifier` followed by `::`
considers only namespaces, types, and templates whose specializations are types. -/
def scopeResolutionRestriction (k : DeclKind) : Bool := DeclKind.isTypeOrTypeTemplate k || DeclKind.isNamespace k

/-- [basic.lookup.qual.general]/1: if a name, `template-id`, `splice-scope-specifier`
or `computed-type-specifier` is followed by `::`, it shall either be a dependent
`splice-scope-specifier` or designate a namespace, class, enumeration, or
dependent type. -/
def QualifiedPrefix.validBeforeScopeResolution (pre : QualifiedPrefix) (designates : Designation) : Bool :=
  match pre with
  | .splice true => true
  | .splice false => designates != .dependentType && designates != .other
  | _ => match designates with
    | .namespace_ _ | .class_ _ | .enum _ | .dependentType => true
    | .other => false

/-! ## [basic.lookup.qual.general]/2: Qualified names and lookup contexts -/

/-- How a type in a lookup context depends on template parameters ([temp.dep.type]). -/
inductive Dependence where
  /-- Not dependent. -/
  | none
  /-- Dependent, and not the current instantiation. -/
  | dependentNotCurrent
  /-- Dependent, and the current instantiation. -/
  | currentInstantiation
  deriving Repr, DecidableEq, Inhabited

/-- The lookup context of a qualified name ([basic.lookup.qual.general]/2). -/
inductive LookupContext where
  /-- The type of the associated object expression of a member-qualified name
  (dependent if the object expression is type-dependent). -/
  | objectExpression (cls : Nat) (dep : Dependence)
  /-- A class or class template nominated by the preceding `nested-name-specifier`. -/
  | type (cls : Nat) (dep : Dependence)
  /-- A template. -/
  | template (id : Nat)
  /-- A namespace. -/
  | namespace (id : Nat)
  /-- An enumeration. -/
  | enumeration (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Whether the lookup context is a class or class template. -/
def LookupContext.isClass : LookupContext → Bool
  | .objectExpression _ _ | .type _ _ => true
  | _ => false

/-- The class of a class lookup context. -/
def LookupContext.class? : LookupContext → Option Nat
  | .objectExpression c _ | .type c _ => some c
  | _ => none

/-- The dependence of the lookup context. -/
def LookupContext.dependence : LookupContext → Dependence
  | .objectExpression _ d | .type _ d => d
  | _ => .none

/-- A qualified name: a member-qualified name, or the terminal name of a
`qualified-id`, `using-declarator`, `typename-specifier`,
`qualified-namespace-specifier`, `nested-name-specifier`, `reflection-name`,
`elaborated-type-specifier` or `class-or-decltype` that has a
`nested-name-specifier` ([basic.lookup.qual.general]/2). -/
inductive QualifiedName where
  /-- The component name of an `unqualified-id` or of a `nested-name-specifier`
  of the form `type-name ::` or `namespace-name ::` in the `id-expression` of a
  `class-member-access-expression`. -/
  | memberQualified (ctx : LookupContext) (n : Name)
  /-- The terminal name of any other qualified construct. -/
  | qualified (ctx : LookupContext) (n : Name)
  deriving Repr, DecidableEq, Inhabited

/-- The name itself. -/
def QualifiedName.name : QualifiedName → Name
  | .memberQualified _ n | .qualified _ n => n

/-- The lookup context of a qualified name. -/
def QualifiedName.lookupContext : QualifiedName → LookupContext
  | .memberQualified c _ | .qualified c _ => c

/-- [basic.lookup.qual.general]/2: whether the name is member-qualified. -/
def QualifiedName.isMemberQualified : QualifiedName → Bool
  | .memberQualified _ _ => true
  | _ => false

/-! ## [basic.lookup.qual.general]/3: Qualified name lookup -/

namespace Program

/-- A search in the scope associated with a lookup context ([basic.lookup.qual.general]/3):
a member search for a class, qualified namespace lookup for a namespace, and the
enumerators for an enumeration. -/
def searchInContext (p : Program) (ctx : MemberContext) (c : LookupContext) (n : Name) : List Decl :=
  match c with
  | .objectExpression cls _ | .type cls _ => (p.memberSearch ctx cls n).getD [] |>.map p.decl
  | .namespace ns => p.qualifiedNamespaceLookup ctx.tu ctx.point ns n
  | .template _ => []
  | .enumeration e =>
    if n.isNonDependentConversionFunctionId then []
    else (p.declarationsIn e).filter fun d => d.name == n && d.kind == .enumerator

/-- [basic.lookup.qual.general]/3: unless otherwise specified, a qualified name
undergoes qualified name lookup in its lookup context from the point where it
appears, unless the lookup context is dependent and not the current
instantiation, or is not a class or class template. -/
def qualifiedLookupFromPoint (q : QualifiedName) : Bool :=
  q.lookupContext.dependence != .dependentNotCurrent && q.lookupContext.isClass

/-- [basic.lookup.qual.general]/3: qualified name lookup performs a search of the
scope associated with the name. If nothing is found for a member-qualified
name that is the terminal name of a `nested-name-specifier` and is not
dependent, it undergoes unqualified lookup. -/
def qualifiedLookup (p : Program) (ctx : MemberContext) (scopeAtP : Nat) (isTerminalName : QualifiedName → Bool)
    (q : QualifiedName) : List Decl :=
  let inContext := p.searchInContext ctx q.lookupContext q.name
  if inContext.isEmpty && q.isMemberQualified && isTerminalName q && q.lookupContext.dependence == .none then
    p.unqualifiedNameLookup ctx scopeAtP q.name
  else inContext

end Program

/-! ## [basic.lookup.qual.general]/4: Names following `~` -/

/-- The ways a name `Q` following `~` is looked up ([basic.lookup.qual.general]/4). -/
inductive DestructorLookup where
  /-- Qualified lookup in a lookup context. -/
  | inContext (c : LookupContext)
  /-- Unqualified lookup as well as qualified lookup (member-qualified `Q`). -/
  | unqualifiedAndQualified (c : LookupContext)
  /-- Unqualified lookup only. -/
  | unqualified
  deriving Repr, DecidableEq, Inhabited

/-- The structure of the `nested-name-specifier` of `Q`, as far as /4 needs it:
whether it nominates a type, and whether its own terminal name is member-qualified. -/
structure NNSInfo where
  /-- The lookup context nominated by the `nested-name-specifier`, if any. -/
  context : Option LookupContext := none
  /-- Whether the `nested-name-specifier` has a further `nested-name-specifier`. -/
  hasOuter : Bool := false
  /-- Whether the terminal name of the `nested-name-specifier` is a member-qualified name. -/
  terminalIsMemberQualified : Bool := false
  /-- Whether `Q` is followed by `<`. -/
  followedByLess : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [basic.lookup.qual.general]/4: the lookups performed for a qualified name `Q`
following `~`. -/
def destructorLookups (q : QualifiedName) (nns : NNSInfo) : List DestructorLookup :=
  if q.isMemberQualified then [.unqualifiedAndQualified q.lookupContext]
  else match nns.context with
    | some c@(LookupContext.type _ _) =>
      if nns.hasOuter then [.inContext c]
      else if nns.terminalIsMemberQualified then [.unqualifiedAndQualified c]
      else [.unqualified]
    | some c => [.inContext c, .unqualified]
    | none => [.unqualified]

/-- [basic.lookup.qual.general]/4: each lookup for `Q` considers only types (if
`Q` is not followed by `<`) and templates whose specializations are types. -/
def destructorRestriction (followedByLess : Bool) : DeclKind → Bool :=
  if followedByLess then DeclKind.isTypeOrTypeTemplate else DeclKind.isType

/-- [basic.lookup.qual.general]/4: a lookup that finds nothing or is ambiguous is
discarded; the `type-name` that is or contains `Q` shall refer to its lookup
context under the interpretation established by at least one successful lookup. -/
def DestructorLookup.isSuccessful (ds : List Decl) : Bool :=
  !ds.isEmpty && (LookupOutcome.ofDeclarations ds).conformance != CppStd.Conformance.illFormed

/-! ## [class.qual]/1: Constructor names -/

/-- The result of a qualified lookup in a class in which function names are not ignored. -/
inductive ClassLookupResult where
  /-- The name designates a member declaration. -/
  | declarations (ds : List Nat)
  /-- The name is considered to name the constructor of the class ([class.qual]/1). -/
  | constructor (cls : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Where a constructor name is used. -/
inductive ConstructorNameUse where
  /-- The `declarator-id` of a (friend) declaration of a constructor. -/
  | declaratorId
  /-- A `using-declaration`. -/
  | usingDeclaration
  /-- Anywhere else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [class.qual]/1: in a lookup for a qualified name `n` whose lookup context is
a class `C` in which function names are not ignored, if the search finds the
injected-class-name of `C`, or `n` is dependent and is the terminal name of a
`using-declarator` naming a constructor, `n` is instead considered to name the
constructor of `C`. -/
def classQualifiedLookup (p : Program) (ctx : MemberContext) (functionNamesIgnored : Bool) (dependent : Bool)
    (namesAConstructor : Bool) (c : LookupContext) (n : Name) : ClassLookupResult :=
  let ds := p.searchInContext ctx c n
  let injected := ds.any fun d => d.kind == .class_ && c.class? == some d.entity.id
  if !functionNamesIgnored && (injected || (dependent && namesAConstructor)) then
    match c.class? with
    | some C => .constructor C
    | none => .declarations (ds.map (·.id))
  else .declarations (ds.map (·.id))

/-- [class.qual]/1: such a constructor name shall be used only in the
`declarator-id` of a (friend) declaration of a constructor or in a `using-declaration`. -/
def ConstructorNameUse.wellFormed : ConstructorNameUse → Bool
  | .other => false
  | _ => true

/-! ### Checks -/

namespace QualChecks

-- The example of [basic.lookup.qual.general]/1].
#guard QualifiedPrefix.validBeforeScopeResolution (.identifier (.ordinary "A")) (.class_ 1)
-- `A b;` fails: here `A` is the local variable `int A;`.
#guard !QualifiedPrefix.validBeforeScopeResolution (.identifier (.ordinary "A")) .other
#guard QualifiedPrefix.validBeforeScopeResolution (.templateId (.ordinary "B")) (.class_ 2)
-- `N::B<0>::n`: `N::B<0>` is a function, not a type.
#guard !QualifiedPrefix.validBeforeScopeResolution (.templateId (.ordinary "B")) .other
#guard QualifiedPrefix.validBeforeScopeResolution (.splice true) .other
#guard !QualifiedPrefix.validBeforeScopeResolution (.splice false) .other
#guard QualifiedPrefix.validBeforeScopeResolution (.splice false) (.class_ 1)
#guard QualifiedPrefix.validBeforeScopeResolution (.identifier (.ordinary "N")) (.namespace_ 1)
#guard QualifiedPrefix.validBeforeScopeResolution (.identifier (.ordinary "D")) .dependentType
-- An identifier followed by `::` is looked up considering only namespaces, types and type templates.
def mixed : List Decl :=
  [Decl.mkSimple 1 0 (.ordinary "A") .function 1, Decl.mkSimple 2 0 (.ordinary "A") .class_ 2,
    Decl.mkSimple 3 0 (.ordinary "A") .variable_ 3, Decl.mkSimple 4 0 (.ordinary "A") .namespace_ 4]
-- (the namespace hides the class, being "any other entity").
#guard (applyRestriction scopeResolutionRestriction false mixed).map (·.id) == [4]
#guard scopeResolutionRestriction .namespace_ && !scopeResolutionRestriction .function

-- The example of [basic.lookup.qual.general]/2]: in `N::C::m.Base::f()`,
-- `Base` is member-qualified; `C`, `m` and `f` are the other qualified names.
def nnsC : LookupContext := .namespace 1
def m : QualifiedName := .qualified nnsC (.ordinary "m")
def base : QualifiedName := .memberQualified (.objectExpression 3 .none) (.ordinary "Base")
def f : QualifiedName := .qualified (.type 4 .none) (.ordinary "f")
#guard !m.isMemberQualified && base.isMemberQualified && !f.isMemberQualified
#guard base.lookupContext.isClass && !m.lookupContext.isClass
#guard QualifiedName.name f == .ordinary "f"
#guard Program.qualifiedLookupFromPoint f
-- A dependent lookup context that is not the current instantiation defers lookup.
#guard !Program.qualifiedLookupFromPoint (.qualified (.type 4 .dependentNotCurrent) (.ordinary "f"))
#guard Program.qualifiedLookupFromPoint (.qualified (.type 4 .currentInstantiation) (.ordinary "f"))
-- A namespace is not a class: the default rule of /3 does not apply to it.
#guard !Program.qualifiedLookupFromPoint m

-- The example of [class.qual]/1].
def scopes : List Scope :=
  [{ id := 0, kind := .namespace }, { id := 1, kind := .class_, parent := some 0, cls := some 1 },
    { id := 2, kind := .class_, parent := some 0, cls := some 2 }]
def graph : ClassGraph := { bases := [(2, [⟨false, 1⟩])] }
def decl (id s : Nat) (n : String) (k : DeclKind) : Decl := Decl.mkSimple id s (.ordinary n) k id
def prog : Program :=
  { scopes := scopes, units := [{ id := 0 }], graph := graph,
    decls := [decl 1 1 "A" .class_, { decl 3 2 "B" .class_ with entity := ⟨2⟩ }] }
def ctx : MemberContext := { tu := 0, point := 100, bases := graph.basesOf }

-- `A::A() { }`: `A::A` names the constructor (the injected-class-name is found; function names are not ignored).
#guard classQualifiedLookup prog ctx false false false (.type 1 .none) (.ordinary "A") == .constructor 1
-- `B::B() { }`: likewise in `B`.
#guard classQualifiedLookup prog ctx false false false (.type 2 .none) (.ordinary "B") == .constructor 2
-- `B::A ba;`: `A` found in `B` is the base class, not `B`'s injected-class-name.
#guard classQualifiedLookup prog ctx false false false (.type 2 .none) (.ordinary "A") ==
  .declarations [1]
-- `A::A a;`: the name designates the constructor, so it is not a type name.
#guard !ConstructorNameUse.wellFormed .other
-- `struct A::A a2;`: in an elaborated-type-specifier function names are ignored, so `A::A` is a type.
#guard classQualifiedLookup prog ctx true false false (.type 1 .none) (.ordinary "A") == .declarations [1]
-- A dependent terminal name of a using-declarator naming a constructor.
#guard classQualifiedLookup prog ctx false true true (.type 2 .none) (.ordinary "A") == .constructor 2
#guard classQualifiedLookup prog ctx false false true (.type 2 .none) (.ordinary "A") == .declarations [1]

-- [basic.lookup.qual.general]/3]: a member-qualified terminal name of a `nested-name-specifier`
-- that is not found in the class undergoes unqualified lookup.
def progQ : Program :=
  { prog with decls := decl 5 0 "B" .typeAlias :: prog.decls }
-- `p->B::f()`: `B` is not a member of `A`; unqualified lookup finds `::B` (a type alias for `A`).
#guard (progQ.qualifiedLookup ctx 0 (fun _ => true) (.memberQualified (.objectExpression 1 .none) (.ordinary "B"))).map (·.id) ==
  [5]
-- A name that is not the terminal name of a `nested-name-specifier` gets no unqualified lookup.
#guard (progQ.qualifiedLookup ctx 0 (fun _ => false) (.memberQualified (.objectExpression 1 .none) (.ordinary "B"))).map (·.id) ==
  []
-- A member that is found is not looked up further.
#guard (progQ.qualifiedLookup ctx 0 (fun _ => true) (.memberQualified (.objectExpression 1 .none) (.ordinary "A"))).map (·.id) ==
  [1]
-- A qualified name in a namespace context searches the namespace.
#guard (progQ.qualifiedLookup ctx 0 (fun _ => true) (.qualified (.namespace 0) (.ordinary "B"))).map (·.id) == [5]
-- An enumeration context finds its enumerators.
def enumProg : Program :=
  { prog with decls := decl 6 0 "E" .enum :: { decl 7 0 "e" .enumerator with scope := 0 } :: prog.decls }
#guard (enumProg.searchInContext ctx (.enumeration 0) (.ordinary "e")).map (·.id) == [7]

-- [basic.lookup.qual.general]/4]: destructor names.
def cctx : LookupContext := .type 3 .none
-- `p->C::I::~I()`: `I` is looked up in the scope of `C`.
#guard destructorLookups (.qualified cctx (.ordinary "I")) { context := some cctx, hasOuter := true } ==
  [.inContext cctx]
-- `q->I1::~I2()`: the terminal name `I1` is member-qualified, so `I2` is looked up like `~I1`.
#guard destructorLookups (.qualified cctx (.ordinary "I2"))
    { context := some cctx, terminalIsMemberQualified := true } == [.unqualifiedAndQualified cctx]
-- A member-qualified `Q` undergoes unqualified as well as qualified lookup.
#guard destructorLookups (.memberQualified (.objectExpression 1 .none) (.ordinary "I"))
    {} == [.unqualifiedAndQualified (.objectExpression 1 .none)]
-- Otherwise, unqualified lookup.
#guard destructorLookups (.qualified cctx (.ordinary "I")) { context := some (.namespace 0) } ==
  [.inContext (.namespace 0), .unqualified]
#guard destructorLookups (.qualified cctx (.ordinary "I")) {} == [.unqualified]
#guard destructorRestriction false .class_ && !destructorRestriction false .classTemplate
#guard destructorRestriction true .classTemplate
#guard DestructorLookup.isSuccessful [prog.decl 1]
#guard !DestructorLookup.isSuccessful []
#guard !DestructorLookup.isSuccessful [{ prog.decl 1 with entity := ⟨9⟩, id := 9 }, prog.decl 1]

end QualChecks

end CppStd.Basic.Part02

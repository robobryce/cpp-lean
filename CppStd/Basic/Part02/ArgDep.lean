import CppStd.Basic.Part02.Unqual

/-!
# [basic.lookup.argdep]: argument-dependent name lookup
-/

namespace CppStd.Basic.Part02

/-! ## [basic.lookup.argdep]/1: When argument-dependent lookup applies -/

/-- The form of the `postfix-expression` of a `function-call-expression`. -/
inductive CallPostfix where
  /-- An `unqualified-id`. -/
  | unqualifiedId (n : Name)
  /-- A parenthesized expression: parentheses prevent argument-dependent lookup. -/
  | parenthesized (inner : CallPostfix)
  /-- Anything else (a `qualified-id`, a member access, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Whether the postfix expression is an `unqualified-id`. -/
def CallPostfix.isUnqualifiedId : CallPostfix → Bool
  | .unqualifiedId _ => true
  | _ => false

/-- [basic.lookup.argdep]/1: argument-dependent lookup applies to a function call
whose `postfix-expression` is an `unqualified-id` when unqualified lookup for
the name finds no declaration of a class member, no function declaration
inhabiting a block scope, and no declaration that is not of a function or
function template. -/
def adlApplies (p : Program) (post : CallPostfix) (found : List Decl) : Bool :=
  post.isUnqualifiedId &&
    !found.any fun d => p.inhabitsClassScope d || (p.inhabitsBlockScope d && d.isFunction) || !d.isFunction

/-! ## [basic.lookup.argdep]/3: Associated entities -/

/-- An associated entity of an argument type. -/
inductive AssocEntity where
  /-- A class (including a union). -/
  | class_ (id : Nat)
  /-- An enumeration type. -/
  | enum (id : Nat)
  /-- A template used as a type template template argument. -/
  | template (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The facts about classes, enumerations and templates that determine
associated entities; owned by [class.derived.general], [class.mem], [dcl.enum],
[temp.arg.template] and [namespace.def]. -/
structure AdlContext where
  /-- Direct and indirect base classes of a complete class (empty for an incomplete one). -/
  bases : Nat → List Nat := fun _ => []
  /-- The class of which a class or enumeration is a member, if any. -/
  memberOf : AssocEntity → Option Nat := fun _ => none
  /-- Whether a class is complete. -/
  complete : Nat → Bool := fun _ => true
  /-- The types of the template arguments provided for template type parameters
  of a class template specialization, keyed by class. -/
  typeTemplateArgs : Nat → List CppType := fun _ => []
  /-- The templates used as type template template arguments. -/
  templateTemplateArgs : Nat → List Nat := fun _ => []
  /-- The classes of which the member templates used as type template template arguments are members. -/
  memberTemplatesOf : Nat → List Nat := fun _ => []
  /-- The innermost enclosing non-inline namespace scope of an associated entity. -/
  innermostNamespace : AssocEntity → Option Nat := fun _ => none
  /-- The inline namespace set of a namespace. -/
  inlineSet : Nat → List Nat := fun _ => []
  deriving Inhabited

/-- The entity id of an associated entity. -/
def AssocEntity.id : AssocEntity → Nat
  | .class_ id | .enum id | .template id => id

/-- Whether the entity is a class. -/
def AssocEntity.isClass : AssocEntity → Bool
  | .class_ _ => true
  | _ => false

namespace AdlContext

/-- [basic.lookup.argdep]/3: the associated entities of an argument type,
computed with `fuel` steps for the recursion through compound types. -/
def associatedAux (c : AdlContext) : Nat → CppType → List AssocEntity
  | 0, _ => []
  | fuel + 1, T =>
    match T with
    | .fundamental .metaInfo => [.enum 0]
    | .fundamental _ => []
    | .class_ e =>
      let member := (c.memberOf (.class_ e.id)).map (AssocEntity.class_ ·) |>.toList
      let self : List AssocEntity := AssocEntity.class_ e.id :: member
      let bases := if c.complete e.id then (c.bases e.id).map (AssocEntity.class_ ·) else []
      self ++ bases ++ (c.typeTemplateArgs e.id).flatMap (c.associatedAux fuel ·)
        ++ (c.templateTemplateArgs e.id).map (AssocEntity.template ·)
        ++ (c.memberTemplatesOf e.id).map (.class_ ·)
    | .enum e =>
      let member := (c.memberOf (.enum e.id)).map (AssocEntity.class_ ·) |>.toList
      (AssocEntity.enum e.id :: member : List AssocEntity)
    | .pointer q => c.associatedAux fuel q.ty
    | .array q _ => c.associatedAux fuel q.ty
    | .function ret params _ _ _ _ =>
      params.flatMap (fun q => c.associatedAux fuel q.ty) ++ c.associatedAux fuel ret.ty
    | .memberPointer cls m => c.associatedAux fuel m.ty ++ c.associatedAux fuel (.class_ cls)
    | .reference _ q => c.associatedAux fuel q.ty

/-- [basic.lookup.argdep]/3: the set of associated entities of an argument type. -/
def associated (c : AdlContext) (T : CppType) : List AssocEntity := (c.associatedAux 16 T).eraseDups

/-- [basic.lookup.argdep]/3: if the argument is an overload set (or the address
of one), its associated entities are the union of those associated with each
member's parameter types and return type; a set named with a `template-id`
also contributes its template template arguments and the entities associated
with its type template arguments. -/
def associatedOfOverloadSet (c : AdlContext) (members : List Decl) (typeArgs : List CppType)
    (ttArgs : List Nat) : List AssocEntity :=
  ((members.flatMap fun d => (d.ty).toList.flatMap c.associated)
    ++ typeArgs.flatMap (c.associated ·) ++ ttArgs.map (AssocEntity.template ·)).eraseDups

/-- [basic.lookup.argdep]/4: the associated namespaces of a call: the innermost
enclosing non-inline namespaces of its associated entities and every element of
their inline namespace sets. -/
def associatedNamespaces (c : AdlContext) (ents : List AssocEntity) : List Nat :=
  (ents.flatMap (fun e => (c.innermostNamespace e).toList) |>.flatMap (fun ns => ns :: c.inlineSet ns)).eraseDups

end AdlContext

/-! ## [basic.lookup.argdep]/4: The lookup -/

namespace Program

/-- The innermost enclosing namespace scope of a declaration. -/
def innermostNamespaceScope (p : Program) (d : Decl) : Option Nat :=
  ((p.scopeChain d.scope).filter fun s => (p.scope s).isNamespace).head?

/-- Whether `d` is a function or function template named `n` that is declared
as a friend of a class of `ents` whose definition is reachable from `P`
([basic.lookup.argdep]/4, second bullet). -/
def adlFriendDeclaration (p : Program) (P : Point) (ents : List AssocEntity) (n : Name) (d : Decl) : Bool :=
  d.isFunction && d.name == n &&
    match d.attrs.friendOf with
    | none => false
    | some c =>
      ents.any (.class_ c == ·) &&
        p.decls.any fun k => k.entity == ⟨c⟩ && k.kind == .class_ && k.attrs.isDefinition && p.reachable P k

/-- [basic.lookup.argdep]/4, third bullet: an exported function or function
template attached to a named module `M`, not appearing in the translation unit
`tu` of the lookup, whose innermost enclosing non-inline namespace scope is that
of a declaration of an associated entity attached to `M`. -/
def adlExportedInModule (p : Program) (c : AdlContext) (tu : Nat) (ents : List AssocEntity) (n : Name)
    (d : Decl) : Bool :=
  d.isFunction && d.name == n && d.attrs.isExported && d.tu != tu && p.attachedToNamedModule d &&
    ents.any fun e =>
      (c.innermostNamespace e == p.innermostNamespaceScope d) &&
        p.decls.any fun k => k.entity == ⟨e.id⟩ && p.attachedToNamedModule k && p.moduleOf k == p.moduleOf d

/-- [basic.lookup.argdep]/4: argument-dependent lookup for a name `n` finds the
declarations of functions and function templates named `n` that are found by a
search in an associated namespace, declared as a friend of an associated class
with a reachable definition, or exported in a named module together with an
associated entity. -/
def adlLookup (p : Program) (c : AdlContext) (ctx : MemberContext) (n : Name) (ents : List AssocEntity) :
    List Decl :=
  let bySearch := (c.associatedNamespaces ents).flatMap fun ns => p.namespaceOwnSearch ctx.tu ctx.point ns n
  let byFriend := p.decls.filter (p.adlFriendDeclaration ctx.point ents n)
  let byModule := p.decls.filter fun d => p.adlExportedInModule c ctx.tu ents n d
  ((bySearch ++ byFriend ++ byModule).filter (·.isFunction)).eraseDupsBy (fun a b => a.id == b.id)

/-- Whether a declaration appearing in another translation unit is ignored by the
dependent-name lookup: it is attached to the global module and is either
discarded or has internal linkage ([basic.lookup.argdep]/4). -/
def adlIgnoredFromContext (p : Program) (ctxTu : Nat) (d : Decl) : Bool :=
  d.tu != ctxTu && !p.attachedToNamedModule d && (d.attrs.inPrivateModuleFragment || p.nameLinkage d == .internal)

/-- [basic.lookup.argdep]/4: if `n` is a dependent name, the lookup is also
performed from each point `(tu, P)` of the instantiation context, ignoring
declarations from other translation units attached to the global module that
are discarded or have internal linkage. -/
def adlLookupDependent (p : Program) (c : AdlContext) (ctx : MemberContext) (n : Name)
    (ents : List AssocEntity) (instantiationContext : List (Nat × Point)) : List Decl :=
  (p.adlLookup c ctx n ents ++ instantiationContext.flatMap fun (tu, P) =>
    (p.adlLookup c { ctx with tu := tu, point := P } n ents).filter fun d =>
      tu == d.tu || !p.adlIgnoredFromContext tu d).eraseDupsBy (fun a b => a.id == b.id)

end Program

/-! ### Checks -/

namespace AdlChecks

/-- `namespace N { struct S { }; void f(S); }` and `void g(NS::T, float);` etc. -/
def nsc : AdlContext :=
  { memberOf := fun _ => none, innermostNamespace := fun _ => some 1, inlineSet := fun _ => [] }

/-- The example of [basic.lookup.argdep]/1: `f(s)` finds `N::f` by ADL; `(f)(s)` does not. -/
def prog : Program :=
  { scopes := [{ id := 0, kind := .namespace }, { id := 1, kind := .namespace, parent := some 0 },
      { id := 2, kind := .block, parent := some 0 }],
    units := [{ id := 0 }],
    decls := [Decl.mkSimple 1 1 (.ordinary "S") .class_ 1, Decl.mkSimple 2 1 (.ordinary "f") .function 2] }
def ctx : MemberContext := { tu := 0, point := 100 }
#guard adlApplies prog (.unqualifiedId (.ordinary "f")) []
#guard !adlApplies prog (.parenthesized (.unqualifiedId (.ordinary "f"))) []
#guard !adlApplies prog (.unqualifiedId (.ordinary "f")) [{ prog.decl 2 with kind := .member }]
-- ... nor a non-function declaration.
-- ... nor a non-function declaration (in a block scope).
#guard !adlApplies prog (.unqualifiedId (.ordinary "f")) [{ prog.decl 2 with scope := 2, kind := .other }]
-- A function declared in a namespace scope does not prevent ADL.
#guard adlApplies prog (.unqualifiedId (.ordinary "f")) [{ prog.decl 2 with scope := 1 }]
-- The associated namespace of `N::S` is `N`, and the search there finds `N::f`.
#guard (nsc.associated (.class_ ⟨1⟩)).map (·.id) == [1]
#guard (nsc.associatedNamespaces [.class_ 1]) == [1]
#guard (Program.adlLookup prog nsc ctx (.ordinary "f") [.class_ 1]).map (·.id) == [2]

/-- The example of [basic.lookup.argdep]/6. -/
def prog6 : Program :=
  { scopes := [{ id := 0, kind := .namespace }, { id := 1, kind := .namespace, parent := some 0 },
      { id := 2, kind := .block, parent := some 0 }],
    units := [{ id := 0 }],
    decls := [Decl.mkSimple 1 1 (.ordinary "T") .class_ 1, Decl.mkSimple 2 1 (.ordinary "f") .function 2,
      Decl.mkSimple 3 1 (.ordinary "g") .function 3, { Decl.mkSimple 4 0 (.ordinary "g") .function 4 with locus := 4 }] }
def blockCtx : MemberContext := { tu := 0, point := 10 }
-- `f(parm)`: unqualified lookup finds nothing, ADL finds `NS::f`.
#guard (prog6.unqualifiedNameLookup blockCtx 2 (.ordinary "f")).map (·.id) == []
#guard (Program.adlLookup prog6 nsc blockCtx (.ordinary "f") [.class_ 1]).map (·.id) == [2]
-- `g(parm, 1)`: unqualified lookup finds `::g(NS::T, float)`, ADL adds `NS::g(NS::T, int)`.
#guard (prog6.unqualifiedNameLookup blockCtx 2 (.ordinary "g")).map (·.id) == [4]
#guard (Program.adlLookup prog6 nsc blockCtx (.ordinary "g") [.class_ 1]).map (·.id) == [3]

-- [basic.lookup.argdep]/3: the rules for each kind of argument type.
def full : AdlContext :=
  { nsc with
    bases := fun id => if id == 1 then [2] else []
    memberOf := fun e => if e == .class_ 3 then some 1 else none
    typeTemplateArgs := fun id => if id == 4 then [.class_ ⟨1⟩] else []
    templateTemplateArgs := fun id => if id == 4 then [7] else []
    memberTemplatesOf := fun id => if id == 4 then [8] else [] }

def q (t : CppType) : QualType := .mk {} t

-- Fundamental types have no associated entities, except `std::meta::info`.
#guard full.associated (.fundamental .int) == []
#guard full.associated (.fundamental .metaInfo) == [.enum 0]
-- A class: itself, its member class, and (if complete) its base classes.
#guard (full.associated (.class_ ⟨1⟩)).map (·.id) == [1, 2]
#guard (full.associated (.class_ ⟨3⟩)).map (·.id) == [3, 1]
#guard ({ full with complete := fun _ => false }).associated (.class_ ⟨1⟩) == [.class_ 1]
-- A class template specialization also contributes its type and template template arguments.
#guard (full.associated (.class_ ⟨4⟩)).map (·.id) == [4, 1, 2, 7, 8]
-- An enumeration: itself and its member class.
#guard (full.associated (.enum ⟨5⟩)) == [.enum 5]
#guard ({ full with memberOf := fun _ => some 1 }).associated (.enum ⟨5⟩) == [.enum 5, .class_ 1]
-- Pointers and arrays: the entities of the pointee / element type.
#guard (full.associated (.pointer (q (.class_ ⟨1⟩)))).map (·.id) == [1, 2]
#guard (full.associated (.array (q (.class_ ⟨1⟩)) (some 3))).map (·.id) == [1, 2]
#guard (full.associated (.array (q (.class_ ⟨1⟩)) none)).map (·.id) == [1, 2]
-- Function types: parameter types and return type.
#guard (full.associated (.function (q (.class_ ⟨1⟩)) [q (.enum ⟨5⟩), q (.fundamental .int)] false {} none false)).map (·.id) ==
  [5, 1, 2]
-- Pointer to member function of `X`: parameter and return types together with `X`.
#guard (full.associated (.memberPointer ⟨3⟩ (q (.function (q (.enum ⟨5⟩)) [q (.fundamental .int)] false {} none false)))).map (·.id) ==
  [5, 3, 1]
-- Pointer to data member of `X`: the member type together with `X`.
-- (the entity of the member type come first, then those of `X`).
#guard (full.associated (.memberPointer ⟨3⟩ (q (.class_ ⟨1⟩)))).map (·.id) == [1, 2, 3]
#guard (full.associated (.reference .lvalue (q (.class_ ⟨3⟩)))).map (·.id) == [3, 1]

/-- An overload set contributes the entities of its members' parameter and return types. -/
def overload : List Decl :=
  [{ Decl.mkSimple 10 0 (.ordinary "h") .function 10 with ty := some (.function (q (.enum ⟨5⟩)) [q (.class_ ⟨1⟩)] false {} none false) },
    { Decl.mkSimple 11 0 (.ordinary "h") .function 11 with ty := some (.function (q (.fundamental .void)) [q (.class_ ⟨3⟩)] false {} none false) }]
#guard (full.associatedOfOverloadSet overload [] []).map (·.id) == [1, 2, 5, 3]
#guard (full.associatedOfOverloadSet overload [.enum ⟨5⟩] [7]).map (·.id) == [1, 2, 5, 3, 7]
-- A set with a single member contributes only that member's entities.
#guard (full.associatedOfOverloadSet (overload.drop 1) [] []).map (·.id) == [3, 1]

/-- Associated namespaces: innermost non-inline namespaces plus their inline namespace sets. -/
def ctx2 : AdlContext :=
  { nsc with
    innermostNamespace := fun e => if e == .class_ 1 then some 1 else some 2,
    inlineSet := fun ns => if ns == 1 then [3] else [] }
#guard ctx2.associatedNamespaces [.class_ 1] == [1, 3]
#guard ctx2.associatedNamespaces [.class_ 1, .class_ 9] == [1, 3, 2]
#guard ctx2.associatedNamespaces [] == []

/-- The example of [basic.lookup.argdep]/5: three translation units. -/
def tuM : TranslationUnit := { id := 0, module := 1, isInterface := true }
def tuN : TranslationUnit := { id := 1, module := 2, isInterface := true, imports := [0] }
def tuQ : TranslationUnit := { id := 2, module := 3, imports := [1] }
/-- Scopes: global `0`, `R = 1`, `S = 2`. -/
def scopes : List Scope :=
  [{ id := 0, kind := .namespace }, { id := 1, kind := .namespace, parent := some 0 },
    { id := 2, kind := .namespace, parent := some 0 }]

def decl (id tu s : Nat) (n : String) (k : DeclKind) (exported : Bool := false) (locus : Nat := 10) : Decl :=
  { Decl.mkSimple id s (.ordinary n) k locus with tu := tu, attrs := { isExported := exported } }

/-- The declarations of the example. -/
def prog5 : Program :=
  { scopes := scopes, units := [tuM, tuN, tuQ],
    decls := [decl 1 0 1 "X" .class_ true, decl 2 0 1 "f" .function true, decl 3 0 2 "f" .function true,
      decl 4 1 1 "make" .function true, { decl 5 1 1 "g" .function (locus := 5) with attrs := { isStatic := true } },
      decl 6 1 0 "apply" .functionTemplate true, decl 7 1 2 "Z" .class_ false] }
def adlCtx : AdlContext :=
  { nsc with innermostNamespace := fun e => if e.id == 1 then some 1 else some 2 }
def ctxQ : MemberContext := { tu := 2, point := 100 }

-- `auto x = make();`: `R::X` is the associated entity, `R` the associated namespace.
#guard (adlCtx.associatedNamespaces [.class_ 1]) == [1]
-- `R::f` and `R::X` are not visible in TU #3 by ordinary lookup: `N` does not re-export `M`.
#guard prog5.importedUnits 2 == [2, 1]
#guard !prog5.precedes 2 100 (prog5.decl 1)
-- `f(x)`: `R::f` from the interface of `M` is found by ADL: it is exported, attached to `M`, and
-- shares its innermost namespace with the associated entity `R::X`, which is attached to `M`.
#guard (Program.adlLookup prog5 adlCtx ctxQ (.ordinary "f") [.class_ 1]).map (·.id) == [2]
-- `f(x, S::Z())`: `S::f` in module `M` is not considered: the associated entity `S::Z` is attached to `N`.
#guard (Program.adlLookup prog5 adlCtx ctxQ (.ordinary "f") [.class_ 1, .class_ 7]).map (·.id) == [2]
-- `adl(N::A{})` in TU #2: `N::adl(int)` is internal, hence not exported; it is found by the search in `N`
-- only in its own translation unit.
#guard (Program.adlLookup prog5 adlCtx { ctxQ with tu := 1 } (.ordinary "g") [.class_ 1]).map (·.id) == [5]
#guard (Program.adlLookup prog5 adlCtx ctxQ (.ordinary "g") [.class_ 1]).map (·.id) == []
-- From an instantiation context in TU #2, the dependent lookup finds `R::g`, but a declaration of another
-- translation unit attached to the global module with internal linkage would be ignored.
#guard (Program.adlLookupDependent prog5 adlCtx ctxQ (.ordinary "g") [.class_ 1] [(1, 100)]).map (·.id) == [5]
def globalG : Decl := { decl 9 3 0 "g" .function with attrs := { isStatic := true } }
def progG : Program :=
  { prog5 with decls := globalG :: prog5.decls, units := prog5.units ++ [{ id := 3 }] }
-- `::g` (global module, internal linkage, another TU) is ignored from the context point in TU #2.
#guard (Program.adlLookupDependent progG adlCtx { ctxQ with tu := 1 } (.ordinary "g")
    [.class_ 1] [(0, 100)]).map (·.id) == [5]
#guard progG.adlIgnoredFromContext 1 globalG
#guard !progG.adlIgnoredFromContext 3 globalG

/-- A friend declaration of an associated class is found when the class's definition is reachable. -/
def friendF : Decl :=
  { decl 20 0 1 "fr" .function with attrs := { friendOf := some 1 } }
def xDef : Decl := { prog5.decl 1 with attrs := { isDefinition := true, isExported := true } }
def prog7 : Program :=
  { prog5 with
    decls := friendF :: xDef :: prog5.decls.drop 1,
    reachable := fun _ d => d.id == 1 }
#guard (Program.adlLookup prog7 adlCtx ctxQ (.ordinary "fr") [.class_ 1]).map (·.id) == [20]
#guard (Program.adlLookup prog5 adlCtx ctxQ (.ordinary "fr") [.class_ 1]).map (·.id) == []
-- Non-functions are not found by ADL.
#guard (Program.adlLookup prog5 adlCtx ctxQ (.ordinary "X") [.class_ 1]).map (·.id) == []

end AdlChecks

end CppStd.Basic.Part02

import CppStd.Declarations.Part02.Ambig

/-!
# [dcl.meaning.general]: General (meaning of declarators)

A declarator contains exactly one declarator-id (/1); friend declarations
(/2) and other declarations (/3) determine the target scope of the
declaration and whether a name is bound; the decl-specifiers apply to each
declarator-id (/4) and the recursive procedure /5–/8 for the type is
`CppStd.Declarations.Part02.typeOf`.
-/

namespace CppStd.Declarations.Part02

/-! ## Declarations found by lookup -/

/-- Kind of a declaration that a declarator can correspond to. -/
inductive DeclKind where
  /-- A non-template function. -/
  | function
  /-- A function template. -/
  | functionTemplate
  deriving Repr, DecidableEq, Inhabited

/-- A declaration found by name lookup, with the facts about it that
[dcl.meaning.general]/2–3 use. -/
structure FoundDecl where
  kind : DeclKind
  /-- The target scope of the declaration ([basic.scope.scope]). -/
  targetScope : Scope
  /-- Whether the declarator corresponds to the declaration. -/
  corresponds : Bool
  /-- Whether the declaration is nominable in the given scope
  ([basic.scope.scope], [basic.lookup.qual]). -/
  nominableIn : Scope → Bool
  /-- Whether the declaration inhabits the given block scope. -/
  inhabits : Scope → Bool
  /-- Whether the declaration is reachable ([module.reach]). -/
  reachable : Bool
  deriving Inhabited

/-- Whether a list of found declarations has a single, common target scope. -/
def commonTargetScope? (ds : List FoundDecl) : Option Scope :=
  match ds with
  | [] => none
  | d :: rest => if rest.all (·.targetScope == d.targetScope) then some d.targetScope else none

/-- The target scope is that of the (at least one) corresponding declarations,
which shall all have the same target scope. -/
def correspondingTargetScope? (ds : List FoundDecl) : Option Scope :=
  commonTargetScope? (ds.filter (·.corresponds))

/-! ## [dcl.meaning.general]/1: the declarator-id -/

/-- [dcl.meaning.general]/1: a declarator contains exactly one declarator-id;
it names the entity that is declared. -/
theorem declarator_ids_length (d : Declarator) : d.ids.length = 1 := d.ids_length

/-- [dcl.meaning.general]/1: the entity is named unless the declarator-id is
omitted (an abstract declarator is used instead). -/
def Declarator.namesEntity (d : Declarator) : Bool := d.name?.isSome

/-- Kinds of declaration in which a declarator whose unqualified-id is a
template-id may appear ([dcl.meaning.general]/1). -/
inductive DeclarationKind where
  /-- A template-declaration ([temp.decls]). -/
  | templateDeclaration
  /-- An explicit specialization ([temp.expl.spec]). -/
  | explicitSpecialization
  /-- An explicit instantiation ([temp.explicit]). -/
  | explicitInstantiation
  /-- Any other declaration. -/
  | ordinary
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.meaning.general]/1: if the unqualified-id in the declarator-id is a
template-id, the declarator shall appear in a template declaration, an
explicit specialization or an explicit instantiation. -/
def templateIdDeclaratorAllowed (kind : DeclarationKind) : Bool :=
  kind != .ordinary

/-- [dcl.meaning.general]/1: the optional attribute-specifier-seq following a
declarator-id appertains to the entity that is declared. -/
def attrsAfterIdAppertainToEntity (d : Declarator) (entity : String) : Bool :=
  d.name? == some entity

/-! ## [dcl.meaning.general]/2: friend declarations -/

/-- A friend declaration, with the facts about its declarator-id and the result
of looking up its terminal name ([dcl.meaning.general]/2). -/
structure FriendDecl where
  /-- Whether the id-expression in the declarator-id is a qualified-id or a
  template-id. -/
  qualifiedOrTemplateId : Bool
  /-- Whether the unqualified-id is a template-id. -/
  isTemplateId : Bool
  /-- Whether the friend declaration is a template declaration. -/
  isTemplateDeclaration : Bool
  /-- The scope in which the friend declaration appears. -/
  enclosingScope : Scope
  /-- Declarations found by the lookup of the terminal name. -/
  found : List FoundDecl
  /-- Deduction from the friend declaration ([temp.deduct.decl]): the
  specialization chosen for a function template, or `none` if deduction
  fails. -/
  deduce : FoundDecl → Option FoundDecl
  deriving Inhabited

namespace FriendDecl

/-- The filter of [dcl.meaning.general]/2 applied to the declarations found
when the friend declaration is not a template declaration. -/
def filterFound (f : FriendDecl) : List FoundDecl :=
  if f.isTemplateDeclaration then f.found
  else if f.isTemplateId then f.found.filter fun d => d.kind == .functionTemplate
  else if f.found.any (fun d => d.corresponds && d.kind == .function) then
    f.found.filter fun d => d.kind == .function
  else f.found

/-- Each remaining function template is replaced by the specialization chosen
by deduction, or discarded if deduction fails. -/
def specializations (f : FriendDecl) : List FoundDecl :=
  (f.filterFound).flatMap fun d =>
    match d.kind with
    | .function => [d]
    | .functionTemplate =>
      match f.deduce d with
      | some x => [x]
      | none => []

/-- [dcl.meaning.general]/2: a friend declarator does not bind a name, in
contrast to an ordinary declaration ([dcl.meaning.general]/3). -/
def bindsName (_ : FriendDecl) : Bool := false

end FriendDecl

/-- Outcome of the scope and correspondence rules. -/
inductive DeclOutcome where
  /-- The declaration is well-formed and has the given target scope. -/
  | ok (target : Scope)
  /-- The declaration violates a "shall" of [dcl.meaning.general]/2 or /3. -/
  | error
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.meaning.general]/2: the target scope of a friend declaration. -/
def friendTargetScope (f : FriendDecl) : DeclOutcome :=
  if f.qualifiedOrTemplateId then
    match correspondingTargetScope? (FriendDecl.specializations f) with
    | some s => .ok s
    | none => .error
  else
    -- the terminal name is not looked up; the target scope is the innermost
    -- enclosing namespace scope
    let target := innermostNamespace f.enclosingScope
    if f.enclosingScope.kind == .block then
      if f.found.any (fun d => d.reachable && d.corresponds && d.inhabits f.enclosingScope) then
        .ok target
      else .error
    else .ok target

namespace Ex

/-- Namespace scopes of the examples. -/
def globalScope : Scope := ⟨.namespace, ""⟩
def nX : Scope := ⟨.namespace, "X"⟩
def nV : Scope := ⟨.namespace, "Q::V"⟩
def nQ : Scope := ⟨.namespace, "Q"⟩
def blockOf (s : Scope) : Scope := ⟨.block, s.name⟩

/-- Deduction always fails. -/
def noDeduce : FoundDecl → Option FoundDecl := fun _ => none

/-- Deduction that picks the declaration itself as a function. -/
def toFunction : FoundDecl → Option FoundDecl := fun d => some { d with kind := .function }

/-- A function declaration found by lookup. -/
def foundFunction (s : Scope) : FoundDecl :=
  { kind := .function, targetScope := s, corresponds := true, nominableIn := fun _ => false, inhabits := fun _ => false, reachable := true }

/-- A friend declaration `friend void V::f()` inside namespace `Q`: the found
declaration of `V::f` has target scope `V`, so the friend declaration has
target scope `V`. -/
example :
    friendTargetScope { qualifiedOrTemplateId := true, isTemplateId := false, isTemplateDeclaration := false, enclosingScope := nQ, found := [foundFunction nV], deduce := noDeduce } =
      DeclOutcome.ok nV := by decide

/-- If nothing corresponding is found, the declaration is ill-formed. -/
example :
    friendTargetScope { qualifiedOrTemplateId := true, isTemplateId := false, isTemplateDeclaration := false, enclosingScope := nQ, found := [], deduce := noDeduce } = DeclOutcome.error := by decide

/-- Declarations with differing target scopes are ill-formed. -/
example :
    friendTargetScope { qualifiedOrTemplateId := true, isTemplateId := false, isTemplateDeclaration := false, enclosingScope := nQ, found := [foundFunction nV, foundFunction nQ], deduce := noDeduce } = DeclOutcome.error := by
  decide

/-- An unqualified friend declaration in namespace scope has the innermost
enclosing namespace scope as target scope, and its name is not looked up. -/
example :
    friendTargetScope { qualifiedOrTemplateId := false, isTemplateId := false, isTemplateDeclaration := false, enclosingScope := blockOf nX, found := [], deduce := noDeduce } = DeclOutcome.error := by
  decide

/-- In a block scope it shall correspond to a reachable declaration
inhabiting the innermost block scope. -/
example :
    friendTargetScope { qualifiedOrTemplateId := false, isTemplateId := false, isTemplateDeclaration := false, enclosingScope := blockOf nX, found := [{ kind := .function, targetScope := blockOf nX, corresponds := true, nominableIn := fun _ => false, inhabits := fun s => s == blockOf nX, reachable := true }], deduce := noDeduce } = DeclOutcome.ok nX := by
  decide

/-- With a template-id, all function declarations are discarded; a found
function template whose deduction fails is discarded, leaving nothing. -/
example :
    FriendDecl.specializations { qualifiedOrTemplateId := true, isTemplateId := true, isTemplateDeclaration := false, enclosingScope := nQ, found := [foundFunction nV, { kind := .functionTemplate, targetScope := nV, corresponds := true, nominableIn := fun _ => false, inhabits := fun _ => false, reachable := true }], deduce := noDeduce } = [] := by decide

/-- With a template-id, a function template is replaced by the specialization
chosen by deduction. -/
example :
    let r := (FriendDecl.specializations { qualifiedOrTemplateId := true, isTemplateId := true, isTemplateDeclaration := false, enclosingScope := nQ, found := [ { kind := .functionTemplate, targetScope := nV, corresponds := true, nominableIn := fun _ => false, inhabits := fun _ => false, reachable := true }], deduce := toFunction })
    r.length = 1 ∧ r[0].kind == .function ∧ r[0].targetScope == nV := by
  decide

/-- If the declarator corresponds to a non-template function, all function
template declarations are discarded. -/
example :
    let f : FriendDecl := { qualifiedOrTemplateId := true, isTemplateId := false, isTemplateDeclaration := false, enclosingScope := nQ, found := [foundFunction nV, { kind := .functionTemplate, targetScope := nV, corresponds := true, nominableIn := fun _ => false, inhabits := fun _ => false, reachable := true }], deduce := noDeduce }
    (f.filterFound).map (·.kind) = [.function] := by
  decide

end Ex

/-! ## [dcl.meaning.general]/3: other declarations -/

/-- Facts about a non-friend declaration that determine its target scope and
whether it binds a name ([dcl.meaning.general]/3). -/
structure OrdinaryDecl where
  /-- Whether the id-expression in the declarator-id is a qualified-id. -/
  qualified : Bool
  /-- The lookup context of the qualified-id ([basic.lookup.qual]). -/
  lookupContext : Scope
  /-- The scope inhabited by the declarator. -/
  enclosingScope : Scope
  /-- Whether the declaration is an explicit instantiation or an incomplete
  explicit specialization. -/
  explicitInstantiationOrSpecialization : Bool
  /-- Whether the declarator declares a class member. -/
  isClassMember : Bool
  /-- Whether the declaration declares a function ([dcl.fct]). -/
  declaresFunction : Bool
  /-- Whether the declaration uses the `extern` specifier. -/
  usesExtern : Bool
  /-- Whether the declaration is attached to a named module ([module.unit]). -/
  attachedToNamedModule : Bool
  /-- Declarations found by the lookup of the terminal name. -/
  found : List FoundDecl
  deriving Inhabited

namespace OrdinaryDecl

/-- [dcl.meaning.general]/3: the scope `S`: the lookup context of a
qualified-id, otherwise the entity associated with the scope inhabited by the
declarator. -/
def S (d : OrdinaryDecl) : Scope :=
  if d.qualified then d.lookupContext else d.enclosingScope

/-- [dcl.meaning.general]/3: the lookup results considered when identifying a
function template specialization being declared: all if the declarator
declares a class member, otherwise only those nominable in `S`. -/
def identifyingResults (d : OrdinaryDecl) : List FoundDecl :=
  if d.isClassMember then d.found else d.found.filter (·.nominableIn d.S)

/-- Whether the declaration binds a name. -/
def bindsName (d : OrdinaryDecl) : Bool := !d.explicitInstantiationOrSpecialization

/-- [dcl.meaning.general]/3: the target scope. -/
def targetScope (d : OrdinaryDecl) : DeclOutcome :=
  if d.qualified && d.enclosingScope.kind != .namespace then .error
  else if d.explicitInstantiationOrSpecialization then .ok d.S
  else if d.qualified then
    -- the declarator shall correspond to one or more declarations nominable
    -- in S, all with the same target scope
    match commonTargetScope? ((d.found.filter (·.nominableIn d.S)).filter (·.corresponds)) with
    | some s => .ok s
    | none => .error
  else if d.enclosingScope.kind == .block && (d.declaresFunction || d.usesExtern) then
    -- shall not be attached to a named module; target scope is the innermost
    -- enclosing namespace scope, but the name is bound in the block scope
    if d.attachedToNamedModule then .error else .ok (innermostNamespace d.enclosingScope)
  else .ok d.S

/-- [dcl.meaning.general]/3: the scope in which the name is bound. -/
def nameBoundIn (d : OrdinaryDecl) : Scope :=
  match d.targetScope with
  | .ok s => if d.enclosingScope.kind == .block && (d.declaresFunction || d.usesExtern) then d.enclosingScope else s
  | .error => d.enclosingScope

end OrdinaryDecl

namespace Ex

/-- `void V::f() { ... }` inside namespace `Q`: OK, target scope `Q::V`. -/
example :
    ({ qualified := true, lookupContext := nV, enclosingScope := nQ, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := true, usesExtern := false, attachedToNamedModule := false, found := [{ kind := .function, targetScope := nV, corresponds := true, nominableIn := fun s => s == nV, inhabits := fun _ => false, reachable := true }] } : OrdinaryDecl).targetScope =
      DeclOutcome.ok nV := by decide

/-- `void V::g() { ... }` when `g` is not yet a member of `V`: error. -/
example :
    ({ qualified := true, lookupContext := nV, enclosingScope := nQ, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := true, usesExtern := false, attachedToNamedModule := false, found := [] } : OrdinaryDecl).targetScope =
      DeclOutcome.error := by decide

/-- `void Q::V::g() { ... }` declared from namespace `R`: the declaration
inhabits a namespace scope, but nothing corresponding is nominable there:
error. -/
example :
    ({ qualified := true, lookupContext := nV, enclosingScope := ⟨.namespace, "R"⟩, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := true, usesExtern := false, attachedToNamedModule := false, found := [] } : OrdinaryDecl).targetScope =
      DeclOutcome.error := by decide

/-- `extern void q();` inside `void X::p()`: declares a function in block
scope; target scope `X`, name bound in the block scope. -/
example :
    ({ qualified := false, lookupContext := nX, enclosingScope := blockOf nX, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := true, usesExtern := true, attachedToNamedModule := false, found := [] } : OrdinaryDecl).targetScope =
      DeclOutcome.ok nX := by decide

example :
    ({ qualified := false, lookupContext := nX, enclosingScope := blockOf nX, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := true, usesExtern := true, attachedToNamedModule := false, found := [] } : OrdinaryDecl).nameBoundIn =
      blockOf nX := by decide

/-- Such a declaration shall not be attached to a named module. -/
example :
    ({ qualified := false, lookupContext := nX, enclosingScope := blockOf nX, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := true, usesExtern := true, attachedToNamedModule := true, found := [] } : OrdinaryDecl).targetScope =
      DeclOutcome.error := by decide

/-- `void X::r() { ... }`: `r` was declared with target scope `X` but its name
is bound in the block scope, so it is not nominable in `X`: error. -/
example :
    ({ qualified := true, lookupContext := nX, enclosingScope := ⟨.namespace, ""⟩, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := true, usesExtern := false, attachedToNamedModule := false, found := [{ kind := .function, targetScope := nX, corresponds := true, nominableIn := fun _ => false, inhabits := fun s => s == blockOf nX, reachable := true }] } : OrdinaryDecl).targetScope =
      DeclOutcome.error := by decide

/-- A declaration of a block-scope variable has target scope the block scope. -/
example :
    ({ qualified := false, lookupContext := nX, enclosingScope := blockOf nX, explicitInstantiationOrSpecialization := false, isClassMember := false, declaresFunction := false, usesExtern := false, attachedToNamedModule := false, found := [] } : OrdinaryDecl).targetScope =
      DeclOutcome.ok (blockOf nX) := by decide

/-- An explicit instantiation does not bind a name. -/
example :
    ({ qualified := true, lookupContext := nX, enclosingScope := nX, explicitInstantiationOrSpecialization := true, isClassMember := false, declaresFunction := true, usesExtern := false, attachedToNamedModule := false, found := [] } : OrdinaryDecl).bindsName = false := by
  decide

/-- `template<> void N::f(int*) {}` with `#2` (in `P`, not nominable in `N`)
and `#1` (nominable): only `#1` is considered, so the declaration identifies
`#1`. -/
example :
    ({ qualified := true, lookupContext := ⟨.namespace, "N"⟩, enclosingScope := ⟨.namespace, ""⟩, explicitInstantiationOrSpecialization := true, isClassMember := false, declaresFunction := true, usesExtern := false, attachedToNamedModule := false, found := [ { kind := .functionTemplate, targetScope := ⟨.namespace, "N::O"⟩, corresponds := true, nominableIn := fun s => s.name == "N", inhabits := fun _ => false, reachable := true }, { kind := .functionTemplate, targetScope := ⟨.namespace, "N::P"⟩, corresponds := true, nominableIn := fun _ => false, inhabits := fun _ => false, reachable := true } ] }
        : OrdinaryDecl).identifyingResults.length = 1 := by decide

/-- For a class member the terminal name is not looked up. -/
example :
    ({ qualified := true, lookupContext := nX, enclosingScope := nX, explicitInstantiationOrSpecialization := true, isClassMember := true, declaresFunction := true, usesExtern := false, attachedToNamedModule := false, found := [foundFunction nV, foundFunction nQ] }
        : OrdinaryDecl).identifyingResults.length = 2 := by decide

end Ex

/-! ## [dcl.meaning.general]/4: specifiers apply to each declarator-id -/

/-- The decl-specifiers of [dcl.meaning.general]/4 that apply directly to each
declarator-id in a simple-declaration or member-declaration. -/
inductive ApplicableSpecifier where
  | static | threadLocal | extern | mutable | friend | inline | virtual | constexpr
  | consteval | constinit | typedef
  /-- An `explicit-specifier` ([dcl.fct.spec]). -/
  | explicit
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.meaning.general]/4: the type specified for each declarator-id depends
on both the decl-specifier-seq and its declarator. -/
def declaredType (T : QualType) (d : Declarator) : QualType := typeOf d T

/-- The type of each declared entity in a declaration with specifiers `T`. -/
def declaredTypesWithSpecifiers (T : QualType) (l : InitDeclaratorList) : List QualType :=
  l.map fun i => declaredType T i.declarator

/-- [dcl.meaning.general]/4: every specifier applies to every declarator of the
declaration, and each gets its own type. -/
theorem declaredTypesWithSpecifiers_map (T : QualType) (l : InitDeclaratorList) :
    declaredTypesWithSpecifiers T l = declaredTypes T l := rfl

/-- The type of a declarator-id depends on the decl-specifier-seq. -/
theorem declaredType_id (T : QualType) (n : String) (p : Bool) : declaredType T (.id n p []) = dropCVOnReference T := rfl

/-- The type of a declarator-id depends on the declarator: a pointer
declarator never has the specifiers' type. -/
theorem declaredType_ptr_ne (T : QualType) (n : String) (p : Bool) :
    declaredType T (.op (.star {} []) (.id n p [])) ≠ T := by
  intro h
  have hnot : (QualType.mk {} (CppType.pointer T)).ty.isReference = false := by
    cases T with
    | mk c t => rfl
  rw [declaredType, typeOf, typeOf, dropCVOnReference, if_neg (by rw [hnot]; decide)] at h
  cases T with
  | mk c t => cases h

/-! ## [dcl.meaning.general]/5: the form `T D` -/

/-- [dcl.meaning.general]/5: a declaration (for each declarator) has the form
`T D` where `T` is an optional attribute-specifier-seq followed by a
decl-specifier-seq and `D` is a declarator. -/
structure TD where
  /-- Optional attribute-specifier-seq appertaining to the declaration. -/
  attrs : AttrSeq
  /-- The decl-specifier-seq, as the type it determines. -/
  T : QualType
  /-- The declarator. -/
  D : Declarator
  deriving Repr, Inhabited

/-- The recursive procedure of [dcl.meaning.general]/5–8 for determining the
type specified for the contained declarator-id. -/
def TD.typeOf (t : TD) : QualType := CppStd.Declarations.Part02.typeOf t.D t.T

/-! ## [dcl.meaning.general]/6: the decl-specifier-seq determines a type -/

/-- Integral type keywords of Table [dcl.type.simple] that combine
(`signed`, `unsigned`, `char`, `short`, `int`, `long`). -/
inductive IntegralKeyword where
  | signed | unsigned | char | short | int | long
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.meaning.general]/6, with Table [dcl.type.simple]: the type determined
by a combination of integral type keywords, e.g. `int unsigned` determines
`unsigned int`. -/
def integralKeywordType (ks : List IntegralKeyword) : Option Fundamental :=
  let count (k : IntegralKeyword) := ks.count k
  let unsigned := count .unsigned == 1
  let base : Option Fundamental :=
    if count .char == 1 then
      if count .signed == 1 then some .signedChar
      else if unsigned then some .unsignedChar else some .char
    else
      match count .long with
      | 2 => some .longLong
      | 1 => some .long
      | 0 => if count .short == 1 then some .short else some .int
      | _ => none
  base.map fun t => if unsigned then t.toUnsigned else t

namespace Ex

/-- `int unsigned i;` — the type specifiers `int unsigned` determine the type
`unsigned int`. -/
example : integralKeywordType [.int, .unsigned] = some .unsignedInt := by decide

/-- `unsigned long long` determines `unsigned long long`. -/
example : integralKeywordType [.unsigned, .long, .long] = some .unsignedLongLong := by decide

/-- `signed char` determines `signed char`. -/
example : integralKeywordType [.signed, .char] = some .signedChar := by decide

/-- `long` determines `long`; `int` determines `int`. -/
example : integralKeywordType [.long] = some .long ∧ integralKeywordType [.int] = some .int := by decide

/-- `int i;` declares `i` with type `int`: an unadorned declarator-id has the
specifiers' type ([dcl.meaning.general]/7). -/
example : typeOf (.id "i" false []) (.unqual (.fundamental .int)) == .unqual (.fundamental .int) := by decide

end Ex

/-! ## [dcl.meaning.general]/7–8: unadorned and parenthesized declarator-ids -/

/-- [dcl.meaning.general]/7: in a declaration `T D` where `D` is an unadorned
declarator-id, the type of the declared entity is `T`. -/
theorem typeOf_id (T : QualType) (n : String) (p : Bool) (a : AttrSeq) :
    typeOf (.id n p a) T = dropCVOnReference T := rfl

/-- For a type that is not a reference, the declared type is exactly `T`. -/
theorem typeOf_id_of_nonreference (T : QualType) (h : T.ty.isReference = false) (n : String) :
    typeOf (.id n false []) T = T := by
  simp [typeOf_id, dropCVOnReference, h]

/-- [dcl.meaning.general]/8: in a declaration `T ( D1 )` the type of the
contained declarator-id is the same as in the declaration `T D1`. Parentheses
do not alter the type of the embedded declarator-id. -/
theorem typeOf_paren (T : QualType) (d : Declarator) : typeOf (.paren d) T = typeOf d T := by
  simp [typeOf]

/-- Parentheses can alter the binding of complex declarators: `int *p[3]` is an
array of pointers to `int`, `int (*p)[3]` a pointer to an array of 3 `int`. -/
example :
    typeOf (.op (.star {} []) (.array (.id "p" false []) (some 3) [])) (.unqual (.fundamental .int)) ==
      QualType.mk {} (CppType.array (QualType.mk {} (CppType.pointer (.unqual (.fundamental .int)))) (some 3)) ∧
    typeOf (.array (.paren (.op (.star {} []) (.id "p" false []))) (some 3) []) (.unqual (.fundamental .int)) ==
      QualType.mk {} (CppType.pointer (QualType.mk {} (CppType.array (.unqual (.fundamental .int)) (some 3)))) := by
  decide

end CppStd.Declarations.Part02

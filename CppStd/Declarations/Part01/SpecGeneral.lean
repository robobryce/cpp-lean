import CppStd.Declarations.Part01.Pre

/-!
# [dcl.spec] Specifiers — [dcl.spec.general], [dcl.stc]
-/

namespace CppStd.Declarations.Part01

open CppStd.Grammar

/-! ## [dcl.spec.general]/1 The grammar -/

/-- [dcl.spec.general]/1: the nine alternatives of `decl-specifier`. -/
theorem declSpecifier_alts : rule_declarations_16.alts =
    [[.nt "storage-class-specifier"], [.nt "defining-type-specifier"], [.nt "function-specifier"],
      [.t "friend"], [.t "typedef"], [.t "constexpr"], [.t "consteval"], [.t "constinit"], [.t "inline"]] := rfl

/-- [dcl.spec.general]/1: a `decl-specifier-seq` is one or more `decl-specifier`s,
each optionally followed by an `attribute-specifier-seq`. -/
theorem declSpecifierSeq_alts : rule_declarations_17.alts =
    [[.nt "decl-specifier", .opt (.nt "attribute-specifier-seq")], [.nt "decl-specifier", .nt "decl-specifier-seq"]] := rfl

/-- [dcl.stc]/1: the four `storage-class-specifier`s. -/
theorem storageClassSpecifier_alts :
    rule_declarations_18.alts = [[.t "static"], [.t "thread_local"], [.t "extern"], [.t "mutable"]] := rfl

/-- The meaning that attributes ([dcl.attr]) give to a type; the attributes of
a `decl-specifier-seq` affect the type only for the declaration they appear in. -/
structure AttrSemantics where
  /-- Apply an `attribute-specifier-seq` to the type it appertains to. -/
  apply : AttrSeq → QualType → QualType
  /-- No attributes: the type is unchanged. -/
  apply_nil : ∀ t, apply [] t = t

/-- [dcl.spec.general]/1: the optional `attribute-specifier-seq` in a
`decl-specifier-seq` appertains to the type determined by the preceding
`decl-specifier`s. -/
def DeclSpecifierSeq.appertainsTo (env : TypeEnv) (s : DeclSpecifierSeq) (t : QualType) : Prop :=
  s.attrsAfter ≠ [] ∧ t = s.typeDenoted env

/-- [dcl.spec.general]/1: the declared type of a `decl-specifier-seq`: the type
its specifiers determine, with its attributes applied. -/
def DeclSpecifierSeq.declaredType (A : AttrSemantics) (env : TypeEnv) (s : DeclSpecifierSeq) :
    Option QualType := s.typeDenoted env |>.map (A.apply s.attrsAfter)

/-- [dcl.spec.general]/1: the `attribute-specifier-seq` affects the type only
for the declaration it appears in, not other declarations involving the same
type: a sequence without attributes declares the bare type. -/
theorem declaredType_no_attrs (A : AttrSemantics) (env : TypeEnv) (s : DeclSpecifierSeq)
    (h : s.attrsAfter = []) : s.declaredType A env = s.typeDenoted env := by
  simp only [DeclSpecifierSeq.declaredType, h]
  cases s.typeDenoted env <;> simp [AttrSemantics.apply_nil]

/-- [dcl.spec.general]/1: two declarations of the same type that differ only in
their attributes have declared types that differ only through the attribute
semantics (the attributes of one never leak into the other). -/
theorem declaredType_independent (A : AttrSemantics) (env : TypeEnv) (s s' : DeclSpecifierSeq)
    (h : s.specs = s'.specs) (t : QualType) (ht : s.typeDenoted env = some t) :
    s.declaredType A env = some (A.apply s.attrsAfter t) ∧
      s'.declaredType A env = some (A.apply s'.attrsAfter t) := by
  have h' : s.typeDenoted env = s'.typeDenoted env := by simp only [DeclSpecifierSeq.typeDenoted, h]
  constructor
  · simp only [DeclSpecifierSeq.declaredType, ht]; rfl
  · simp only [DeclSpecifierSeq.declaredType]; rw [← h', ht]; rfl

/-! ## [dcl.spec.general]/2 At most one of each -/

/-- [dcl.spec.general]/2: at most one of each of `friend`, `typedef` and
`inline` shall appear in a `decl-specifier-seq`. -/
def atMostOneEach (specs : List DeclSpecifier) : Bool :=
  specs.countP (· == .friend) ≤ 1 && specs.countP (· == .typedef) ≤ 1 && specs.countP (· == .inline) ≤ 1

/-- [dcl.spec.general]/2: at most one of `constexpr`, `consteval` and
`constinit` shall appear in a `decl-specifier-seq`. -/
def atMostOneConstexpr (specs : List DeclSpecifier) : Bool :=
  specs.countP (· ∈ [.constexpr, .consteval, .constinit]) ≤ 1

/-- [dcl.spec.general]/2: well-formedness of a `decl-specifier-seq` as far as
this paragraph is concerned. -/
def DeclSpecifierSeq.specifierCount_wf (s : DeclSpecifierSeq) : Bool :=
  atMostOneEach s.specs && atMostOneConstexpr s.specs

/-- [dcl.spec.general]/2: a well-formed sequence contains each of the four
specifiers at most once. -/
theorem atMostOne_specifierCount (s : DeclSpecifierSeq) (h : s.specifierCount_wf = true) :
    atMostOneEach s.specs = true ∧ atMostOneConstexpr s.specs = true := by
  simp only [DeclSpecifierSeq.specifierCount_wf, Bool.and_eq_true] at h
  exact h

/- [dcl.spec.general]/2: `constexpr` and `constinit` cannot be combined, nor
two `inline`s; unrelated specifiers can. -/
#guard !({ specs := [.constexpr, .constinit], attrsAfter := [] } : DeclSpecifierSeq).specifierCount_wf
#guard !({ specs := [.inline, .inline], attrsAfter := [] } : DeclSpecifierSeq).specifierCount_wf
#guard ({ specs := [.inline, .constexpr, .friend], attrsAfter := [] } : DeclSpecifierSeq).specifierCount_wf

/-! ## [dcl.spec.general]/3 Interpreting a `type-name` in a `decl-specifier-seq` -/

/-- A token of a `decl-specifier-seq` as far as [dcl.spec.general]/3 is
concerned. -/
inductive DeclSpecToken where
  /-- A keyword that is a `simple-type-specifier` (and so a
  `defining-type-specifier`), e.g. `int`, `unsigned`. -/
  | keyword (k : TypeKeyword)
  /-- A `type-name` (a `typedef-name`, `class-name` or `enum-name`). -/
  | typeName (n : String)
  /-- A `cv-qualifier`. -/
  | cv (q : CVQual)
  /-- Any other `decl-specifier` (`static`, `friend`, ...). -/
  | other (spelling : String)
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.spec.general]/3: a token that is a `defining-type-specifier` other
than a `cv-qualifier`. -/
def DeclSpecToken.isNonCVDefiningType : DeclSpecToken → Bool
  | keyword _ | typeName _ => true
  | cv _ | other _ => false

/-- [dcl.spec.general]/3: a parsed `decl-specifier-seq`: the specifiers of
the sequence, and the `type-name`s that were taken as the name being
(re)declared rather than as part of the sequence. -/
structure ParsedDeclSpecifiers where
  specifiers : List DeclSpecToken
  /-- Names interpreted as the declared name. -/
  declaredNames : List String
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.spec.general]/3: if a `type-name` is encountered while parsing a
`decl-specifier-seq`, it is interpreted as part of the `decl-specifier-seq`
if and only if there is no previous `defining-type-specifier` other than a
`cv-qualifier` in the sequence. -/
def interpretDeclSpecifiers.go (acc : ParsedDeclSpecifiers) (seen : Bool) : List DeclSpecToken → ParsedDeclSpecifiers
  | [] => acc
  | DeclSpecToken.typeName n :: r =>
      if seen then go { acc with declaredNames := acc.declaredNames ++ [n] } seen r
      else go { acc with specifiers := acc.specifiers ++ [.typeName n] } true r
  | t :: r => go { acc with specifiers := acc.specifiers ++ [t] } (seen || t.isNonCVDefiningType) r

/-- See `interpretDeclSpecifiers.go`. -/
def interpretDeclSpecifiers (tokens : List DeclSpecToken) : ParsedDeclSpecifiers :=
  interpretDeclSpecifiers.go ⟨[], []⟩ false tokens

/- [dcl.spec.general]/3 examples. `static Pc;`: `Pc` is part of the
`decl-specifier-seq`, so no name is declared. -/
#guard interpretDeclSpecifiers [.other "static", .typeName "Pc"] == ⟨[.other "static", .typeName "Pc"], []⟩
/- `void f(const Pc)`: `Pc` is part of the sequence (`char* const`). -/
#guard interpretDeclSpecifiers [.cv .const, .typeName "Pc"] == ⟨[.cv .const, .typeName "Pc"], []⟩
/- `void g(const int Pc)`: `int` is a defining type specifier, so `Pc` is
the name declared. -/
#guard interpretDeclSpecifiers [.cv .const, .keyword .int, .typeName "Pc"] ==
  ⟨[.cv .const, .keyword .int], ["Pc"]⟩
/- `void h(unsigned Pc)`: `unsigned` implies `int`, so `Pc` is the name. -/
#guard interpretDeclSpecifiers [.keyword .unsigned, .typeName "Pc"] == ⟨[.keyword .unsigned], ["Pc"]⟩
/- `void k(unsigned int Pc)`. -/
#guard interpretDeclSpecifiers [.keyword .unsigned, .keyword .int, .typeName "Pc"] ==
  ⟨[.keyword .unsigned, .keyword .int], ["Pc"]⟩

/-- [dcl.spec.general]/3: a `type-name` is part of the sequence only if it is
not preceded by a non-cv defining type specifier; `go` with `seen = false`
keeps the first `type-name` it meets as a specifier. -/
theorem interpretDeclSpecifiers_first_typeName (acc : ParsedDeclSpecifiers) (n : String)
    (r : List DeclSpecToken) :
    interpretDeclSpecifiers.go acc false (.typeName n :: r) =
      interpretDeclSpecifiers.go { acc with specifiers := acc.specifiers ++ [.typeName n] } true r := rfl

/-- [dcl.spec.general]/3: a `type-name` preceded by a non-cv defining type
specifier is the name being (re)declared. -/
theorem interpretDeclSpecifiers_after_type (acc : ParsedDeclSpecifiers) (seen : Bool) (n : String)
    (r : List DeclSpecToken) :
    interpretDeclSpecifiers.go acc true (.typeName n :: r) =
      interpretDeclSpecifiers.go { acc with declaredNames := acc.declaredNames ++ [n] } true r := rfl

/-- [dcl.spec.general]/3: tokens that are not `type-name`s all become
specifiers. -/
theorem interpretDeclSpecifiers_no_typeName (l : List DeclSpecToken)
    (h : ∀ t ∈ l, ∀ n, t ≠ DeclSpecToken.typeName n) (acc : ParsedDeclSpecifiers) (seen : Bool) :
    interpretDeclSpecifiers.go acc seen l = { acc with specifiers := acc.specifiers ++ l } := by
  revert acc seen
  induction l with
  | nil => intro acc seen; cases acc; simp [interpretDeclSpecifiers.go]
  | cons t r ih =>
    intro acc seen
    have ht : ∀ n, t ≠ DeclSpecToken.typeName n := fun n => h t (List.mem_cons_self ..) n
    have hr : ∀ x ∈ r, ∀ n, x ≠ DeclSpecToken.typeName n := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases t with
    | keyword k =>
        rw [show interpretDeclSpecifiers.go acc seen (DeclSpecToken.keyword k :: r) =
          interpretDeclSpecifiers.go { acc with specifiers := acc.specifiers ++ [DeclSpecToken.keyword k] }
            (seen || (DeclSpecToken.keyword k).isNonCVDefiningType) r from rfl, ih hr]
        cases acc; rw [List.append_assoc]; rfl
    | cv q =>
        rw [show interpretDeclSpecifiers.go acc seen (DeclSpecToken.cv q :: r) =
          interpretDeclSpecifiers.go { acc with specifiers := acc.specifiers ++ [DeclSpecToken.cv q] }
            (seen || (DeclSpecToken.cv q).isNonCVDefiningType) r from rfl, ih hr]
        cases acc; rw [List.append_assoc]; rfl
    | other s =>
        rw [show interpretDeclSpecifiers.go acc seen (DeclSpecToken.other s :: r) =
          interpretDeclSpecifiers.go { acc with specifiers := acc.specifiers ++ [DeclSpecToken.other s] }
            (seen || (DeclSpecToken.other s).isNonCVDefiningType) r from rfl, ih hr]
        cases acc; rw [List.append_assoc]; rfl
    | typeName n => exact absurd rfl (ht n)

/-! ## [dcl.stc]/1 The `storage-class-specifier`s -/

/-- [dcl.stc]/1: the `storage-class-specifier`s of a `decl-specifier-seq`. -/
def storageClassSpecifiers (specs : List DeclSpecifier) : List StorageClassSpecifier :=
  specs.filterMap fun d => match d with | .storage s => some s | _ => none

/-- The scope in which a declaration appears, as far as [dcl.stc] needs it. -/
inductive ScopeKind where
  /-- Namespace scope. -/
  | namespace
  /-- Block scope. -/
  | block
  /-- Class scope (a member declaration). -/
  | classScope
  /-- A function parameter. -/
  | parameter
  deriving Repr, DecidableEq, Inhabited

/-- What a declaration declares, as far as [dcl.stc] needs it. -/
inductive DeclSubject where
  /-- A variable declared in the given scope. -/
  | variable (scope : ScopeKind)
  /-- A function. -/
  | function (scope : ScopeKind)
  /-- A structured binding declaration ([dcl.struct.bind]). -/
  | structuredBinding
  /-- An anonymous union ([class.union.anon]). -/
  | anonymousUnion
  /-- A static data member. -/
  | staticDataMember
  /-- A non-static data member. -/
  | nonStaticDataMember
  /-- A function parameter. -/
  | functionParameter
  /-- A class member that is not a data member. -/
  | otherMember
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.stc]/1: a `simple-declaration` with a `storage-class-specifier` shall
have no `typedef` in its `decl-specifier-seq` and a non-empty
`init-declarator-list` (except for an anonymous union declared in a namespace
scope). -/
def storageRequiresDeclarator_wf (d : SimpleDeclaration) (subject : DeclSubject) : Bool :=
  let hasStorage := !(storageClassSpecifiers d.specs).isEmpty
  !hasStorage || (!d.specs.contains .typedef &&
    (!d.declarators.isEmpty || (subject == .anonymousUnion && storageRequiresDeclarator_wf.isAnonymousUnionAtNamespaceScope d)))
where
  /-- Whether the declaration is that of an anonymous union at namespace scope. -/
  isAnonymousUnionAtNamespaceScope (d : SimpleDeclaration) : Bool := d.specs ==
    [.definingType (.classSpec none)]

/-- [dcl.stc]/1: at most one `storage-class-specifier` shall appear in a
`decl-specifier-seq`, except that `thread_local` may appear with `static` or
`extern`. -/
def storageClassCount_wf (specs : List DeclSpecifier) : Bool :=
  let scs := storageClassSpecifiers specs
  let nonThread := scs.filter (· != .threadLocal)
  nonThread.length ≤ 1 && scs.count .threadLocal ≤ 1

/- [dcl.stc]/1 checks. -/
#guard storageClassCount_wf [.storage .static, .storage .threadLocal]
#guard !storageClassCount_wf [.storage .static, .storage .extern]
#guard !storageClassCount_wf [.storage .threadLocal, .storage .threadLocal]

/-- [dcl.stc]/1: if `thread_local` appears in any declaration of a variable it
shall be present in all declarations of that entity. -/
def threadLocalConsistent (decls : List (List DeclSpecifier)) : Bool :=
  let has := decls.map (fun s => storageClassSpecifiers s |>.contains .threadLocal)
  has.all (· == has.head?.getD true)

/-- [dcl.stc]/1: the `storage-class-specifier` applies to the name declared by
each `init-declarator` in the list: every declared name gets the storage class. -/
def storageAppliesTo (d : SimpleDeclaration) : List (String × List StorageClassSpecifier) :=
  d.declarators.filterMap fun ide => ide.declarator.declaratorId.introduces |>.map (·, storageClassSpecifiers d.specs)

/-- [dcl.stc]/1: all declared names of a declaration receive the same
`storage-class-specifier`s. -/
theorem storageAppliesTo_all (d : SimpleDeclaration) :
    ∀ p ∈ storageAppliesTo d, p.2 = storageClassSpecifiers d.specs := by
  intro p hp
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hp
  cases h : a.declarator.declaratorId.introduces with
  | none => rw [h] at ha; cases ha
  | some x =>
    rw [h] at ha
    simp only [Option.map_some] at ha
    cases ha
    rfl

/-- [dcl.stc]/2 (note): a variable declared without a `storage-class-specifier`
at block scope or as a function parameter has automatic storage duration by
default ([basic.stc.auto]). -/
def defaultStorageDuration (subject : DeclSubject) (hasStorageClass : Bool) : Option StorageDuration :=
  if hasStorageClass then none
  else match subject with
    | .variable .block | .variable .parameter | .functionParameter => some .automatic
    | _ => none

/- [dcl.stc]/2: an unqualified block-scope variable or parameter is automatic. -/
#guard defaultStorageDuration (.variable .block) false == some .automatic
#guard defaultStorageDuration (.functionParameter) false == some .automatic
/- With a storage class, or at namespace scope, the default rule says nothing. -/
#guard defaultStorageDuration (.variable .block) true == none
#guard defaultStorageDuration (.variable .namespace) false == none

/-! ## [dcl.stc]/3 `thread_local` -/

/-- [dcl.stc]/3: `thread_local` shall be applied only to the declaration of a
variable of namespace or block scope, to a structured binding declaration, or
to the declaration of a static data member. -/
def threadLocalAllowed (subject : DeclSubject) : Bool :=
  match subject with
  | .variable .namespace | .variable .block | .structuredBinding | .staticDataMember => true
  | _ => false

/- [dcl.stc]/3 checks. -/
#guard threadLocalAllowed (.variable .block)
#guard !threadLocalAllowed (.functionParameter)
#guard !threadLocalAllowed (.function .namespace)
#guard threadLocalAllowed .staticDataMember

/-- [dcl.stc]/3: when `thread_local` is applied to a variable of block scope,
`static` is implied if no other `storage-class-specifier` appears in the
`decl-specifier-seq`. -/
def impliedStatic (subject : DeclSubject) (specs : List DeclSpecifier) : List StorageClassSpecifier :=
  let scs := storageClassSpecifiers specs
  if subject == .variable .block && scs == [.threadLocal] then [.static, .threadLocal] else scs

/-- [dcl.stc]/3: the implied specifier appears only in the one case. -/
theorem impliedStatic_eq (subject : DeclSubject) (specs : List DeclSpecifier)
    (h : ¬ (subject = .variable .block && storageClassSpecifiers specs = [.threadLocal])) :
    impliedStatic subject specs = storageClassSpecifiers specs := by
  simp only [impliedStatic]
  split
  · simp_all
  · rfl

/- `thread_local` alone at block scope implies `static`. -/
#guard impliedStatic (.variable .block) [.storage .threadLocal] == [.static, .threadLocal]
/- With `extern` or at namespace scope nothing is implied. -/
#guard impliedStatic (.variable .block) [.storage .threadLocal, .storage .extern] == [.threadLocal, .extern]
#guard impliedStatic (.variable .namespace) [.storage .threadLocal] == [.threadLocal]

/-- [dcl.stc]/3: `thread_local` indicates thread storage duration
([basic.stc.thread]). -/
theorem threadLocal_duration (subject : DeclSubject) (specs : List DeclSpecifier)
    (h : storageClassSpecifiers specs = [.threadLocal]) :
    impliedStatic subject specs = [.threadLocal] ∨ impliedStatic subject specs = [.static, .threadLocal] := by
  simp only [impliedStatic, h]
  split <;> simp

/-! ## [dcl.stc]/4 `static` -/

/-- [dcl.stc]/4: `static` shall be applied only to the declaration of a
variable or function, to a structured binding declaration, or to the
declaration of an anonymous union; there can be no `static` function
declarations within a block, nor any `static` function parameters. -/
def staticAllowed (subject : DeclSubject) : Bool :=
  match subject with
  | .variable _ | .structuredBinding | .anonymousUnion => true
  | .function .block | .functionParameter => false
  | .function _ => true
  | _ => false

/- [dcl.stc]/4 checks. -/
#guard staticAllowed (.variable .block)
#guard staticAllowed (.function .namespace)
#guard !staticAllowed (.function .block)
#guard !staticAllowed .functionParameter
#guard !staticAllowed (.nonStaticDataMember) -- `static` in a class declares a static member ([class.static])

/-- [dcl.stc]/4: a `static` specifier used in the declaration of a variable
declares the variable to have static storage duration, unless accompanied by
`thread_local`, which declares thread storage duration. -/
def staticStorageDuration (specs : List DeclSpecifier) : Option StorageDuration :=
  let scs := storageClassSpecifiers specs
  if scs.contains .threadLocal then some .thread
  else if scs.contains .static then some .static
  else none

/- [dcl.stc]/4 checks. -/
#guard staticStorageDuration [.storage .static] == some .static
#guard staticStorageDuration [.storage .static, .storage .threadLocal] == some .thread
#guard staticStorageDuration [.storage .threadLocal] == some .thread
#guard staticStorageDuration [] == none

/-- [dcl.stc]/4: the duration is a function of the storage-class-specifiers
present. -/
theorem staticStorageDuration_thread (specs : List DeclSpecifier)
    (h : (storageClassSpecifiers specs).contains .threadLocal = true) :
    staticStorageDuration specs = some .thread := by
  simp only [staticStorageDuration, h, ite_true]

/-! ## [dcl.stc]/5 `extern` -/

/-- [dcl.stc]/5: `extern` shall be applied only to the declaration of a
variable or function; it shall not be used in the declaration of a class
member or function parameter. -/
def externAllowed (subject : DeclSubject) : Bool :=
  match subject with
  | .variable _ | .function _ => true
  | _ => false

/- [dcl.stc]/5 checks. -/
#guard externAllowed (.variable .namespace)
#guard !externAllowed (.nonStaticDataMember)
#guard !externAllowed .functionParameter

/-! ## [dcl.stc]/6 Consistency of linkage -/

/-- The facts about a declaration that [dcl.stc]/6's example uses to determine
the linkage of a name ([basic.link]). -/
structure LinkageFacts where
  /-- What is declared. -/
  subject : DeclSubject
  /-- `static` appears in the `decl-specifier-seq`. -/
  static : Bool
  /-- `extern` appears in the `decl-specifier-seq`. -/
  extern : Bool
  /-- `inline` appears in the `decl-specifier-seq` (it has no effect on
  linkage). -/
  inline : Bool
  /-- The declared entity is a `const` variable not declared `inline`
  ([basic.link]: such a name has internal linkage unless declared `extern`). -/
  constVar : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The linkage a single declaration gives a name when nothing was declared
before it ([basic.link]/3–4, as used by the [dcl.stc]/6 example): `static`
and non-extern `const` variables give internal linkage; names of namespace
scope that are not `static` get external linkage; block-scope variables
without `extern` get none. -/
def givenLinkage (f : LinkageFacts) : Linkage :=
  if f.static || (f.constVar && !f.extern) then .internal
  else match f.subject with
    | .variable .block => if f.extern then .external else .none
    | .variable .namespace | .function .namespace | .function .block => .external
    | _ => .none

/-- The linkage a declaration *forces* on a name regardless of earlier
declarations: `static`, and a `const` variable not declared `extern`. -/
def forcedLinkage (f : LinkageFacts) : Option Linkage :=
  if f.static || (f.constVar && !f.extern) then some .internal else none

/-- Combining the linkage known so far with a new declaration of the entity. -/
inductive CombineResult where
  /-- The entity's linkage after the declaration. -/
  | ok (l : Linkage)
  /-- The declarations give the name inconsistent linkages. -/
  | inconsistent
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.stc]/6: all declarations for a given entity shall give its name the
same linkage; the linkage given by a later declaration is that of the earlier
ones unless the later declaration forces another one. -/
def combineLinkage (prev : Option Linkage) (f : LinkageFacts) : CombineResult :=
  match prev with
  | none => .ok (givenLinkage f)
  | some l =>
      match forcedLinkage f with
      | none => .ok l
      | some g => if g == l then .ok l else .inconsistent

/-- [dcl.stc]/6: the linkage of a list of declarations of one entity. -/
def linkagesOf (decls : List LinkageFacts) : CombineResult :=
  linkagesOf.go decls none
where
  /-- `go` folds `combineLinkage` over the declarations. -/
  go : List LinkageFacts → Option Linkage → CombineResult
    | [], none => .ok .none
    | [], some l => .ok l
    | f :: r, prev =>
        match combineLinkage prev f with
        | .inconsistent => .inconsistent
        | .ok l => go r (some l)

/-- [dcl.stc]/6: the linkage of the example's pairs of declarations. -/
def linkageOfPair (f g : LinkageFacts) : CombineResult :=
  match combineLinkage none f with
  | .inconsistent => .inconsistent
  | .ok l => combineLinkage (some l) g

namespace LinkageFacts

/-- A namespace-scope function without specifiers. -/
def fn (static extern inline : Bool) : LinkageFacts where
  subject := .function .namespace; static := static; extern := extern; inline := inline; constVar := false
/-- A namespace-scope variable with the given specifiers. -/
def var (static extern : Bool) : LinkageFacts where
  subject := .variable .namespace; static := static; extern := extern; inline := false; constVar := false

end LinkageFacts

/- [dcl.stc]/6 example. -/
#guard linkageOfPair (LinkageFacts.fn true false false) (LinkageFacts.fn false false false) == .ok .internal -- f: internal, still internal
#guard linkageOfPair (LinkageFacts.fn false false false) (LinkageFacts.fn true false false) == .inconsistent -- g: error
#guard linkageOfPair (LinkageFacts.fn false false false) (LinkageFacts.fn false false true) == .ok .external -- h: external
#guard linkageOfPair (LinkageFacts.fn false false true) (LinkageFacts.fn false false false) == .ok .external -- l: external
#guard linkageOfPair (LinkageFacts.fn false false true) (LinkageFacts.fn false true false) == .ok .external -- m: external
#guard linkageOfPair (LinkageFacts.fn true false false) (LinkageFacts.fn false false true) == .ok .internal -- n: internal
#guard linkageOfPair (LinkageFacts.var true false) (LinkageFacts.var false false) == .ok .internal -- a: internal (ill-formed for another reason: two definitions)
#guard linkageOfPair (LinkageFacts.var true false) (LinkageFacts.var false true) == .ok .internal -- b: still internal
#guard linkageOfPair (LinkageFacts.var false false) (LinkageFacts.var true false) == .inconsistent -- c: error
#guard linkageOfPair (LinkageFacts.var false true) (LinkageFacts.var true false) == .inconsistent -- d: error

/-- [dcl.stc]/6: a declaration that forces no linkage keeps the previous one. -/
theorem combineLinkage_unforced (l : Linkage) (f : LinkageFacts) (h : forcedLinkage f = none) :
    combineLinkage (some l) f = .ok l := by simp only [combineLinkage, h]

/-- [dcl.stc]/6: `inline` has no effect on the linkage. -/
theorem givenLinkage_inline (f : LinkageFacts) : givenLinkage { f with inline := !f.inline } = givenLinkage f := rfl

/-! ## [dcl.stc]/7 Forward declarations of classes -/

/-- A use of a declared but undefined class type `S` in an `extern`
declaration ([dcl.stc]/7). -/
inductive ClassUse where
  /-- `extern S a;` -/
  | externDeclaration
  /-- `S* p;` or `S& r = ...;` -/
  | pointerOrReference
  /-- `g(a)`: passing an object of the type by value. -/
  | passByValue
  /-- `f()`: calling a function whose return type is the class. -/
  | callReturning
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.stc]/7: a name of a declared but undefined class can be used in an
`extern` declaration; such a declaration can only be used in ways that do not
require a complete class type. -/
def ClassUse.requiresCompleteType : ClassUse → Bool
  | .externDeclaration | .pointerOrReference => false
  | .passByValue | .callReturning => true

/- [dcl.stc]/7 example. -/
#guard !ClassUse.requiresCompleteType .externDeclaration
#guard ClassUse.requiresCompleteType .passByValue
#guard ClassUse.requiresCompleteType .callReturning

/-- [dcl.stc]/7: the uses permitted on an incomplete class are exactly those
not requiring a complete type. -/
theorem ClassUse.permitted_iff (u : ClassUse) :
    (ClassUse.requiresCompleteType u = false) ↔ u = .externDeclaration ∨ u = .pointerOrReference := by
  cases u <;> simp [ClassUse.requiresCompleteType]

/-! ## [dcl.stc]/8 `mutable` -/

/-- [dcl.stc]/8: `mutable` shall appear only in the declaration of a
non-static data member whose type is neither const-qualified nor a reference
type. -/
def mutableAllowed (subject : DeclSubject) (ty : QualType) : Bool :=
  subject == .nonStaticDataMember && !(ty.cv.const || ty.ty.isReference)

/- [dcl.stc]/8 example: `mutable const int* p;` is OK (the member type is
`pointer to const int`, not const-qualified) ... -/
#guard mutableAllowed .nonStaticDataMember (.mk {} (.pointer (.mk CV.c (.fundamental .int))))
/- ... but `mutable int* const q;` is an error. -/
#guard !mutableAllowed .nonStaticDataMember (.mk CV.c (.pointer (.mk {} (.fundamental .int))))
#guard !mutableAllowed .nonStaticDataMember (QualType.mk {} (.reference .lvalue (.mk {} (.fundamental .int))))
#guard !mutableAllowed .staticDataMember QualType.int

/-! ## [dcl.stc]/9 (note) `mutable` and `const` -/

/-- [dcl.stc]/9: whether an access to a member is const-qualified: a
`mutable` member nullifies a `const` qualifier applied to the containing
object. -/
def memberAccessIsConst (objectConst : Bool) (memberMutable : Bool) (memberDeclaredConst : Bool) : Bool :=
  memberDeclaredConst || (objectConst && !memberMutable)

/- `y.x.i++` is well-formed when `i` is mutable and `y` is const; `y.x.j++`
is not. -/
#guard !memberAccessIsConst true true false
#guard memberAccessIsConst true false false
/- A `const` member is const even in a non-const object, mutable or not. -/
#guard memberAccessIsConst false true true
#guard memberAccessIsConst false false true

/-- [dcl.stc]/9: `mutable` never makes a const-qualified member modifiable. -/
theorem memberAccessIsConst_declared (o m : Bool) : memberAccessIsConst o m true = true := by
  simp only [memberAccessIsConst, Bool.true_or]

end CppStd.Declarations.Part01

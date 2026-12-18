import CppStd.Declarations.Part01.Constexpr

/-!
# Type specifiers ([dcl.type.general], [dcl.type.cv], [dcl.type.simple],
[dcl.type.pack.index], [dcl.type.elab], [dcl.type.decltype])
-/

namespace CppStd.Declarations.Part01

open CppStd.Grammar

/-! ## [dcl.type.general]/1 Grammar -/

/-- [dcl.type.general]/1: `type-specifier` is a `simple-type-specifier`, an
`elaborated-type-specifier`, a `typename-specifier` or a `cv-qualifier`. -/
theorem typeSpecifier_alts : rule_declarations_22.alts =
  [[.nt "simple-type-specifier"], [.nt "elaborated-type-specifier"], [.nt "typename-specifier"],
    [.nt "cv-qualifier"]] := rfl

/-- [dcl.type.general]/1: `type-specifier-seq` grammar. -/
theorem typeSpecifierSeq_alts : rule_declarations_23.alts =
  [[.nt "type-specifier", .opt (.nt "attribute-specifier-seq")],
    [.nt "type-specifier", .nt "type-specifier-seq"]] := rfl

/-- [dcl.type.general]/1: `defining-type-specifier` is a `type-specifier`, a
`class-specifier` or an `enum-specifier`. -/
theorem definingTypeSpecifier_alts : rule_declarations_24.alts =
  [[.nt "type-specifier"], [.nt "class-specifier"], [.nt "enum-specifier"]] := rfl

/-- [dcl.type.general]/1: `defining-type-specifier-seq` grammar. -/
theorem definingTypeSpecifierSeq_alts : rule_declarations_25.alts =
  [[.nt "defining-type-specifier", .opt (.nt "attribute-specifier-seq")],
    [.nt "defining-type-specifier", .nt "defining-type-specifier-seq"]] := rfl

/-- A `type-specifier-seq` or `defining-type-specifier-seq`, flattened into
its specifiers with the optional `attribute-specifier-seq` that follows each. -/
abbrev TypeSpecSeq := List (TypeSpecifier × AttrSeq)

/-- [dcl.type.general]/1: the optional `attribute-specifier-seq` appertains to
the type denoted by the preceding `type-specifier`s. -/
def attrsAppertainTo (seq : TypeSpecSeq) (attrs : AttrSeq) : List TypeSpecifier :=
  (seq.take (seq.findIdx (fun (_, a) => a == attrs) + 1)).map Prod.fst

/-- The declaration an `attribute-specifier-seq` appears in. -/
structure TypeAttrsContext where
  /-- The declaration the attributes appear in. -/
  decl : Nat
  /-- The type the attributes appertain to. -/
  ty : QualType
  /-- The attributes. -/
  attrs : AttrSeq
  deriving Inhabited

/-- [dcl.type.general]/1: the `attribute-specifier-seq` affects the type only
for the declaration it appears in, not other declarations involving the same
type. -/
def typeAffectedBy (c : TypeAttrsContext) (d : Nat) : Bool := d == c.decl

/- [dcl.type.general]/1 checks. -/
#guard attrsAppertainTo [(.cv .const, []), (.simple (.keyword .int), ["attr"])] ["attr"] == [.cv .const, .simple (.keyword .int)]
/- Attributes after the first specifier appertain to its type only. -/
#guard attrsAppertainTo [(.cv .const, ["attr"]), (.simple (.keyword .int), [])] ["attr"] == [.cv .const]
#guard typeAffectedBy ⟨1, QualType.int, ["attr"]⟩ 1
#guard !(typeAffectedBy ⟨1, QualType.int, ["attr"]⟩ 2)

/-- [dcl.type.general]/1: another declaration of the same type is unaffected. -/
theorem typeAffectedBy_other (c : TypeAttrsContext) (d : Nat) (h : d ≠ c.decl) :
    typeAffectedBy c d = false := by
  simp only [typeAffectedBy, Nat.beq_eq]
  exact decide_eq_false h

/-! ## [dcl.type.general]/2 At most one type specifier -/

/-- The kinds of simple type specifiers that may be combined, for
[dcl.type.general]/2: the integral keywords plus a catch-all for everything
else. -/
inductive SimpleSpec where
  /-- `const`. -/
  | const
  /-- `volatile`. -/
  | volatile
  /-- `signed`. -/
  | signed
  /-- `unsigned`. -/
  | unsigned
  /-- `short`. -/
  | short
  /-- `long`. -/
  | long
  /-- `int`. -/
  | int
  /-- `char`. -/
  | char
  /-- `double`. -/
  | double
  /-- Any other type specifier (`float`, `bool`, a type name, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Maps a simple type keyword to the specifier kind used for the
combination rule. -/
def SimpleSpec.ofKeyword : TypeKeyword → SimpleSpec
  | .signed => .signed | .unsigned => .unsigned | .short => .short | .long => .long
  | .int => .int | .char => .char | .double => .double | _ => .other

/-- [dcl.type.general]/2: whether two simple type specifiers may be combined:
at most one type-specifier is allowed, except that `const` and `volatile`
combine with anything but themselves, `signed`/`unsigned` with `char`,
`long`, `short` or `int`, `short`/`long` with `int`, `long` with `double`
and `long` with `long`. -/
def combinable (a b : SimpleSpec) : Bool :=
  if a == b then a == .long
  else if a ∈ [.const, .volatile] || b ∈ [.const, .volatile] then true
  else if (a == .long && b == .double) || (a == .double && b == .long) then true
  else if a ∈ [.signed, .unsigned] then b ∈ [.char, .long, .short, .int]
  else if b ∈ [.signed, .unsigned] then a ∈ [.char, .long, .short, .int]
  else if a ∈ [.short, .long] then b == .int
  else if b ∈ [.short, .long] then a == .int
  else false

/- [dcl.type.general]/2 checks. -/
#guard combinable .const .int
#guard combinable .volatile .const
#guard !combinable .const .const
#guard !combinable .volatile .volatile
#guard combinable .unsigned .long
#guard !combinable .unsigned .double
#guard combinable .long .long
#guard combinable .long .double
#guard combinable .short .int
#guard !combinable .short .short
#guard !combinable .int .double
#guard !combinable .other .int
#guard !combinable .other .other

/-- [dcl.type.general]/2: a sequence of simple type specifiers is valid if
every pair may be combined. -/
def pairwiseCombinable : List SimpleSpec → Bool
  | [] => true
  | a :: rest => (rest.map (combinable a)).all id && pairwiseCombinable rest

/-- [dcl.type.general]/2: a sequence of simple type specifiers is valid if
every pair of distinct specifiers may be combined. -/
def combination_wf (specs : List SimpleSpec) : Bool :=
  pairwiseCombinable specs

/- `unsigned long long int` and `const volatile int` are valid; `int int`
and `short double` are not. -/
#guard combination_wf [.unsigned, .long, .long, .int]
#guard combination_wf [.const, .volatile, .int]
#guard !combination_wf [.int, .int]
#guard !combination_wf [.short, .double]
#guard !combination_wf [.other, .other]

/- Order does not matter: `unsigned const int` and `const int unsigned`
are both valid combinations. -/
#guard combination_wf [.unsigned, .const, .int]
#guard combination_wf [.const, .int, .unsigned]

/-- [dcl.type.general]/2: `const` and `volatile` combine with any single
other specifier. -/
theorem combination_wf_cv_other (s : SimpleSpec) (h1 : s ≠ .const) (h2 : s ≠ .volatile) :
    combination_wf [.const, .volatile, s] = true := by
  cases s <;> first | rfl | (exact absurd rfl h1) | (exact absurd rfl h2)

/-- [dcl.type.general]/3: whether a `defining-type-specifier` is a `cv-qualifier`. -/
def isCVDef (d : DefiningTypeSpecifier) : Bool := match d with | .type (.cv _) => true | _ => false

/-- Whether a `type-specifier` is a `cv-qualifier`. -/
def isCVSpec (t : TypeSpecifier) : Bool := match t with | .cv _ => true | _ => false

/-- [dcl.type.general]/2: at most one `defining-type-specifier` that is not
a `cv-qualifier` in a complete `decl-specifier-seq` or `defining-type-specifier-seq`. -/
def oneDefiningTypeSpec (ds : List DefiningTypeSpecifier) : Bool :=
  ds.countP (fun d => !isCVDef d) ≤ 1

/- [dcl.type.general]/2 checks. -/
#guard oneDefiningTypeSpec [.type (.simple (.keyword .int)), .type (.cv .const)]
#guard !oneDefiningTypeSpec [.type (.simple (.keyword .int)), .classSpec none]
#guard !oneDefiningTypeSpec [.classSpec (some "A"), .enumSpec none]

/-- A `type-specifier` that is neither a `cv-qualifier` nor an integral or
floating-point keyword (those may combine per [dcl.type.general]/2). -/
def isPlainTypeSpec (t : TypeSpecifier) : Bool :=
  match t with
  | .cv _ => false
  | .simple (.keyword _) => false
  | _ => true

/-- The simple type keywords of a list of `type-specifier`s. -/
def typeSpecKeywords (ts : List TypeSpecifier) : List SimpleSpec :=
  ts.filterMap fun t => match t with | .simple (.keyword k) => some (SimpleSpec.ofKeyword k) | _ => none

def oneTypeSpec (ts : List TypeSpecifier) : Bool :=
  let plain := ts.countP isPlainTypeSpec
  plain ≤ 1 && (plain == 0 || (typeSpecKeywords ts).isEmpty) && combination_wf (typeSpecKeywords ts)

/- [dcl.type.general]/2 checks. -/
#guard oneTypeSpec [.cv .const, .simple (.keyword .int), .cv .volatile]
#guard !oneTypeSpec [.simple (.keyword .int), .elaborated (.templateId .struct "S")]

/-- [dcl.type.general]/2: a `defining-type-specifier` that is a `cv-qualifier`
does not count towards the one-type-specifier rule. -/
theorem oneTypeSpec_cv_first (ts : List TypeSpecifier) :
    oneTypeSpec ((.cv .const) :: ts) = oneTypeSpec ts := by
  simp only [oneTypeSpec, List.countP_cons_of_neg (by decide : ¬ (fun t => isPlainTypeSpec t) (TypeSpecifier.cv CVQual.const) = true),
    typeSpecKeywords, List.filterMap_cons]

/-! ## [dcl.type.general]/3 At least one defining-type-specifier -/


/-- [dcl.type.general]/3: at least one `defining-type-specifier` that is not a
`cv-qualifier` shall appear in a complete `type-specifier-seq` or
`decl-specifier-seq`, except in a declaration of a constructor, destructor or
conversion function. -/
def completeTypeSeq_wf (ctx : DeclContext) (ds : List DefiningTypeSpecifier) : Bool :=
  ctx == .specialMember || ds.any (fun d => !isCVDef d)

/- [dcl.type.general]/3 checks. -/
#guard completeTypeSeq_wf .ordinary [.type (.simple (.keyword .int))]
#guard !completeTypeSeq_wf .ordinary [.type (.cv .const)]
#guard completeTypeSeq_wf .specialMember [.type (.cv .const)]
#guard completeTypeSeq_wf .ordinary [.classSpec none]

/-- The `defining-type-specifier`s of a `decl-specifier-seq`. -/
def definingTypeSpecs (specs : List DeclSpecifier) : List DefiningTypeSpecifier :=
  specs.filterMap fun s => match s with | .definingType d => some d | _ => none

/-- [dcl.type.general]/3 applied to a `decl-specifier-seq`. -/
def declSpecifiersType_wf (ctx : DeclContext) (specs : List DeclSpecifier) : Bool :=
  completeTypeSeq_wf ctx (definingTypeSpecs specs)

/- `const int ci = 3;` has a non-cv defining-type-specifier (`int`) ... -/
#guard declSpecifiersType_wf .ordinary [.definingType (.type (.cv .const)), .definingType (.type (.simple (.keyword .int)))]
/- ... whereas `const ci;` does not. -/
#guard !declSpecifiersType_wf .ordinary [.definingType (.type (.cv .const))]

/-- [dcl.type.general]/3: a well-formed ordinary declaration has a non-cv
defining-type-specifier. -/
theorem completeTypeSeq_wf_has_nonCV (ctx : DeclContext) (ds : List DefiningTypeSpecifier)
    (h : completeTypeSeq_wf ctx ds = true) (hc : ctx ≠ .specialMember) :
    ∃ d ∈ ds, isCVDef d = false := by
  simp only [completeTypeSeq_wf, beq_iff_eq, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd h hc
  · obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 h
    exact ⟨d, hd, by simpa using hd'⟩

/-! ## [dcl.type.general]/4 Note -/

/-- [dcl.type.general]/4 note: where each kind of type specifier is discussed. -/
def discussedIn : TypeSpecifier → String
  | .simple (.computed (.packIndex)) => "dcl.type.pack.index"
  | .simple (.computed .decltype) => "dcl.type.decltype"
  | .simple (.computed .splice) => "dcl.type.splice"
  | .simple (.placeholder _) => "dcl.spec.auto"
  | .simple _ => "dcl.type.simple"
  | .elaborated _ => "dcl.type.elab"
  | .typename => "temp.res"
  | .cv _ => "dcl.type.cv"

/- [dcl.type.general]/4 checks. -/
#guard discussedIn (.typename) == "temp.res"
#guard discussedIn (.cv .const) == "dcl.type.cv"
#guard discussedIn (.elaborated (.simple .struct [] [] "S")) == "dcl.type.elab"

/-! ## [dcl.type.cv]/1 The cv-qualifiers -/

/-- [dcl.type.cv]/1: `cv-qualifier-seq` is a `cv-qualifier` optionally followed
by a `cv-qualifier-seq`. -/
theorem cvQualifierSeq_alts : rule_declarations_42.alts = [[.nt "cv-qualifier", .opt (.nt "cv-qualifier-seq")]] := rfl

/-- [dcl.type.cv]/1: there are two `cv-qualifier`s, `const` and `volatile`. -/
theorem cvQualifier_alts : rule_declarations_43.alts = [[.t "const"], [.t "volatile"]] := rfl

/-- The two cv-qualifiers. -/
def cvQualifiers : List CVQual := [.const, .volatile]

#guard cvQualifiers.length == 2

/-- [dcl.type.cv]/1: each `cv-qualifier` shall appear at most once in a
`cv-qualifier-seq`. -/
def cvQualifierSeq_wf (qs : List CVQual) : Bool :=
  qs.countP (· == .const) ≤ 1 && qs.countP (· == .volatile) ≤ 1

/- [dcl.type.cv]/1 checks. -/
#guard cvQualifierSeq_wf [.const]
#guard cvQualifierSeq_wf [.volatile, .const]
#guard !cvQualifierSeq_wf [.const, .const]
#guard !cvQualifierSeq_wf [.volatile, .const, .volatile]

/-- [dcl.type.cv]/1: a well-formed `cv-qualifier-seq` has no repeated qualifier. -/
theorem cvQualifierSeq_wf_iff (qs : List CVQual) :
    cvQualifierSeq_wf qs = true ↔ qs.countP (· == .const) ≤ 1 ∧ qs.countP (· == .volatile) ≤ 1 := by
  simp only [cvQualifierSeq_wf, Bool.and_eq_true, decide_eq_true_eq]

/-- [dcl.type.cv]/1: if a `cv-qualifier` appears in a `decl-specifier-seq`, the
`init-declarator-list` shall not be empty. -/
def cv_wf (d : SimpleDeclaration) : Bool :=
  !(d.specs.any fun s => match s with | .definingType (.type (.cv _)) => true | _ => false) ||
    !d.declarators.isEmpty

/- [dcl.type.cv]/1 checks. -/
#guard cv_wf ⟨[], [.definingType (.type (.cv .const)), .definingType (.type (.simple (.keyword .int)))], [⟨.id (.name "ci"), none⟩]⟩
#guard !cv_wf ⟨[], [.definingType (.type (.cv .const)), .definingType (.type (.simple (.keyword .int)))], []⟩
#guard cv_wf ⟨[], [.definingType (.type (.simple (.keyword .int)))], []⟩

/-- [dcl.type.cv]/1: redundant cv-qualifications are ignored (e.g. introduced
by typedefs). -/
theorem seqCV_redundant (q : CVQual) : CVQual.seqCV [q, q] = CVQual.seqCV [q] := by
  cases q <;> rfl

theorem union_idem (c x : CV) : (c.union x).union x = c.union x := by
  cases c <;> cases x <;> simp [CV.union]

/-- [dcl.type.cv]/1: a repeated `cv-qualifier` at the front of a sequence is
ignored. -/
theorem seqCV_redundant_cons (q : CVQual) (qs : List CVQual) :
    CVQual.seqCV (q :: q :: qs) = CVQual.seqCV (q :: qs) := by
  simp only [CVQual.seqCV, List.foldl_cons]
  rw [union_idem]

/-! ## [dcl.type.cv]/2 Note: const objects -/

/-- [dcl.type.cv]/2 note: declaring a variable `const` can affect its linkage
([dcl.stc]) and its usability in constant expressions ([expr.const.init]). -/
theorem const_affects_linkage (subject : DeclSubject) (hext : ext = false) :
    givenLinkage ⟨subject, false, ext, false, true⟩ = .internal := by
  simp only [givenLinkage, hext]
  rfl

/-- [dcl.type.cv]/2 note: the definition of an object of const-qualified type
must specify an initializer or be subject to default-initialization
([dcl.init]). -/
def constObjectDefinition_wf (isConst hasInitializer defaultInitializable : Bool) : Bool :=
  !isConst || hasInitializer || defaultInitializable

/- [dcl.type.cv]/2 checks. -/
#guard constObjectDefinition_wf true true false
#guard constObjectDefinition_wf true false true
#guard !constObjectDefinition_wf true false false
#guard constObjectDefinition_wf false false false

/-- [dcl.type.cv]/2 note: a well-formed const object definition is initialized
or default-initializable. -/
theorem constObjectDefinition_wf_of (isConst hasInit dflt : Bool)
    (h : constObjectDefinition_wf isConst hasInit dflt = true) (hc : isConst = true) :
    hasInit = true ∨ dflt = true := by
  simp only [constObjectDefinition_wf, hc, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  exact h

/-! ## [dcl.type.cv]/3 Note: access paths -/

/-- [dcl.type.cv]/3 note: a pointer or reference to a cv-qualified type need
not actually point or refer to a cv-qualified object, but it is treated as if
it does; a const-qualified access path cannot be used to modify an object even
if the object is non-const and can be modified through some other access path. -/
def canModifyThrough (pathCV : CV) (_objectCV : CV) : Bool := !pathCV.const

/- `const int* cip; cip = &i; *cip = 4;` is an error although `i` is not
const; `*ip = 4` through `int* ip` is fine. -/
#guard !canModifyThrough CV.c {}
#guard canModifyThrough {} {}
#guard !canModifyThrough CV.c CV.c

/-- [dcl.type.cv]/3 note: cv-qualifiers are supported by the type system so
that they cannot be subverted without casting. -/
theorem canModifyThrough_requires_cast (pathCV objectCV : CV) (h : pathCV.const = true) :
    canModifyThrough pathCV objectCV = false := by
  simp only [canModifyThrough, h, Bool.not_true]

/-! ## [dcl.type.cv]/4 Modifying a const object -/

/-- The properties of an object being modified through an access path. -/
structure ModifyFacts where
  /-- Whether the access path is const-qualified. -/
  pathConst : Bool
  /-- Whether the object (or subobject) itself is const. -/
  objectConst : Bool
  /-- Whether the member is `mutable` ([class.this]). -/
  mutable : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.cv]/4: any attempt to modify a const object during its lifetime
results in undefined behavior; a const-qualified access path to a non-const
object cannot be used to modify it (ill-formed); a `mutable` member of a
const object may be modified. -/
def modificationBehavior (f : ModifyFacts) : Option BehaviorClass :=
  if f.mutable then some .defined
  else if f.pathConst then none
  else if f.objectConst then some .undefined
  else some .defined

/-- The program is ill-formed when modification is not permitted at all. -/
def modificationIllFormed (f : ModifyFacts) : Bool := modificationBehavior f == none

/-- The behavior when modification is permitted. -/
def modificationDefined (f : ModifyFacts) : Bool := modificationBehavior f == some .defined

/- `const int ci = 3; ci = 4;` error: attempt to modify const. -/
#guard modificationIllFormed ⟨true, true, false⟩
/- `cip = &i; *cip = 4;` error: modify through pointer to const. -/
#guard modificationIllFormed ⟨true, false, false⟩
/- `ip = const_cast<int*>(cip); *ip = 4;` defined: `*ip` points to `i`. -/
#guard modificationDefined ⟨false, false, false⟩
/- `int* iq = const_cast<int*>(ciq); *iq = 4;` undefined behavior: modifies a const object. -/
#guard (modificationBehavior ⟨false, true, false⟩ == some .undefined)
/- `y.x.i++;` well-formed: mutable member can be modified. -/
#guard modificationDefined ⟨true, true, true⟩
/- `y.x.j++;` error: const-qualified member modified. -/
#guard modificationIllFormed ⟨true, true, false⟩
/- `p->x.j = 99;` undefined behavior: modifies a const subobject. -/
#guard (modificationBehavior ⟨false, true, false⟩ == some .undefined)

/-- [dcl.type.cv]/4: a mutable member of a const object may be modified with
defined behavior. -/
theorem modificationBehavior_mutable (f : ModifyFacts) (h : f.mutable = true) :
    modificationBehavior f = some .defined := by simp [modificationBehavior, h]

/-- [dcl.type.cv]/4: modifying a const object through a non-const access path
is undefined behavior. -/
theorem modificationBehavior_const_object (f : ModifyFacts) (hp : f.pathConst = false)
    (ho : f.objectConst = true) (hm : f.mutable = false) : modificationBehavior f = some .undefined := by
  simp [modificationBehavior, hp, ho, hm]

/-! ## [dcl.type.cv]/5 Volatile glvalues -/

/-- [dcl.type.cv]/5: the semantics of an access through a volatile glvalue are
implementation-defined; accessing an object defined with a volatile-qualified
type through a non-volatile glvalue is undefined behavior. -/
def volatileAccessBehavior (glvalueVolatile objectVolatile : Bool) : BehaviorClass :=
  if objectVolatile && !glvalueVolatile then .undefined
  else if glvalueVolatile then .implementationDefined
  else .defined

/- [dcl.type.cv]/5 checks. -/
#guard volatileAccessBehavior true true == .implementationDefined
#guard volatileAccessBehavior true false == .implementationDefined
#guard volatileAccessBehavior false true == .undefined
#guard volatileAccessBehavior false false == .defined

/-- [dcl.type.cv]/5: accessing a volatile object through a non-volatile glvalue
is undefined behavior. -/
theorem volatileAccess_nonVolatile (h : objectVolatile = true) (g : Bool) (hg : g = false) :
    volatileAccessBehavior g objectVolatile = .undefined := by simp [volatileAccessBehavior, hg, h]

/-- [dcl.type.cv]/5: any access through a volatile glvalue has
implementation-defined semantics. -/
theorem volatileAccess_volatile (o : Bool) : volatileAccessBehavior true o = .implementationDefined := by
  simp [volatileAccessBehavior]

/-! ## [dcl.type.cv]/6 Note -/

/-- [dcl.type.cv]/6 note: `volatile` is a hint to the implementation to avoid
aggressive optimization involving the object because its value may change by
means undetectable by an implementation; the semantics are intended to be the
same as in C. -/
def volatileHint (valueMayChangeUndetectably : Bool) : Prop := valueMayChangeUndetectably = true

/-- An implementation for which `volatile` indicates that special hardware
instructions are needed to access the object. -/
def specialHardwareInstructions (needsSpecialInstructions : Bool) : Bool := needsSpecialInstructions

/- [dcl.type.cv]/6 note checks. -/
#guard specialHardwareInstructions true
#guard !specialHardwareInstructions false

/-! ## [dcl.type.simple]/1 Grammar -/

/-- [dcl.type.simple]/1: `simple-type-specifier` grammar. -/
theorem simpleTypeSpecifier_alts : rule_declarations_26.alts =
  [[.opt (.nt "nested-name-specifier"), .nt "type-name"],
    [.nt "nested-name-specifier", .t "template", .nt "simple-template-id"],
    [.nt "computed-type-specifier"], [.nt "placeholder-type-specifier"],
    [.opt (.nt "nested-name-specifier"), .nt "simple-template-name"], [.nt "pack-index-template-name"],
    [.t "char"], [.t "char8_t"], [.t "char16_t"], [.t "char32_t"], [.t "wchar_t"], [.t "bool"],
    [.t "short"], [.t "int"], [.t "long"], [.t "signed"], [.t "unsigned"], [.t "float"], [.t "double"],
    [.t "void"]] := rfl

/-- [dcl.type.simple]/1: `type-name` is a `class-name`, `enum-name` or `typedef-name`. -/
theorem typeName_alts : rule_declarations_27.alts =
  [[.nt "class-name"], [.nt "enum-name"], [.nt "typedef-name"]] := rfl

/-- [dcl.type.simple]/1: `computed-type-specifier` is a `decltype-specifier`,
`pack-index-specifier` or `splice-type-specifier`. -/
theorem computedTypeSpecifier_alts : rule_declarations_28.alts =
  [[.nt "decltype-specifier"], [.nt "pack-index-specifier"], [.nt "splice-type-specifier"]] := rfl

/-- [dcl.type.simple]/1: the simple type specifiers are the keyword forms. -/
def simpleTypeKeywords : List TypeKeyword :=
  [.char, .char8T, .char16T, .char32T, .wcharT, .bool, .short, .int, .long, .signed, .unsigned, .float, .double, .void]

#guard simpleTypeKeywords.length == 14

/-- [dcl.type.simple]/1: each keyword alternative of the grammar is one of
the simple type keywords. -/
theorem simpleTypeKeywords_alts : rule_declarations_26.alts.drop 6 == simpleTypeKeywords.map (fun k => [.t k.spelling]) := rfl

/-! ## [dcl.type.simple]/2 Component names -/

/-- [dcl.type.simple]/2: the component names of a `simple-type-specifier` are
those of its `nested-name-specifier`, `type-name`, `simple-template-id`,
`simple-template-name` and/or `type-constraint`; the component name of a
`type-name` is the first name in it. -/
def SimpleTypeSpecifier.componentNames : SimpleTypeSpecifier → List String
  | .typeName nested n => nested ++ [n.names.head?].flatMap Option.toList
  | .simpleTemplateId nested n => nested ++ [n]
  | .simpleTemplateName nested n => nested ++ [n]
  | .packIndexTemplateName n => [n]
  | .placeholder (.auto (some tc)) | .placeholder (.decltypeAuto (some tc)) => [tc]
  | .placeholder _ => []
  | .keyword _ => []
  | .computed _ => []

/- [dcl.type.simple]/2 checks. -/
#guard SimpleTypeSpecifier.componentNames (.typeName ["N"] ⟨["X", "x"]⟩) == ["N", "X"]
#guard SimpleTypeSpecifier.componentNames (.simpleTemplateId ["N"] "S") == ["N", "S"]
#guard SimpleTypeSpecifier.componentNames (.placeholder (.auto (some "C"))) == ["C"]
#guard SimpleTypeSpecifier.componentNames (.keyword .int) == []

/-- [dcl.type.simple]/2: the component name of a `type-name` is the first name in it. -/
theorem componentNames_typeName (nested : NestedNameSpecifier) (n : String) (rest : List String) :
    SimpleTypeSpecifier.componentNames (.typeName nested ⟨n :: rest⟩) = nested ++ [n] := rfl

/-! ## [dcl.type.simple]/3 Placeholders and deduced class types -/

/-- What a `type-specifier` of the form `typename`-prefixed `simple-template-name`,
`pack-index-template-name` or `splice-specifier` can designate. -/
inductive Target where
  /-- A class template. -/
  | classTemplate
  /-- An alias template. -/
  | aliasTemplate
  /-- A type template template parameter. -/
  | typeTemplateTemplateParameter
  /-- A function template or anything else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.simple]/3: an alias template `A` is deducible if its
`defining-type-id` is a `simple-template-id` whose `template-name` names a
deducible template other than a type template template parameter of `A`. -/
def aliasDeducible (target : Target) (isParameterOfSelf : Bool) : Bool :=
  !isParameterOfSelf && target != .other

/-- [dcl.type.simple]/3: a `deducible template` is a class template, a type
template template parameter, or an alias template whose `defining-type-id` is
of the form `typename` `nested-name-specifier` `template` `simple-template-id`
naming a deducible template other than a type template template parameter of `A`. -/
def Deducible (target : Target) (isParameterOfSelf : Bool) : Bool :=
  match target with
  | .classTemplate | .typeTemplateTemplateParameter => true
  | .aliasTemplate => aliasDeducible target isParameterOfSelf
  | .other => false

/- [dcl.type.simple]/3 checks. -/
#guard Deducible .classTemplate false
#guard Deducible .typeTemplateTemplateParameter false
#guard Deducible .aliasTemplate false
#guard !Deducible .aliasTemplate true
#guard !Deducible .other false

/-- [dcl.type.simple]/3: an alias template is deducible iff its
`defining-type-id` names a deducible template other than one of its own
parameters. -/
theorem Deducible_alias (isParam : Bool) : Deducible .aliasTemplate isParam = aliasDeducible .aliasTemplate isParam := rfl

def isDeducedClassPlaceholder (dependent : Bool) (target : Target) (form : SimpleTypeSpecifier) : Bool :=
  !dependent && (match form with
    | .simpleTemplateName _ _ | .packIndexTemplateName _ => target != .other
    | .computed .splice => target == .classTemplate || target == .aliasTemplate
    | _ => false)

/- [dcl.type.simple]/3 checks. -/
#guard isDeducedClassPlaceholder false .classTemplate (.simpleTemplateName [] "S")
#guard !isDeducedClassPlaceholder true .classTemplate (.simpleTemplateName [] "S")
#guard !isDeducedClassPlaceholder false .other (.simpleTemplateName [] "S")
#guard isDeducedClassPlaceholder false .aliasTemplate (.computed .splice)
#guard !isDeducedClassPlaceholder false .typeTemplateTemplateParameter (.computed .splice)
#guard !isDeducedClassPlaceholder false .classTemplate (.keyword .int)

/-- [dcl.type.simple]/3 note: an injected-class-name is never interpreted as
a `template-name` where class template argument deduction would be performed
([temp.local]). -/
def injectedClassNameAsTemplateName : Bool := false

#guard !injectedClassNameAsTemplateName

/-! ## [dcl.type.simple]/3 Table dcl.type.simple -/

/-- The fundamental type named by a single simple type keyword (Table dcl.type.simple). -/
def singleKeywordType : TypeKeyword → Option Fundamental
  | .char => some .char | .char8T => some .char8T | .char16T => some .char16T | .char32T => some .char32T
  | .wcharT => some .wcharT | .bool => some .bool | .int => some .int | .float => some .float
  | .double => some .double | .void => some .void | .signed => some .int | .unsigned => some .unsignedInt
  | .long => some .long | .short => some .short

/-- Table dcl.type.simple: the fundamental type specified by a list of
integral and floating-point keywords, in any order. `none` for invalid
combinations. -/
def keywordCombinationType (ks : List TypeKeyword) : Option Fundamental :=
  match ks with
  | [k] => singleKeywordType k
  | _ =>
    if ks.all (fun k => k ∈ [.signed, .unsigned, .short, .long, .int, .char, .double]) then
      match (ks.count .signed, ks.count .unsigned, ks.count .short, ks.count .long, ks.count .int, ks.count .char, ks.count .double) with
      | (0, 1, 0, 0, _, 0, 0) => some .unsignedInt
      | (1, 0, 0, 0, _, 0, 0) => some .int
      | (1, 0, 1, 0, _, 0, 0) => some .short
      | (0, 1, 1, 0, _, 0, 0) => some .unsignedShort
      | (1, 0, 0, 1, _, 0, 0) => some .long
      | (0, 1, 0, 1, _, 0, 0) => some .unsignedLong
      | (1, 0, 0, 2, _, 0, 0) => some .longLong
      | (0, 0, 0, 2, _, 0, 0) => some .longLong
      | (0, 0, 0, 1, _, 0, 0) => some .long
      | (0, 0, 1, 0, _, 0, 0) => some .short
      | (0, 1, 0, 2, _, 0, 0) => some .unsignedLongLong
      | (0, 0, 0, 1, _, 0, 1) => some .longDouble
      | (1, 0, 0, 0, 0, 1, 0) => some .signedChar
      | (0, 1, 0, 0, 0, 1, 0) => some .unsignedChar
      | _ => none
    else none

/-- The types named by Table dcl.type.simple, as a function of the keyword
list. -/
def tableType (ks : List TypeKeyword) : Option QualType := (keywordCombinationType ks).map (fun f => .mk {} (.fundamental f))

/- Table dcl.type.simple rows (keyword part). -/
#guard tableType [.int] == some QualType.int
#guard tableType [.signed] == some QualType.int
#guard tableType [.signed, .int] == some QualType.int
#guard tableType [.unsigned] == some (.mk {} (.fundamental .unsignedInt))
#guard tableType [.unsigned, .int] == some (.mk {} (.fundamental .unsignedInt))
#guard tableType [.unsigned, .char] == some (.mk {} (.fundamental .unsignedChar))
#guard tableType [.signed, .char] == some (.mk {} (.fundamental .signedChar))
#guard tableType [.char] == some (.mk {} (.fundamental .char))
#guard tableType [.char8T] == some (.mk {} (.fundamental .char8T))
#guard tableType [.char16T] == some (.mk {} (.fundamental .char16T))
#guard tableType [.char32T] == some (.mk {} (.fundamental .char32T))
#guard tableType [.bool] == some (.mk {} (.fundamental .bool))
#guard tableType [.unsigned, .short] == some (.mk {} (.fundamental .unsignedShort))
#guard tableType [.unsigned, .short, .int] == some (.mk {} (.fundamental .unsignedShort))
#guard tableType [.unsigned, .long] == some (.mk {} (.fundamental .unsignedLong))
#guard tableType [.unsigned, .long, .int] == some (.mk {} (.fundamental .unsignedLong))
#guard tableType [.unsigned, .long, .long] == some (.mk {} (.fundamental .unsignedLongLong))
#guard tableType [.unsigned, .long, .long, .int] == some (.mk {} (.fundamental .unsignedLongLong))
#guard tableType [.signed, .long] == some (.mk {} (.fundamental .long))
#guard tableType [.signed, .long, .int] == some (.mk {} (.fundamental .long))
#guard tableType [.signed, .long, .long] == some (.mk {} (.fundamental .longLong))
#guard tableType [.signed, .long, .long, .int] == some (.mk {} (.fundamental .longLong))
#guard tableType [.long, .long, .int] == some (.mk {} (.fundamental .longLong))
#guard tableType [.long, .long] == some (.mk {} (.fundamental .longLong))
#guard tableType [.long, .int] == some (.mk {} (.fundamental .long))
#guard tableType [.long] == some (.mk {} (.fundamental .long))
#guard tableType [.signed, .short, .int] == some (.mk {} (.fundamental .short))
#guard tableType [.signed, .short] == some (.mk {} (.fundamental .short))
#guard tableType [.short, .int] == some (.mk {} (.fundamental .short))
#guard tableType [.short] == some (.mk {} (.fundamental .short))
#guard tableType [.wcharT] == some (.mk {} (.fundamental .wcharT))
#guard tableType [.float] == some (.mk {} (.fundamental .float))
#guard tableType [.double] == some (.mk {} (.fundamental .double))
#guard tableType [.long, .double] == some (.mk {} (.fundamental .longDouble))
#guard tableType [.void] == some (.mk {} (.fundamental .void))
/- Invalid combinations have no type. -/
#guard tableType [.int, .int] == none
#guard tableType [.signed, .unsigned] == none
#guard tableType [.short, .long] == none
#guard tableType [.float, .double] == none
#guard tableType [.bool, .int] == none

/-- [dcl.type.simple]/3: the other `simple-type-specifier`s specify a
previously-declared type, a type determined from an expression, or one of the
fundamental types. -/
def SimpleTypeSpecifier.specifies (env : TypeEnv) (s : SimpleTypeSpecifier) : Option QualType :=
  s.denotes env

/-- [dcl.type.simple]/3: the keyword forms specify exactly the fundamental
types of Table dcl.type.simple. -/
theorem denotes_keyword_agrees_table (k : TypeKeyword) :
    (SimpleTypeSpecifier.keyword k).denotes (fun _ => none) = tableType [k] := by
  cases k <;> rfl

theorem denotes_typeName (env : TypeEnv) (nested : NestedNameSpecifier) (n : String) :
    (SimpleTypeSpecifier.typeName nested ⟨[n]⟩).denotes env = env n := by
  simp only [SimpleTypeSpecifier.denotes]
  rfl

/-! ## [dcl.type.simple]/4 Intermixing -/


/-- [dcl.type.simple]/4: when multiple `simple-type-specifier`s are allowed,
they can be freely intermixed with other `decl-specifier`s in any order. -/
def intermix_wf (specs : List DeclSpecifier) : Bool :=
  combination_wf (specs.filterMap fun s => match s with
    | .definingType (.type (.simple (.keyword k))) => some (SimpleSpec.ofKeyword k)
    | _ => none) && oneTypeSpec (specs.filterMap fun s => match s with | .definingType (.type t) => some t | _ => none)


/- `const unsigned int x` and `unsigned const int x` are both well-formed. -/
#guard intermix_wf [.definingType (.type (.cv .const)), .definingType (.type (.simple (.keyword .unsigned))), .definingType (.type (.simple (.keyword .int)))]
#guard intermix_wf [.definingType (.type (.simple (.keyword .unsigned))), .definingType (.type (.cv .const)), .definingType (.type (.simple (.keyword .int)))]
#guard !intermix_wf [.definingType (.type (.simple (.keyword .int))), .definingType (.type (.simple (.keyword .float)))]

/-- [dcl.type.simple]/4 note: it is implementation-defined whether objects of
`char` type are represented as signed or unsigned quantities; the `signed`
specifier forces `char` objects to be signed and is redundant in other
contexts. -/
def charSignedness : BehaviorClass := .implementationDefined

/- [dcl.type.simple]/4 note: `signed char` is a distinct type from `char`
and from `unsigned char`. -/
#guard tableType [.signed, .char] != tableType [.char]
#guard tableType [.signed, .char] != tableType [.unsigned, .char]
#guard tableType [.char] != tableType [.unsigned, .char]

/-! ## [dcl.type.pack.index]/1 Grammar -/

/-- [dcl.type.pack.index]: `pack-index-specifier` is
`typedef-name ... [ constant-expression ]`. -/
theorem packIndexSpecifier_alts : rule_declarations_29.alts =
  [[.nt "typedef-name", .t "...", .t "[", .nt "constant-expression", .t "]"]] := rfl

/-- A `pack-index-specifier`: the pack name and the index expression. -/
structure PackIndexSpecifier where
  /-- The `typedef-name` `P`. -/
  name : String
  /-- The value of the `constant-expression`. -/
  index : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.pack.index]/1: the `typedef-name` `P` shall be an `identifier`
that denotes a pack. -/
def packIndexPack_wf (denotesPack : String → Bool) (p : PackIndexSpecifier) : Bool := denotesPack p.name

/-- [dcl.type.pack.index]/2: the `constant-expression` shall be a converted
constant expression of type `std::size_t` whose value `V`, the index, satisfies
`0 ≤ V < sizeof...(P)`. -/
def packIndexIndex_wf (packSize : Nat) (p : PackIndexSpecifier) : Bool := p.index < packSize

/- [dcl.type.pack.index] checks for `T...[1]` in a pack of three types. -/
#guard packIndexPack_wf (fun n => n == "T") ⟨"T", 1⟩
#guard !packIndexPack_wf (fun _ => false) ⟨"T", 1⟩
#guard packIndexIndex_wf 3 ⟨"T", 1⟩
#guard !packIndexIndex_wf 3 ⟨"T", 3⟩
#guard !packIndexIndex_wf 3 ⟨"T", 0⟩ == false

/-- [dcl.type.pack.index]/2: a valid index is less than the pack size. -/
theorem packIndexIndex_wf_lt (packSize : Nat) (p : PackIndexSpecifier) (h : packIndexIndex_wf packSize p = true) :
    p.index < packSize := by
  simp only [packIndexIndex_wf] at h
  exact of_decide_eq_true h

/-- [dcl.type.pack.index]/3: a `pack-index-specifier` is a pack expansion. -/
def PackIndexSpecifier.isPackExpansion (_ : PackIndexSpecifier) : Bool := true

/-- [dcl.type.pack.index]/4 note: the `pack-index-specifier` denotes the type
of the `V`th element of the pack. -/
def packIndexType (pack : List QualType) (p : PackIndexSpecifier) : Option QualType := pack[p.index]?

/- `pack...[0]` denotes the first element. -/
#guard packIndexType [QualType.int, QualType.double] ⟨"pack", 0⟩ == some QualType.int
#guard packIndexType [QualType.int, QualType.double] ⟨"pack", 1⟩ == some QualType.double
#guard packIndexType [QualType.int] ⟨"pack", 1⟩ == none

/-- [dcl.type.pack.index]/4: an in-range index denotes an element of the pack. -/
theorem packIndexType_mem (pack : List QualType) (p : PackIndexSpecifier) (_h : p.index < pack.length)
    (t : QualType) (ht : packIndexType pack p = some t) : t ∈ pack := List.mem_of_getElem? ht

/-! ## [dcl.type.elab]/1 Grammar -/

/-- [dcl.type.elab]: `elaborated-type-specifier` grammar. -/
theorem elaboratedTypeSpecifier_alts : rule_declarations_30.alts =
  [[.nt "class-key", .opt (.nt "attribute-specifier-seq"), .opt (.nt "nested-name-specifier"), .nt "identifier"],
    [.nt "class-key", .nt "simple-template-id"],
    [.nt "class-key", .nt "nested-name-specifier", .opt (.t "template"), .nt "simple-template-id"],
    [.t "enum", .opt (.nt "nested-name-specifier"), .nt "identifier"]] := rfl

/-- [dcl.type.elab]/1: the component names of an `elaborated-type-specifier`
are its `identifier` (if any) and those of its `nested-name-specifier` and
`simple-template-id` (if any). -/
def ElaboratedTypeSpecifier.componentNames : ElaboratedTypeSpecifier → List String
  | .simple _ _ nested id => nested ++ [id]
  | .templateId _ n => [n]
  | .nestedTemplateId _ nested n => nested ++ [n]
  | .enum nested id => nested ++ [id]

/- [dcl.type.elab]/1 checks. -/
#guard ElaboratedTypeSpecifier.componentNames (.simple .struct [] ["N"] "S") == ["N", "S"]
#guard ElaboratedTypeSpecifier.componentNames (.templateId .class "S") == ["S"]
#guard ElaboratedTypeSpecifier.componentNames (.enum [] "E") == ["E"]

/-! ## [dcl.type.elab]/2 Elaborated type specifiers as declarations -/

/-- The contexts in which an `elaborated-type-specifier` may be the sole
constituent of a declaration. -/
inductive ElabDeclContext where
  /-- An `explicit-specialization` ([temp.expl.spec]). -/
  | explicitSpecialization
  /-- A partial specialization ([temp.spec.partial]). -/
  | partialSpecialization
  /-- An explicit instantiation ([temp.explicit]). -/
  | explicitInstantiation
  /-- An ordinary declaration. -/
  | ordinary
  deriving Repr, DecidableEq, Inhabited

/-- The form of an `elaborated-type-specifier` that is a declaration by itself. -/
inductive ElabDeclForm where
  /-- `class-key attribute-specifier-seq identifier ;` declares the
  identifier as a `class-name`. -/
  | declaresClass (k : ClassKey) (attrs : AttrSeq) (id : String)
  /-- `class-key attribute-specifier-seq simple-template-id ;` declares a
  partial specialization. -/
  | templateId (k : ClassKey) (attrs : AttrSeq) (name : String)
  /-- Any other form. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.elab]/2: if an `elaborated-type-specifier` is the sole
constituent of a declaration, the declaration is ill-formed unless it is an
explicit specialization, a partial specialization, an explicit instantiation,
or has one of the forms `class-key attribute-specifier-seq identifier ;` or
`class-key attribute-specifier-seq simple-template-id ;`. -/
def soleConstituent_wf (ctx : ElabDeclContext) (f : ElabDeclForm) : Bool :=
  ctx ∉ [.explicitSpecialization, .partialSpecialization, .explicitInstantiation] → f ≠ .other

/- [dcl.type.elab]/2 checks. -/
#guard soleConstituent_wf .ordinary (.declaresClass .struct [] "S")
#guard soleConstituent_wf .ordinary (.templateId .class [] "S")
#guard !soleConstituent_wf .ordinary .other
#guard soleConstituent_wf .explicitSpecialization .other
#guard soleConstituent_wf .partialSpecialization .other
#guard soleConstituent_wf .explicitInstantiation .other

/-- [dcl.type.elab]/2: in the `class-key attribute-specifier-seq identifier ;`
case the `elaborated-type-specifier` declares the identifier as a `class-name`. -/
def declaresClassName (f : ElabDeclForm) : Bool := match f with | .declaresClass _ _ _ => true | _ => false

/-- [dcl.type.elab]/2: the `simple-template-id` form shall appear only in an
`explicit-specialization` or in a `template-declaration` (where it declares a
partial specialization). -/
def templateIdForm_wf (ctx : ElabDeclContext) (f : ElabDeclForm) : Bool :=
  !(match f with | .templateId _ _ _ => true | _ => false) ||
    ctx ∈ [.explicitSpecialization, .partialSpecialization, .explicitInstantiation]

/- [dcl.type.elab]/2 checks. -/
#guard templateIdForm_wf .explicitSpecialization (.templateId .class [] "S")
#guard templateIdForm_wf .partialSpecialization (.templateId .class [] "S")
#guard !templateIdForm_wf .ordinary (.templateId .class [] "S")
#guard templateIdForm_wf .ordinary (.declaresClass .class [] "S")

/-- [dcl.type.elab]/2: the `attribute-specifier-seq`, if any, appertains to
the class or template being declared. -/
def attrsAppertainToDeclared (f : ElabDeclForm) : Bool :=
  match f with | .declaresClass _ _ _ | .templateId _ _ _ => true | _ => false

/-! ## [dcl.type.elab]/3 Other elaborated type specifiers -/

/-- The result of unqualified lookup for the `identifier`. -/
inductive LookupResult where
  /-- Lookup finds a declaration. -/
  | found
  /-- Lookup finds nothing. -/
  | notFound
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.elab]/3: otherwise, an `elaborated-type-specifier` `E` shall not
have an `attribute-specifier-seq`; if `E` contains an `identifier` but no
`nested-name-specifier` and lookup for the identifier finds nothing, `E` shall
not be introduced by `enum` and declares the identifier as a `class-name`
whose target scope is the nearest enclosing namespace or block scope. -/
def elab_wf (hasAttrs : Bool) (k : Option ClassKey) (isEnum : Bool) (hasIdentifier : Bool)
    (hasNested : Bool) (lookup : LookupResult) : Bool :=
  !hasAttrs && (hasIdentifier && !hasNested → lookup != .notFound || !isEnum)

/-- Whether `E` declares its identifier as a `class-name`. -/
def elabDeclaresClass (hasIdentifier hasNested : Bool) (lookup : LookupResult) : Bool :=
  hasIdentifier && !hasNested && lookup == .notFound

/- [dcl.type.elab]/3 checks: `class S;` with `S` undeclared declares `S`. -/
#guard elab_wf false (some .class) false true false .notFound
/- `enum E;` with `E` undeclared is ill-formed. -/
#guard !elab_wf false none true true false .notFound
/- An `attribute-specifier-seq` is not allowed. -/
#guard !elab_wf true (some .class) false true false .found
#guard elabDeclaresClass true false .notFound
#guard !elabDeclaresClass true true .notFound
#guard !elabDeclaresClass true false .found

/-- [dcl.type.elab]/3: the target scope of a declaring `elaborated-type-specifier`
is the nearest enclosing namespace or block scope. -/
def targetScope : ScopeKind := .namespace

/-- [dcl.type.elab]/3: a well-formed declaring elaborated-type-specifier is
not introduced by `enum`. -/
theorem elab_wf_not_enum (hasAttrs : Bool) (k : Option ClassKey) (isEnum : Bool) (hasId hasNested : Bool)
    (lookup : LookupResult) (h : elab_wf hasAttrs k isEnum hasId hasNested lookup = true)
    (hd : hasId && !hasNested = true) (hl : lookup == .notFound) : isEnum = false := by
  revert hd hl
  cases hasId <;> cases hasNested <;> cases lookup <;> cases isEnum <;> intro hd hl <;>
    simp_all [elab_wf]

/-! ## [dcl.type.elab]/4 Friend type specifiers -/

/-- [dcl.type.elab]/4: a `friend-type-specifier` that is an
`elaborated-type-specifier` shall have one of the forms `class-key
nested-name-specifier identifier`, `class-key simple-template-id` or
`class-key nested-name-specifier template simple-template-id`; no
`attribute-specifier-seq`, and in the first form unqualified lookup does not
consider scopes containing the nearest enclosing namespace or block scope: no
name is bound. -/
def friendElab_wf (e : ElaboratedTypeSpecifier) : Bool :=
  match e with
  | .simple _ attrs _ _ => attrs.isEmpty
  | .templateId _ _ | .nestedTemplateId _ _ _ => true
  | .enum _ _ => false

/-- [dcl.type.elab]/4: lookup for the `identifier` of the first form ignores
scopes containing the target scope, so no name is bound. -/
def friendElabLookupBindsName : Bool := false

/- [dcl.type.elab]/4 checks. -/
#guard friendElab_wf (.simple .class [] ["N"] "S")
#guard !friendElab_wf (.simple .class ["attr"] [] "S")
#guard friendElab_wf (.templateId .struct "S")
#guard friendElab_wf (.nestedTemplateId .class ["N"] "S")
#guard !friendElab_wf (.enum [] "E")
#guard !friendElabLookupBindsName

/-- [dcl.type.elab]/4 note: a `using-directive` in the target scope is ignored
if it refers to a namespace not contained by that scope. -/
def usingDirectiveConsidered (contained : Bool) : Bool := contained

/-! ## [dcl.type.elab]/5 Note -/

/-- [dcl.type.elab]/5 note: an `elaborated-type-specifier` can be used to
refer to a previously declared `class-name` or `enum-name` even if the name
has been hidden by a non-type declaration. -/
def findsHiddenType (_hiddenByNonType : Bool) : Bool := true

/-! ## [dcl.type.elab]/6 Resolving the name -/

/-- What the name of an `elaborated-type-specifier` resolves to. -/
inductive Resolution where
  /-- A `class-name` or `enum-name`. -/
  | className
  /-- A `typedef-name`. -/
  | typedefName
  /-- A template type-parameter, as in `friend class T;`. -/
  | templateTypeParameter
  /-- Nothing. -/
  | notFound
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.elab]/6: if the name resolves to a `class-name` or `enum-name`
the `elaborated-type-specifier` introduces it like a `simple-type-specifier`
introduces its `type-name`; if it resolves to a `typedef-name`, the
`elaborated-type-specifier` is ill-formed. -/
def elabResolution_wf (r : Resolution) : Bool := r != .typedefName && r != .templateTypeParameter

/-- [dcl.type.elab]/6: the name is introduced into the declaration. -/
def introducesName (r : Resolution) : Bool := r == .className

/- [dcl.type.elab]/6 checks. -/
#guard elabResolution_wf .className
#guard !elabResolution_wf .typedefName
#guard introducesName .className
#guard !introducesName .typedefName
/- Within a class template with template type-parameter `T`, `friend class T;`
is ill-formed (resolves to a typedef-name-like type) ... -/
#guard !elabResolution_wf .templateTypeParameter
/-- [dcl.type.elab]/6: the similar declaration `friend T;` (a
`friend-type-specifier` that is not an elaborated-type-specifier) is
well-formed since it does not use the `class` elaboration. -/
def plainFriendTypeSpec_wf (r : Resolution) : Bool := r != .typedefName

/- ... while `friend T;` is well-formed ([class.friend]). -/
#guard plainFriendTypeSpec_wf .templateTypeParameter
#guard !plainFriendTypeSpec_wf .typedefName

/-- [dcl.type.elab]/6: an `elaborated-type-specifier` resolving to a
`typedef-name` is ill-formed. -/
theorem elabResolution_wf_typedef (r : Resolution) (h : r = .typedefName) :
    elabResolution_wf r = false := by simp [elabResolution_wf, h]

/-! ## [dcl.type.elab]/7 Agreement of the class-key -/

/-- The kind of a type named by an `elaborated-type-specifier`. -/
inductive TypeKind where
  /-- An enumeration ([dcl.enum]). -/
  | enumeration
  /-- A union ([class.union]). -/
  | union
  /-- A non-union class ([class.pre]). -/
  | nonUnionClass
  deriving Repr, DecidableEq, Inhabited

/-- The keyword introducing an `elaborated-type-specifier`: a class key or `enum`. -/
inductive TagKeyword where
  /-- `class`. -/
  | classK
  /-- `struct`. -/
  | structK
  /-- `union`. -/
  | unionK
  /-- `enum`. -/
  | enumK
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.type.elab]/7: the `class-key` or `enum` keyword shall agree in kind
with the declaration to which the name refers: `enum` for an enumeration,
`union` for a union, and `class` or `struct` for a non-union class. -/
def tagAgrees (k : TagKeyword) (d : TypeKind) : Bool :=
  match k, d with
  | .enumK, .enumeration => true
  | .unionK, .union => true
  | .classK, .nonUnionClass | .structK, .nonUnionClass => true
  | _, _ => false

/- [dcl.type.elab]/7 checks: `enum class E { a, b }; enum E x = E::a;` OK. -/
#guard tagAgrees .enumK .enumeration
/- `struct S { } s; class S* p = &s;` OK: `class` and `struct` agree for a non-union class. -/
#guard tagAgrees .classK .nonUnionClass
#guard tagAgrees .structK .nonUnionClass
#guard tagAgrees .unionK .union
#guard !tagAgrees .unionK .nonUnionClass
#guard !tagAgrees .classK .union
#guard !tagAgrees .enumK .nonUnionClass
#guard !tagAgrees .classK .enumeration

/-- [dcl.type.elab]/7: an agreeing `struct` may be replaced by `class` and
vice versa, but not by `union` or `enum`, for a non-union class. -/
theorem tagAgrees_nonUnion (_k : TagKeyword) (h : tagAgrees k .nonUnionClass = true) :
    k == .classK || k == .structK := by
  cases k <;> simp [tagAgrees] at h ⊢

/-! ## [dcl.type.decltype]/1 Grammar and rules -/

/-- [dcl.type.decltype]: `decltype-specifier` is `decltype ( expression )`. -/
theorem decltypeSpecifier_alts : rule_declarations_31.alts =
  [[.t "decltype", .t "(", .nt "expression", .t ")"]] := rfl

/-- The description of an expression `E` for [dcl.type.decltype]/1. -/
inductive ExprDesc where
  /-- An unparenthesized `id-expression` naming a structured binding; the
  referenced type. -/
  | structuredBinding (referenced : QualType)
  /-- An unparenthesized `id-expression` naming a constant template parameter. -/
  | constantTemplateParameter (t : QualType)
  /-- An unparenthesized `id-expression` or class member access; `none` if
  there is no such entity (the program is ill-formed). -/
  | namedEntity (t : Option QualType)
  /-- An unparenthesized `splice-expression`. -/
  | splice (t : QualType)
  /-- Any other expression: its value category and type. -/
  | other (vc : ValueCategory) (t : QualType)
  deriving Inhabited

/-- [dcl.type.decltype]/1: the type denoted by `decltype(E)`: for an
unparenthesized `id-expression` or class member access, the type of the
entity named; for an xvalue `T&&`, for an lvalue `T&`, otherwise `T`. -/
def decltypeType : ExprDesc → Option QualType
  | .structuredBinding t => some t
  | .constantTemplateParameter t => some t
  | .namedEntity t => t
  | .splice t => some t
  | .other .xvalue t => some (.mk {} (.reference .rvalue t))
  | .other .lvalue t => some (.mk {} (.reference .lvalue t))
  | .other .prvalue t => some t

/-- `decltype(E)` is ill-formed iff `E` names no entity. -/
def decltype_wf (e : ExprDesc) : Bool := decltypeType e != none

/- [dcl.type.decltype]/1 example checks. -/
#guard decltypeType (.other .xvalue (.mk CV.c (.fundamental .int))) ==
  some (.mk {} (.reference .rvalue (.mk CV.c (.fundamental .int))))
#guard decltypeType (.namedEntity (some QualType.int)) == some QualType.int
#guard decltypeType (.other .prvalue (.mk {} (.fundamental .double))) == some (.mk {} (.fundamental .double))
#guard decltypeType (.other .lvalue (.mk CV.c (.fundamental .double))) ==
  some (.mk {} (.reference .lvalue (.mk CV.c (.fundamental .double))))
#guard decltypeType (.namedEntity none) == none
#guard !decltype_wf (.namedEntity none)
#guard decltypeType (.other .lvalue QualType.int) == some (.mk {} (.reference .lvalue QualType.int))

/-- [dcl.type.decltype]/1: the operand of `decltype` is an unevaluated operand. -/
def decltypeOperandEvaluated : Bool := false

/-- [dcl.type.decltype]/1: parenthesizing an `id-expression` of type `T`
turns it into an lvalue, so `decltype((x))` is `T&` while `decltype(x)` is `T`. -/
theorem decltype_parenthesized_lvalue (t : QualType) :
    decltypeType (.other .lvalue t) = some (.mk {} (.reference .lvalue t)) := rfl

/-- [dcl.type.decltype]/1: an xvalue operand yields an rvalue reference. -/
theorem decltypeType_xvalue (t : QualType) :
    decltypeType (.other .xvalue t) = some (.mk {} (.reference .rvalue t)) := rfl

/-- [dcl.type.decltype]/1: a prvalue operand yields the type itself. -/
theorem decltypeType_prvalue (t : QualType) : decltypeType (.other .prvalue t) = some t := rfl

/-! ## [dcl.type.decltype]/2 Prvalue operands -/

/-- [dcl.type.decltype]/2: if the operand of a `decltype-specifier` is a
prvalue that is not a (possibly parenthesized) immediate invocation, the
temporary materialization conversion is not applied and no result object is
provided for the prvalue. -/
def temporaryMaterialized (isPrvalue isImmediateInvocation : Bool) : Bool :=
  isPrvalue && isImmediateInvocation

/-- [dcl.type.decltype]/2: the type of the prvalue may be incomplete or an
abstract class type. -/
def requiresCompleteType (isPrvalue isImmediateInvocation : Bool) : Bool :=
  temporaryMaterialized isPrvalue isImmediateInvocation

/-- [dcl.type.decltype]/2 note: storage is not allocated for the prvalue and
it is not destroyed, so a class type is not instantiated as a result of being
the type of a function call in this context. -/
def destructorUsed (isPrvalue isImmediateInvocation : Bool) : Bool :=
  temporaryMaterialized isPrvalue isImmediateInvocation

/- `decltype(i(h<T>()))` with `h<T>()` a prvalue of class type `A<T>`:
`i(h<T>())` is a prvalue of type `A<T>` whose destructor is not used ... -/
#guard !destructorUsed true false
/- ... whereas a parenthesized immediate invocation does use it. -/
#guard destructorUsed true true
#guard !requiresCompleteType true false

/-- [dcl.type.decltype]/2: a non-immediate prvalue operand introduces no
temporary, so no destructor is used and no storage is allocated. -/
theorem destructorUsed_iff_materialized (isPrvalue isImm : Bool) :
    destructorUsed isPrvalue isImm = true ↔ temporaryMaterialized isPrvalue isImm = true := Iff.rfl

end CppStd.Declarations.Part01

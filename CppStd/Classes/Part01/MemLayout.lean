import CppStd.Classes.Part01.Mem

/-!
# [class.mem.general] Class members — general (part 2: paragraphs 14–32)
-/

namespace CppStd.Classes.Part01

/-- Boolean of a decidable proposition. -/
def tt (p : Prop) [Decidable p] : Bool := if p then true else false

theorem tt_eq_true (p : Prop) [Decidable p] : tt p = true ↔ p := by
  unfold tt; split <;> simp_all

/-! ## [class.mem.general]/14 – bit-field widths -/

/- All prefixes of a token list, shortest first. -/
def prefixes (l : List String) : List (List String) :=
  (List.range (l.length + 1)).map (l.take ·)

/-- Picks the longest member of a list of candidates (ordered shortest first)
satisfying `isCE`; `[]` if none. -/
def longestOf (isCE : List String → Bool) : List (List String) → List String
  | [] => []
  | p :: ps => let r := longestOf isCE ps; if r.isEmpty && isCE p then p else r

/-- [class.mem.general]/14: "In a member-declarator for a bit-field, the
constant-expression is parsed as the longest sequence of tokens that could
syntactically form a constant-expression." `isCE` is the syntactic
predicate for constant-expression ([expr.const]); the result is the longest
prefix satisfying it. -/
def longestCEPrefix (isCE : List String → Bool) (toks : List String) : List String :=
  longestOf isCE (prefixes toks)

/-- Every candidate is a prefix of the tokens. -/
theorem prefixes_mem (toks : List String) (p : List String) (hp : p ∈ prefixes toks) :
    ∃ rest, p ++ rest = toks := by
  simp only [prefixes, List.mem_map] at hp
  cases hp with
  | intro i hi => have he := hi.2; subst he; exact ⟨toks.drop i, List.take_append_drop i toks⟩

/-- The result is a prefix of the tokens. -/
theorem longestCEPrefix_isPrefix (isCE : List String → Bool) (toks : List String) :
    ∃ rest, longestCEPrefix isCE toks ++ rest = toks := by
  unfold longestCEPrefix
  have gen : ∀ l, (∀ p ∈ l, ∃ rest, p ++ rest = toks) → ∃ rest, longestOf isCE l ++ rest = toks := by
    intro l
    induction l with
    | nil => intro _; exact ⟨toks, rfl⟩
    | cons p ps ih =>
        intro h
        have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
        simp only [longestOf]
        split
        · exact h p (List.mem_cons_self ..)
        · exact hr
  exact gen _ (fun p hp => prefixes_mem toks p hp)

/-- [class.mem.general]/14 example: `int x1 : 8 = 42;` — width `8`, initializer `= 42`. -/
private def isLit : List String → Bool
  | ["8"] => true
  | ["true", "?", "8", ":", "a"] => true
  | ["1", "||", "new", "int", "{", "0", "}"] => true
  | ["true", "?", "8", ":", "a", "=", "42"] => true
  | _ => false

example : longestCEPrefix isLit ["8", "=", "42"] = ["8"] := by decide
/-- `int y1 : true ? 8 : a = 42;`: the third operand of `?:` is an
assignment-expression, so the whole `true ? 8 : a = 42` is the width and no
initializer is present. -/
example : longestCEPrefix isLit ["true", "?", "8", ":", "a", "=", "42"] =
    ["true", "?", "8", ":", "a", "=", "42"] := by decide
/- `int z : 1 || new int { 0 };`: no initializer. -/
example : longestCEPrefix isLit ["1", "||", "new", "int", "{", "0", "}"] =
    ["1", "||", "new", "int", "{", "0", "}"] := by decide

/- The tokens after the width are the (absent or present) initializer. -/
def initializerTokens (isCE : List String → Bool) (toks : List String) : List String :=
  toks.drop (longestCEPrefix isCE toks).length

/-- [class.mem.general]/14 example: with the width `8`, `= 42` remains as the
brace-or-equal-initializer. -/
example : initializerTokens isLit ["8", "=", "42"] = ["=", "42"] := by decide
example : initializerTokens isLit ["true", "?", "8", ":", "a", "=", "42"] = [] := by decide

/-! ## [class.mem.general]/15 – brace-or-equal-initializers -/

/- [class.mem.general]/15: "A brace-or-equal-initializer shall appear only
in the declaration of a data member." -/
def initializerRule (d : MemberDeclarator) : Requirement :=
  ⟨d.initializer.isNone || !d.declarator.ty.isFunction, .illFormed⟩

/-- [class.mem.general]/15: a brace-or-equal-initializer for a non-static
data member specifies a *default member initializer*. -/
def defaultMemberInitializer (d : MemberDeclarator) : Option String :=
  if d.initializer.isSome && !d.declarator.ty.isFunction && !d.declarator.isStatic then d.initializer else none

/-- [class.mem.general]/15: the default member initializer "shall not
directly or indirectly cause the implicit definition of a defaulted default
constructor for the enclosing class or the exception specification of that
constructor". `needs init` lists the special member functions whose
definitions the evaluation of `init` would require. -/
def dmiRule (needs : String → List SpecialKind) (init : String) : Requirement :=
  ⟨!(needs init).contains SpecialKind.defaultCtor, Conformance.illFormed⟩

/-- [class.mem.general]/15: an immediate invocation that is a
potentially-evaluated subexpression of a default member initializer. -/
structure ImmediateInvocation where
  /-- The invocation is an immediate function invocation ([expr.const.imm]). -/
  isImmediate : Bool := true
  /-- Potentially-evaluated subexpression ([intro.execution]). -/
  potentiallyEvaluated : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/15: such an invocation is neither evaluated nor
checked for being a constant expression at the point where it appears. -/
def ImmediateInvocation.treatmentInDMI (e : ImmediateInvocation) : Bool × Bool :=
  if e.isImmediate && e.potentiallyEvaluated then (false, false) else (true, true)

example : (Inhabited.default : ImmediateInvocation).treatmentInDMI = (false, false) := by decide
example : ({ potentiallyEvaluated := false } : ImmediateInvocation).treatmentInDMI = (true, true) := by decide

/-- A function declarator used in the examples. -/
private def fnDecl : Declarator := { name := some "f", ty := .function (.mk {} (.fundamental .void)) [] false {} none false }

/-! ## [class.mem.general]/16–19 – decl-specifiers, attributes, virt-specifiers -/

/-- [class.mem.general]/16: "A member shall not be declared with the `extern`
storage-class-specifier. Within a class definition, a member shall not be
declared with the `thread_local` storage-class-specifier unless also declared
`static`." -/
def storageClassRule (specs : List DeclSpec) : Requirement :=
  ⟨!(specs.contains .extern) && (!(specs.contains .threadLocal) || specs.contains .static), .illFormed⟩

/-- Whether a decl-specifier is a type-specifier that is not a cv-qualifier. -/
def DeclSpec.isTypeSpec : DeclSpec → Bool
  | .typeSpec _ => true
  | _ => false

/-- [class.mem.general]/17: when declaring another kind of member the
decl-specifier-seq shall contain a type-specifier that is not a cv-qualifier. -/
def hasNonCVTypeSpecifier (specs : List DeclSpec) : Bool := specs.any (·.isTypeSpec)

/-- Kinds of members as far as [class.mem.general]/17 is concerned. -/
inductive SpecialMemberKind where
  | constructor | destructor | conversionFunction | other
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/17: "The decl-specifier-seq may be omitted in
constructor, destructor, and conversion function declarations only." -/
def declSpecifierSeqOmissionRule (k : SpecialMemberKind) (specs : List DeclSpec) : Requirement :=
  ⟨specs.isEmpty → k ≠ SpecialMemberKind.other, .illFormed⟩

/-- [class.mem.general]/17: the member-declarator-list can be omitted only
after a class-specifier or an enum-specifier or in a friend declaration. -/
def declaratorListOmissionRule (specifiesType : Bool) (declarators : Option (List MemberDeclarator))
    (isFriend : Bool) : Requirement :=
  ⟨declarators.isSome || specifiesType || isFriend, .illFormed⟩

/-- [class.mem.general]/17: "A pure-specifier shall be used only in the
declaration of a virtual function that is not a friend declaration." -/
def pureSpecifierRule (d : MemberDeclarator) (isVirtual : Bool) (isFriend : Bool) : Requirement :=
  ⟨!d.pure || (isVirtual && !isFriend && d.declarator.ty.isFunction), .illFormed⟩

/-- `S();` and `~S();` may omit the decl-specifier-seq; `int i;` may not omit
the type-specifier. -/
example : (declSpecifierSeqOmissionRule SpecialMemberKind.constructor []).holds = true := by
  simp [declSpecifierSeqOmissionRule]
example : (declSpecifierSeqOmissionRule SpecialMemberKind.other []).holds = false := by
  simp [declSpecifierSeqOmissionRule]
example : (pureSpecifierRule { declarator := fnDecl, pure := true } true false).holds = true := by
  simp [pureSpecifierRule, fnDecl, CppType.isFunction]
example : (pureSpecifierRule { declarator := fnDecl, pure := true } false false).holds = false := by
  simp [pureSpecifierRule, fnDecl, CppType.isFunction]

/- [class.mem.general]/18: the optional attribute-specifier-seq in a
member-declaration appertains to each of the entities declared by the
member-declarators. -/
def attributesOf (attrs : List String) (d : MemberDeclaration) : List (Entity × List String) :=
  (declaredEntities d).map fun e => (e, attrs)

/-- [class.mem.general]/18: "it shall not appear if the optional
member-declarator-list is omitted." -/
def attributeRule (attrs : List String) (declarators : Option (List MemberDeclarator)) : Requirement :=
  ⟨attrs.isEmpty || declarators.isSome, .illFormed⟩

example : (attributeRule ["noreturn"] none).holds = false := by simp [attributeRule]
example : (attributeRule ["noreturn"] (some [{ declarator := fnDecl }])).holds = true := by simp [attributeRule]

/-- [class.mem.general]/19: "A virt-specifier-seq shall contain at most one of
each virt-specifier." -/
def virtSpecifiersDistinct (vs : List VirtSpecifier) : Bool :=
  vs.length == vs.eraseDups.length

/-- [class.mem.general]/19: "A virt-specifier-seq shall appear only in the
first declaration of a virtual member function." -/
def virtSpecifierRule (vs : List VirtSpecifier) (isFirstDeclaration : Bool) (isVirtual : Bool) : Requirement :=
  ⟨vs.isEmpty || (isFirstDeclaration && isVirtual), .illFormed⟩

example : virtSpecifiersDistinct [.override, .final] = true := by decide
example : virtSpecifiersDistinct [.override, .override] = false := by decide
example : (virtSpecifierRule [VirtSpecifier.override] false true).holds = false := by
  simp [virtSpecifierRule]

/-! ## [class.mem.general]/20 – member types -/

/-- [class.mem.general]/20: "The type of a non-static data member shall not be
an incomplete type, an abstract class type, or a (possibly multidimensional)
array thereof." -/
def memberTypeRule (isComplete : EntityId → Bool) (isAbstractOf : EntityId → Bool) (m : DataMember) : Requirement :=
  ⟨match m.ty with
    | .classType id _ _ => isComplete id && !isAbstractOf id
    | _ => true, .illFormed⟩

/-- [class.mem.general]/20 note: "In particular, a class `C` cannot contain a
non-static member of class `C`, but it can contain a pointer or reference to
an object of class `C`." -/
def containsSelfAsMember (X : ClassShape) : Bool :=
  X.members.any fun m => match m.ty with
    | .classType id _ _ => id == X.id
    | _ => false

/-- A class is incomplete inside its own definition, so a non-static data
member of the class's own type violates the rule. -/
theorem selfMemberViolates (X : ClassShape) (m : DataMember) (hm : m.ty = MemberType.classType X.id false default) :
    (memberTypeRule (fun id => id != X.id) (fun _ => false) m).holds = false := by
  simp [memberTypeRule, hm]

/-! ## [class.mem.general]/23 – example `tnode` -/

/-- `struct tnode { char tword[20]; int count; tnode* left; tnode* right; };` -/
private def tnode : ClassShape :=
  { id := EntityId.mk 21
    members :=
      [ { name := some "tword", ty := .scalar (.mk {} (.array (.mk {} (.fundamental .char)) (some 20))) }
      , { name := some "count", ty := .scalar (.mk {} (.fundamental .int)) }
      , { name := some "left", ty := .scalar (.mk {} (.pointer (.mk {} (.class_ (EntityId.mk 21))))) }
      , { name := some "right", ty := .scalar (.mk {} (.pointer (.mk {} (.class_ (EntityId.mk 21))))) } ] }

/-- It contains an array of twenty characters, an integer, and two pointers
to objects of the same type. -/
example : tnode.members.length = 4 := by decide
example : (tnode.members.map (·.name)) = [some "tword", some "count", some "left", some "right"] := by decide
/- A pointer to `tnode` as member type: the class does not contain itself. -/
example : containsSelfAsMember tnode = false := by decide
/- An object `s` of type `tnode` has four member subobjects. -/
example : (memberSubobjects tnode).length = 4 := by decide

/- Member lookup by name: `sp->count`, `s.left`, `s.right->tword[0]`. -/
def lookupMember (X : ClassShape) (n : String) : Option DataMember :=
  X.members.find? (·.name == some n)

example : (lookupMember tnode "count").map (·.name) = some (some "count") := by decide
example : (lookupMember tnode "tword").map (·.ty) =
    some (.scalar (.mk {} (.array (.mk {} (.fundamental .char)) (some 20)))) := by decide
/-- `right` and `left` have the same type: pointer to `tnode`. -/
example : (lookupMember tnode "right").map (·.ty) = (lookupMember tnode "left").map (·.ty) := by decide

/-! ## [class.mem.general]/25–26 – member names -/

/- [class.mem.general]/25: if `T` is the name of a class, each static data
member, member function, member type, member template and enumerator of an
unscoped enumeration member, and each member of an anonymous union member,
shall have a name different from `T`. -/
def classNameRule (className : String) (entities : List Entity) (enumerators : List String)
    (anonymousUnionMembers : List String) : Requirement :=
  ⟨(entities.all (fun e => !(e.name == some className)) && enumerators.all (· != className)) ∧
      anonymousUnionMembers.all (· != className), .illFormed⟩

/-- [class.mem.general]/26: "In addition, if class `T` has a user-declared
constructor, every non-static data member of class `T` shall have a name
different from `T`." -/
def ctorNameRule (X : ClassShape) (className : String) : Requirement :=
  ⟨!X.userDeclaredCtor || X.members.all (fun m => !(m.name == some className)), .illFormed⟩

private def exEnts : List Entity :=
  [{ name := some "T", kind := .memberFunction }, { name := some "f", kind := .memberFunction }]

example : (classNameRule "T" exEnts [] []).holds = false := by simp [classNameRule, exEnts]
private def fEnt : Entity := { name := some "f", kind := .memberFunction }

example : (classNameRule "T" [fEnt] ["T"] []).holds = false := by simp [classNameRule, fEnt]
example : (classNameRule "T" [fEnt] [] ["T"]).holds = false := by simp [classNameRule, fEnt]
private def selfNamed : ClassShape :=
  { id := EntityId.mk 1, userDeclaredCtor := true,
    members := [{ name := some "T", ty := .scalar (.mk {} (.fundamental .int)) }] }

example : (ctorNameRule selfNamed "T").holds = false := by simp [ctorNameRule, selfNamed]

/-! ## [class.mem.general]/27–29 – common initial sequence, layout-compatible classes -/

/-- A non-static data member or bit-field of a standard-layout struct as far
as layout compatibility is concerned ([class.mem.general]/27). -/
structure LayoutEntity where
  /-- The type, with cv-qualifiers stripped (cv-qualified versions are
  layout-compatible, [basic.types]). -/
  ty : LayoutType
  /-- Alignment requirement ([basic.align]). -/
  alignment : Nat
  /-- Bit-field width, if a bit-field. -/
  width : Option Nat := none
  /-- Declared `[[no_unique_address]]` ([dcl.attr.nouniqueaddr]). -/
  noUniqueAddress : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/27: corresponding entities are layout-compatible
(either both bit-fields of the same width or neither, same alignment, and —
when `nuaAttributeApplies` — neither declared `no_unique_address`) and have
layout-compatible types. -/
def cisCompatible (nuaAttributeApplies : Bool) (a b : LayoutEntity) : Bool :=
  tt (a.width = b.width) && tt (a.alignment = b.alignment) &&
    (!nuaAttributeApplies || (!a.noUniqueAddress && !b.noUniqueAddress)) &&
    tt (a.ty = b.ty)

/-- [class.mem.general]/27: the *common initial sequence* of two
standard-layout structs is the longest sequence of non-static data members
and bit-fields in declaration order, starting with the first such entity in
each, such that corresponding entities are compatible. -/
def commonInitialSequenceLength (nuaAttributeApplies : Bool) (A B : List LayoutEntity) : Nat :=
  match A, B with
  | a :: as, b :: bs => if cisCompatible nuaAttributeApplies a b then 1 + commonInitialSequenceLength nuaAttributeApplies as bs else 0
  | _, _ => 0

/-- The common initial sequence is a prefix of both structs. -/
theorem cis_le_length (n : Bool) (A B : List LayoutEntity) :
    commonInitialSequenceLength n A B ≤ A.length ∧ commonInitialSequenceLength n A B ≤ B.length := by
  induction A generalizing B with
  | nil => simp [commonInitialSequenceLength]
  | cons a as ih =>
      cases B with
      | nil => simp [commonInitialSequenceLength]
      | cons b bs =>
          simp only [commonInitialSequenceLength]
          split
          · have := ih bs
            simp only [List.length_cons]
            omega
          · simp

/-- [class.mem.general]/27 example. -/
private def intE (n : Nat) : LayoutEntity := { ty := .otherType (.mk {} (.fundamental .int)), alignment := n }
private def charE (n : Nat) : LayoutEntity := { ty := .otherType (.mk {} (.fundamental .char)), alignment := n }
private def uintE (n : Nat) : LayoutEntity := { ty := .otherType (.mk {} (.fundamental .unsignedInt)), alignment := n }

/-- `struct A { int a; char b; };` -/
private def A_ : List LayoutEntity := [intE 4, charE 1]
/-- `struct B { const int b1; volatile char b2; };` — cv-qualifiers are ignored. -/
private def B_ : List LayoutEntity := [intE 4, charE 1]
/-- `struct C { int c; unsigned : 0; char b; };` — the unnamed zero-width
bit-field breaks the sequence. -/
private def C_ : List LayoutEntity := [intE 4, { ty := .otherType (.mk {} (.fundamental .unsignedInt)), alignment := 4, width := some 0 }, charE 1]
/-- `struct D { int d; char b : 4; };` -/
private def D_ : List LayoutEntity := [intE 4, { ty := .otherType (.mk {} (.fundamental .char)), alignment := 1, width := some 4 }]
/-- `struct E { unsigned int e; char b; };` -/
private def E_ : List LayoutEntity := [uintE 4, charE 1]

/-- The common initial sequence of `A` and `B` comprises all members of either class. -/
example : commonInitialSequenceLength true A_ B_ = 2 := by decide
/- Of `A` and `C` and of `A` and `D` it comprises the first member in each case. -/
example : commonInitialSequenceLength true A_ C_ = 1 := by decide
example : commonInitialSequenceLength true A_ D_ = 1 := by decide
/- The common initial sequence of `A` and `E` is empty. -/
example : commonInitialSequenceLength true A_ E_ = 0 := by decide

/- [class.mem.general]/28: two standard-layout structs are *layout-compatible
classes* if their common initial sequence comprises all members and bit-fields
of both classes. -/
def layoutCompatibleClasses (n : Bool) (A B : List LayoutEntity) : Bool :=
  tt (commonInitialSequenceLength n A B = A.length) && tt (A.length = B.length)

/-- [class.mem.general]/29: two standard-layout unions are layout-compatible
if they have the same number of non-static data members and corresponding
non-static data members (in any order) have layout-compatible types. -/
def layoutCompatibleUnions (n : Bool) (U V : List LayoutEntity) : Bool :=
  tt (U.length = V.length) && (U.map (fun u => V.any (cisCompatible n u))).all id &&
    (V.map (fun v => U.any (cisCompatible n v))).all id

/-- `A` and `B` are layout-compatible classes. -/
example : layoutCompatibleClasses true A_ B_ = true := by decide
example : layoutCompatibleClasses true A_ C_ = false := by decide
/- Unions with the same members in a different order are layout-compatible. -/
example : layoutCompatibleUnions true [intE 4, charE 1] [charE 1, intE 4] = true := by decide
example : layoutCompatibleUnions true [intE 4] [intE 4, charE 1] = false := by decide

/-- Compatibility is symmetric. -/
theorem cisCompatible_symm (n : Bool) (a b : LayoutEntity) :
    cisCompatible n a b = cisCompatible n b a := by
  cases n <;> simp [cisCompatible, Bool.and_comm, Bool.and_left_comm, eq_comm]

/-- The common initial sequence does not depend on the order of the two structs. -/
theorem commonInitialSequenceLength_symm (n : Bool) (A B : List LayoutEntity) :
    commonInitialSequenceLength n A B = commonInitialSequenceLength n B A := by
  induction A generalizing B with
  | nil => cases B <;> rfl
  | cons a as ih =>
      cases B with
      | nil => rfl
      | cons b bs =>
          simp only [commonInitialSequenceLength, cisCompatible_symm n a b, ih bs]

/-- [class.mem.general]/28: layout compatibility of classes is symmetric. -/
theorem layoutCompatibleClasses_symm (n : Bool) (A B : List LayoutEntity) :
    layoutCompatibleClasses n A B = true ↔ layoutCompatibleClasses n B A = true := by
  simp only [layoutCompatibleClasses, Bool.and_eq_true, tt_eq_true, commonInitialSequenceLength_symm]
  constructor
  · intro h
    exact ⟨h.1.trans h.2, h.2.symm⟩
  · intro h
    exact ⟨h.1.trans h.2, h.2.symm⟩

/-! ## [class.mem.general]/30–31 – reading through a union; addresses -/

/-- [class.mem.general]/30: "In a standard-layout union with an active member
of struct type `T1`, it is permitted to read a non-static data member `m` of
another union member of struct type `T2` provided `m` is part of the common
initial sequence of `T1` and `T2`; the behavior is as if the corresponding
member of `T1` were nominated." `i` is the index of `m` in `T2`. -/
def permittedUnionRead (n : Bool) (T1 T2 : List LayoutEntity) (i : Nat) : Bool :=
  i < commonInitialSequenceLength n T1 T2

/-- [class.mem.general]/30 example: `struct T1 { int a, b; }; struct T2 { int c; double d; };
union U { T1 t1; T2 t2; }; u.t2.c` reads `u.t1.a`. -/
example : permittedUnionRead true [intE 4, intE 4] [intE 4, uintE 4] 0 = true := by decide
example : permittedUnionRead true [intE 4, intE 4] [intE 4, uintE 4] 1 = false := by decide

/-- The member read is the corresponding member of `T1` (same index). -/
def correspondingMember (T1 : List LayoutEntity) (i : Nat) : Option LayoutEntity := T1[i]?

/-- [class.mem.general]/31: "If a standard-layout class object has any
non-static data members, its address is the same as the address of its first
non-static data member if that member is not a bit-field. Its address is also
the same as the address of each of its base class subobjects." -/
def sameAddressAsFirstMember (X : ClassShape) (addr : Subobject → Nat) (objAddr : Nat) : Prop :=
  match X.members with
  | [] => True
  | m :: _ => m.bitFieldWidth.isSome ∨ addr (.member m 0) = objAddr

/-- [class.mem.general]/31: padding may occur within a standard-layout struct
object but not at its beginning. -/
def paddingAtStart (offsets : List Nat) : Bool :=
  match offsets with
  | [] => false
  | o :: _ => o ≠ 0

/-- [class.mem.general]/31: the object and its first subobject are
pointer-interconvertible ([basic.compound]). -/
def pointerInterconvertibleWithFirst (X : ClassShape) : Bool :=
  X.members ≠ [] && (X.members.head?.map (·.bitFieldWidth.isNone)).getD false

/-! ## [class.mem.general]/32 – data member descriptions -/

/-- A reflection ([basic.fundamental]): value or template parameter object. -/
inductive Reflection where
  /-- A reflection representing a value. -/
  | value (name : String)
  /-- A reflection representing a template parameter object. -/
  | templateParameterObject (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/32: a *data member description* is a sextuple
`(T, N, A, W, NUA, ANN)` describing the potential declaration of a
non-static data member: type, identifier or `⊥`, alignment or `⊥`, bit-field
width or `⊥`, `[[no_unique_address]]`, and a sequence of reflections. -/
structure DataMemberDescription where
  /-- `T`: a type. -/
  ty : QualType
  /-- `N`: an identifier or `⊥` (unnamed). -/
  name : Option String
  /-- `A`: an alignment or `⊥`. -/
  alignment : Option Nat
  /-- `W`: a bit-field width or `⊥`. -/
  width : Option Nat
  /-- `NUA`. -/
  noUniqueAddress : Bool
  /-- `ANN`: a sequence of reflections representing values or template
  parameter objects. -/
  annotations : List Reflection
  deriving DecidableEq, Repr, Inhabited

/-- [class.mem.general]/32: "Two data member descriptions are equal if each of
their respective components are the same entity, the same identifier, the
same value, the same sequence, or both `⊥`." -/
def DataMemberDescription.equal (d₁ d₂ : DataMemberDescription) : Bool :=
  tt (d₁.ty = d₂.ty) && tt (d₁.name = d₂.name) &&
    tt (d₁.alignment = d₂.alignment) && tt (d₁.width = d₂.width) &&
    tt (d₁.noUniqueAddress = d₂.noUniqueAddress) &&
    tt (d₁.annotations = d₂.annotations)

/-- Equality of descriptions is componentwise. -/
theorem DataMemberDescription.equal_iff (d₁ d₂ : DataMemberDescription) : d₁.equal d₂ = true ↔
    (((((d₁.ty = d₂.ty ∧ d₁.name = d₂.name) ∧ d₁.alignment = d₂.alignment) ∧ d₁.width = d₂.width) ∧
        d₁.noUniqueAddress = d₂.noUniqueAddress) ∧ d₁.annotations = d₂.annotations) := by
  simp [DataMemberDescription.equal, tt_eq_true]

/-- Componentwise equality is equality of descriptions. -/
theorem DataMemberDescription.equal_iff' (d₁ d₂ : DataMemberDescription) : d₁.equal d₂ = true ↔ d₁ = d₂ := by
  cases d₁; cases d₂; simp only [DataMemberDescription.equal, tt_eq_true, Bool.and_eq_true, And.intro,
    DataMemberDescription.mk.injEq]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩

/-- [class.mem.general]/32 note: the components describe a data member with
that type, name, alignment, width and attribute. -/
def DataMemberDescription.toDataMember (d : DataMemberDescription) : DataMember :=
  { name := d.name, ty := .scalar d.ty, bitFieldWidth := d.width, alignment := d.alignment }

/-! ## [class.mem.general]/24 note – address order of members -/

/-- [class.mem.general]/24 note: non-variant non-static data members of
non-zero size ([intro.object]) are allocated so that later members have higher
addresses within a class object ([expr.rel]); implementation alignment
requirements can cause two adjacent members not to be allocated immediately
after each other, as can space for managing virtual functions
([class.virtual]) and virtual base classes ([class.mi]). -/
def addressesIncrease (offsets : List Nat) : Bool :=
  match offsets with
  | [] | [_] => true
  | a :: b :: rest => a < b && addressesIncrease (b :: rest)

/-- Padding may be inserted between adjacent members, so consecutive members
need not be adjacent. -/
def adjacentWithPadding (offsets : List Nat) : Bool := addressesIncrease offsets

example : addressesIncrease [0, 4, 8] = true := by decide
example : addressesIncrease [0, 8, 4] = false := by decide
/-- `char c; int i;` with `i` at offset 4: padding after `c`. -/
example : adjacentWithPadding [0, 4] = true := by decide

/-- A member of zero size (e.g. `[[no_unique_address]]`) is not constrained
by the ordering rule. -/
def memberSubjectToOrderRule (m : DataMember) : Bool := !m.zeroSize && !m.variant

end CppStd.Classes.Part01

import CppStd.Classes.Part02.Model

/-!
# [class.static] Static members
-/

namespace CppStd.Classes.Part02

/-! ## [class.static.general] General -/

/-- An expression that refers to a member ([expr.ref], [expr.prim.id.qual]). -/
inductive MemberRef where
  /-- The `qualified-id` `C::s` ([expr.prim.id.qual]). -/
  | qualified (cls : ClassId) (name : String)
  /-- Class member access `E.s` or `E->s` ([expr.ref]). -/
  | memberAccess (objectExpression : String) (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- [class.static.general]/1: whether referring to the member evaluates an
object expression. Only the member access syntax does. -/
def MemberRef.evaluatesObjectExpression : MemberRef → Bool
  | .qualified _ _ => false
  | .memberAccess _ _ => true

/-- [class.static.general]/1: the two ways of referring to a static member
`s` of class `X`: the `qualified-id` `X::s` (no object necessary) and the
class member access syntax (the object expression is evaluated). -/
def MemberRef.refersToStaticMember (r : MemberRef) (X : ClassId) (s : String) : Bool :=
  match r with
  | .qualified c n => c == X && n == s
  | .memberAccess _ n => n == s

/-- `process::reschedule();` refers to the static member without an object. -/
example : (MemberRef.qualified ⟨1⟩ "reschedule").refersToStaticMember ⟨1⟩ "reschedule" := by decide
example : !(MemberRef.qualified ⟨1⟩ "reschedule").evaluatesObjectExpression := by decide

/-- `g().reschedule();` refers to the same member and `g()` is called. -/
example : (MemberRef.memberAccess "g()" "reschedule").refersToStaticMember ⟨1⟩ "reschedule" := by decide
example : (MemberRef.memberAccess "g()" "reschedule").evaluatesObjectExpression := by decide

/-- The `qualified-id` form never evaluates an object expression. -/
theorem MemberRef.not_evaluates_of_qualified (c : ClassId) (n : String) :
    !(MemberRef.qualified c n).evaluatesObjectExpression := by simp [MemberRef.evaluatesObjectExpression]

/-! ### Access control and the `static` specifier ([class.static.general]/2) -/

/-- The relation of the context of a reference to the class owning a member
([class.access]). -/
inductive AccessContext where
  /-- A reference from a member or friend of the owning class. -/
  | sameClass
  /-- A reference from a member of a class derived from the owning class. -/
  | derived
  /-- Any other context. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The usual member access rules ([class.access.spec]/1): `public` members
are accessible everywhere, `protected` members in the owning class and in
derived classes, `private` members only in the owning class (friends are
taken to be part of the owning class here). -/
def Access.accessibleFrom : Access → AccessContext → Bool
  | .pub, _ => true
  | .prot, .sameClass | .prot, .derived => true
  | .prot, .other => false
  | .priv, .sameClass => true
  | .priv, .derived | .priv, .other => false

/-- [class.static.general]/2: static members obey the usual class member
access rules. -/
def staticMemberAccessible (m : ClassMember) (ctx : AccessContext) : Bool :=
  m.access.accessibleFrom ctx

/-- The rule for a static member is the rule for any member. -/
theorem staticMemberAccessible_eq (m : ClassMember) (ctx : AccessContext) :
    staticMemberAccessible m ctx = m.access.accessibleFrom ctx := rfl

/-- A private static member is not accessible from an unrelated context. -/
example : !staticMemberAccessible { name := "s", kind := .staticData, access := .priv } .other := by decide
/-- A public static member is. -/
example : staticMemberAccessible { name := "reschedule", kind := .staticFunction } .other := by decide

/-- Where a declaration appears ([class.static.general]/2). -/
inductive DeclContext where
  /-- Within the `member-specification` of a class definition. -/
  | memberSpec
  /-- At namespace scope. -/
  | namespaceScope
  /-- At block scope. -/
  | blockScope
  deriving Repr, DecidableEq, Inhabited

/-- [class.static.general]/2: the `static` specifier may only be used in member
declarations that appear within the `member-specification` of the class
definition. -/
def staticSpecifierAllowed : DeclContext → Bool
  | .memberSpec => true
  | .namespaceScope | .blockScope => false

/-- It cannot be specified in member declarations at namespace scope. -/
theorem staticSpecifier_not_allowed_at_namespace_scope : !staticSpecifierAllowed .namespaceScope := by
  simp [staticSpecifierAllowed]

/-- Nor at block scope. -/
theorem staticSpecifier_not_allowed_at_block_scope : !staticSpecifierAllowed .blockScope := by
  simp [staticSpecifierAllowed]

/-- [class.static.general]/2: well-formedness of a declaration with a `static`
specifier. -/
def StaticDeclaration.wellFormed (ctx : DeclContext) (hasStaticSpecifier : Bool) : Prop :=
  hasStaticSpecifier → staticSpecifierAllowed ctx = true

/-- Any declaration without `static` is fine. -/
theorem StaticDeclaration.wellFormed_of_no_static (ctx : DeclContext) :
    StaticDeclaration.wellFormed ctx false := by simp [StaticDeclaration.wellFormed]

/-- A declaration with `static` is well-formed exactly in a member-specification. -/
theorem StaticDeclaration.wellFormed_iff (ctx : DeclContext) :
    StaticDeclaration.wellFormed ctx true ↔ ctx = .memberSpec := by
  simp only [StaticDeclaration.wellFormed, staticSpecifierAllowed]
  cases ctx <;> simp

/-! ## [class.static.mfct] Static member functions -/

/-- The context of a function definition. -/
inductive DefinitionSite where
  /-- Inside the class definition. -/
  | inClass
  /-- Outside the class definition, qualified with the class name. -/
  | outOfLine
  /-- A context that is neither. -/
  | elsewhere
  deriving Repr, DecidableEq, Inhabited

/-- [class.static.mfct]/1: the rules of [class.mfct] for member functions
apply to static member functions too: like any member function they may be
defined in the class or outside of it (and are then `inline` only in the
first case), and nowhere else. -/
def MemberRules.mayBeDefinedAt (k : MemberKind) (site : DefinitionSite) : Bool :=
  (k == .function || k == .staticFunction) && (site == .inClass || site == .outOfLine)

/-- [class.mfct]/1, /4: a member function defined in its class is an inline
member function; one defined outside is not (unless declared `inline`). -/
def MemberRules.isInlineByDefinitionSite (k : MemberKind) (site : DefinitionSite) : Bool :=
  mayBeDefinedAt k site && site == .inClass

/-- Static and non-static member functions obey the same definition-site rules. -/
theorem MemberRules.mayBeDefinedAt_static_eq_nonStatic (site : DefinitionSite) :
    mayBeDefinedAt .staticFunction site = mayBeDefinedAt .function site := by
  simp [mayBeDefinedAt]

/-- [class.static.mfct]/2: a member function has an implicit object parameter
(a `this` pointer, [expr.prim.this]) exactly if it is non-static. -/
def MemberRules.hasThisPointer (k : MemberKind) : Bool := k == .function

/-- A static member function does not have a `this` pointer. -/
theorem MemberRules.static_has_no_this : !hasThisPointer .staticFunction := by simp [hasThisPointer]

/-- [class.static.mfct]/2: a static member function cannot be qualified with
`const`, `volatile` or `virtual`. -/
def MemberRules.staticMemberFunctionWellFormed (k : MemberKind) (cv : CV) (isVirtual : Bool) : Prop :=
  k ≠ .staticFunction ∨ (¬cv.const ∧ ¬cv.volatile ∧ ¬isVirtual)

instance instDecidableStatic1 (k : MemberKind) (cv : CV) (v : Bool) : Decidable (MemberRules.staticMemberFunctionWellFormed k cv v) := by
  unfold MemberRules.staticMemberFunctionWellFormed; infer_instance

/-- A static member function may not be `const`. -/
example : ¬MemberRules.staticMemberFunctionWellFormed .staticFunction CV.c false := by decide

/-- A static member function may not be `virtual`. -/
example : ¬MemberRules.staticMemberFunctionWellFormed .staticFunction CV.none true := by decide

/-- An unqualified, non-virtual static member function is fine. -/
example : MemberRules.staticMemberFunctionWellFormed .staticFunction CV.none false := by decide

/-- A non-static member function may be `const` and `virtual`. -/
example : MemberRules.staticMemberFunctionWellFormed .function CV.cv true := by decide

/-- A non-virtual, unqualified member of any other kind is fine too. -/
example : MemberRules.staticMemberFunctionWellFormed .staticData CV.none false := by decide

/-! ## [class.static.data] Static data members -/

/-- [class.static.data]/1: how many copies of a static data member exist. -/
inductive CopyMode where
  /-- Declared `thread_local`: one copy per thread. -/
  | perThread
  /-- Otherwise: one copy shared by all objects of the class. -/
  | shared
  deriving Repr, DecidableEq, Inhabited

/-- [class.static.data]/1: a static data member is not part of the subobjects
of a class; the number of copies depends only on `thread_local` and on the
number of threads, never on the number of objects. -/
def StaticData.copyMode (isThreadLocal : Bool) : CopyMode :=
  if isThreadLocal then .perThread else .shared

/-- Number of copies of a static data member in a program with `objects`
objects of the class and `threads` threads. -/
def StaticData.copies (isThreadLocal : Bool) (objects threads : Nat) : Nat :=
  match StaticData.copyMode isThreadLocal with
  | .perThread => threads
  | .shared => 1

/-- The number of copies never depends on the number of objects. -/
theorem StaticData.copies_independent_of_objects (isThreadLocal : Bool) (o1 o2 threads : Nat) :
    StaticData.copies isThreadLocal o1 threads = StaticData.copies isThreadLocal o2 threads := by
  simp [StaticData.copies, StaticData.copyMode]

/-- A static data member is not a subobject of any object of the class. -/
def StaticData.isSubobjectOfInstance (m : ClassMember) : Bool :=
  m.kind == .data

/-- A static data member is not part of the subobjects. -/
example : !StaticData.isSubobjectOfInstance { name := "running", kind := .staticData } := by decide

/-- [class.static.data]/2: is a class unnamed ([class.pre]), local
([class.local]/1), or a (possibly indirectly) nested class of such a class?
`fuel` bounds the chain of enclosing classes. -/
def ClassTable.inUnnamedOrLocalChain (ct : ClassTable) : Nat → ClassId → Bool
  | 0, _ => false
  | n + 1, c =>
      match ct.find? c with
      | none => false
      | some k =>
        k.isUnnamed || k.inBlockScope ||
          match k.enclosing with
          | none => false
          | some e => ct.inUnnamedOrLocalChain n e

/-- [class.static.data]/2: a static data member shall not be `mutable`, and
shall not be a direct member of an unnamed or local class or of a nested
class thereof (decision procedure). -/
def StaticData.declarationOk (ct : ClassTable) (m : ClassMember) (owner : ClassId) : Bool :=
  m.kind != .staticData || (!m.isMutable && !ct.inUnnamedOrLocalChain ct.classes.length owner)

/-- [class.static.data]/2, as a proposition. -/
def StaticData.declarationWellFormed (ct : ClassTable) (m : ClassMember) (owner : ClassId) : Prop :=
  m.kind ≠ .staticData ∨ (¬m.isMutable ∧ ¬ct.inUnnamedOrLocalChain ct.classes.length owner)

theorem StaticData.declarationWellFormed_iff (ct : ClassTable) (m : ClassMember) (owner : ClassId) :
    StaticData.declarationOk ct m owner = true ↔ StaticData.declarationWellFormed ct m owner := by
  simp only [StaticData.declarationOk, StaticData.declarationWellFormed, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  cases h : ct.inUnnamedOrLocalChain ct.classes.length owner <;> simp [h]

instance instDecidableStatic2 (ct : ClassTable) (m : ClassMember) (owner : ClassId) : Decidable (StaticData.declarationWellFormed ct m owner) :=
  decidable_of_iff _ (StaticData.declarationWellFormed_iff ct m owner)

/-- An `int` static data member of an ordinary class is well-formed. -/
example : StaticData.declarationWellFormed ⟨[]⟩ { name := "s", kind := .staticData } ⟨0⟩ := by decide

/-- A `mutable` static data member is not. -/
example : ¬StaticData.declarationWellFormed ⟨[]⟩ { name := "s", kind := .staticData, isMutable := true } ⟨0⟩ := by
  decide

/-- A static data member of an unnamed class is not. -/
example : ¬StaticData.declarationWellFormed ⟨[{ id := ⟨0⟩, isUnnamed := true }]⟩
    { name := "s", kind := .staticData } ⟨0⟩ := by decide

/-- A static data member of a nested class of a local class is not. -/
example : ¬StaticData.declarationWellFormed
    ⟨[{ id := ⟨0⟩, inBlockScope := true }, { id := ⟨1⟩, enclosing := some ⟨0⟩ }]⟩
    { name := "s", kind := .staticData } ⟨1⟩ := by decide

/-- [class.static.data]/3, /4: the declaration of a static data member. -/
structure StaticDataDecl where
  /-- Declared with the `inline` specifier. -/
  isInline : Bool := false
  isConstexpr : Bool := false
  isVolatile : Bool := false
  isConst : Bool := false
  isThreadLocal : Bool := false
  /-- Type of the member. -/
  ty : QualType := .unqual (.fundamental .void)
  /-- Whether the type is complete at the declaration. -/
  typeIsComplete : Bool := true
  /-- The declaration appears in the class definition. -/
  inClass : Bool := true
  /-- A `brace-or-equal-initializer` is present in the class. -/
  hasInitializerInClass : Bool := false
  /-- Every `initializer-clause` that is an `assignment-expression` is a
  constant expression ([expr.const.const]). -/
  initializerIsConstant : Bool := false
  /-- The member is odr-used in the program ([term.odr.use]). -/
  isOdrUsed : Bool := false
  /-- A definition at namespace scope exists. -/
  nsDefined : Bool := false
  /-- The namespace-scope definition contains an initializer. -/
  nsDefinitionHasInitializer : Bool := false
  /-- A namespace-scope redeclaration of a `constexpr` member. -/
  constexprRedeclared : Bool := false
  deriving Inhabited

/-- [class.static.data]/3: the declaration of a non-inline static data member
in its class definition is not a definition; an inline static data member's
declaration is a definition. -/
def StaticDataDecl.isDefinition (d : StaticDataDecl) : Bool := !d.inClass || d.isInline

/-- [class.static.data]/3: such a declaration may be of an incomplete type
other than cv `void`; a definition needs a complete type. -/
def StaticDataDecl.typeAllowed (d : StaticDataDecl) : Bool :=
  if d.isDefinition then d.typeIsComplete
  else !(d.ty.ty.isVoid && d.ty.cv.const)

/-- `static process* running;` may be of pointer-to-incomplete type. -/
def sdIncompletePtr : StaticDataDecl :=
  { ty := .unqual (.pointer (.unqual (.class_ ⟨1⟩))), typeIsComplete := false }

/-- A member of type `const void`. -/
def sdConstVoid : StaticDataDecl := { ty := .mk CV.c (.fundamental .void) }

/-- [class.static.data]/3 (note): the `initializer` in the definition of a
static data member is in the scope of its class ([basic.scope.class]): a
name in it resolves to a member of the class when the class declares that
name, before looking in the enclosing scope. -/
def resolveInMemberInitializer (owner : ClassId) (classMembers : List String) (name : String) :
    Option ClassId × String :=
  if classMembers.contains name then (some owner, name) else (none, name)

/-- `process* process::run_chain = running;`: `running` is `process::running`. -/
example : resolveInMemberInitializer ⟨1⟩ ["run_chain", "running"] "running" = (some ⟨1⟩, "running") := by
  decide

/-- A name not declared in the class is looked up in the enclosing scope. -/
example : resolveInMemberInitializer ⟨1⟩ ["run_chain", "running"] "get_main" = (none, "get_main") := by
  decide

/-- A namespace-scope definition of an incomplete type. -/
def sdIncompleteDef : StaticDataDecl := { ty := .unqual (.class_ ⟨1⟩), typeIsComplete := false, inClass := false }

example : sdIncompletePtr.typeAllowed := by decide
example : !sdConstVoid.typeAllowed := by decide
example : !sdIncompleteDef.typeAllowed := by decide

example : resolveInMemberInitializer ⟨1⟩ ["run_chain", "running"] "running" = (some ⟨1⟩, "running") := by
  decide

/-- A name not declared in the class is looked up in the enclosing scope. -/
example : resolveInMemberInitializer ⟨1⟩ ["run_chain", "running"] "get_main" = (none, "get_main") := by
  decide

/-- [class.static.data]/4: which static data members may be declared with a
`brace-or-equal-initializer`: a non-volatile non-inline `const` member of
integral or enumeration type whose `initializer-clause`s that are
`assignment-expression`s are constant expressions; an inline static data
member (whose declaration is a definition). -/
def StaticDataDecl.inClassInitializerAllowed (d : StaticDataDecl) : Bool :=
  (!d.isVolatile && !d.isInline && d.isConst && (d.ty.ty.isIntegral || d.ty.ty.isEnum) && d.initializerIsConstant) ||
    d.isInline

/-- The predicate is exactly the disjunction of the two cases of the draft. -/
theorem StaticDataDecl.inClassInitializerAllowed_iff (d : StaticDataDecl) :
    d.inClassInitializerAllowed = true ↔
      (¬d.isVolatile ∧ ¬d.isInline ∧ d.isConst ∧ (d.ty.ty.isIntegral = true ∨ d.ty.ty.isEnum = true) ∧
        d.initializerIsConstant) ∨ d.isInline := by
  simp only [StaticDataDecl.inClassInitializerAllowed, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true']
  cases h : d.isInline <;> simp [h, and_assoc]

/-- [class.static.data]/4: well-formedness of a static data member's
declaration and (namespace-scope) definition. -/
def StaticDataDecl.wellFormed (d : StaticDataDecl) : Prop :=
  (d.hasInitializerInClass → d.inClassInitializerAllowed) ∧
    (d.isOdrUsed ∧ ¬d.isInline → d.nsDefined ∧ ¬d.nsDefinitionHasInitializer) ∧
    (d.isConstexpr ∧ d.hasInitializerInClass → d.constexprRedeclared → ¬d.nsDefinitionHasInitializer)

instance instDecidableStatic3 (d : StaticDataDecl) : Decidable d.wellFormed := by
  unfold StaticDataDecl.wellFormed; infer_instance

/-- A `const int` with a constant initializer, odr-used, not defined at namespace scope. -/
def sdConstIntNoDef : StaticDataDecl :=
  { isConst := true, ty := .unqual (.fundamental .int), hasInitializerInClass := true,
    initializerIsConstant := true, isOdrUsed := true }

/-- The same member, defined at namespace scope without an initializer. -/
def sdConstIntDefined : StaticDataDecl := { sdConstIntNoDef with nsDefined := true }

/-- The same member, defined at namespace scope with an initializer. -/
def sdConstIntDefinedWithInit : StaticDataDecl := { sdConstIntDefined with nsDefinitionHasInitializer := true }

/-- An inline static data member with an initializer. -/
def sdInline : StaticDataDecl := { isInline := true, hasInitializerInClass := true }

/-- A non-const, non-inline static data member with an initializer. -/
def sdPlainWithInit : StaticDataDecl := { hasInitializerInClass := true, isOdrUsed := true, nsDefined := true }

/-- A `volatile const int` member with an initializer. -/
def sdVolatileConstInt : StaticDataDecl :=
  { isConst := true, isVolatile := true, ty := .unqual (.fundamental .int), hasInitializerInClass := true,
    initializerIsConstant := true }

/-- A `const int` member whose initializer-clause is not a constant expression. -/
def sdConstIntNonConstInit : StaticDataDecl :=
  { isConst := true, ty := .unqual (.fundamental .int), hasInitializerInClass := true }

/-- A `constexpr` member redeclared at namespace scope with no initializer. -/
def sdConstexprRedeclared : StaticDataDecl :=
  { isConstexpr := true, isInline := true, hasInitializerInClass := true, isOdrUsed := true, nsDefined := true,
    constexprRedeclared := true }

/-- [class.static.data]/4: the member shall still be defined in namespace
scope if it is odr-used. -/
example : ¬sdConstIntNoDef.wellFormed := by decide

/-- That definition shall not contain an initializer. -/
example : sdConstIntDefined.wellFormed := by decide
example : ¬sdConstIntDefinedWithInit.wellFormed := by decide

/-- The declaration of an inline static data member (a definition) may
specify a `brace-or-equal-initializer`. -/
example : sdInline.wellFormed := by decide

/-- Declarations of other static data members shall not specify a
`brace-or-equal-initializer`. -/
example : ¬sdPlainWithInit.wellFormed := by decide
example : ¬sdVolatileConstInt.wellFormed := by decide
example : ¬sdConstIntNonConstInit.wellFormed := by decide

/-- A `constexpr` member may be redeclared in namespace scope with no
initializer (deprecated, [depr.static.constexpr]). -/
example : sdConstexprRedeclared.wellFormed := by decide

/-- [class.static.data]/5 (note): in a valid program there is exactly one
definition of a static data member that is odr-used. -/
def StaticDataDecl.validDefinitions (ds : List StaticDataDecl) : Prop :=
  ∀ d ∈ ds, d.isOdrUsed → (ds.filter (fun e => e.isDefinition)).length = 1

/-- [class.static.data]/6 (note): static data members of a class in namespace
scope have the linkage of the name of the class ([basic.link]). -/
def StaticDataDecl.linkageOf (classLinkage : Linkage) (ownerInNamespaceScope : Bool) : Linkage :=
  if ownerInNamespaceScope then classLinkage else .none

/-- The linkage of the member is that of the class. -/
theorem StaticDataDecl.linkageOf_namespace (l : Linkage) :
    StaticDataDecl.linkageOf l true = l := by simp [StaticDataDecl.linkageOf]

/-- `process::run_chain` has external linkage as `process` does. -/
example : StaticDataDecl.linkageOf .external true = .external := by rfl

end CppStd.Classes.Part02

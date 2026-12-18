import CppStd.Declarations.Part05.Syntax

/-!
# [dcl.attr.grammar]/7–8 and the per-attribute syntactic rules

Which entity or statement an attribute-specifier-seq appertains to, which
attributes and alignment-specifiers may apply to it, the form of each standard
attribute's attribute-argument-clause, non-standard and reserved
attribute-tokens. The rules come from [dcl.attr.grammar]/7–8, [dcl.align]/1,
and the first paragraphs of [dcl.attr.assume] … [dcl.attr.annotation].
-/

namespace CppStd.Declarations.Part05

open CppStd

/-! ## Combining conformance verdicts -/

/-- The worse of two translation-time verdicts ([intro.compliance.general]):
a diagnosable violation dominates, then "no diagnostic required". -/
def worst : Conformance → Conformance → Conformance
  | .illFormed, _ => .illFormed
  | _, .illFormed => .illFormed
  | .illFormedNDR, _ => .illFormedNDR
  | _, .illFormedNDR => .illFormedNDR
  | .wellFormed, .wellFormed => .wellFormed

/-- The worst verdict of a list of checks. -/
def worstOf (l : List Conformance) : Conformance := l.foldr worst .wellFormed

theorem worst_eq_wellFormed {a b : Conformance} :
    worst a b = .wellFormed ↔ a = .wellFormed ∧ b = .wellFormed := by
  cases a <;> cases b <;> simp [worst]

/-- A list of checks is well-formed exactly when each check is. -/
theorem worstOf_eq_wellFormed {l : List Conformance} :
    worstOf l = .wellFormed ↔ ∀ c ∈ l, c = .wellFormed := by
  induction l with
  | nil => simp [worstOf]
  | cons x xs ih =>
    have : worstOf (x :: xs) = worst x (worstOf xs) := rfl
    rw [this, worst_eq_wellFormed, ih]
    simp

/-! ## What an attribute-specifier-seq appertains to -/

/-- Kinds of label ([stmt.label]). -/
inductive LabelKind where
  | identifier | case | default
  deriving Repr, DecidableEq

/-- Kinds of statement that take an attribute-specifier-seq ([stmt.pre]); a
null statement is an expression-statement without expression ([stmt.expr]). -/
inductive StatementKind where
  | null | expression | compound | selection | iteration | expansion | jump
  | assertion | tryBlock
  deriving Repr, DecidableEq

/-- [dcl.attr.grammar]/7: the entity or statement to which an
attribute-specifier-seq appertains, "identified by the syntactic context
where it appears" ([stmt], [dcl], [dcl.decl]); the distinctions are those the
rules of [dcl.align] and [dcl.attr.assume] … [dcl.attr.annotation] draw. -/
inductive Target where
  /-- Declaration of a class (class-head or elaborated-type-specifier). -/
  | class_
  | enumeration
  | typeAlias
  /-- A variable other than a function parameter, static data member or
  exception-declaration: whether it is a block variable ([basic.scope.block]),
  its storage duration, and whether the declaration is a definition. -/
  | variable_ (block : Bool) (sd : StorageDuration) (isDefinition : Bool)
  | staticDataMember
  /-- A parameter-declaration; `ofFunctionDeclaration` when it is in the
  function declarator of a function declaration ([dcl.fct]). -/
  | functionParameter (ofFunctionDeclaration : Bool)
  /-- The exception-declaration of a handler ([except.handle]). -/
  | exceptionDeclaration
  /-- A structured binding declaration ([dcl.struct.bind]), which introduces a variable. -/
  | structuredBindingDeclaration
  /-- One structured binding (`sb-identifier`). -/
  | structuredBinding
  /-- Result binding of a postcondition assertion ([dcl.contract.res]). -/
  | resultBinding
  | nonStaticDataMember (bitField : Bool)
  | function
  /-- The function call operator (template) of a lambda ([expr.prim.lambda]). -/
  | lambdaCallOperator
  | namespace_
  | enumerator
  | concept_
  | templateSpecialization
  | label (k : LabelKind)
  | statement (k : StatementKind)
  | baseSpecifier
  /-- A type (attribute-specifier-seq after a decl-specifier-seq or in a
  declarator), a contract assertion, a translation unit construct, …:
  contexts to which no rule of this unit lets a standard attribute apply. -/
  | other
  deriving Repr, DecidableEq

namespace Target

/-- Variables ([basic.pre]): declared objects and references other than
non-static data members; function parameters and exception-declarations
declare variables. -/
def isVariable : Target → Bool
  | variable_ .. | staticDataMember | functionParameter _ | exceptionDeclaration
  | structuredBindingDeclaration => true
  | _ => false

/-- Functions; a lambda's call operator is a function ([expr.prim.closure]). -/
def isFunction : Target → Bool
  | function | lambdaCallOperator => true
  | _ => false

end Target

/-- [dcl.align]/1: an alignment-specifier "may be applied to a variable or to
a class data member, but it shall not be applied to a bit-field, a function
parameter, or an exception-declaration"; it "may also be applied to the
declaration of a class". -/
def alignasAppliesTo : Target → Bool
  | .functionParameter _ | .exceptionDeclaration => false
  | .nonStaticDataMember bitField => !bitField
  | .class_ => true
  | t => t.isVariable

/-- [dcl.align]/1: "An alignment-specifier with an ellipsis is a pack
expansion" ([temp.variadic]). -/
def AlignmentSpecifier.isPackExpansion {T E : Type} (a : AlignmentSpecifier T E) : Bool :=
  a.ellipsis

/- [dcl.align]/8, example: `alignas(double) void f();` — error: alignment
applied to function; `alignas(double) unsigned char c[sizeof(double)];` — OK. -/
#guard !alignasAppliesTo .function
#guard alignasAppliesTo (.variable_ false .static true)
#guard alignasAppliesTo .staticDataMember && alignasAppliesTo (.nonStaticDataMember false)
#guard !alignasAppliesTo (.nonStaticDataMember true)
#guard !alignasAppliesTo .enumeration

/-! ## The attributes specified in [dcl.attr] -/

/-- The attribute-tokens specified in [dcl.attr]: [dcl.attr.assume],
[dcl.attr.deprecated], [dcl.attr.fallthrough], [dcl.attr.indet],
[dcl.attr.likelihood], [dcl.attr.unused], [dcl.attr.nodiscard],
[dcl.attr.noreturn], [dcl.attr.nouniqueaddr]. -/
inductive StdAttr where
  | assume | deprecated | fallthrough | indeterminate | likely | unlikely
  | maybeUnused | nodiscard | noreturn | noUniqueAddress
  deriving Repr, DecidableEq

/-- All standard attributes. -/
def StdAttr.all : List StdAttr :=
  [.assume, .deprecated, .fallthrough, .indeterminate, .likely, .unlikely,
   .maybeUnused, .nodiscard, .noreturn, .noUniqueAddress]

theorem StdAttr.mem_all (a : StdAttr) : a ∈ StdAttr.all := by cases a <;> decide

/-- The identifier of each standard attribute-token (paragraph 1 of each subclause). -/
def StdAttr.name : StdAttr → String
  | .assume => "assume" | .deprecated => "deprecated" | .fallthrough => "fallthrough"
  | .indeterminate => "indeterminate" | .likely => "likely" | .unlikely => "unlikely"
  | .maybeUnused => "maybe_unused" | .nodiscard => "nodiscard" | .noreturn => "noreturn"
  | .noUniqueAddress => "no_unique_address"

#guard (StdAttr.all.map StdAttr.name).eraseDups.length == 10
#guard StdAttr.all.all fun a => isAsciiId a.name

/-- The standard attribute denoted by an attribute-token: the standard
attributes are not attribute-scoped-tokens. -/
def StdAttr.ofToken (t : AttributeToken) : Option StdAttr :=
  if t.isScoped then none else StdAttr.all.find? (·.name == t.name)

#guard StdAttr.all.all fun a => StdAttr.ofToken ⟨none, a.name⟩ == some a
#guard StdAttr.ofToken ⟨some "gnu", "noreturn"⟩ == none
#guard StdAttr.ofToken ⟨none, "carries_dependency"⟩ == none

/-- Requirement on the attribute-argument-clause of a standard attribute. -/
inductive ArgRequirement where
  /-- "No attribute-argument-clause shall be present." -/
  | absent
  /-- "An attribute-argument-clause may be present and, if present, it shall
  have the form `( unevaluated-string )`." -/
  | optionalUnevaluatedString
  /-- "An attribute-argument-clause shall be present and shall have the form
  `( conditional-expression )`." -/
  | conditionalExpression
  deriving Repr, DecidableEq

/-- Recognizers for the two forms an attribute-argument-clause of a standard
attribute can be required to have; the forms are owned by [lex.string.uneval]
(`unevaluated-string`) and [expr.cond] (`conditional-expression`). -/
structure ArgSyntax where
  isUnevaluatedString : List Tok → Bool
  isConditionalExpression : List Tok → Bool

/-- Whether an (optional) attribute-argument-clause meets a requirement. -/
def ArgRequirement.satisfied (S : ArgSyntax) : ArgRequirement → Option (List Tok) → Bool
  | .absent, args => args.isNone
  | .optionalUnevaluatedString, none => true
  | .optionalUnevaluatedString, some ts => S.isUnevaluatedString ts
  | .conditionalExpression, none => false
  | .conditionalExpression, some ts => S.isConditionalExpression ts

/-- The attribute-argument-clause rule of each standard attribute:
[dcl.attr.assume]/1, [dcl.attr.deprecated]/1, [dcl.attr.fallthrough]/1,
[dcl.attr.indet]/1, [dcl.attr.likelihood]/1, [dcl.attr.unused]/1,
[dcl.attr.nodiscard]/1, [dcl.attr.noreturn]/1, [dcl.attr.nouniqueaddr]/1. -/
def StdAttr.argRequirement : StdAttr → ArgRequirement
  | .assume => .conditionalExpression
  | .deprecated | .nodiscard => .optionalUnevaluatedString
  | .fallthrough | .indeterminate | .likely | .unlikely | .maybeUnused | .noreturn
  | .noUniqueAddress => .absent

/-- To what each standard attribute may be applied.
* [dcl.attr.assume]/1: a null statement.
* [dcl.attr.deprecated]/2: "the declaration of a class, a type alias, a
  variable, a non-static data member, a function, a namespace, an
  enumeration, an enumerator, a concept, or a template specialization".
* [dcl.attr.fallthrough]/1: a null statement.
* [dcl.attr.indet]/1: "the definition of a block variable with automatic
  storage duration or … a parameter-declaration of a function declaration".
* [dcl.attr.likelihood]/1: "labels or statements".
* [dcl.attr.unused]/2: "the declaration of a class, type alias, variable
  (including a structured binding declaration), structured binding, result
  binding, non-static data member, function, enumeration, or enumerator, or …
  an identifier label".
* [dcl.attr.nodiscard]/1: "a function or a lambda call operator or … the
  declaration of a class or enumeration".
* [dcl.attr.noreturn]/1: "a function or a lambda call operator".
* [dcl.attr.nouniqueaddr]/1: "a non-static data member other than a
  bit-field". -/
def StdAttr.appliesTo : StdAttr → Target → Bool
  | .assume, t => t == .statement .null
  | .deprecated, t =>
    t == .class_ || t == .typeAlias || t.isVariable ||
    (match t with | .nonStaticDataMember _ => true | _ => false) ||
    t.isFunction || t == .namespace_ || t == .enumeration || t == .enumerator ||
    t == .concept_ || t == .templateSpecialization
  | .fallthrough, t => t == .statement .null
  | .indeterminate, t =>
    t == .variable_ true .automatic true || t == .functionParameter true
  | .likely, t | .unlikely, t =>
    (match t with | .label _ | .statement _ => true | _ => false)
  | .maybeUnused, t =>
    t == .class_ || t == .typeAlias || t.isVariable || t == .structuredBinding ||
    t == .resultBinding ||
    (match t with | .nonStaticDataMember _ => true | _ => false) ||
    t.isFunction || t == .enumeration || t == .enumerator || t == .label .identifier
  | .nodiscard, t => t.isFunction || t == .class_ || t == .enumeration
  | .noreturn, t => t.isFunction
  | .noUniqueAddress, t => t == .nonStaticDataMember false

/-- [dcl.attr.grammar]/4: "an ellipsis may appear only if that attribute's
specification permits it" — no attribute specified in [dcl.attr] permits it. -/
def StdAttr.permitsEllipsis (_ : StdAttr) : Bool := false

/-- The rules of paragraph 1 (and 2) of [dcl.attr.assume] …
[dcl.attr.nouniqueaddr] as one table: token, argument-clause rule, and
whether the attribute may be applied to statements, labels, or declarations. -/
def standardAttributeTable : List (String × ArgRequirement × Bool × Bool × Bool) :=
  StdAttr.all.map fun a =>
    (a.name, a.argRequirement,
     a.appliesTo (.statement .null),
     a.appliesTo (.label .identifier),
     a.appliesTo .function || a.appliesTo (.nonStaticDataMember false) ||
       a.appliesTo (.functionParameter true))

#guard standardAttributeTable ==
  [("assume",            .conditionalExpression,     true,  false, false),
   ("deprecated",        .optionalUnevaluatedString, false, false, true),
   ("fallthrough",       .absent,                    true,  false, false),
   ("indeterminate",     .absent,                    false, false, true),
   ("likely",            .absent,                    true,  true,  false),
   ("unlikely",          .absent,                    true,  true,  false),
   ("maybe_unused",      .absent,                    false, true,  true),
   ("nodiscard",         .optionalUnevaluatedString, false, false, true),
   ("noreturn",          .absent,                    false, false, true),
   ("no_unique_address", .absent,                    false, false, true)]

/-! ## [dcl.attr.grammar]/8: non-standard and reserved attribute-tokens -/

/-- [dcl.attr.grammar]/8: an attribute-token "specified in this document". -/
def isStandardToken (t : AttributeToken) : Bool := (StdAttr.ofToken t).isSome

/-- `std` followed by zero or more digits. -/
def isStdDigits (s : String) : Bool :=
  match s.toList with
  | 's' :: 't' :: 'd' :: ds => ds.all Char.isDigit
  | _ => false

/-- [dcl.attr.grammar]/8: "An attribute-token is reserved for future
standardization if it is not an attribute-scoped-token and is not specified
in this document, or it is an attribute-scoped-token and its
attribute-namespace is `std` followed by zero or more digits." -/
def isReservedToken (t : AttributeToken) : Bool :=
  match t.ns with
  | none => !isStandardToken t
  | some n => isStdDigits n

#guard isReservedToken ⟨none, "frobnicate"⟩
#guard !isReservedToken ⟨none, "noreturn"⟩
#guard isReservedToken ⟨some "std", "x"⟩ && isReservedToken ⟨some "std26", "x"⟩
#guard !isReservedToken ⟨some "stdx", "x"⟩ && !isReservedToken ⟨some "gnu", "noreturn"⟩

/-- A token is standard, reserved, or scoped in a non-`std` namespace; the
last kind is what implementations "should choose a distinctive name" for. -/
theorem token_trichotomy (t : AttributeToken) :
    isStandardToken t = true ∨ isReservedToken t = true ∨
      (∃ n, t.ns = some n ∧ isStdDigits n = false) := by
  unfold isReservedToken
  cases h : t.ns with
  | none => cases hs : isStandardToken t <;> simp
  | some n => cases hd : isStdDigits n <;> simp

/-- A standard attribute-token is never reserved. -/
theorem not_reserved_of_standard {t : AttributeToken} (h : isStandardToken t = true) :
    isReservedToken t = false := by
  unfold isReservedToken
  cases hn : t.ns with
  | none => simp [h]
  | some n =>
    simp [isStandardToken, StdAttr.ofToken, AttributeToken.isScoped, hn] at h

/-- [dcl.attr.grammar]/8: the implementation's treatment of attribute-tokens
not specified in the draft: "the behavior is implementation-defined; any such
attribute-token that is not recognized by the implementation is ignored." -/
structure AttributeImplementation where
  /-- The non-standard attribute-tokens the implementation recognizes. -/
  recognized : AttributeToken → Bool
  /-- Implementation-defined: whether a recognized non-standard attribute
  (with its argument clause and ellipsis) is accepted on a target. -/
  accepts : Attribute → Target → Bool
  /-- [dcl.attr.grammar]/8: "Each implementation should choose a distinctive
  name for the attribute-namespace in an attribute-scoped-token": the
  namespaces the implementation uses for its own attributes. -/
  vendorNamespaces : List String

/-- [dcl.attr.grammar]/8, recommendation on vendor namespaces, together with
the reservation: an implementation's own attribute namespaces are not `std`
followed by digits. -/
def AttributeImplementation.distinctiveNamespaces (I : AttributeImplementation) : Prop :=
  ∀ n ∈ I.vendorNamespaces, isStdDigits n = false

instance (I : AttributeImplementation) : Decidable I.distinctiveNamespaces :=
  inferInstanceAs (Decidable (∀ n ∈ I.vendorNamespaces, _))

/-- [dcl.attr.grammar]/8: classification of the behavior of an attribute:
defined by the draft for standard attributes, implementation-defined
otherwise. -/
def attributeBehavior (t : AttributeToken) : BehaviorClass :=
  if isStandardToken t then .defined else .implementationDefined

/-- [dcl.attr.grammar]/8: the attributes that remain after the unrecognized
non-standard ones are ignored. -/
def retainedAttributes (I : AttributeImplementation) (as : List Attribute) : List Attribute :=
  as.filter fun a => isStandardToken a.token || I.recognized a.token

/-- Standard attributes are never ignored. -/
theorem mem_retained_of_standard (I : AttributeImplementation) {as : List Attribute}
    {a : Attribute} (ha : a ∈ as) (hs : isStandardToken a.token = true) :
    a ∈ retainedAttributes I as := by
  simp [retainedAttributes, ha, hs]

/-- Ignoring is idempotent. -/
theorem retainedAttributes_idem (I : AttributeImplementation) (as : List Attribute) :
    retainedAttributes I (retainedAttributes I as) = retainedAttributes I as := by
  simp [retainedAttributes, List.filter_filter]

/-! ## [dcl.attr.grammar]/7: appertainment -/

/-- Properties of a declaration that the appertainment rules consult. -/
structure DeclProps where
  /-- A friend declaration ([class.friend]). -/
  isFriend : Bool := false
  isDefinition : Bool := true
  /-- Host scope of the declaration ([basic.scope.scope]). -/
  hostScope : Nat := 0
  /-- Target scope of the declaration ([basic.scope.scope]). -/
  targetScope : Nat := 0
  deriving Repr, DecidableEq

/-- [dcl.attr.grammar]/7: the entity or statement an attribute-specifier-seq
appertains to, with the properties of the declaration it appears in. -/
structure Subject where
  target : Target
  /-- The declaration the sequence appears in (ignored for statements and labels). -/
  decl : DeclProps := {}
  /-- For a function parameter declaration in a function declarator of a
  function declaration `D′`: the properties of `D′` ([dcl.attr.annotation]/1). -/
  enclosingFunction : Option DeclProps := none
  /-- For a function parameter: whether its type is `void`. -/
  parameterIsVoid : Bool := false
  deriving Repr, DecidableEq

/-- [dcl.attr.annotation]/1: the declaration `X`: "`D′` if `D` is a function
parameter declaration in a function declarator of a function declaration
`D′`, and `D` otherwise". -/
def Subject.annotationX (s : Subject) : DeclProps :=
  match s.target, s.enclosingFunction with
  | .functionParameter _, some d' => d'
  | _, _ => s.decl

/-- [dcl.attr.annotation]/1: the kinds of thing an annotation may be applied
to: "a base-specifier or … a declaration D of a type, type alias, variable,
function, function parameter of non-void type, namespace, enumerator, or
non-static data member". -/
def annotationKindOK (s : Subject) : Bool :=
  match s.target with
  | .baseSpecifier => true
  | .class_ | .enumeration | .typeAlias => true
  | .functionParameter _ => !s.parameterIsVoid
  | .nonStaticDataMember _ => true
  | .namespace_ | .enumerator => true
  | t => t.isVariable || t.isFunction

/-- [dcl.attr.annotation]/1: an annotation may be applied to the kinds of
`annotationKindOK` "unless the host scope of X differs from its target scope
or X is a non-defining friend declaration". The exclusions speak of the
declaration `D`, so they do not restrict a base-specifier. -/
def annotationAppliesTo (s : Subject) : Bool :=
  annotationKindOK s &&
  (s.target == .baseSpecifier ||
    (s.annotationX.hostScope == s.annotationX.targetScope &&
     !(s.annotationX.isFriend && !s.annotationX.isDefinition)))

/-- [dcl.attr.grammar]/7 with the per-attribute rules: verdict for one
attribute appertaining to a subject. A standard attribute must be allowed on
the target, have an argument clause of the required form, and no ellipsis
([dcl.attr.grammar]/4); a recognized non-standard attribute is subject to
the implementation; an unrecognized one is ignored ([dcl.attr.grammar]/8). -/
def attributeConformance (S : ArgSyntax) (I : AttributeImplementation) (tgt : Target)
    (a : Attribute) : Conformance :=
  match StdAttr.ofToken a.token with
  | some s =>
    if s.appliesTo tgt && s.argRequirement.satisfied S a.args &&
        (!a.ellipsis || s.permitsEllipsis) then .wellFormed
    else .illFormed
  | none =>
    if I.recognized a.token && !I.accepts a tgt then .illFormed else .wellFormed

/-- [dcl.attr.likelihood]/1: "The attribute-token `likely` shall not appear in
an attribute-specifier-seq that contains the attribute-token `unlikely`." -/
def likelihoodConflict (as : List Attribute) : Bool :=
  hasToken as ⟨none, "likely"⟩ && hasToken as ⟨none, "unlikely"⟩

/-- [dcl.attr.grammar]/7: "If an attribute-specifier-seq appertains to a
friend declaration, that declaration shall be a definition." -/
def friendRuleViolated {T E : Type} (seq : AttributeSpecifierSeq T E) (s : Subject) : Bool :=
  !seq.isEmpty && s.decl.isFriend && !s.decl.isDefinition

/-- Verdict for one attribute-specifier appertaining to a subject:
[dcl.attr.grammar]/2 (using-prefix), /7 (each attribute and
alignment-specifier must be allowed to apply), [dcl.align]/1,
[dcl.attr.annotation]/1. -/
def specifierConformance {T E : Type} (S : ArgSyntax) (I : AttributeImplementation)
    (s : Subject) : AttributeSpecifier T E → Conformance
  | .attributes p list =>
    worst (usingPrefixConformance p list)
      (worstOf ((AttributeSpecifier.attributes (T := T) (E := E) p list).attributeList.map
        (attributeConformance S I s.target)))
  | .annotations _ => if annotationAppliesTo s then .wellFormed else .illFormed
  | .alignment _ => if alignasAppliesTo s.target then .wellFormed else .illFormed

/-- [dcl.attr.grammar]/7: verdict for an attribute-specifier-seq appertaining
to a subject: "If an attribute-specifier-seq that appertains to some entity
or statement contains an attribute or alignment-specifier that is not allowed
to apply to that entity or statement, the program is ill-formed", the friend
rule, and [dcl.attr.likelihood]/1. -/
def seqConformance {T E : Type} (S : ArgSyntax) (I : AttributeImplementation)
    (s : Subject) (seq : AttributeSpecifierSeq T E) : Conformance :=
  worstOf
    ((if friendRuleViolated seq s then Conformance.illFormed else .wellFormed) ::
     (if likelihoodConflict (attributesOfSeq seq) then Conformance.illFormed else .wellFormed) ::
     seq.map (specifierConformance S I s))

/-- An absent attribute-specifier-seq is always fine. -/
theorem seqConformance_nil {T E : Type} (S : ArgSyntax) (I : AttributeImplementation)
    (s : Subject) : seqConformance S I s ([] : AttributeSpecifierSeq T E) = .wellFormed := by
  simp [seqConformance, friendRuleViolated, likelihoodConflict, attributesOfSeq, hasToken,
    worstOf, worst]

/-- [dcl.attr.grammar]/7: a well-formed sequence contains no
alignment-specifier on a target that [dcl.align]/1 excludes. -/
theorem alignasAppliesTo_of_wellFormed {T E : Type} {S : ArgSyntax}
    {I : AttributeImplementation} {s : Subject} {seq : AttributeSpecifierSeq T E}
    (h : seqConformance S I s seq = .wellFormed) {a : AlignmentSpecifier T E}
    (ha : .alignment a ∈ seq) : alignasAppliesTo s.target = true := by
  rw [seqConformance, worstOf_eq_wellFormed] at h
  have := h (specifierConformance S I s (.alignment a))
    (by simp only [List.mem_cons, List.mem_map]; exact .inr (.inr ⟨_, ha, rfl⟩))
  simp only [specifierConformance] at this
  split at this
  · assumption
  · cases this

/-! ### Examples -/

/-- Argument-clause recognizers for the examples: an unevaluated-string is a
single token beginning with `"`; anything non-empty and balanced passes for a
conditional-expression. -/
def exampleArgSyntax : ArgSyntax where
  isUnevaluatedString
    | [.other s] => s.toList.head? == some '"'
    | _ => false
  isConditionalExpression ts := !ts.isEmpty && isBalanced ts

/-- An implementation that recognizes the attribute namespace `vendor` and
accepts its attributes anywhere. -/
def exampleImplementation : AttributeImplementation where
  recognized t := t.ns == some "vendor"
  accepts _ _ := true
  vendorNamespaces := ["vendor"]

example : exampleImplementation.distinctiveNamespaces := by decide

/-- Verdict for a `[[ … ]]` attribute-specifier, given by spellings, on a subject. -/
def checkOn (s : Subject) (specs : List (List String)) : Option Conformance :=
  (specs.mapM parseSpec).map fun ps =>
    seqConformance exampleArgSyntax exampleImplementation s
      (ps.map fun (p, l) => (AttributeSpecifier.attributes p l : AttributeSpecifier Unit Unit))

/- [dcl.attr.assume]/1,3: `[[assume(x >= 0)]];` on a null statement; the
argument clause is required; not on other statements. -/
#guard checkOn ⟨.statement .null, {}, none, false⟩
  [["[", "[", "assume", "(", "x", ">=", "0", ")", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.statement .null, {}, none, false⟩ [["[", "[", "assume", "]", "]"]] == some .illFormed
#guard checkOn ⟨.statement .expression, {}, none, false⟩
  [["[", "[", "assume", "(", "x", ")", "]", "]"]] == some .illFormed
/- [dcl.attr.deprecated]/1: with and without an unevaluated-string. -/
#guard checkOn ⟨.function, {}, none, false⟩ [["[", "[", "deprecated", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.namespace_, {}, none, false⟩
  [["[", "[", "deprecated", "(", "\"use g\"", ")", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.function, {}, none, false⟩
  [["[", "[", "deprecated", "(", "42", ")", "]", "]"]] == some .illFormed
#guard checkOn ⟨.statement .null, {}, none, false⟩ [["[", "[", "deprecated", "]", "]"]] == some .illFormed
/- [dcl.attr.fallthrough]/1. -/
#guard checkOn ⟨.statement .null, {}, none, false⟩ [["[", "[", "fallthrough", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.statement .null, {}, none, false⟩
  [["[", "[", "fallthrough", "(", "1", ")", "]", "]"]] == some .illFormed
/- [dcl.attr.indet]/1,3: `int x [[indeterminate]]` in a block; `T t [[indeterminate]]`
as a parameter; not on a variable with static storage duration. -/
#guard checkOn ⟨.variable_ true .automatic true, {}, none, false⟩
  [["[", "[", "indeterminate", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.functionParameter true, {}, none, false⟩
  [["[", "[", "indeterminate", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.variable_ true .static true, {}, none, false⟩
  [["[", "[", "indeterminate", "]", "]"]] == some .illFormed
#guard checkOn ⟨.variable_ false .static true, {}, none, false⟩
  [["[", "[", "indeterminate", "]", "]"]] == some .illFormed
/- [dcl.attr.likelihood]/1,3: `if (n > 5) [[unlikely]] { … }`, `[[likely]] case 2:`;
both together are ill-formed, in one specifier or in two. -/
#guard checkOn ⟨.statement .compound, {}, none, false⟩ [["[", "[", "unlikely", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.label .case, {}, none, false⟩ [["[", "[", "likely", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.label .case, {}, none, false⟩ [["[", "[", "likely", ",", "unlikely", "]", "]"]]
  == some .illFormed
#guard checkOn ⟨.statement .compound, {}, none, false⟩
  [["[", "[", "likely", "]", "]"], ["[", "[", "unlikely", "]", "]"]] == some .illFormed
#guard checkOn ⟨.function, {}, none, false⟩ [["[", "[", "likely", "]", "]"]] == some .illFormed
/- [dcl.attr.unused]/5, example: on the function `f`, its parameters, the
variable `b` and the label `x`. -/
#guard [Target.function, .functionParameter true, .variable_ true .automatic true,
        .label .identifier].all fun t =>
  checkOn ⟨t, {}, none, false⟩ [["[", "[", "maybe_unused", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.label .case, {}, none, false⟩ [["[", "[", "maybe_unused", "]", "]"]] == some .illFormed
#guard checkOn ⟨.namespace_, {}, none, false⟩ [["[", "[", "maybe_unused", "]", "]"]] == some .illFormed
/- [dcl.attr.nodiscard]/5, example: `struct [[nodiscard]] my_scopeguard`,
`[[nodiscard]] my_unique(int fd)`. -/
#guard checkOn ⟨.class_, {}, none, false⟩ [["[", "[", "nodiscard", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.function, {}, none, false⟩ [["[", "[", "nodiscard", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.enumeration, {}, none, false⟩
  [["[", "[", "nodiscard", "(", "\"why\"", ")", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.variable_ false .static true, {}, none, false⟩
  [["[", "[", "nodiscard", "]", "]"]] == some .illFormed
/- [dcl.attr.noreturn]/4, example: `[[ noreturn ]] void f()`. -/
#guard checkOn ⟨.function, {}, none, false⟩ [["[", "[", "noreturn", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.lambdaCallOperator, {}, none, false⟩ [["[", "[", "noreturn", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.class_, {}, none, false⟩ [["[", "[", "noreturn", "]", "]"]] == some .illFormed
/- [dcl.attr.nouniqueaddr]/2, example: `[[no_unique_address]] Hash hasher;`. -/
#guard checkOn ⟨.nonStaticDataMember false, {}, none, false⟩
  [["[", "[", "no_unique_address", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.nonStaticDataMember true, {}, none, false⟩
  [["[", "[", "no_unique_address", "]", "]"]] == some .illFormed
#guard checkOn ⟨.staticDataMember, {}, none, false⟩
  [["[", "[", "no_unique_address", "]", "]"]] == some .illFormed
/- [dcl.attr.grammar]/4: no standard attribute permits an ellipsis. -/
#guard checkOn ⟨.function, {}, none, false⟩ [["[", "[", "noreturn", "...", "]", "]"]] == some .illFormed
/- [dcl.attr.grammar]/8: an unrecognized non-standard attribute is ignored;
[dcl.attr.grammar]/9 example: `int i [[vendor::attr([[]])]];` is a
well-formed implementation-defined attribute. -/
#guard checkOn ⟨.function, {}, none, false⟩ [["[", "[", "acme", "::", "frob", "]", "]"]] == some .wellFormed
#guard checkOn ⟨.variable_ true .automatic true, {}, none, false⟩
  [["[", "[", "vendor", "::", "attr", "(", "[", "[", "]", "]", ")", "]", "]"]] == some .wellFormed
/- [dcl.attr.grammar]/4: `[[]]` has no effect, anywhere. -/
#guard checkOn ⟨.other, {}, none, false⟩ [["[", "[", "]", "]"]] == some .wellFormed
/- [dcl.attr.grammar]/7: a friend declaration with attributes shall be a definition. -/
#guard checkOn ⟨.function, { isFriend := true, isDefinition := false }, none, false⟩
  [["[", "[", "noreturn", "]", "]"]] == some .illFormed
#guard checkOn ⟨.function, { isFriend := true, isDefinition := true }, none, false⟩
  [["[", "[", "noreturn", "]", "]"]] == some .wellFormed
/- [dcl.attr.grammar]/2 example, third declaration, on the function `h`. -/
#guard checkOn ⟨.function, {}, none, false⟩
  [["[", "[", "using", "CC", ":", "CC", "::", "opt", "(", "1", ")", "]", "]"]] == some .illFormed

/-! ## Recommended practice on `__has_cpp_attribute` -/

/-- What an implementation must be able to do for the value of a
has-attribute-expression ([cpp.cond]) of a standard attribute to be non-zero,
according to the notes and recommended-practice paragraphs:
[dcl.attr.assume]/2, [dcl.attr.deprecated]/4, [dcl.attr.fallthrough]/2,
[dcl.attr.likelihood]/2, [dcl.attr.unused]/4, [dcl.attr.nodiscard]/4,
[dcl.attr.noreturn]/3, [dcl.attr.nouniqueaddr]/2. -/
inductive Capability where
  /-- Attempts to deduce information from assumptions. -/
  | deducesFromAssumptions
  /-- Can issue diagnostic messages for uses of deprecated names and entities. -/
  | issuesDeprecationDiagnostics
  /-- The attribute causes suppression of implicit-fallthrough warnings. -/
  | suppressesFallthroughWarnings
  /-- Attempts to use `likely`/`unlikely` for optimizations. -/
  | usesLikelihoodForOptimization
  /-- The attribute causes suppression of used/unused warnings. -/
  | suppressesUnusedWarnings
  /-- Can issue warnings for discarded nodiscard calls. -/
  | issuesDiscardWarnings
  /-- Can issue warnings when a noreturn function might return. -/
  | issuesMayReturnWarnings
  /-- The attribute can cause a potentially-overlapping subobject to have zero size. -/
  | zeroSizeSubobjects
  deriving Repr, DecidableEq

/-- The capability tied to each attribute's has-attribute-expression; the
draft states none for `indeterminate`. -/
def StdAttr.capability : StdAttr → Option Capability
  | .assume => some .deducesFromAssumptions
  | .deprecated => some .issuesDeprecationDiagnostics
  | .fallthrough => some .suppressesFallthroughWarnings
  | .indeterminate => none
  | .likely | .unlikely => some .usesLikelihoodForOptimization
  | .maybeUnused => some .suppressesUnusedWarnings
  | .nodiscard => some .issuesDiscardWarnings
  | .noreturn => some .issuesMayReturnWarnings
  | .noUniqueAddress => some .zeroSizeSubobjects

/-- An implementation's choices relevant to the recommended practice. -/
structure AttributeSupport where
  /-- Value of the has-attribute-expression for each standard attribute ([cpp.cond]). -/
  hasAttributeValue : StdAttr → Nat
  has : Capability → Bool

/-- Recommended practice ("should", not a conformance requirement): the value
of a has-attribute-expression "should be 0 unless the implementation can" do
what the attribute is for. -/
def AttributeSupport.followsRecommendedPractice (A : AttributeSupport) : Prop :=
  ∀ a c, a.capability = some c → A.has c = false → A.hasAttributeValue a = 0

instance (A : AttributeSupport) : Decidable A.followsRecommendedPractice :=
  decidable_of_iff (∀ a ∈ StdAttr.all, ∀ c ∈ a.capability, A.has c = false → A.hasAttributeValue a = 0)
    ⟨fun h a c hc => h a (StdAttr.mem_all a) c (by simp [hc]),
     fun h a _ c hc => h a c (by simpa using hc)⟩

/-- An implementation that ignores every standard attribute and reports 0
everywhere follows the recommended practice. -/
example : AttributeSupport.followsRecommendedPractice ⟨fun _ => 0, fun _ => false⟩ := by
  intro a c _ _; rfl

/-- One that reports `noreturn` as supported without being able to warn does not. -/
example : ¬ AttributeSupport.followsRecommendedPractice
    ⟨fun a => if a = .noreturn then 200809 else 0, fun _ => false⟩ := by
  intro h
  have := h .noreturn .issuesMayReturnWarnings rfl rfl
  simp at this

end CppStd.Declarations.Part05

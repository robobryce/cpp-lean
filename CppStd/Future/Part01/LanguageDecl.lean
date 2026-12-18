import CppStd.Future.Part01.Language

/-!
# Core-language deprecations, part 2

[depr.impldec], [depr.static.constexpr], [depr.lit], [depr.template.template].
-/

namespace CppStd.Future.Part01

open CppStd.Grammar

/-! ## [depr.impldec] Implicit declaration of copy functions -/

/-- The user-declared special members of a class and the status of its
implicitly-declared copy functions ([class.copy.ctor], [class.copy.assign]). -/
structure ClassCopySpec where
  /-- The class has a user-declared copy constructor. -/
  userDeclaredCopyCtor : Bool
  /-- The class has a user-declared copy assignment operator. -/
  userDeclaredCopyAssign : Bool
  /-- The class has a user-declared destructor. -/
  userDeclaredDtor : Bool
  /-- The copy constructor is implicitly declared and defaulted. -/
  implicitCopyCtorDefaulted : Bool
  /-- The copy assignment operator is implicitly declared and defaulted. -/
  implicitCopyAssignDefaulted : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [depr.impldec]/1: the implicit definition of a copy constructor as
defaulted is deprecated if the class has a user-declared copy assignment
operator or a user-declared destructor. -/
def ClassCopySpec.deprecatedCopyCtor (c : ClassCopySpec) : Bool :=
  c.implicitCopyCtorDefaulted && (c.userDeclaredCopyAssign || c.userDeclaredDtor)

/-- [depr.impldec]/1: the implicit definition of a copy assignment operator as
defaulted is deprecated if the class has a user-declared copy constructor or a
user-declared destructor. -/
def ClassCopySpec.deprecatedCopyAssign (c : ClassCopySpec) : Bool :=
  c.implicitCopyAssignDefaulted && (c.userDeclaredCopyCtor || c.userDeclaredDtor)

def deprImpldec : DeprecatedFeature where
  A := ClassCopySpec
  isUse := fun c => c.deprecatedCopyCtor || c.deprecatedCopyAssign
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-! Example: a class with a user-declared destructor and defaulted copy
constructor (`struct X { ~X(); };`) — the implicit copy constructor is deprecated. -/
#guard deprImpldec.isUse ⟨false, false, true, true, true⟩ = true
/-! A class with all special members implicitly defaulted and none user-declared: not deprecated. -/
#guard deprImpldec.isUse ⟨false, false, false, true, true⟩ = false
/-! A class with a user-declared copy constructor has no defaulted copy constructor;
its defaulted copy assignment (if any) is deprecated. -/
#guard deprImpldec.isUse ⟨true, false, false, false, true⟩ = true
/-! A class with both copy functions user-declared: nothing is deprecated. -/
#guard deprImpldec.isUse ⟨true, true, false, false, false⟩ = false

/-- A use is a defaulted implicit copy function that the rule singles out:
the predicate is the disjunction of the two cases of the paragraph. -/
theorem deprImpldec_isUse_iff (c : ClassCopySpec) :
    deprImpldec.isUse c = true ↔
      (c.implicitCopyCtorDefaulted = true ∧ (c.userDeclaredCopyAssign = true ∨ c.userDeclaredDtor = true)) ∨
      (c.implicitCopyAssignDefaulted = true ∧ (c.userDeclaredCopyCtor = true ∨ c.userDeclaredDtor = true)) := by
  simp [deprImpldec, ClassCopySpec.deprecatedCopyCtor, ClassCopySpec.deprecatedCopyAssign, Bool.and_eq_true,
    Bool.or_eq_true]

/-- A class with a user-declared destructor and no user-declared copy function has
both implicit copy functions deprecated. -/
theorem deprecated_both_of_dtor (c : ClassCopySpec) (hd : c.userDeclaredDtor = true)
    (h1 : c.userDeclaredCopyCtor = false) (h2 : c.userDeclaredCopyAssign = false)
    (hi : c.implicitCopyCtorDefaulted = true ∧ c.implicitCopyAssignDefaulted = true) :
    c.deprecatedCopyCtor = true ∧ c.deprecatedCopyAssign = true := by
  refine ⟨?_, ?_⟩ <;> simp [ClassCopySpec.deprecatedCopyCtor, ClassCopySpec.deprecatedCopyAssign, hd, hi, h1, h2]

/-! ## [depr.static.constexpr] Redeclaration of `static constexpr` data members -/

/-- A declaration of a `constexpr` static data member, possibly the redundant
out-of-class redeclaration of [depr.static.constexpr]/1. -/
structure StaticConstexprRedecl where
  /-- The declaration is outside the class definition. -/
  outsideClass : Bool
  /-- The member is declared `constexpr` in the class. -/
  isConstexpr : Bool
  /-- This declaration has an initializer. -/
  hasInitializer : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [depr.static.constexpr]/1: a `constexpr` static data member may be
redundantly redeclared outside the class with no initializer; this usage
is deprecated. -/
def StaticConstexprRedecl.isDeprecated (d : StaticConstexprRedecl) : Bool :=
  d.outsideClass && d.isConstexpr && (d.hasInitializer == false)

def deprStaticConstexpr : DeprecatedFeature where
  A := StaticConstexprRedecl
  isUse := StaticConstexprRedecl.isDeprecated
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-! Example: `constexpr int A::n;` — deprecated redundant declaration. -/
#guard deprStaticConstexpr.isUse ⟨true, true, false⟩ = true
/-! `static constexpr int n = 5;` in the class: the definition, not deprecated. -/
#guard deprStaticConstexpr.isUse ⟨false, true, true⟩ = false
/-! A non-constexpr static data member redeclared outside the class: required, not deprecated. -/
#guard deprStaticConstexpr.isUse ⟨true, false, false⟩ = false
/-! An out-of-class declaration with an initializer is not a redundant redeclaration. -/
#guard deprStaticConstexpr.isUse ⟨true, true, true⟩ = false

/-- Only declarations outside the class without initializer are deprecated. -/
theorem isDeprecated_shape (d : StaticConstexprRedecl) (h : d.isDeprecated = true) :
    d.outsideClass = true ∧ d.isConstexpr = true ∧ d.hasInitializer = false := by
  simp only [StaticConstexprRedecl.isDeprecated, Bool.and_eq_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have := h.2
  cases hd : d.hasInitializer <;> simp_all

/-! ## [depr.lit] Literal operator function declarations using an identifier -/

/-- The forms of `literal-operator-id` [over.literal]. -/
inductive LiteralOperatorId where
  /-- `operator ""identifier` — the deprecated form (alternative 1). -/
  | stringLiteralIdentifier (id : String)
  /-- `operator ""_suffix` — `user-defined-string-literal` (alternative 2). -/
  | userDefinedStringLiteral (suffix : String)
  deriving Repr, DecidableEq, Inhabited

/-! The grammar of `literal-operator-id` [over.literal]: the first alternative
is the deprecated one, the second is a `user-defined-string-literal`. -/
#guard rule_overloading_2.alts.length = 2
#guard rule_overloading_2.alts[0]! = [.t "operator", .nt "unevaluated-string", .nt "identifier"]
#guard rule_overloading_2.alts[1]! = [.t "operator", .nt "user-defined-string-literal"]

/-- [depr.lit]/1: a `literal-operator-id` of the form
`operator unevaluated-string identifier` is deprecated. -/
def LiteralOperatorId.isDeprecated : LiteralOperatorId → Bool
  | .stringLiteralIdentifier _ => true
  | .userDefinedStringLiteral _ => false

def deprLit : DeprecatedFeature where
  A := LiteralOperatorId
  isUse := LiteralOperatorId.isDeprecated
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-! Example: `operator""_km` is a `user-defined-string-literal`: not deprecated. -/
#guard deprLit.isUse (.userDefinedStringLiteral "_km") = false
/-! `operator ""km` uses an identifier: deprecated. -/
#guard deprLit.isUse (.stringLiteralIdentifier "km") = true

/-- A deprecated id uses the first grammar alternative. -/
theorem deprLit_isUse_iff (l : LiteralOperatorId) :
    deprLit.isUse l = true ↔ ∃ id, l = LiteralOperatorId.stringLiteralIdentifier id := by
  cases l with
  | stringLiteralIdentifier id => simp [deprLit, LiteralOperatorId.isDeprecated]
  | userDefinedStringLiteral s =>
      simp [deprLit, LiteralOperatorId.isDeprecated]

/-! ## [depr.template.template] `template` keyword before qualified names -/

/-- A use of the `template` keyword in a qualified name ([temp.names]). -/
structure QualifiedNameUse where
  /-- The keyword `template` appears before the name. -/
  hasTemplateKeyword : Bool
  /-- The name is followed by a template argument list (`simple-template-id`). -/
  hasArgumentList : Bool
  /-- The name denotes a class template or an alias template. -/
  namesClassOrAliasTemplate : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [depr.template.template]/1: the use of the keyword `template` before the
qualified name of a class or alias template without a template argument
list is deprecated. -/
def QualifiedNameUse.isDeprecated (q : QualifiedNameUse) : Bool :=
  q.hasTemplateKeyword && (q.hasArgumentList == false) && q.namesClassOrAliasTemplate

def deprTemplateTemplate : DeprecatedFeature where
  A := QualifiedNameUse
  isUse := QualifiedNameUse.isDeprecated
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-! `T::template Foo<int>` — the keyword is followed by an argument list: not deprecated. -/
#guard deprTemplateTemplate.isUse ⟨true, true, true⟩ = false
/-! `T::template Foo` as a template template argument: deprecated. -/
#guard deprTemplateTemplate.isUse ⟨true, false, true⟩ = true
/-! `T::template f` naming a function template: not covered (not a class or alias template). -/
#guard deprTemplateTemplate.isUse ⟨true, false, false⟩ = false
/-! `T::Foo` without the keyword: not deprecated. -/
#guard deprTemplateTemplate.isUse ⟨false, false, true⟩ = false

/-! In the draft's grammar the `template` keyword in a `nested-name-specifier`
is always followed by a `simple-template-id`, i.e. an argument list; the
deprecated uses are those where it is not. -/
#guard rule_expressions_4.name = "nested-name-specifier"
#guard rule_expressions_4.alts.length = 7
#guard rule_expressions_4.alts[6]! = [.nt "nested-name-specifier", .opt (.t "template"), .nt "simple-template-id", .t "::"]
#guard rule_expressions_4.alts.all (fun alt =>
    alt.all (fun s => s != .t "template")) = true

theorem deprTemplateTemplate_isUse_iff (q : QualifiedNameUse) :
    deprTemplateTemplate.isUse q = true ↔
      q.hasTemplateKeyword = true ∧ q.hasArgumentList = false ∧ q.namesClassOrAliasTemplate = true := by
  simp only [QualifiedNameUse.isDeprecated, deprTemplateTemplate, Bool.and_eq_true]
  cases q.hasArgumentList <;> simp

end CppStd.Future.Part01

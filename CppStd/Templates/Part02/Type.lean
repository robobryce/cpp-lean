/-
Formalization of [temp.type] (type equivalence), [temp.decls] (template
declarations), [temp.class] (class templates), [temp.mem] (member templates).
-/
import CppStd.Templates.Part02.Decl

namespace CppStd.Templates.Part02

/-! ## [temp.type] Type equivalence -/

/-- [temp.type]/1: corresponding `template-argument`s are "the same": type
arguments are the same type, constant arguments are template-argument-equivalent
and template arguments refer to the same template. -/
@[reducible] def sameArgs : List TemplateArgument → List TemplateArgument → Prop
  | [], [] => True
  | .type t :: as, .type t' :: bs => t = t' ∧ sameArgs as bs
  | .constant v :: as, .constant v' :: bs => ConstValue.argEquiv v v' = true ∧ sameArgs as bs
  | .template t :: as, .template t' :: bs => t = t' ∧ sameArgs as bs
  | _, _ => False

/-- [temp.type]/1: two `template-id`s are the same if their names refer to the
same template and corresponding template arguments are the same. -/
@[reducible] def sameTemplateId (a b : TemplateId) : Prop :=
  a.template = b.template ∧ sameArgs a.args b.args

theorem sameArgs_refl : ∀ as : List TemplateArgument, sameArgs as as := by
  intro as
  induction as with
  | nil => exact trivial
  | cons a as ih =>
      cases a with
      | type _ => exact ⟨rfl, ih⟩
      | constant v => exact ⟨ConstValue.argEquiv_refl v, ih⟩
      | template _ => exact ⟨rfl, ih⟩

/-- [temp.type]/1: identity of `template-id`s is reflexive. -/
theorem sameTemplateId_refl (a : TemplateId) : sameTemplateId a a := ⟨rfl, sameArgs_refl a.args⟩

theorem sameArgs_symm : ∀ (as bs : List TemplateArgument), sameArgs as bs → sameArgs bs as
  | [], [], _ => trivial
  | .type _ :: as, .type _ :: bs, h => ⟨h.1.symm, sameArgs_symm as bs h.2⟩
  | .constant v :: as, .constant v' :: bs, h => ⟨ConstValue.argEquiv_symm v v' h.1, sameArgs_symm as bs h.2⟩
  | .template _ :: as, .template _ :: bs, h => ⟨h.1.symm, sameArgs_symm as bs h.2⟩
  | .type _ :: _, .constant _ :: _, h => False.elim h
  | .constant _ :: _, .type _ :: _, h => False.elim h
  | .type _ :: _, .template _ :: _, h => False.elim h
  | .template _ :: _, .type _ :: _, h => False.elim h
  | .constant _ :: _, .template _ :: _, h => False.elim h
  | .template _ :: _, .constant _ :: _, h => False.elim h
  | [], _ :: _, h => False.elim h
  | .type _ :: _, [], h => False.elim h
  | .constant _ :: _, [], h => False.elim h
  | .template _ :: _, [], h => False.elim h

/-- [temp.type]/1: identity of `template-id`s is symmetric. -/
theorem sameTemplateId_symm {a b : TemplateId} (h : sameTemplateId a b) : sameTemplateId b a :=
  ⟨h.1.symm, sameArgs_symm _ _ h.2⟩

/-- [temp.type]/1: two `template-id`s that are the same refer to the same class,
function or variable (whatever `denotes` assigns to a `template-id`). -/
theorem sameTemplateId_denotes (denotes : TemplateId → Denotation) (respects : ∀ a b,
    sameArgs a b → ∀ t, denotes ⟨t, a⟩ = denotes ⟨t, b⟩) {a b : TemplateId}
    (h : sameTemplateId a b) : denotes a = denotes b := by
  obtain ⟨ht, ha⟩ := h
  show denotes ⟨a.template, a.args⟩ = denotes ⟨b.template, b.args⟩
  rw [← ht]
  exact respects a.args b.args ha a.template

/-- [temp.type]/2: two integral values are template-argument-equivalent only if
of the same type and same value. -/
theorem argEquiv_integral {t v t' v'} :
    ConstValue.argEquiv (.integral t v) (.integral t' v') = true → t = t' ∧ v = v' := by
  intro h
  simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- [temp.type]/2: two enumeration values are template-argument-equivalent only
if their values are the same. -/
theorem argEquiv_enum {e v e' v'} :
    ConstValue.argEquiv (.enum e v) (.enum e' v') = true → e = e' ∧ v = v' := by
  intro h
  simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- [temp.type]/2: two pointer values are template-argument-equivalent only if
of the same type and with the same pointer value. -/
theorem argEquiv_pointer {t a t' a'} :
    ConstValue.argEquiv (.pointer t a) (.pointer t' a') = true → t = t' ∧ a = a' := by
  intro h
  simp only [ConstValue.argEquiv, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- [temp.type]/2: two union values are template-argument-equivalent only if
they have the same active member; if it is `some x`, their subobjects are
template-argument-equivalent. -/
theorem argEquiv_union {a ms a' ms'} :
    ConstValue.argEquiv (.union a ms) (.union a' ms') = true → a = a' := by
  intro h
  simp only [ConstValue.argEquiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · simp only [Option.isNone] at h1
    cases a <;> cases a' <;> simp_all
  · exact h1

/-- [temp.type]/2: two union values with active members are
template-argument-equivalent only if the active subobjects are. -/
theorem argEquiv_union_active {x ms y ms'} (h : ConstValue.argEquiv (.union (some x) ms) (.union (some y) ms') = true) :
    x = y ∧ ConstValue.allEquiv ms ms' = true := by
  simp only [ConstValue.argEquiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp at h1
  · exact ⟨Option.some.inj h1, h2⟩

/-- [temp.type]/2: two class values are template-argument-equivalent only if
corresponding direct subobjects and reference members are. -/
theorem argEquiv_class {ms ms'} (h : ConstValue.argEquiv (.class_ ms) (.class_ ms') = true) :
    ConstValue.allEquiv ms ms' = true := h

/-- [temp.type]/3 (example): `buffer<char, 2*512>` and `buffer<char, 1024>` denote the same type: the
constant arguments `2*512` and `1024` are both integral constants of value
1024. -/
example :
    sameTemplateId ⟨⟨1⟩, [.type (QualType.unqual (.fundamental .char)), .constant (.integral .int ((Expr.mul (.intLit 2) (.intLit 512)).eval []))]⟩
      ⟨⟨1⟩, [.type (QualType.unqual (.fundamental .char)), .constant (.integral .int 1024)]⟩ := by
  decide

/-- [temp.type]/3 (example): `list<int, &error_handler2>` (`x2`, `x3`) is one type, distinct from
the types of `x1` (`&error_handler1`) and `x4` (`list<char, …>`). -/
def errorHandler (n : Nat) : ConstValue :=
  .reference (QualType.mk {} (.function (QualType.unqual (.fundamental .void)) [] false {} none false)) ⟨n⟩

example : sameTemplateId ⟨⟨2⟩, [.type (QualType.unqual (.fundamental .int)), .constant (errorHandler 2)]⟩
    ⟨⟨2⟩, [.type (QualType.unqual (.fundamental .int)), .constant (errorHandler 2)]⟩ := by decide

example : ¬ sameTemplateId ⟨⟨2⟩, [.type (QualType.unqual (.fundamental .int)), .constant (errorHandler 1)]⟩
    ⟨⟨2⟩, [.type (QualType.unqual (.fundamental .int)), .constant (errorHandler 2)]⟩ := by decide

example : ¬ sameTemplateId ⟨⟨2⟩, [.type (QualType.unqual (.fundamental .char)), .constant (errorHandler 2)]⟩
    ⟨⟨2⟩, [.type (QualType.unqual (.fundamental .int)), .constant (errorHandler 2)]⟩ := by decide

/-- [temp.type]/4: a type denoted by `decltype(e)` for a type-dependent `e`, or by
a `pack-index-specifier` `T...[constant-expression]`. -/
inductive DependentType where
  /-- `decltype(e)` for a type-dependent expression `e`. -/
  | decltype (e : Expr)
  /-- `T...[index]` for a type template parameter pack `pack`. -/
  | packIndexType (pack : Nat) (index : Expr)
  deriving Inhabited

/-- [temp.type]/4, [temp.type]/5: two such specifiers refer to the same type only if
their expressions are equivalent ([temp.over.link]) — resp. if they name the
same pack and, when neither index is value-dependent, their indices have the
same value, otherwise the indices are equivalent. -/
def DependentType.sameType : DependentType → DependentType → Prop
  | .decltype e, .decltype e' => e.equivalent e' = true
  | .packIndexType p i, .packIndexType q j =>
      p = q ∧
        (if i.valueDependent || j.valueDependent then i.equivalent j = true else i.eval [] = j.eval [])
  | _, _ => False

/-- Do the specifiers' expressions contain `lambda-expression`s? -/
def DependentType.hasLambda : DependentType → Bool
  | .decltype e => e.hasLambda
  | .packIndexType _ i => i.hasLambda

/-- [temp.type]/4, [temp.type]/5: the same-type relation on dependent type specifiers is
reflexive (for expressions without `lambda-expression`s, which are never
equivalent). -/
theorem DependentType.sameType_refl : ∀ t : DependentType, t.hasLambda = false → t.sameType t := by
  intro t h
  cases t with
  | decltype e =>
      simp only [DependentType.hasLambda] at h
      simp [DependentType.sameType, Expr.equivalent, h]
  | packIndexType p i =>
      simp only [DependentType.hasLambda] at h
      refine ⟨rfl, ?_⟩
      by_cases hd : i.valueDependent = true
      · simp [hd, Expr.equivalent_self i h]
      · simp only [Bool.not_eq_true] at hd
        simp [hd]

/-- [temp.type]/4: expression equivalence is symmetric (identity up to
`lambda-expression`s, which are never equivalent). -/
theorem Expr.equivalent_symm {a b : Expr} (h : a.equivalent b = true) : b.equivalent a = true := by
  simp only [Expr.equivalent_eq] at h ⊢
  exact ⟨h.1.symm, h.1 ▸ h.2⟩

/-- [temp.type]/5: a `pack-index-specifier` is a `typedef-name` for the pack's
`index`-th element when instantiated; the typedef-names must refer to the same
template parameter pack. -/
structure PackIndexSpecifier where
  /-- The template parameter pack named. -/
  pack : Nat
  /-- The `constant-expression`. -/
  index : Expr
  deriving Inhabited

/-- [temp.type]/6: a `pack-index-template-name` `P...[constant-expression]`. -/
structure PackIndexTemplateName where
  /-- The `simple-template-name`, a template parameter pack. -/
  name : Nat
  /-- The `constant-expression`. -/
  index : Expr
  deriving Inhabited

/-- The condition of [temp.type]/5 on two `pack-index-specifier`s. -/
def PackIndexSpecifier.sameType (a b : PackIndexSpecifier) : Prop :=
  DependentType.sameType (.packIndexType a.pack a.index) (.packIndexType b.pack b.index)

/-- The condition of [temp.type]/6 on two `pack-index-template-name`s: same
rule as for `pack-index-specifier`s. -/
def PackIndexTemplateName.sameTemplate (a b : PackIndexTemplateName) : Prop :=
  DependentType.sameType (.packIndexType a.name a.index) (.packIndexType b.name b.index)

/-- [temp.type]/5: `T...[I]` and `T...[J]` name the same type when neither index is
value-dependent and the values agree (`I`, `J` are literals here). -/
example :
    PackIndexSpecifier.sameType ⟨0, .intLit 1⟩ ⟨0, .add (.intLit 1) (.intLit 0)⟩ := by
  simp [PackIndexSpecifier.sameType, DependentType.sameType, Expr.valueDependent, Expr.eval]

/-- [temp.type]/6: pack-index-template-names of different packs name different templates. -/
example : ¬ PackIndexTemplateName.sameTemplate ⟨0, .intLit 1⟩ ⟨1, .intLit 1⟩ := by
  simp [PackIndexTemplateName.sameTemplate, DependentType.sameType]

/-! ## [temp.decls.general] General -/

/-- [temp.decls.general]/1: the template parameters of a template are specified
in the angle-bracket-enclosed list following `template`: the
`template-parameter-list` of the `template-head`. -/
def templateHeadGrammar : Grammar.Rule := CppStd.Grammar.rule_templates_1

/-- [temp.decls.general]/2: whether a template declaration is a primary
template declaration or a partial specialization: it depends on whether the
name of the template is followed by a `template-argument-list`. -/
inductive TemplateDeclKind where
  /-- The name is not followed by a `template-argument-list`. -/
  | primary
  /-- The name is followed by a `template-argument-list`: a partial
  specialization. -/
  | partialSpecialization
  deriving Repr, DecidableEq, Inhabited

/-- A `template-declaration` of a class, function or variable template. -/
structure TemplateDeclaration where
  /-- What the template declares. -/
  kind : TemplateKind
  /-- The `template-head`. -/
  head : TemplateHead
  /-- Whether the name is followed by a `template-argument-list`. -/
  hasArgumentList : Bool
  deriving Inhabited

/-- [temp.decls.general]/2 -/
def TemplateDeclaration.declKind (d : TemplateDeclaration) : TemplateDeclKind :=
  if d.hasArgumentList then .partialSpecialization else .primary

/-- [temp.decls.general]/2: the template argument list of a primary template is the template argument
list of its `template-head`. -/
def TemplateDeclaration.argumentList (d : TemplateDeclaration) : List ArgPattern :=
  d.head.argumentList

/-- [temp.decls.general]/2: a partial specialization shall be of a class or variable template. -/
def TemplateDeclaration.conformance (d : TemplateDeclaration) : Conformance :=
  match d.declKind with
  | .primary => .wellFormed
  | .partialSpecialization => if mayBePartiallySpecialized d.kind then .wellFormed else .illFormed

/-- [temp.decls.general]/3: a construct of a templated function that is
instantiated separately from the function definition. -/
inductive SeparatelyInstantiated where
  /-- A default argument. -/
  | defaultArgument
  /-- A `noexcept-specifier`. -/
  | noexceptSpecifier
  /-- A `function-contract-specifier`. -/
  | functionContractSpecifier
  deriving Repr, DecidableEq, Inhabited

/-- Constructs that are considered definitions for name lookup and
instantiation ([temp.decls.general]/3). -/
inductive DefinitionConstruct where
  /-- A separately instantiated construct. -/
  | separate (c : SeparatelyInstantiated)
  /-- A `type-constraint`. -/
  | typeConstraint
  /-- A `requires-clause`. -/
  | requiresClause
  /-- A substatement of a constexpr if statement. -/
  | constexprIfSubstatement (nesting : Nat)
  /-- The `compound-statement` of an `expansion-statement`. -/
  | expansionStatementBody
  deriving Repr, DecidableEq, Inhabited

/-- [temp.decls.general]/3: for purposes of name lookup and instantiation,
these constructs are considered definitions. -/
def consideredDefinition : DefinitionConstruct → Bool
  | _ => true

/-- [temp.decls.general]/3: each such construct is a separate definition,
unrelated to the templated function definition and to any other such construct:
`isSeparate c D` holds if `c` is a definition and is distinct from every
definition in `D` other than itself. -/
def isSeparate (c : DefinitionConstruct) (D : List DefinitionConstruct) : Prop :=
  consideredDefinition c ∧ ∀ d ∈ D, d ≠ c → d ≠ c

/-- [temp.decls.general]/3: two distinct constructs are two distinct definitions. -/
theorem DefinitionConstruct.separate_ne (a b : SeparatelyInstantiated) (h : a ≠ b) :
    DefinitionConstruct.separate a ≠ DefinitionConstruct.separate b := by
  intro e
  exact h (DefinitionConstruct.separate.inj e)

/-- [temp.decls.general]/3: the substatements of a constexpr if statement are
considered definitions — also when nested. -/
example : consideredDefinition (.constexprIfSubstatement 3) = true := rfl

/-- [temp.decls.general]/3: the body of an expansion statement is considered a
template definition, and is not one of the separately instantiated constructs. -/
example : DefinitionConstruct.separate SeparatelyInstantiated.defaultArgument
    ≠ DefinitionConstruct.expansionStatementBody := by simp

/-- The default argument is a definition unrelated to the `noexcept-specifier`. -/
example : isSeparate (DefinitionConstruct.separate .defaultArgument)
    [DefinitionConstruct.separate .noexceptSpecifier, DefinitionConstruct.expansionStatementBody] := by
  simp [isSeparate, consideredDefinition]

/-- [temp.decls.general]/4: an `alias-declaration` cannot declare a `template-id`,
so it is not possible to partially or explicitly specialize an alias template. -/
example : mayBePartiallySpecialized .alias = false ∧ mayBeExplicitlySpecialized .alias = false := by decide

/-! ## [temp.class.general] Class templates -/

/-- [temp.class.general]/1: a class template has a specialization for every
argument list whose length is the number of template parameters, and for no
other. -/
theorem ClassTemplate.specialization_eq_some_iff (c : ClassTemplate) (args : List TemplateArgument) :
    c.specialization args = some ⟨c.id, args⟩ ↔ args.length = c.head.params.length := by
  simp [ClassTemplate.specialization]

/-- [temp.class.general]/2 (example): the class template `Array` with member functions
`explicit Array(int)`, `T& operator[](int)` and `T& elem(int i) { return v[i]; }`. -/
def arrayTemplate : ClassTemplate :=
  { name := "Array", id := ⟨10⟩, key := .class_,
    head := ⟨[.type_ none false false], none⟩,
    members :=
      [ { name := "Array", access := .publ,
          kind := .function [QualType.unqual (.fundamental .int)] (QualType.unqual (.fundamental .void)) none }
      , { name := "operator[]", access := .publ,
          kind := .function [QualType.unqual (.fundamental .int)] (QualType.unqual (.class_ ⟨11⟩)) none }
      , { name := "elem", access := .publ,
          kind := .function [QualType.unqual (.fundamental .int)] (QualType.unqual (.class_ ⟨11⟩)) none }
      , { name := "v", access := .priv, kind := .data (QualType.unqual (.class_ ⟨11⟩)) }
      , { name := "sz", access := .priv, kind := .data (QualType.unqual (.fundamental .int)) } ] }

/-- [temp.class.general]/2: `Array<int>` and `Array<dcomplex>` are two of the unbounded set of
classes defined by the template. -/
example : (arrayTemplate.specialization [.type (QualType.unqual (.fundamental .int))]).isSome := by
  unfold ClassTemplate.specialization arrayTemplate
  decide

example : arrayTemplate.specialization [.type (QualType.unqual (.fundamental .int)), .type (QualType.unqual (.fundamental .int))] = none := by
  unfold ClassTemplate.specialization arrayTemplate
  decide

/-- [temp.class.general]/3: a member of a class template defined outside the class template
definition is a template definition whose `template-head` shall be equivalent to
that of the class template, and the class template name shall be followed by
the template argument list of that `template-head`. A `template-head` that is
functionally equivalent but not equivalent makes the program ill-formed, no
diagnostic required ([temp.over.link]/7); functional equivalence is in general
undecidable and is supplied by the caller. -/
def outOfClassMemberConformance (classHead defHead : TemplateHead) (args : List ArgPattern)
    (functionallyEquivalent : Bool) : Conformance :=
  if args = defHead.argumentList ∧ defHead.equivalent classHead then .wellFormed
  else if functionallyEquivalent then .illFormedNDR
  else .illFormed

/-- The heads of the example: `template<class T1, class T2> struct A`. -/
def headA : TemplateHead := ⟨[.type_ none false false, .type_ none false false], none⟩

/-- [temp.class.general]/3 (example): `template<class T2, class T1> void A<T2,T1>::f1()` is well-formed. -/
example :
    outOfClassMemberConformance headA ⟨[.type_ none false false, .type_ none false false], none⟩
      [.type (.param 0), .type (.param 1)] false = .wellFormed := by
  decide

/-- [temp.class.general]/3 (example): `template<class T2, class T1> void A<T1,T2>::f2()` is an error:
the argument list does not match the template-head. -/
example :
    outOfClassMemberConformance headA ⟨[.type_ none false false, .type_ none false false], none⟩
      [.type (.param 1), .type (.param 0)] false = .illFormed := by
  decide

/-- [temp.class.general]/3 (example): `template<class ... Types> struct B`; `B<Types...>::f3` is well-formed, `B<Types>::f4` is not. -/
def headB : TemplateHead := ⟨[.type_ none true false], none⟩

example :
    outOfClassMemberConformance headB headB [.type (.param 0)] false = .wellFormed := by
  decide

example :
    outOfClassMemberConformance headB headB [.type (.param 0), .type (.param 0)] false = .illFormed := by
  decide

/-- [temp.class.general]/3 (example): `template<C T> struct S`; `template<C A> void S<A>::f()` is well-formed (template parameters are positional, so the two heads coincide). -/
def headC : TemplateHead := ⟨[.type_ (some (.atom "C" "p0")) false false], none⟩

example : outOfClassMemberConformance headC headC [.type (.param 0)] false = .wellFormed := by
  decide

/-- [temp.class.general]/3 (example): `template<typename T> void S<T>::g()` has no matching declaration:
ill-formed (the declared member is constrained, the definition's head is not; a
`requires-clause` mismatch is not functional equivalence). -/
example :
    outOfClassMemberConformance headC ⟨[.type_ none false false], none⟩ [.type (.param 0)] false = .illFormed := by
  decide

/-- [temp.class.general]/3 (example): `template<typename T> requires C<T> void S<T>::h()` is
functionally equivalent to the declaration but not equivalent: ill-formed, no
diagnostic required. -/
example :
    outOfClassMemberConformance headC ⟨[.type_ none false false], none⟩ [.type (.param 0)] true = .illFormedNDR := by
  decide

/-- [temp.class.general]/4: `class`-key agreement, e.g. a `struct` cannot be specialized as a `class`. -/
example : (classKeyRequirement .struct_ .class_).holds = false ∧ (classKeyRequirement .struct_ .struct_).holds := by
  simp [classKeyRequirement]

/-! ## [temp.mem.func] Member functions of class templates -/

/-- Abstract state of an `Array<T>` object ([temp.mem.func]/1). -/
structure ArrayState where
  /-- The elements. -/
  v : List Int
  /-- The size. -/
  sz : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [temp.mem.func]/1 (example): `T& Array<T>::operator[](int i) { if (i<0 || sz<=i) error("Array: range error"); return v[i]; }`.
An out-of-range index is a range error (`none`), not a result. -/
def ArrayState.operatorIndex (s : ArrayState) (i : Int) : Option Int :=
  if i < 0 ∨ s.sz ≤ i then none else s.v[i.toNat]?

/-- [temp.mem.func]/1 (example): `T& elem(int i) { return v[i]; }`. -/
def ArrayState.elem (s : ArrayState) (i : Nat) : Option Int := s.v[i]?

example : (⟨[1, 2, 3], 3⟩ : ArrayState).operatorIndex 1 = some 2 := by decide
example : (⟨[1, 2, 3], 3⟩ : ArrayState).operatorIndex 3 = none := by decide
example : (⟨[1, 2, 3], 3⟩ : ArrayState).operatorIndex (-1) = none := by decide

/-- [temp.mem.func]/1 (example): a constrained member function can be defined out of line only
with the same trailing `requires-clause` as its declaration; otherwise there is
no matching function in the class template specialization. -/
def outOfLineRequiresConformance (declared defined : Option Constraint) : Conformance :=
  if declared = defined then .wellFormed else .illFormed

/-- `void f() requires C<T>` defined as `void S<T>::f() requires C<T>` is well-formed. -/
example : outOfLineRequiresConformance (some (.atom "C" "T")) (some (.atom "C" "T")) = .wellFormed := by
  decide

/-- `void g() requires C<T>` defined as `void S<T>::g()` is an error. -/
example : outOfLineRequiresConformance (some (.atom "C" "T")) none = .illFormed := by decide

/-- [temp.mem.func]/2: the template arguments for a member function of a class
template are the template arguments of the type of the object for which it is
called. -/
def memberFunctionTemplateArguments (objectType : TemplateId) (_declaring : TemplateId) : List TemplateArgument :=
  objectType.args

/-- [temp.mem.func]/2 (example): `v1[3] = 7` calls `Array<int>::operator[]`. -/
example :
    memberFunctionTemplateArguments ⟨⟨10⟩, [.type (QualType.unqual (.fundamental .int))]⟩ ⟨⟨10⟩, []⟩
      = [.type (QualType.unqual (.fundamental .int))] := rfl

/-! ## [temp.deduct.guide] Deduction guides -/

/-- The `deduction-guide` grammar rule. -/
def deductionGuideGrammar : Grammar.Rule := CppStd.Grammar.rule_templates_23

/-- A deduction guide ([temp.deduct.guide]): `explicit-specifier opt simple-template-name
( parameter-declaration-clause ) -> simple-template-id requires-clause opt`. -/
structure DeductionGuide where
  /-- `explicit`? -/
  explicit : Bool
  /-- The `simple-template-name`; also the `template-name` of the result. -/
  name : String
  /-- Whether the `parameter-declaration-clause` contains a generic parameter
  type placeholder (`auto`), [dcl.spec.auto]. -/
  hasPlaceholder : Bool
  /-- The parameter types, as deduction patterns ([temp.deduct]). -/
  params : List TypePattern
  /-- The class template named by the `simple-template-id`. -/
  result : EntityId
  /-- Produces the `template-argument-list` of the result from the deduced
  arguments (the parts naming template parameters of the guide). -/
  resultArgs : Bindings → List TemplateArgument
  /-- The optional `requires-clause`. -/
  requires : Option Constraint
  /-- The scope of the declaration. -/
  scope : Scope
  /-- The access of the declaration. -/
  access : Access
  deriving Inhabited

/-- [temp.deduct.guide]/1: deduction guides are not found by name lookup;
instead all reachable deduction guides declared for the class template are
considered. -/
def reachableGuides (guides : List DeductionGuide) (reachable : DeductionGuide → Bool)
    (cls : EntityId) : List DeductionGuide :=
  guides.filter fun g => reachable g ∧ g.result = cls

theorem reachableGuides_only_declared_for (guides : List DeductionGuide) (reachable : DeductionGuide → Bool)
    (c : EntityId) : ∀ g ∈ reachableGuides guides reachable c, g.result = c := by
  simp [reachableGuides]

/-- [temp.deduct.guide]/2 (example): the guide `template<class U> S(U) -> S<typename U::type>` for
`template<class T, class D = int> struct S`. `U::type` is looked up in the
argument class: for `A` it is `short`. -/
def guideS : DeductionGuide :=
  { explicit := false, name := "S", hasPlaceholder := false, params := [.param 0], result := ⟨20⟩,
    resultArgs := fun b =>
      match List.lookup 0 b with
      | some (.type (.concrete (.mk _ (.class_ _)))) =>
          [.type (QualType.unqual (.fundamental .short)), .type (QualType.unqual (.fundamental .int))]
      | _ => [],
    requires := none, scope := ⟨0, .namespace⟩, access := .publ }

/-- [temp.deduct.guide]/2: `S x{A()}` deduces `U = A`, hence `x` is of type `S<short, int>`
(`D` takes its default argument `int`). -/
example :
    (match deduceArgs [] [.type (.param 0)] [.type (.concrete (QualType.unqual (.class_ ⟨30⟩)))] with
    | some b => guideS.resultArgs b
    | none => []) =
      [.type (QualType.unqual (.fundamental .short)), .type (QualType.unqual (.fundamental .int))] := by
  decide

/-- The first restriction ([temp.deduct.guide]/3): a generic parameter type placeholder shall not appear
in the parameter-declaration-clause of a deduction guide. -/
def noPlaceholderRequirement (g : DeductionGuide) : Requirement := { holds := g.hasPlaceholder = false }

/-- [temp.deduct.guide]/3: the `simple-template-id` shall name a class template specialization. -/
def namesClassTemplateRequirement (g : DeductionGuide) (c : ClassTemplate) : Requirement := { holds := g.result = c.id }

/-- [temp.deduct.guide]/3: the `simple-template-name` shall be the same identifier as the
`template-name` of the `simple-template-id`. -/
def sameIdentifierRequirement (g : DeductionGuide) (c : ClassTemplate) : Requirement := { holds := g.name = c.name }

/-- [temp.deduct.guide]/3: the guide shall inhabit the scope of the class template and have
the same access. -/
def scopeAccessRequirement (g : DeductionGuide) (_c : ClassTemplate) (scope : Scope) (access : Access) :
    Requirement := { holds := g.scope = scope ∧ g.access = access }

/-- [temp.deduct.guide]/3: two deduction guides for the same class template shall not have
equivalent `parameter-declaration-clause`s if either is reachable from the
other. -/
def noEquivalentParamsRequirement (g : DeductionGuide) (others : List DeductionGuide)
    (reachableFrom : DeductionGuide → DeductionGuide → Bool) : Requirement := { holds := ∀ g' ∈ others, (reachableFrom g g' ∨ reachableFrom g' g) → g.params ≠ g'.params }

/-- [temp.deduct.guide]/3: the restrictions on a deduction guide, collected. -/
def DeductionGuide.requirements (g : DeductionGuide) (classTemplate : ClassTemplate)
    (classScope : Scope) (classAccess : Access) (others : List DeductionGuide)
    (reachableFrom : DeductionGuide → DeductionGuide → Bool) : List Requirement :=
  [ noPlaceholderRequirement g
  , namesClassTemplateRequirement g classTemplate
  , sameIdentifierRequirement g classTemplate
  , scopeAccessRequirement g classTemplate classScope classAccess
  , noEquivalentParamsRequirement g others reachableFrom ]

/-! ## [temp.mem.class], [temp.static], [temp.mem.enum] -/

/-- A use of a member class of a class template ([temp.mem.class]/1). -/
inductive MemberClassUse where
  /-- Declaring a pointer to it (`A<int>::B* b1`): does not require `B` to be defined. -/
  | pointerDeclaration
  /-- Creating an object of it (`A<int>::B b2`): requires `B` to be defined. -/
  | objectDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- [temp.mem.class]/1 (note): the member class must be defined before its first use that
requires an instantiation. -/
def MemberClassUse.requiresDefinition : MemberClassUse → Bool
  | .pointerDeclaration => false
  | .objectDeclaration => true

/-- [temp.mem.class]/1: a member class may be defined outside the class template definition; a use
that requires a definition is well-formed iff the definition is reachable
before the use (positions are declaration points). -/
def memberClassUseConformance (use : MemberClassUse) (definitionPoint usePoint : Nat) : Conformance :=
  if use.requiresDefinition ∧ usePoint < definitionPoint then .illFormed else .wellFormed

/-- `A<int>::B* b1` before the definition of `A<T>::B` is fine. -/
example : memberClassUseConformance .pointerDeclaration 2 1 = .wellFormed := by decide

/-- `A<int>::B b2` after the definition of `A<T>::B` is fine. -/
example : memberClassUseConformance .objectDeclaration 2 3 = .wellFormed := by decide

/-- `A<int>::B b2` before the definition would be ill-formed. -/
example : memberClassUseConformance .objectDeclaration 3 2 = .illFormed := by decide

/-- A static data member of a class template ([temp.static]). -/
structure StaticDataMember where
  /-- The member's name. -/
  name : String
  /-- The type; an array of unknown bound is written with `bound = none`. -/
  ty : QualType
  /-- The array bound, if the member is an array. -/
  bound : Option Nat
  /-- Whether it is a static data member *template*. -/
  isTemplate : Bool
  deriving Inhabited

/-- [temp.static]/1: a definition for a static data member or static data member template may be
provided in a namespace scope enclosing the definition of the static member's
class template. -/
def StaticDataMember.mayBeDefinedIn (_m : StaticDataMember) (defScope classScope : Scope) : Prop :=
  defScope.kind = .namespace ∧ defScope.encloses classScope

/-- [temp.static]/1 (example): `template<class T> T X<T>::s = 0;` and `template<class T> const T limits::min = { }`
are definitions at namespace scope enclosing `X` and `limits`. -/
example : ({ name := "s", ty := QualType.unqual (.fundamental .int), bound := none, isTemplate := false } : StaticDataMember).mayBeDefinedIn ⟨1, .namespace⟩ ⟨2, .class_⟩ := by
  simp [StaticDataMember.mayBeDefinedIn, Scope.encloses]

example : ({ name := "min", ty := QualType.unqual (.fundamental .int), bound := none, isTemplate := true } : StaticDataMember).mayBeDefinedIn ⟨1, .namespace⟩ ⟨2, .class_⟩ := by
  simp [StaticDataMember.mayBeDefinedIn, Scope.encloses]

/-- [temp.static]/2: an explicit specialization of a static data member declared as an array of
unknown bound can have a different bound from its definition, if any. -/
structure StaticArrayMember where
  /-- The bound in the primary definition (`A<T>::i[4]`), if any. -/
  primaryBound : Option Nat
  /-- The bound in the explicit specialization (`A<int>::i[] = { 1}`). -/
  specializationBound : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- [temp.static]/2: no requirement ties the two bounds together: every combination is
well-formed. -/
def StaticArrayMember.explicitSpecializationConformance (_ : StaticArrayMember) : Conformance := .wellFormed

/-- The example: four elements in the definition, one element in the explicit specialization. -/
example : ({ primaryBound := some 4, specializationBound := some 1 } : StaticArrayMember).explicitSpecializationConformance = .wellFormed := by
  decide

/-- An enumeration member of a class template ([temp.mem.enum]). -/
structure EnumMember where
  /-- The enum's name. -/
  name : String
  /-- The underlying type (`E : T`), if fixed. -/
  underlying : Option TypePattern
  /-- The enumerators. -/
  enumerators : List String
  deriving Inhabited

/-- [temp.mem.enum]/1: an enumeration member may be defined outside the class template
definition, with the same underlying type as declared. -/
def EnumMember.outOfClassConformance (declared defined : EnumMember) : Conformance :=
  if declared.name = defined.name ∧ declared.underlying = defined.underlying then .wellFormed else .illFormed

/-- The example: `template<class T> enum A<T>::E : T { e1, e2 };` -/
def enumE : EnumMember := { name := "E", underlying := some (.param 0), enumerators := ["e1", "e2"] }

example : enumE.outOfClassConformance enumE = .wellFormed := by decide

/-! ## [temp.mem] Member templates -/

/-- [temp.mem]/1: a member template of a class template defined outside the class template
definition shall be specified with a `template-head` equivalent to that of
the class template followed by a `template-head` equivalent to that of the
member template. -/
def memberTemplateHeadRequirement (classHead memberHead outer inner : TemplateHead) : Requirement := { holds := outer.equivalent classHead ∧ inner.equivalent memberHead }

/-- The member `template<class T2> int compare(const T2&)` of `template<class T> struct string`. -/
def stringCompare : FunctionTemplate :=
  { name := "compare", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.lref (.const_ (.param 0))], retType := .concrete (QualType.unqual (.fundamental .int)), hasDefault := fun _ => false, variadic := false }

/-- [temp.mem]/1 (example): `template<class T> template<class T2> int string<T>::compare(const T2& s)` is well-formed. -/
example :
    (memberTemplateHeadRequirement ⟨[.type_ none false false], none⟩ stringCompare.head
      ⟨[.type_ none false false], none⟩ ⟨[.type_ none false false], none⟩).holds := by
  unfold memberTemplateHeadRequirement
  decide

/-- [temp.mem]/1 (example): `template<C1 T> template<C2 U> void S<T>::f(U)` is well-formed. -/
def headS : TemplateHead := ⟨[.type_ (some (.atom "C1" "p0")) false false], none⟩
def headCU : TemplateHead := ⟨[.type_ (some (.atom "C2" "p0")) false false], none⟩

example : (memberTemplateHeadRequirement headS headCU headS headCU).holds := by
  unfold memberTemplateHeadRequirement
  decide

/-- [temp.mem]/1 (example): `template<C1 T> template<typename U> void S<T>::g(U)` is an error: the
inner `template-head` is not equivalent to the declaration's. -/
example : (memberTemplateHeadRequirement headS headCU headS ⟨[.type_ none false false], none⟩).holds = false := by
  unfold memberTemplateHeadRequirement
  decide

/-- [temp.mem]/2: a local class of non-closure type shall not have member templates. -/
def noMemberTemplateInLocalClass (isLocal isClosure hasMemberTemplate : Bool) : Requirement := { holds := (isLocal ∧ isClosure = false) → hasMemberTemplate = false }

/-- [temp.mem]/2: a destructor shall not be a member template. -/
def destructorNotMemberTemplate (isDestructor : Bool) (isMemberTemplate : Bool) : Requirement := { holds := isDestructor → isMemberTemplate = false }

/-- [temp.mem]/3: a member function template shall not be declared `virtual`. -/
def memberTemplateNotVirtual (isVirtual : Bool) (isMemberFunctionTemplate : Bool) : Requirement := { holds := isMemberFunctionTemplate → isVirtual = false }

/-- [temp.mem]/2: a non-template member function with a given name and type and a member
function template of the same name that could generate a specialization of
the same type can both be declared; a use of that name and type refers to the
non-template member unless an explicit template argument list is supplied. -/
def selectMember (explicitTemplateArguments nonTemplateMatches templateMatches : Bool) : Option Bool :=
  if explicitTemplateArguments then some false
  else if nonTemplateMatches then some true
  else if templateMatches then some false
  else none

/-- `ac.f(1)`: the non-template member `void f(int)` is selected. -/
example : selectMember false true true = some true := by rfl

/-- `ac.f('c')`: the member function template is selected. -/
example : selectMember false false true = some false := by rfl

/-- `ac.f<>(1)`: the explicit template argument list selects the member function template. -/
example : selectMember true true true = some false := by rfl

/-- [temp.mem]/4: a specialization of a member function template does not override a virtual
function from a base class, even if it has the same type; a non-template
member function with that type does. -/
def OverridesVirtual (candidateIsTemplateSpecialization : Bool) (sameType : Bool) : Prop :=
  ¬candidateIsTemplateSpecialization ∧ sameType

/-- `D::f(T)` does not override `B::f(int)`. -/
example : ¬ OverridesVirtual true true := fun h => absurd rfl h.1

/-- `D::f(int)` overrides `B::f(int)`. -/
example : OverridesVirtual false true := ⟨by decide, rfl⟩

/-- How a particular specialization of a conversion function template can be
designated ([temp.mem]/5). -/
inductive Designation where
  /-- A `splice-expression`. -/
  | spliceExpression
  /-- A `template-id` with an explicit template argument list — not available
  for conversion function templates. -/
  | templateId
  deriving Repr, DecidableEq, Inhabited

/-- [temp.mem]/5: an expression designating a particular specialization of a conversion
function template can only be formed with a `splice-expression`. -/
def Designation.allowedForConversionFunctionTemplate : Designation → Bool
  | .spliceExpression => true
  | .templateId => false

/-- [temp.mem]/5: a specialization of a conversion function template is named in the same way
as a non-template conversion function to the same type: `A::operator T*()`. -/
def conversionFunctionName (cls : String) (target : String) : String :=
  cls ++ "::operator " ++ target ++ "()"

example : conversionFunctionName "A" "int*" = "A::operator int*()" := rfl

end CppStd.Templates.Part02

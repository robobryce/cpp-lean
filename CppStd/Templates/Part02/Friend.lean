/-
Formalization of [temp.friend] (Friends).
-/
import CppStd.Templates.Part02.Decl

namespace CppStd.Templates.Part02

/-! ## What a friend declaration names -/

/-- [temp.friend]/1: a friend of a class or class template can be a function
template or class template, a specialization of a function template or class
template, or a non-template function or class. -/
inductive FriendKind where
  /-- A function template. -/
  | functionTemplate (t : EntityId)
  /-- A class template. -/
  | classTemplate (t : EntityId)
  /-- A specialization of a function template. -/
  | functionTemplateSpecialization (id : TemplateId)
  /-- A specialization of a class template. -/
  | classTemplateSpecialization (id : TemplateId)
  /-- A non-template function. -/
  | nonTemplateFunction (f : EntityId)
  /-- A non-template class. -/
  | nonTemplateClass (c : EntityId)
  deriving DecidableEq, Inhabited

/-- A `friend` declaration inside a class or class template. -/
structure FriendDecl where
  /-- What it names. -/
  kind : FriendKind
  /-- Is it a template friend declaration (`template<…> friend …`)? -/
  isTemplate : Bool
  /-- Is the friend defined in the class? -/
  isDefinition : Bool
  /-- Do the template arguments of the named specialization depend on the
  template parameters of the enclosing class template (`preempt<T>`,
  `process(task<T>*)`)? -/
  dependentArgs : Bool
  /-- The template whose specialization is named, if any. -/
  template : Option EntityId
  /-- The point of declaration ([temp.friend]/2). -/
  declaredAt : Nat
  /-- Whether the friend declaration declares a partial specialization. -/
  declaresPartialSpecialization : Bool
  /-- Whether a function parameter has a default argument. -/
  hasDefaultArgument : Bool
  /-- Whether the declaration uses `inline`, `constexpr` or `consteval`. -/
  hasInlineConstexprConsteval : Bool
  /-- Whether the friend declaration has a `requires-clause`. -/
  hasRequiresClause : Bool
  /-- Whether the constraint depends on a template parameter of an enclosing
  template. -/
  constraintDependsOnEnclosing : Bool
  /-- Whether the class granting friendship is a local class. -/
  inLocalClass : Bool
  /-- Whether the name designates a member of a dependent type
  (`A<T>::B`): the `nested-name-specifier` ends with a
  `simple-template-id` naming a class template. -/
  memberOfDependentType : Bool
  /-- Does the `nested-name-specifier` end with a `simple-template-id`? -/
  nestedEndsWithSimpleTemplateId : Bool
  deriving DecidableEq, Inhabited

/-- [temp.friend]/1: the friends declared by the class template `task` of the example. -/
def taskFriends : List FriendDecl :=
  [ { kind := .nonTemplateFunction ⟨1⟩, isTemplate := false, isDefinition := false, dependentArgs := false, template := none, declaredAt := 0, declaresPartialSpecialization := false, hasDefaultArgument := false, hasInlineConstexprConsteval := false, hasRequiresClause := false, constraintDependsOnEnclosing := false, inLocalClass := false, memberOfDependentType := false, nestedEndsWithSimpleTemplateId := false }  -- next_time()
  , { kind := .nonTemplateFunction ⟨2⟩, isTemplate := false, isDefinition := false, dependentArgs := true, template := none, declaredAt := 0, declaresPartialSpecialization := false, hasDefaultArgument := false, hasInlineConstexprConsteval := false, hasRequiresClause := false, constraintDependsOnEnclosing := false, inLocalClass := false, memberOfDependentType := false, nestedEndsWithSimpleTemplateId := false }  -- process(task<T>*)
  , { kind := .functionTemplateSpecialization ⟨⟨3⟩, []⟩, isTemplate := false, isDefinition := false, dependentArgs := true, template := some ⟨3⟩, declaredAt := 0, declaresPartialSpecialization := false, hasDefaultArgument := false, hasInlineConstexprConsteval := false, hasRequiresClause := false, constraintDependsOnEnclosing := false, inLocalClass := false, memberOfDependentType := false, nestedEndsWithSimpleTemplateId := false }  -- preempt<T>(task<T>*)
  , { kind := .functionTemplate ⟨4⟩, isTemplate := true, isDefinition := false, dependentArgs := false, template := some ⟨4⟩, declaredAt := 0, declaresPartialSpecialization := false, hasDefaultArgument := false, hasInlineConstexprConsteval := false, hasRequiresClause := false, constraintDependsOnEnclosing := false, inLocalClass := false, memberOfDependentType := false, nestedEndsWithSimpleTemplateId := false }  -- func<C>
  , { kind := .classTemplateSpecialization ⟨⟨5⟩, [.type (QualType.unqual (.fundamental .int))]⟩, isTemplate := false, isDefinition := false, dependentArgs := false, template := some ⟨5⟩, declaredAt := 0, declaresPartialSpecialization := false, hasDefaultArgument := false, hasInlineConstexprConsteval := false, hasRequiresClause := false, constraintDependsOnEnclosing := false, inLocalClass := false, memberOfDependentType := false, nestedEndsWithSimpleTemplateId := false }  -- task<int>
  , { kind := .classTemplate ⟨6⟩, isTemplate := true, isDefinition := false, dependentArgs := false, template := some ⟨6⟩, declaredAt := 0, declaresPartialSpecialization := false, hasDefaultArgument := false, hasInlineConstexprConsteval := false, hasRequiresClause := false, constraintDependsOnEnclosing := false, inLocalClass := false, memberOfDependentType := false, nestedEndsWithSimpleTemplateId := false } ]  -- frd<P>

/-- [temp.friend]/1, [temp.friend]/2: when a class template is instantiated, each friend
declaration is found by name lookup as if the corresponding entity had been
declared at the point of instantiation. A friend whose arguments depend on
the enclosing template's parameters names a specialization with the
instantiation's arguments; every other friend names the same entity for every
specialization (a template friend declaration names all of its
specializations). -/
def FriendDecl.friendsOf (d : FriendDecl) (classArgs : List TemplateArgument) : List FriendKind :=
  if d.isTemplate then [d.kind] else
  match d.kind, d.dependentArgs with
  | .functionTemplateSpecialization id, true => [.functionTemplateSpecialization ⟨id.template, classArgs⟩]
  | .classTemplateSpecialization id, true => [.classTemplateSpecialization ⟨id.template, classArgs⟩]
  | k, _ => [k]

/-- Every specialization of `task` has `next_time()` as a friend. -/
example : (taskFriends.head (by decide)).friendsOf [] = [.nonTemplateFunction ⟨1⟩] := by decide

/-- Every specialization of `task` has an appropriately typed `process(task<T>*)` as a
friend. -/
example : (taskFriends[1]'(by decide)).friendsOf [.type (QualType.unqual (.fundamental .int))] =
    [.nonTemplateFunction ⟨2⟩] := by decide

/-- Every specialization of `task` has the specialization `preempt<T>(task<T>*)` as a friend. -/
example : (taskFriends[2]'(by decide)).friendsOf [.type (QualType.unqual (.fundamental .int))] =
    [.functionTemplateSpecialization ⟨⟨3⟩, [.type (QualType.unqual (.fundamental .int))]⟩] := by decide

/-- [temp.friend]/2: the friend declarations are found by name lookup at the point of
instantiation, as if declared there. -/
def FriendDecl.visibleAt (d : FriendDecl) (pointOfInstantiation : Nat) : Prop :=
  d.declaredAt ≤ pointOfInstantiation

theorem FriendDecl.visibleAt_refl (d : FriendDecl) : d.visibleAt d.declaredAt := Nat.le_refl _

/-! ## Friend templates -/

/-- [temp.friend]/3: a friend template may be declared within a class or class template;
a friend function template may be defined within a class or class template,
but a friend class template may not be defined in a class or class template. -/
def friendTemplateDefinitionRequirement (isClassTemplate isDefinition : Bool) : Requirement :=
  { holds := isDefinition → isClassTemplate = false }

/-- `template<class T> friend class B;` in `A` is well-formed (not a definition). -/
example : (friendTemplateDefinitionRequirement true false).holds := by simp [friendTemplateDefinitionRequirement]

/-- `template<class T> friend class B { };` in `A` is ill-formed. -/
example : ¬ (friendTemplateDefinitionRequirement true true).holds := by simp [friendTemplateDefinitionRequirement]

/-- `template<class T> friend void f(T) { }` in `A` is well-formed. -/
example : (friendTemplateDefinitionRequirement false true).holds := by simp [friendTemplateDefinitionRequirement]

/-- How a template named by a friend declaration is specialized ([temp.friend]/4). -/
inductive SpecializationKind where
  /-- Implicitly instantiated ([temp.inst]). -/
  | implicit
  /-- Partially specialized ([temp.spec.partial]). -/
  | partial_
  /-- Explicitly specialized ([temp.expl.spec]). -/
  | explicit
  deriving Repr, DecidableEq, Inhabited

/-- The specialization of a template friend declaration for given template arguments. -/
def FriendKind.specialize (f : FriendKind) (args : List TemplateArgument) : FriendKind :=
  match f with
  | .functionTemplate t => .functionTemplateSpecialization ⟨t, args⟩
  | .classTemplate t => .classTemplateSpecialization ⟨t, args⟩
  | k => k

/-- Is `k` a specialization of the template named by `f`? -/
def FriendKind.isSpecializationOfTemplate (k f : FriendKind) : Prop :=
  match f, k with
  | .functionTemplate t, .functionTemplateSpecialization ⟨t', _⟩ => t = t'
  | .classTemplate t, .classTemplateSpecialization ⟨t', _⟩ => t = t'
  | _, _ => False

/-- `k` is a friend of the specialization `classArgs` of the class granting friendship. -/
def FriendDecl.friendsWith (d : FriendDecl) (classArgs : List TemplateArgument) (k : FriendKind) : Prop :=
  ∃ f ∈ d.friendsOf classArgs, k = f ∨ k.isSpecializationOfTemplate f

/-- [temp.friend]/4: a template friend declaration specifies that all specializations of
that template — implicitly instantiated, partially specialized or explicitly
specialized — are friends of the class containing the declaration. -/
theorem FriendDecl.allSpecializationsAreFriends {d : FriendDecl} (h : d.isTemplate = true)
    (classArgs : List TemplateArgument) (_k : SpecializationKind) (args : List TemplateArgument) :
    d.friendsWith classArgs (d.kind.specialize args) := by
  have hm : d.kind ∈ d.friendsOf classArgs := by simp [FriendDecl.friendsOf, h]
  have h2 : ∀ k : FriendKind, k.specialize args = k ∨ (k.specialize args).isSpecializationOfTemplate k := by
    intro k
    cases k <;> simp [FriendKind.specialize, FriendKind.isSpecializationOfTemplate]
  exact ⟨d.kind, hm, h2 d.kind⟩

/-! ## Friends that are members of a dependent type -/

/-- [temp.friend]/5: a template friend declaration declaring a member of a dependent
type to be a friend. The `nested-name-specifier` ends with a
`simple-template-id` `C` naming a class template; the template parameters
of the declaration shall be deducible from `C`. -/
structure DependentMemberFriend where
  /-- The class template named by `C`. -/
  cls : EntityId
  /-- The template arguments of `C`, as deduction patterns for the friend
  declaration's template parameters (`A<T>::B`, `A<T*>::h`). -/
  pattern : List TypePattern
  /-- Does the `nested-name-specifier` end with a `simple-template-id`? -/
  endsWithSimpleTemplateId : Bool
  /-- Does the declaration declare a function or specify a type with an
  `elaborated-type-specifier`? -/
  declaresFunctionOrType : Bool
  /-- The declared function's signature (`void A<T>::f()`, `T A<T>::i()`), with
  template-parameter-dependent types written as patterns. -/
  declaredRet : TypePattern
  /-- The member's name. -/
  member : String
  deriving DecidableEq, Inhabited

/-- Can the template parameters be deduced from the pattern `C`? -/
def deducibleFromPattern (pattern : List TypePattern) : Prop :=
  ∃ S : List TypePattern, (deduceArgs [] (pattern.map ArgPattern.type) (S.map ArgPattern.type)).isSome

/-- [temp.friend]/5: the declaration shall declare a function or specify a type with an
`elaborated-type-specifier`, with a `nested-name-specifier` ending with a
`simple-template-id`, and the template parameters shall be deducible from
`C` (some argument list can be deduced). -/
def DependentMemberFriend.requirements (d : DependentMemberFriend) : List Requirement :=
  [ { holds := d.declaresFunctionOrType }
  , { holds := d.endsWithSimpleTemplateId }
  , { holds := deducibleFromPattern d.pattern } ]

/-- Substitute deduced type arguments into a type pattern. -/
def substitutePattern (p : TypePattern) (b : Bindings) : TypePattern :=
  match p with
  | .param i => match List.lookup i b with
    | some (.type q) => q
    | _ => p
  | .concrete _ => p
  | .ptr q => .ptr (substitutePattern q b)
  | .const_ q => .const_ (substitutePattern q b)
  | .lref q => .lref (substitutePattern q b)
  | .rref q => .rref (substitutePattern q b)
  | .classSpec n as => .classSpec n as

/-- [temp.friend]/5: a member of a specialization `S` of the class template is a friend
if deduction of the template parameters of `C` from `S` succeeds and
substituting the deduced arguments into the friend declaration produces a
declaration that corresponds to the member of the specialization (here: the
same return type). -/
def DependentMemberFriend.grantsTo (d : DependentMemberFriend) (S : List TypePattern)
    (memberRet : TypePattern) : Prop :=
  (deduceArgs [] (d.pattern.map ArgPattern.type) (S.map ArgPattern.type)).isSome ∧
    substitutePattern d.declaredRet ((deduceArgs [] (d.pattern.map ArgPattern.type) (S.map ArgPattern.type)).getD []) = memberRet

/-- The class template `A` of the example: `A<T>::B`, `A<T>::f`, `A<T>::D::g`, `A<T*>::h`, `A<T>::i`. -/
def clsA : EntityId := ⟨40⟩

/-- `template<class T> friend struct A<T>::B;` -/
def friendB : DependentMemberFriend :=
  { cls := clsA, pattern := [.param 0], endsWithSimpleTemplateId := true, declaresFunctionOrType := true,
    declaredRet := .classSpec "B" [], member := "B" }

/-- `template<class T> friend void A<T>::f();` declares `void f()`; `A<int>::f` is `int f()`. -/
def friendF : DependentMemberFriend :=
  { cls := clsA, pattern := [.param 0], endsWithSimpleTemplateId := true, declaresFunctionOrType := true,
    declaredRet := .concrete (QualType.unqual (.fundamental .void)), member := "f" }

/-- `template<class T> friend int *A<T*>::h();` -/
def friendH : DependentMemberFriend :=
  { cls := clsA, pattern := [.ptr (.param 0)], endsWithSimpleTemplateId := true, declaresFunctionOrType := true,
    declaredRet := .ptr (.concrete (QualType.unqual (.fundamental .int))), member := "h" }

/-- `template<class T> friend void A<T>::D::g();`: the nested-name-specifier `A<T>::D` does
not end with a `simple-template-id`. -/
def friendG : DependentMemberFriend :=
  { cls := clsA, pattern := [.param 0], endsWithSimpleTemplateId := false, declaresFunctionOrType := true,
    declaredRet := .concrete (QualType.unqual (.fundamental .void)), member := "g" }

/-- The specialization `A<int>` (as the argument `S` of the deduction). -/
def specInt : List TypePattern := [.concrete (QualType.unqual (.fundamental .int))]

/-- The specialization `A<int*>`. -/
def specIntPtr : List TypePattern := [.ptr (.concrete (QualType.unqual (.fundamental .int)))]

/-- The specialization `A<float*>`. -/
def specFloatPtr : List TypePattern := [.ptr (.concrete (QualType.unqual (.fundamental .float)))]

/-- The declarations are well-formed except `A<T>::D::g`. -/
example : ∀ r ∈ friendB.requirements ++ friendH.requirements, r.holds := by
  intro r hr
  simp only [DependentMemberFriend.requirements, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  · rfl
  · rfl
  · exact ⟨specInt, by decide⟩
  · rfl
  · rfl
  · exact ⟨specIntPtr, by decide⟩

example : ¬ (friendG.requirements)[1].holds := by simp [DependentMemberFriend.requirements, friendG]

/-- Friendship is granted to `A<int>::B` (deduction of `T` from `A<int>` succeeds and the
substituted declaration `struct A<int>::B` corresponds to the member). -/
example : friendB.grantsTo specInt (.classSpec "B" []) := by
  unfold DependentMemberFriend.grantsTo friendB specInt
  decide

/-- Friendship is not granted to `A<int>::f()`: the substituted declaration returns `void`,
but the member `A<int>::f` returns `int`. -/
example : ¬ friendF.grantsTo specInt (.concrete (QualType.unqual (.fundamental .int))) := by
  unfold DependentMemberFriend.grantsTo friendF specInt
  decide

/-- Friendship is granted to `A<int*>::h()` and `A<float*>::h()`: both return `int*`. -/
example : friendH.grantsTo specIntPtr (.ptr (.concrete (QualType.unqual (.fundamental .int)))) := by
  unfold DependentMemberFriend.grantsTo friendH specIntPtr
  decide

example : friendH.grantsTo specFloatPtr (.ptr (.concrete (QualType.unqual (.fundamental .int)))) := by
  unfold DependentMemberFriend.grantsTo friendH specFloatPtr
  decide

/-! ## Further restrictions -/

/-- [temp.friend]/6: a friend template shall not be declared in a local class. -/
def noFriendTemplateInLocalClass (inLocalClass isTemplate : Bool) : Requirement :=
  { holds := inLocalClass → isTemplate = false }

/-- [temp.friend]/7: friend declarations shall not declare partial specializations. -/
def noPartialSpecializationFriend (declaresPartialSpecialization : Bool) : Requirement :=
  { holds := declaresPartialSpecialization = false }

/-- `template<class T> friend class A<T*>;` is an error. -/
example : ¬ (noPartialSpecializationFriend true).holds := by simp [noPartialSpecializationFriend]

/-- Does the friend kind name a specialization of a template? -/
def FriendKind.isTemplateSpecialization : FriendKind → Bool
  | .functionTemplateSpecialization _ | .classTemplateSpecialization _ => true
  | _ => false

/-- [temp.friend]/8: when a friend declaration refers to a specialization of a function
template, the function parameter declarations shall not include default
arguments, nor shall `inline`, `constexpr` or `consteval` be used. -/
def specializationFriendRequirements (d : FriendDecl) : List Requirement :=
  if d.kind.isTemplateSpecialization then
    [ { holds := d.hasDefaultArgument = false }, { holds := d.hasInlineConstexprConsteval = false } ]
  else []

/-- [temp.friend]/9: a non-template friend declaration with a `requires-clause` shall be a
definition; a friend function template with a constraint that depends on a
template parameter from an enclosing template shall be a definition. -/
def constrainedFriendRequirements (d : FriendDecl) : List Requirement :=
  [ { holds := (d.hasRequiresClause ∧ d.isTemplate = false) → d.isDefinition = true }
  , { holds := (d.isTemplate ∧ d.hasRequiresClause ∧ d.constraintDependsOnEnclosing) → d.isDefinition = true } ]

/-- [temp.friend]/9: such a constrained friend function or function template declaration does
not declare the same function or function template as a declaration in any
other scope. -/
def constrainedFriendIsDistinct (d : FriendDecl) (otherScopeDeclarations : List FriendDecl) : Prop :=
  ((d.hasRequiresClause ∧ d.isTemplate = false) ∨ (d.isTemplate ∧ d.hasRequiresClause ∧ d.constraintDependsOnEnclosing)) →
    ∀ d' ∈ otherScopeDeclarations, d' ≠ d

end CppStd.Templates.Part02

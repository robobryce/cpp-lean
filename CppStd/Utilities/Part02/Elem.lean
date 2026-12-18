import CppStd.Utilities.Part02.Types
import CppStd.Utilities.Part02.Class

/-!
# [tuple.elem]/8: why `get` is a non-member function

The note explains a design decision: had element access been a member
function template of `tuple`, generic code would have had to spell
`t.template get<I>()`. We model the parsing rule it relies on
([temp.names]/4: when a `<` after a name starts a template-argument-list)
for the two possible forms of `get`, and prove that the non-member form
chosen by the standard never requires the `template` keyword, while the
member alternative does for a type-dependent object expression.
-/

namespace CppStd.Utilities.Part02

open CppStd

/-! ## Call sites -/

/-- The static type of the object expression `e` in `get<I>(e)` or
`e.get<I>()`, as known at template definition time: either a type that is
known (`tuple<int, double>&`) or one that depends on a template parameter
(`T&` for a template parameter `T`), see [temp.dep.type]. -/
inductive ObjectStaticType where
  /-- A type not depending on a template parameter. -/
  | concrete (t : Ty)
  /-- A type that depends on a template parameter. -/
  | dependent
  deriving DecidableEq, Repr

/-- Does the type of the object expression depend on a template parameter? -/
def ObjectStaticType.isDependent : ObjectStaticType → Bool
  | .concrete _ => false
  | .dependent => true

/-- The two ways the library could provide `get<I>` ([tuple.elem] before /1):
the non-member function template `get<I>(e)` that the standard specifies, or
a member function template `template<size_t I> tuple_element_t<I, tuple<Types...>>& get() &;`
of `tuple<Types...>` ([tuple.tuple]) invoked as `e.get<I>()`. -/
inductive AccessForm where
  /-- `get<I>(e)`: an unqualified name, declared in namespace `std`. -/
  | nonMember
  /-- `e.get<I>()` / `e.template get<I>()`: a member of the class template. -/
  | member
  deriving DecidableEq, Repr

/-- A call site of element access: `get<I>(e)`, `e.get<I>()` or
`e.template get<I>()`. -/
structure CallSite where
  /-- The static type of the object expression `e`. -/
  objectType : ObjectStaticType
  /-- Whether the member access is spelled with the `template` keyword
  (`e.template get<I>()`); irrelevant to the non-member form. -/
  usesTemplateKeyword : Bool
  deriving DecidableEq, Repr

/-! ## [temp.names]/4: when `<` starts a template-argument-list -/

/-- [temp.names]/4: whether the `<` following the name `get` is interpreted
as the delimiter of a template-argument-list (and not as less-than).

* Non-member form: `get` is an unqualified name for which name lookup
  "either finds one or more functions or finds nothing", so the `<` always
  starts a template-argument-list, whether or not `e` has a dependent type.
* Member form: name lookup of `get` in the object expression's class finds
  a declaration of a template only if the object type is not dependent; for
  a dependent object type nothing is found at template definition time, and
  the `<` starts a template-argument-list only if the name follows the
  keyword `template` in the class-member-access expression. -/
def lessIsTemplateArgDelimiter (site : CallSite) (form : AccessForm) : Bool :=
  match form with
  | .nonMember => true
  | .member => site.usesTemplateKeyword || !site.objectType.isDependent

/-- The conformance of the call site: it is well-formed exactly when its
`<` is a template-argument-list delimiter ([temp.names]/4); otherwise
`e.get<I>()` parses as `(e.get < I) > ()` and is ill-formed. -/
def callSiteConformance (site : CallSite) (form : AccessForm) : Conformance :=
  if lessIsTemplateArgDelimiter site form then .wellFormed else .illFormed

/-- The call site needs the `template` keyword for the given form: written
without the keyword it is ill-formed. -/
def requiresTemplateKeyword (site : CallSite) (form : AccessForm) : Bool :=
  callSiteConformance { site with usesTemplateKeyword := false } form == .illFormed

/-! ## The content of the note -/

/-- [tuple.elem]/8: the non-member `get<I>(e)` never requires the `template`
keyword, at any call site, including one whose object type depends on a
template parameter. -/
theorem requiresTemplateKeyword_nonMember (site : CallSite) :
    requiresTemplateKeyword site .nonMember = false := by
  simp [requiresTemplateKeyword, callSiteConformance, lessIsTemplateArgDelimiter]

/-- [tuple.elem]/8: every call of the non-member `get<I>(e)` is well-formed
as a template-id, whether the type of `e` is dependent or not. -/
theorem callSiteConformance_nonMember (site : CallSite) :
    callSiteConformance site .nonMember = .wellFormed := by
  simp [callSiteConformance, lessIsTemplateArgDelimiter]

/-- [tuple.elem]/8: the member form requires the `template` keyword exactly
when the type of the object expression depends on a template parameter. -/
theorem requiresTemplateKeyword_member (site : CallSite) :
    requiresTemplateKeyword site .member = site.objectType.isDependent := by
  simp [requiresTemplateKeyword, callSiteConformance, lessIsTemplateArgDelimiter,
    ObjectStaticType.isDependent]
  cases site.objectType <;> simp

/-- [tuple.elem]/8: there is a call site (a generic function's parameter of
dependent type) at which the member form, written without the keyword, is
ill-formed: `template<class T> void f(T& t) { auto& r = t.get<0>(); }`. -/
theorem memberForm_illFormed_of_dependent :
    callSiteConformance ⟨ObjectStaticType.dependent, false⟩ .member = .illFormed := by
  simp [callSiteConformance, lessIsTemplateArgDelimiter, ObjectStaticType.isDependent]

/-- [temp.names]/4 example, `t.template get<0>()`: with the keyword, the
member form is well-formed for every call site, dependent or not. -/
theorem memberForm_wellFormed_with_keyword (site : CallSite) :
    callSiteConformance { site with usesTemplateKeyword := true } .member = .wellFormed := by
  simp [callSiteConformance, lessIsTemplateArgDelimiter]

/-- For an object of a concrete tuple type, the member form is well-formed
without the keyword as well: name lookup finds the member template. -/
theorem memberForm_wellFormed_of_concrete (t : List Ty) :
    callSiteConformance ⟨.concrete (Ty.lref (Ty.tup t)), false⟩ .member = .wellFormed := by
  simp [callSiteConformance, lessIsTemplateArgDelimiter, ObjectStaticType.isDependent]

/-- [tuple.elem]/8: the two forms agree on concrete call sites (both are
well-formed without the keyword) and differ exactly on dependent ones, where
only the non-member form chosen by the standard is well-formed without the
keyword. -/
theorem callSiteConformance_member_iff (site : CallSite) (h : site.usesTemplateKeyword = false) :
    callSiteConformance site .member = .wellFormed ↔ site.objectType.isDependent = false := by
  simp [callSiteConformance, lessIsTemplateArgDelimiter, h]

/-! ## Relation to the synopsis -/

/-- The form of element access that the synopsis ([tuple.syn]) and [tuple.elem]
specify: both `get` overload sets are non-member function templates. -/
def SynopsisEntity.accessForm : SynopsisEntity → Option AccessForm
  | .getByIndex | .getByType => some .nonMember
  | _ => none

/-- [tuple.elem]/8: the `get` overloads of the synopsis (`get<I>` and
`get<T>`) are non-member function templates, so at every call site they are
well-formed template-ids and never require the `template` keyword. -/
theorem SynopsisEntity.get_never_requires_template_keyword
    (e : SynopsisEntity) (site : CallSite) (form : AccessForm)
    (h : e.accessForm = some form) :
    requiresTemplateKeyword site form = false ∧ callSiteConformance site form = .wellFormed := by
  cases e <;> simp_all [SynopsisEntity.accessForm] <;> subst h <;>
    simp [requiresTemplateKeyword_nonMember, callSiteConformance_nonMember]

/-! ## Checks -/

-- Generic code `template<class T> void f(T& t)`: `t.get<0>()` is ill-formed
-- (`<` is read as less-than), `t.template get<0>()` is OK.
#guard requiresTemplateKeyword ⟨.dependent, false⟩ .member = true
#guard callSiteConformance ⟨.dependent, false⟩ .member = .illFormed
#guard callSiteConformance ⟨.dependent, true⟩ .member = .wellFormed
-- `get<0>(t)` is OK with no keyword, dependent or not.
#guard requiresTemplateKeyword ⟨.dependent, false⟩ .nonMember = false
#guard callSiteConformance ⟨.dependent, false⟩ .nonMember = .wellFormed
-- For `tuple<int, double> td;` both `td.get<0>()` and `get<0>(td)` would be OK.
#guard requiresTemplateKeyword ⟨.concrete (Ty.lref (Ty.tup [Ty.int, Ty.double])), false⟩ .member = false
#guard callSiteConformance ⟨.concrete (Ty.lref (Ty.tup [Ty.int, Ty.double])), false⟩ .member = .wellFormed
-- The synopsis provides `get` as a non-member.
#guard SynopsisEntity.getByIndex.accessForm = some .nonMember
#guard SynopsisEntity.getByType.accessForm = some .nonMember
#guard SynopsisEntity.tuple.accessForm = none

end CppStd.Utilities.Part02

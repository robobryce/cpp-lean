import CppStd.Overloading.Part01.Viable

/-!
# Candidate functions and argument lists: general ([over.match.funcs.general])
-/

namespace CppStd.Overloading.Part01

/-! ## [over.match.funcs.general]/2–4: the implicit object parameter -/

/-- The class used to define the type of the implicit object parameter of a
function ([over.match.funcs.general]/4): for a conversion function, the class
of the implied object argument; for a non-conversion function nominated by a
`using`-declaration in a derived class, the derived class; otherwise the class
of which the function is a direct member. -/
structure ImplicitObjectContext where
  /-- Class of the implied object argument. -/
  impliedObjectClass : Option EntityId := none
  /-- Derived class nominating the function by a `using`-declaration. -/
  usingNomination : Option EntityId := none
  deriving Repr, Inhabited

/-- [over.match.funcs.general]/4: the type of the implicit object parameter of
a member function of class `X` with cv-qualification `cv` and ref-qualifier
`ref`: "lvalue reference to `cv X`" without a ref-qualifier or with `&`, and
"rvalue reference to `cv X`" with `&&`. -/
def implicitObjectParamType (X : EntityId) (cv : CV) (ref : RefQualifier) : QualType :=
  match ref with
  | some .rvalue => rvalueRefTo (classQual cv X)
  | _ => lvalueRefTo (classQual cv X)

/-- [over.match.funcs.general]/4: the class of which `f` is considered a member
for the purpose of defining the type of the implicit object parameter. -/
def classForImplicitObject (ctx : ImplicitObjectContext) (f : Function) : Option EntityId :=
  if f.isConversionFunction then ctx.impliedObjectClass
  else (ctx.usingNomination <|> f.memberOf?)

/-- [over.match.funcs.general]/2: the implicit object parameter of `f`, if
it has one: an extra first parameter representing the object for which the
member function has been called. An implicit object member function that is
not a constructor always has one; a static member function has one only if the
argument list includes an implied object argument, and that parameter matches
any object ([over.match.funcs.general]/4). -/
def implicitObjectParam? (ctx : ImplicitObjectContext) (impliedObject : Bool)
    (f : Function) : Option Param :=
  match f.kind with
  | .implicitObjectMember _ =>
      some { type := implicitObjectParamType ((classForImplicitObject ctx f).getD default) f.cv f.ref,
             restriction := .noUserDefined,
             unqualifiedObjectParam := f.ref.isNone }
  | .staticMember _ =>
      if impliedObject then some { matchesAnyObject := true, restriction := .noUserDefined } else none
  | _ => none

/-- The implicit object parameter retains its identity: no user-defined
conversion can be applied to achieve a type match with it
([over.match.funcs.general]/5). -/
theorem implicitObjectParam_noUserDefined (ctx : ImplicitObjectContext) (impliedObject : Bool)
    (f : Function) (p : Param) (h : implicitObjectParam? ctx impliedObject f = some p) :
    p.restriction = .noUserDefined := by
  unfold implicitObjectParam? at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · simp at h
  · simp at h

/-- The candidate function derived from a declaration: the implicit object
parameter, if any, is first in the parameter list ([over.match.funcs.general]/2)
and the parameter indices of default arguments are shifted accordingly. -/
def toCandidate (ctx : ImplicitObjectContext) (impliedObject : Bool) (f : Function) : Candidate :=
  let iop := implicitObjectParam? ctx impliedObject f
  { fn := f
    params := iop.elim [] (· :: []) ++ f.params.map Param.ofType
    variadic := f.variadic
    declarations := f.declarations.map fun d =>
      { d with defaults := d.defaults.map fun k => if iop.isSome then k + 1 else k } }

/-- [over.match.funcs.general]/3: the implied object argument is the first
argument of the argument list, denoting the object to be operated on. -/
def withImpliedObject (obj : Argument) (args : List Argument) : List Argument := obj :: args

/-- [over.match.funcs.general]/5: during overload resolution the implied
object argument is indistinguishable from other arguments: it is an ordinary
first argument. -/
theorem viable_impliedObject_ordinary (o : Oracles ICS) (c : Candidate) (obj : Argument)
    (args : List Argument) :
    viable o c (withImpliedObject obj args) = true ↔
      hasEnoughParameters (args.length + 1) c = true ∧ o.satisfied c = true ∧
        hasConversion o (args.length + 1) c 0 obj = true ∧
        ∀ (a : Argument) (i : Nat), args[i]? = some a → hasConversion o (args.length + 1) c (i + 1) a = true := by
  rw [viable_iff, withImpliedObject]
  simp only [List.length_cons]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, h₃ obj 0 List.getElem?_cons_zero, ?_⟩
    intro a i hi
    exact h₃ a (i + 1) (by rw [List.getElem?_cons_succ]; exact hi)
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, h₂, ?_⟩
    intro a i hi
    cases i with
    | zero =>
        rw [List.getElem?_cons_zero] at hi
        rw [← Option.some.inj hi]
        exact h₃
    | succ i => rw [List.getElem?_cons_succ] at hi; exact h₄ a i hi

/-! ## [over.match.funcs.general]/5: rvalues and the implicit object parameter -/

/-- [over.match.funcs.general]/5: for implicit object member functions declared
without a ref-qualifier, even if the implicit object parameter is not
const-qualified, an rvalue can be bound to the parameter as long as in all
other respects the argument can be converted to the parameter's type: the
conversion sequence does not depend on the value category of the argument. The
ranking of conversion sequences is therefore unaffected by the argument being
an rvalue. -/
def Oracles.bindsRvaluesToUnqualifiedObjectParams {ICS : Type} (o : Oracles ICS) : Prop :=
  ∀ (a : Argument) (p : Param), p.unqualifiedObjectParam →
    o.ics a p = o.ics { a with category := .lvalue } p

/-! ## [over.match.funcs.general]/6: one user-defined conversion -/

/-- [over.match.funcs.general]/6: other than in list-initialization only one
user-defined conversion is allowed in an implicit conversion sequence. -/
def Oracles.singleUserDefinedConversion {ICS : Type} (o : Oracles ICS) : Prop :=
  ∀ (a : Argument) (p : Param) (s : ICS), o.ics a p = some s → o.userDefinedConversions s ≤ 1

/-! ## [over.match.funcs.general]/7: conversion functions as candidates -/

/-- A conversion function of a class `S` considered as a candidate function
([over.match.funcs.general]/7): the result of a search for the
`conversion-function-id` `operator T` in `S`, which can find a specialization
of a conversion function template. -/
structure ConversionFunction where
  /-- The conversion function; `returnType` is its conversion-type-id. -/
  fn : Function
  /-- Hidden within `S` by another declaration. -/
  hidden : Bool := false
  /-- Whether the conversion function found is a template specialization
  (generated by template argument deduction, [over.match.funcs.general]/8). -/
  isTemplateSpecialization : Bool := false
  deriving Repr, Inhabited

/-- The permissible types of conversion functions in a context: one set for
non-explicit conversion functions and one set for explicit conversion functions
([over.match.funcs.general]/7). -/
structure PermissibleTypes where
  /-- Types that make a non-explicit conversion function a candidate. -/
  nonExplicit : QualType → Bool := fun _ => false
  /-- Types that make an explicit conversion function a candidate. -/
  explicit : QualType → Bool := fun _ => false

/-- All four cv-qualifications. -/
def allCV : List CV := [{}, CV.c, CV.v, CV.cv]

/-- [over.match.funcs.general]/7: if initializing an object, for any
permissible type `cv U`, `cv2 U`, `cv2 U&` and `cv2 U&&` are also permissible
types. -/
def objectPermissibleClosure (p : QualType → Bool) (q : QualType) : Bool :=
  p q ||
    (match q.ty with
     | .reference _ r => p r.removeCV
     | _ => p q.removeCV)

/-- The closure of the empty set of permissible types is empty. -/
theorem objectPermissibleClosure_false (q : QualType) :
    objectPermissibleClosure (fun _ => false) q = false := by
  simp only [objectPermissibleClosure]
  split <;> rfl

/-- Whether a conversion function yields a permissible type for
non-explicit conversion functions (`ne`) or for explicit ones (`ex`), and is
therefore a candidate ([over.match.funcs.general]/7). -/
def ConversionFunction.isCandidate (initObject : Bool) (pt : PermissibleTypes)
    (cf : ConversionFunction) : Bool :=
  let ok (p : QualType → Bool) (q : QualType) : Bool :=
    if initObject then objectPermissibleClosure p q else p q
  !cf.hidden && !cf.isTemplateSpecialization &&
    (if ok pt.explicit cf.fn.returnType then true
     else ok pt.nonExplicit cf.fn.returnType && !cf.fn.explicit)

/-- The non-template conversion functions of `S` that are candidate functions
([over.match.funcs.general]/7). -/
def conversionFunctionCandidates (initObject : Bool) (S : EntityId) (pt : PermissibleTypes)
    (fs : List ConversionFunction) : List Function :=
  (fs.filter fun cf => cf.fn.memberOf? == some S && cf.isCandidate initObject pt).map (·.fn)

/-- If the set of permissible types for explicit conversion functions is empty,
any candidates that are explicit are discarded ([over.match.funcs.general]/7):
no candidate is then explicit. -/
theorem conversionFunctionCandidates_noExplicit (initObject : Bool) (S : EntityId)
    (pt : PermissibleTypes) (fs : List ConversionFunction) (h : pt.explicit = fun _ => false)
    {f : Function} (hc : f ∈ conversionFunctionCandidates initObject S pt fs) :
    f.explicit = false := by
  simp only [conversionFunctionCandidates, List.mem_map, List.mem_filter, Bool.and_eq_true] at hc
  obtain ⟨cf', ⟨-, hc'⟩, hcf⟩ := hc
  subst hcf
  simp only [ConversionFunction.isCandidate, Bool.and_eq_true] at hc'
  obtain ⟨-, hc'⟩ := hc'
  have hex : (if initObject then objectPermissibleClosure pt.explicit cf'.fn.returnType
      else pt.explicit cf'.fn.returnType) = false := by
    rw [h]
    cases initObject <;> simp [objectPermissibleClosure_false]
  rw [hex] at hc'
  simp at hc'
  exact hc'.2.2

/-! ## [over.match.funcs.general]/8: function templates -/

/-- A function template whose candidate function template specializations are
generated using template argument deduction ([temp.over], [temp.deduct]). -/
structure FunctionTemplate where
  /-- The function template declaration. -/
  decl : Function
  /-- The specializations generated for an argument list; template argument
  deduction is owned by [temp.deduct]. -/
  specializations : List Argument → List Function
  deriving Inhabited

/-- [over.match.funcs.general]/8 footnote: the process of argument deduction
fully determines the parameter types of the specializations, which therefore
contain no template parameter types and are treated like non-template
functions. -/
def FunctionTemplate.fullyDeducts (t : FunctionTemplate) : Prop :=
  ∀ args, ∀ s ∈ t.specializations args, s.isTemplate = false

/-- [over.match.funcs.general]/8: the candidate functions generated from
function templates. If a constructor template or conversion function template
has a value-dependent `explicit`-specifier, deduction is performed first and
the generated specialization is then removed if the context admits only
candidates that are not explicit and the specialization is explicit. -/
def templateCandidates (admitsOnlyNonExplicit : Bool) (ts : List FunctionTemplate)
    (args : List Argument) : List Function :=
  ((ts.flatMap fun t => t.specializations args).filter fun s =>
    !(admitsOnlyNonExplicit && s.explicit)).map fun s => { s with isTemplate := false }

/-- A name can refer to function templates as well as non-template functions;
the candidates generated from the templates are combined with the
non-template candidate functions ([over.match.funcs.general]/8). -/
def combineCandidates (nonTemplate : List Function) (fromTemplates : List Function) :
    List Function :=
  fromTemplates ++ nonTemplate

/-! ## [over.match.funcs.general]/9: excluded candidates -/

/-- The referent of a reference type, or the type itself. -/
def referent (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => r
  | _ => q

/-- [over.match.funcs.general]/9: a defaulted move special member function
that is defined as deleted is excluded from the set of candidate functions in
all contexts. -/
def isExcludedMoveDeleted (c : Candidate) : Bool := c.fn.defaultedMoveDeleted

/-- [over.match.funcs.general]/9: a constructor inherited from class type `C`
that has a first parameter of type "reference to `cv1 P`" is excluded when
constructing an object of type `cv2 D` if the argument list has exactly one
argument and `C` is reference-related to `P` and `P` is reference-related to
`D` ([class.inhctor.init]); `referenceRelated` is owned by [dcl.init.ref]. -/
def isExcludedInheritedConstructor (referenceRelated : QualType → QualType → Bool)
    (c : Candidate) (args : List Argument) : Bool :=
  match c.fn.inheritedFrom, c.params with
  | some C, p :: _ =>
      args.length == 1 && p.type.ty.isReference &&
        referenceRelated (classQual {} C) (referent p.type) &&
        referenceRelated (referent p.type) (classQual {} (c.fn.memberOf?.getD default))
  | _, _ => false

/-- The candidates remaining after the exclusions of [over.match.funcs.general]/9. -/
def afterExclusions (referenceRelated : QualType → QualType → Bool) (args : List Argument)
    (cs : List Candidate) : List Candidate :=
  cs.filter fun c => !isExcludedMoveDeleted c && !isExcludedInheritedConstructor referenceRelated c args

end CppStd.Overloading.Part01

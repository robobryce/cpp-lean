import CppStd.Overloading.Part01.Resolve

/-!
# Overload resolution for initialization: [over.match.ctor], [over.match.copy],
# [over.match.conv], [over.match.ref], [over.match.list]
-/

namespace CppStd.Overloading.Part01

/-- The kinds of initialization that submit to overload resolution
([dcl.init]). -/
inductive InitializationKind where
  /-- Direct-initialization. -/
  | direct
  /-- Copy-initialization from an expression of the same or a derived class
  type. -/
  | copy
  /-- Default-initialization. -/
  | default
  /-- Direct-list-initialization. -/
  | directList
  /-- Copy-list-initialization. -/
  | copyList
  deriving Repr, DecidableEq, Inhabited

/-- [over.match.ctor]/1: for direct-initialization or default-initialization
(including default-initialization in the context of copy-list-initialization)
the candidate functions are all the constructors of the class; otherwise only
the non-explicit constructors are candidates. -/
def InitializationKind.admitsExplicit : InitializationKind → Bool
  | .direct | .default | .directList => true
  | .copy | .copyList => false

/-- Whether the initialization is a copy-initialization, in which an explicit
constructor chosen makes the initialization ill-formed. -/
def InitializationKind.isCopyInitialization : InitializationKind → Bool
  | .copy | .copyList => true
  | _ => false

/-! ## [over.match.ctor] -/

/-- Direct- or default-initialization of an object of class type, or
copy-initialization from an expression of the same or a derived class type
([over.match.ctor]/1). -/
structure ConstructorInitialization where
  /-- The class of the object being initialized. -/
  cls : EntityId
  /-- Kind of initialization. -/
  kind : InitializationKind := .direct
  /-- All constructors of the class. -/
  constructors : List Function := []
  /-- The arguments of the initializer: the expression-list or
  assignment-expression of the initializer. -/
  initializerArguments : List Argument := []
  deriving Repr, Inhabited

/-- The candidate constructors ([over.match.ctor]/1). -/
def ConstructorInitialization.candidateFunctions (ci : ConstructorInitialization) :
    List Function :=
  ci.constructors.filter fun c => ci.kind.admitsExplicit || !c.explicit

/-- [over.match.ctor]/1: the argument list is the expression-list or
assignment-expression of the initializer; for default-initialization it is
empty. -/
def ConstructorInitialization.arguments (ci : ConstructorInitialization) : List Argument :=
  if ci.kind == .default then [] else ci.initializerArguments

/-- The overload context of initialization by constructor. -/
def ConstructorInitialization.context (ci : ConstructorInitialization) : OverloadContext :=
  ⟨.constructorInitialization, ci.candidateFunctions.map (toCandidate {} false), ci.arguments⟩

/-- [over.match.ctor]/1: overload resolution selects the constructor. -/
def ConstructorInitialization.resolution (o : Oracles ICS) (ci : ConstructorInitialization) :
    Option Candidate := resolve o ci.context

/-- [over.match.ctor]/1: for default-initialization in the context of
copy-list-initialization, if an explicit constructor is chosen, the
initialization is ill-formed. -/
def ConstructorInitialization.conformance (o : Oracles ICS) (ci : ConstructorInitialization) :
    Conformance :=
  match ci.resolution o with
  | some c =>
      if ci.kind.isCopyInitialization && c.fn.explicit then .illFormed
      else invocationConformance o ci.context
  | none => .illFormed

theorem ConstructorInitialization_conformance_explicit (o : Oracles ICS)
    (ci : ConstructorInitialization) {c : Candidate} (h : ci.resolution o = some c)
    (hk : ci.kind.isCopyInitialization) (he : c.fn.explicit) :
    ci.conformance o = .illFormed := by
  simp only [ConstructorInitialization.conformance, h, hk, he]
  rfl

/-- For default-initialization the argument list is empty, so only candidates
with no required parameters can be viable. -/
theorem ConstructorInitialization_default_empty (ci : ConstructorInitialization)
    (h : ci.kind = .default) : ci.arguments = [] := by simp [ConstructorInitialization.arguments, h]

/-! ## [over.match.copy] -/

/-- Copy-initialization of an object of class type `cv1 T` from an initializer
expression ([over.match.copy]/1). -/
structure CopyInitialization where
  /-- The class `T` of the object being initialized. -/
  cls : EntityId := default
  /-- Constructors of `T`. -/
  constructors : List Function := []
  /-- The initializer expression, whose type is `cv S` when it is of class
  type. -/
  initializer : Argument := default
  /-- Conversion functions declared in `S` (and its base classes), when the
  initializer expression is of class type `cv S`. -/
  conversionFunctions : List ConversionFunction := []
  /-- Whether a temporary object is being initialized to be bound to the
  first parameter of a constructor whose parameter is of type "reference to
  `cv2 T`", the constructor being called with a single argument in the
  context of direct-initialization of an object of type `cv3 T`: then the
  permissible types for explicit conversion functions are the same as for
  non-explicit ones. -/
  temporaryForConstructorReference : Bool := false
  /-- Whether the second class is derived from the first ([dcl.init]). -/
  isDerivedFrom : EntityId → EntityId → Bool := fun _ _ => false

/-- The class `S` of the initializer expression, if it has class type. -/
def CopyInitialization.sourceClass? (ci : CopyInitialization) : Option EntityId :=
  classId? ci.initializer.type

/-- [over.match.copy]/1: the candidate functions are the non-explicit
constructors of `T` and, when the initializer expression is of class type
`cv S`, the conversion functions of `S` whose conversion type is `T` or a
class derived from `T` (permissible for non-explicit conversion functions),
with the same permissible types for explicit conversion functions only in the
case of a temporary bound to a constructor's reference parameter. -/
def CopyInitialization.permissibleTypes (ci : CopyInitialization) : PermissibleTypes where
  nonExplicit := fun q => match classId? q with
    | some U => U == ci.cls || ci.isDerivedFrom U ci.cls
    | none => false
  explicit := fun q =>
    if ci.temporaryForConstructorReference then
      match classId? q with
      | some U => U == ci.cls || ci.isDerivedFrom U ci.cls
      | none => false
    else false

def CopyInitialization.candidateFunctions (ci : CopyInitialization) : List Candidate :=
  (ci.constructors.filter fun c => !c.explicit).map (toCandidate {} false) ++
    (ci.sourceClass?.elim [] fun S =>
      conversionFunctionCandidates false S ci.permissibleTypes ci.conversionFunctions).map
      (toCandidate { impliedObjectClass := ci.sourceClass? } false)

/-- [over.match.copy]/2: in both cases, the argument list has one argument,
which is the initializer expression; it is compared against the first
parameter of the constructors and the object parameter of the conversion
functions. -/
def CopyInitialization.context (ci : CopyInitialization) : OverloadContext :=
  ⟨.copyInitialization, ci.candidateFunctions, [ci.initializer]⟩

def CopyInitialization.resolution (o : Oracles ICS) (ci : CopyInitialization) : Option Candidate :=
  resolve o ci.context

/-- The single argument is compared against the first parameter (or implicit
object parameter) of every candidate. -/
theorem CopyInitialization_viable_iff (o : Oracles ICS) (ci : CopyInitialization) (c : Candidate) :
    viable o c ci.context.arguments = true ↔
      hasEnoughParameters 1 c = true ∧ o.satisfied c = true ∧
        hasConversion o 1 c 0 ci.initializer = true := by
  simp only [CopyInitialization.context, viable_iff, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, h₃ ci.initializer 0 (by simp)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun a i hi => ?_⟩
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero] at hi
        rw [← Option.some.inj hi]; exact h₃
    | succ i => simp at hi

/-! ## [over.match.conv] -/

/-- Initialization of an object of non-class type `cv T` from an initializer
expression of class type, by a conversion function ([over.match.conv]/1). -/
structure ConversionInitialization where
  /-- The type `T` of the object being initialized. -/
  targetType : QualType := voidType
  /-- Whether the initialization is a direct-initialization. -/
  direct : Bool := false
  /-- The initializer expression, of class type. -/
  initializer : Argument := default
  /-- Conversion functions declared in the initializer's class (and its base
  classes, when not hidden). -/
  conversionFunctions : List ConversionFunction := []
  /-- Whether a type can be converted to another via a standard conversion
  sequence ([over.ics.scs]). -/
  hasStandardConversion : QualType → QualType → Bool := fun _ _ => false
  /-- Whether a type can be converted to another with a (possibly trivial)
  qualification conversion ([conv.qual]). -/
  hasQualificationConversion : QualType → QualType → Bool := fun _ _ => false

/-- [over.match.conv]/1: the permissible types for non-explicit conversion
functions are those that can be converted to `T` via a standard conversion
sequence; for direct-initialization, the permissible types for explicit
conversion functions are those that can be converted to `T` with a (possibly
trivial) qualification conversion; otherwise there are none. -/
def ConversionInitialization.permissibleTypes (ci : ConversionInitialization) : PermissibleTypes
    where
  nonExplicit := fun q => ci.hasStandardConversion q ci.targetType
  explicit := fun q =>
    if ci.direct then ci.hasQualificationConversion q ci.targetType else false

def ConversionInitialization.sourceClass? (ci : ConversionInitialization) : Option EntityId :=
  classId? ci.initializer.type

def ConversionInitialization.candidateFunctions (ci : ConversionInitialization) : List Function :=
  ci.sourceClass?.elim [] fun S =>
    conversionFunctionCandidates false S ci.permissibleTypes ci.conversionFunctions

/-- [over.match.conv]/2: the argument list has one argument, the initializer
expression, compared against the object parameter of the conversion
functions. -/
def ConversionInitialization.context (ci : ConversionInitialization) : OverloadContext :=
  ⟨.conversionInitialization,
    ci.candidateFunctions.map (toCandidate { impliedObjectClass := ci.sourceClass? } false),
    [ci.initializer]⟩

def ConversionInitialization.resolution (o : Oracles ICS) (ci : ConversionInitialization) :
    Option Candidate := resolve o ci.context

/-- If the initialization is not a direct-initialization, no explicit
conversion function is a candidate ([over.match.conv]/1). -/
theorem ConversionInitialization_noExplicit (ci : ConversionInitialization)
    (hd : ¬ ci.direct) {f : Function} (h : f ∈ ci.candidateFunctions) : f.explicit = false := by
  have hpt : ci.permissibleTypes.explicit = fun _ => false := by
    funext q
    simp only [ConversionInitialization.permissibleTypes]
    cases hd' : ci.direct with
    | true => exact absurd hd' hd
    | false => rfl
  simp only [ConversionInitialization.candidateFunctions] at h
  cases hs : ci.sourceClass? with
  | none => rw [hs] at h; exact (List.not_mem_nil h).elim
  | some S =>
      rw [hs] at h
      exact conversionFunctionCandidates_noExplicit false S _ _ hpt h

/-! ## [over.match.ref] -/

/-- Initialization of a reference by a conversion function for direct
reference binding ([over.match.ref]/1). -/
structure ReferenceInitialization where
  /-- Kind of the reference "reference to `cv1 T`" being initialized. -/
  refKind : RefKind := .lvalue
  /-- The referenced type `cv1 T`. -/
  referencedType : QualType := voidType
  /-- Whether `T` is of function type (an lvalue of function type is converted
  to as an rvalue). -/
  referentIsFunction : Bool := false
  /-- Whether the initialization is a direct-initialization. -/
  direct : Bool := false
  /-- The initializer expression, of class type. -/
  initializer : Argument := default
  /-- Conversion functions declared in the initializer's class (and its base
  classes, when not hidden). -/
  conversionFunctions : List ConversionFunction := []
  /-- Whether `cv1 T` is reference-compatible with `cv2 T2` ([dcl.init.ref]). -/
  referenceCompatible : QualType → QualType → Bool := fun _ _ => false
  /-- Whether a type can be converted to another with a (possibly trivial)
  qualification conversion ([conv.qual]). -/
  hasQualificationConversion : QualType → QualType → Bool := fun _ _ => false

/-- [over.match.ref]/1: the set `R` of all lvalue reference types (when
converting to an lvalue) and of all non-reference types and rvalue reference
types (when converting to an rvalue or an lvalue of function type). -/
def ReferenceInitialization.inR (ri : ReferenceInitialization) (q : QualType) : Bool :=
  if ri.refKind == .lvalue && !ri.referentIsFunction then
    (match q.ty with | .reference .lvalue _ => true | _ => false)
  else (match q.ty with | .reference .lvalue _ => false | _ => true)

/-- The type `cv T2` of a permissible type `cv T2` or "reference to
`cv2 T2`". -/
def stripReference (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => r
  | _ => q

/-- [over.match.ref]/1: the permissible types for non-explicit conversion
functions are the members of `R` having the form `cv T2` or "reference to
`cv2 T2`" where `cv1 T` is reference-compatible with `cv2 T2`; for
direct-initialization, the permissible types for explicit conversion functions
are the members of `R` where `T2` can be converted to `T` with a (possibly
trivial) qualification conversion; otherwise there are none. -/
def ReferenceInitialization.permissibleTypes (ri : ReferenceInitialization) : PermissibleTypes
    where
  nonExplicit := fun q => ri.inR q && ri.referenceCompatible ri.referencedType (stripReference q)
  explicit := fun q =>
    if ri.direct then ri.inR q && ri.hasQualificationConversion (stripReference q) ri.referencedType
    else false

def ReferenceInitialization.sourceClass? (ri : ReferenceInitialization) : Option EntityId :=
  classId? ri.initializer.type

def ReferenceInitialization.candidateFunctions (ri : ReferenceInitialization) : List Function :=
  ri.sourceClass?.elim [] fun S =>
    conversionFunctionCandidates false S ri.permissibleTypes ri.conversionFunctions

/-- [over.match.ref]/2: the argument list has one argument, the initializer
expression, compared against the object parameter of the conversion
functions. -/
def ReferenceInitialization.context (ri : ReferenceInitialization) : OverloadContext :=
  ⟨.referenceBinding,
    ri.candidateFunctions.map (toCandidate { impliedObjectClass := ri.sourceClass? } false),
    [ri.initializer]⟩

def ReferenceInitialization.resolution (o : Oracles ICS) (ri : ReferenceInitialization) :
    Option Candidate := resolve o ri.context

/-! ## [over.match.list] -/

/-- List-initialization of an object of non-aggregate class type `T` or
formation of a list-initialization sequence ([over.match.list]/1). -/
structure ListInitialization where
  /-- The class `T`. -/
  cls : EntityId := default
  /-- Kind of list-initialization. -/
  kind : InitializationKind := .directList
  /-- All constructors of `T`. -/
  constructors : List Function := []
  /-- The initializer-list constructors of `T` ([dcl.init.list]). -/
  initializerListConstructors : List Function := []
  /-- Whether `T` has a default constructor. -/
  hasDefaultConstructor : Bool := false
  /-- The elements of the initializer list. -/
  elements : List Argument := []
  deriving Repr, Inhabited

/-- The first phase ([over.match.list]/1): performed if the initializer list
is not empty or `T` has no default constructor; the candidate functions are
the initializer-list constructors and the argument list consists of the
initializer list as a single argument. -/
def ListInitialization.firstPhaseContext (li : ListInitialization) : OverloadContext :=
  ⟨.constructorInitialization, li.initializerListConstructors.map (toCandidate {} false),
    [prval (.mk {} (.array (.mk {} (.fundamental .void)) (some li.elements.length)))]⟩

/-- The second phase: the candidate functions are all the constructors of `T`
and the argument list consists of the elements of the initializer list. -/
def ListInitialization.secondPhaseContext (li : ListInitialization) : OverloadContext :=
  ⟨.constructorInitialization, li.constructors.map (toCandidate {} false), li.elements⟩

/-- [over.match.list]/1: overload resolution selects the constructor in two
phases. The first phase is performed if the initializer list is not empty or
`T` has no default constructor; otherwise, or if no viable initializer-list
constructor is found, the second phase is performed. -/
def ListInitialization.resolution (o : Oracles ICS) (li : ListInitialization) : Option Candidate :=
  if !li.elements.isEmpty || !li.hasDefaultConstructor then
    if (viableSet o li.firstPhaseContext.candidates li.firstPhaseContext.arguments).isEmpty then
      resolve o li.secondPhaseContext
    else resolve o li.firstPhaseContext
  else resolve o li.secondPhaseContext

/-- In copy-list-initialization, if an explicit constructor is chosen, the
initialization is ill-formed ([over.match.list]/1). -/
def ListInitialization.conformance (o : Oracles ICS) (li : ListInitialization) : Conformance :=
  match li.resolution o with
  | some c =>
      if li.kind.isCopyInitialization && c.fn.explicit then .illFormed
      else if !c.isFunction || o.accessible c then .wellFormed else .illFormed
  | none => .illFormed

theorem ListInitialization_conformance_explicit (o : Oracles ICS) (li : ListInitialization)
    {c : Candidate} (h : li.resolution o = some c) (hk : li.kind.isCopyInitialization)
    (he : c.fn.explicit) : li.conformance o = .illFormed := by
  simp only [ListInitialization.conformance, h, hk, he]
  rfl

/-- If the initializer list is empty and `T` has a default constructor, the
first phase is skipped ([over.match.list]/1). -/
theorem ListInitialization_emptyList_skipsFirstPhase (o : Oracles ICS) (li : ListInitialization)
    (he : li.elements = []) (hd : li.hasDefaultConstructor) :
    li.resolution o = resolve o li.secondPhaseContext := by
  simp only [ListInitialization.resolution, he, List.isEmpty_nil, hd, Bool.not_true,
    Bool.false_or]
  simp

end CppStd.Overloading.Part01

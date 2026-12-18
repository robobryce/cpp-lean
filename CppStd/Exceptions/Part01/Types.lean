import CppStd.Core

/-!
# Exception types and handler matching: [except.throw]/3, [except.throw]/6, [except.handle]/1–3

Types that are incomplete, abstract, or related by derivation, and the
pointer conversions of [conv.ptr], [conv.qual] and [conv.fctptr] are defined
in other clauses; here they are parameters of `CppStd.Exceptions.Part01.TypeContext`
(minimal local definitions) and the rules of this clause are functions of them.
-/

namespace CppStd.Exceptions.Part01

open CppType QualType

mutual
  /-- Constructor tag of a `CppType`, used to compare types structurally. -/
  def cppTypeTag : CppType → Nat
    | fundamental _ => 0 | pointer _ => 1 | reference _ _ => 2 | array _ _ => 3
    | function _ _ _ _ _ _ => 4 | class_ _ => 5 | enum _ => 6 | memberPointer _ _ => 7
  /-- Structural equality test for `CppType`; `CppType` and `QualType` carry no
  instances in `CppStd.Core`. -/
  def cppTypeEqb : CppType → CppType → Bool
    | fundamental a, fundamental b => decide (a = b)
    | pointer p, pointer q => qualTypeEqb p q
    | reference k₁ p, reference k₂ q => decide (k₁ = k₂) && qualTypeEqb p q
    | array p n₁, array q n₂ => qualTypeEqb p q && decide (n₁ = n₂)
    | function r₁ ps₁ v₁ cv₁ rf₁ n₁, function r₂ ps₂ v₂ cv₂ rf₂ n₂ =>
        qualTypeEqb r₁ r₂ && listEqbs ps₁ ps₂ && decide (v₁ = v₂) && decide (cv₁ = cv₂) &&
          decide (rf₁ = rf₂) && decide (n₁ = n₂)
    | class_ a, class_ b => decide (a = b)
    | enum a, enum b => decide (a = b)
    | memberPointer c₁ p, memberPointer c₂ q => decide (c₁ = c₂) && qualTypeEqb p q
    | a, b => cppTypeTag a == cppTypeTag b
  /-- Structural equality test for `QualType`. -/
  def qualTypeEqb : QualType → QualType → Bool
    | .mk c₁ t₁, .mk c₂ t₂ => decide (c₁ = c₂) && cppTypeEqb t₁ t₂
  /-- Structural equality test for a parameter-type-list. -/
  def listEqbs : List QualType → List QualType → Bool
    | [], [] => true
    | x :: xs, y :: ys => qualTypeEqb x y && listEqbs xs ys
    | _, _ => false
end

theorem cppTypeTag_distinct (a _b : CppType) (hna : ∀ x, a ≠ fundamental x) (hnp : ∀ x, a ≠ pointer x)
    (hnr : ∀ k x, a ≠ reference k x) (hna2 : ∀ x n, a ≠ array x n)
    (hnf : ∀ r p v c q n, a ≠ function r p v c q n) (hnc : ∀ x, a ≠ class_ x)
    (hne : ∀ x, a ≠ enum x) (hnm : ∀ c x, a ≠ memberPointer c x) : False := by
  cases a <;> first
    | exact hna _ rfl
    | exact hnp _ rfl
    | exact hnr _ _ rfl
    | exact hna2 _ _ rfl
    | exact hnf _ _ _ _ _ _ rfl
    | exact hnc _ rfl
    | exact hne _ rfl
    | exact hnm _ _ rfl

theorem cppTypeEqb_iff (a : CppType) : ∀ b, cppTypeEqb a b = true ↔ a = b := by
  refine @CppType.rec (fun q => ∀ r, qualTypeEqb q r = true ↔ q = r)
      (fun a => ∀ b, cppTypeEqb a b = true ↔ a = b)
      (fun ps => ∀ qs, listEqbs ps qs = true ↔ ps = qs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  case refine_1 => intro _ t ih; intro r; cases r <;> rw [qualTypeEqb.eq_def] <;> simp_all
  case refine_2 => intro t; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all
  case refine_3 => intro q ih; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all
  case refine_4 => intro k q ih; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all
  case refine_5 => intro q n ih; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all
  case refine_6 => intro r ps v cv rf n ihr ihps; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all [and_assoc]
  case refine_7 => intro id; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all
  case refine_8 => intro id; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all
  case refine_9 => intro c q ih; intro b; cases b <;> rw [cppTypeEqb.eq_def] <;> simp only [cppTypeTag] <;> simp_all
  case refine_10 => intro qs; cases qs <;> rw [listEqbs.eq_def] <;> simp_all
  case refine_11 => intro x xs ihx ihs; intro qs; cases qs <;> rw [listEqbs.eq_def] <;> simp_all

theorem qualTypeEqb_iff (q r : QualType) : qualTypeEqb q r = true ↔ q = r := by
  cases q with | mk c₁ t₁ => cases r with | mk c₂ t₂ => simp [qualTypeEqb, cppTypeEqb_iff]

instance : DecidableEq QualType := fun a b =>
  if h : qualTypeEqb a b = true then isTrue (qualTypeEqb_iff a b |>.mp h)
  else isFalse fun e => h (by rw [← e]; exact (qualTypeEqb_iff a a).mpr rfl)

instance : DecidableEq CppType := fun a b =>
  if h : cppTypeEqb a b = true then isTrue (cppTypeEqb_iff a b |>.mp h)
  else isFalse fun e => h (by rw [← e]; exact (cppTypeEqb_iff a a).mpr rfl)

/-! ## Class hierarchy ([class.derivation], [class.member.lookup]) -/

/-- Direct base-class relations of a program. Only public bases are recorded,
since a non-public base is never a "public base class" for the purposes of
[except.handle]/3. -/
structure ClassHierarchy where
  /-- Direct public base classes of each class ([class.derivation.general]/1). -/
  directPublicBases : List (EntityId × List EntityId)
  /-- Pairs `(B, D)` such that `B` is an ambiguous base class of `D`
  ([class.member.lookup]/1, [conv.ptr]/3 "ambiguous classes"). -/
  ambiguousBases : List (EntityId × EntityId)
  deriving Repr, DecidableEq, Inhabited

namespace ClassHierarchy

/-- Direct public bases of `c`. -/
def directBases (h : ClassHierarchy) (c : EntityId) : List EntityId :=
  (h.directPublicBases.lookup c).getD []

/-- Every class mentioned in the hierarchy. -/
def classes (h : ClassHierarchy) : List EntityId :=
  ((h.directPublicBases.flatMap fun (c, bs) => c :: bs) ++
    (h.ambiguousBases.flatMap fun (b, d) => [b, d])).eraseDups

/-- `reaches fuel d b`: `b` is a base class of `d` through a chain of direct
public bases ([class.derivation]/2). `fuel` bounds the chain length. -/
def reaches (h : ClassHierarchy) : Nat → EntityId → EntityId → Bool
  | 0, _, _ => false
  | fuel + 1, d, b => d == b || (h.directBases d).any fun x => h.reaches fuel x b

/-- Enough fuel for any chain of distinct classes. -/
def fuel (h : ClassHierarchy) : Nat := h.classes.length + 1

theorem reaches_refl (h : ClassHierarchy) (n : Nat) (c : EntityId) :
    h.reaches (n + 1) c c = true := by simp [reaches]

/-- More fuel finds at least as many base classes. -/
theorem reaches_mono (h : ClassHierarchy) : ∀ n d b, h.reaches n d b = true → h.reaches (n + 1) d b = true := by
  intro n
  induction n with
  | zero => intro d b hb; simp [reaches] at hb
  | succ n ih =>
      intro d b hb
      have e1 : h.reaches (n + 1) d b = (d == b || (h.directBases d).any fun x => h.reaches n x b) := rfl
      have e2 : h.reaches (n + 2) d b = (d == b || (h.directBases d).any fun x => h.reaches (n + 1) x b) := rfl
      rw [e1] at hb
      rw [e2]
      cases hdb : d == b with
      | true => simp only [Bool.true_or]
      | false =>
          rw [hdb] at hb
          simp only [Bool.false_or] at hb ⊢
          have hall : (h.directBases d).any (fun x => h.reaches (n + 1) x b) = true := by
            obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp hb
            exact List.any_eq_true.mpr ⟨x, hx, ih x b hx'⟩
          rw [hall]

theorem reaches_direct (h : ClassHierarchy) (n : Nat) (d b : EntityId)
    (hb : b ∈ h.directBases d) : h.reaches (n + 2) d b = true := by
  have e : h.reaches (n + 2) d b = (d == b || (h.directBases d).any fun x => h.reaches (n + 1) x b) := rfl
  rw [e]
  cases hdb : d == b with
  | true => simp only [Bool.true_or]
  | false =>
      simp only [Bool.false_or]
      exact List.any_eq_true.mpr ⟨b, hb, reaches_refl h n b⟩

end ClassHierarchy

/-! ## Exception specification ([except.spec]/1) -/

/-- The predicate "this function cannot exit via an exception"
([except.spec]/1). -/
inductive ExceptionSpec where
  /-- The predicate is false ([except.spec]/1). -/
  | potentiallyThrowing
  /-- The predicate is true ([except.spec]/1). -/
  | nonThrowing
  deriving Repr, DecidableEq, Inhabited

namespace ExceptionSpec

/-- The predicate that *is* the exception specification ([except.spec]/1). -/
def cannotExitViaException : ExceptionSpec → Bool
  | potentiallyThrowing => false
  | nonThrowing => true

/-- `s` is potentially-throwing iff its predicate is false. -/
def isPotentiallyThrowing (s : ExceptionSpec) : Bool := !s.cannotExitViaException

theorem nonThrowing_iff (s : ExceptionSpec) : s = nonThrowing ↔ s.cannotExitViaException = true := by
  cases s <;> simp [cannotExitViaException]

/-- The exception specification `noexcept(true)` / `noexcept(false)`. -/
def ofBool (b : Bool) : ExceptionSpec := if b then .nonThrowing else .potentiallyThrowing

theorem ofBool_true : ofBool true = nonThrowing := rfl
theorem ofBool_false : ofBool false = potentiallyThrowing := rfl

end ExceptionSpec

/-- The exception specification of a function type: its `noexcept-specifier`
([except.spec]/4, [dcl.fct]). -/
def exceptionSpecOfType : CppType → Option ExceptionSpec
  | function _ _ _ _ _ isNoexcept => some (if isNoexcept then .nonThrowing else .potentiallyThrowing)
  | _ => none

/-! ## Type facts owned by other subclauses -/

/-- Type properties that [except] relies on and that are defined elsewhere in
the draft. An instance describes one program. -/
structure TypeContext where
  /-- [class.derivation]: the base-class graph. -/
  hierarchy : ClassHierarchy
  /-- Class types that are incomplete in this context ([basic.types.general]/8). -/
  incompleteClasses : List EntityId
  /-- Abstract class types ([class.abstract]/2). -/
  abstractClasses : List EntityId
  /-- Class types for which copy-initialization from an lvalue of type
  `const T` is well-formed, i.e. a usable copy constructor is selected
  ([class.copy.ctor], [dcl.init]). -/
  copyInitializableClasses : List EntityId
  deriving Repr, DecidableEq, Inhabited

namespace TypeContext

/-- [basic.types.general]/8: completeness. An array of unknown bound is an
incomplete type ([dcl.array]/1); fundamental types are complete. -/
def isComplete (c : TypeContext) : CppType → Bool
  | class_ id => !(c.incompleteClasses.contains id)
  | array _ none => false
  | array _ (some _) => true
  | fundamental _ => true
  | pointer _ => true
  | reference _ _ => true
  | function _ _ _ _ _ _ => true
  | enum _ => true
  | memberPointer _ _ => true

theorem fundamental_complete (c : TypeContext) (f : Fundamental) :
    c.isComplete (fundamental f) = true := rfl

/-- [class.abstract]/2: whether a class type is abstract. -/
def isAbstract (c : TypeContext) : CppType → Bool
  | class_ id => c.abstractClasses.contains id
  | _ => false

theorem abstract_isClass (c : TypeContext) (t : CppType) (h : c.isAbstract t = true) :
    t.isClass = true := by
  cases t with
  | class_ _ => rfl
  | _ => simp [isAbstract] at h

/-- `B` is a base class of `D` ([class.derivation]/2). -/
def isBaseClass (c : TypeContext) (B D : CppType) : Bool :=
  match B, D with
  | class_ b, class_ d => c.hierarchy.reaches c.hierarchy.fuel d b
  | _, _ => false

/-- `B` is an unambiguous public base class of `D` ([class.derivation]/2,
[class.member.lookup], [conv.ptr]/3). -/
def isUnambiguousPublicBase (c : TypeContext) (B D : CppType) : Bool :=
  c.isBaseClass B D &&
    match B, D with
    | class_ b, class_ d => !(c.hierarchy.ambiguousBases.contains (b, d))
    | _, _ => false

theorem unambiguousPublicBase_isBase (c : TypeContext) (B D : CppType)
    (h : c.isUnambiguousPublicBase B D = true) : c.isBaseClass B D = true := by
  simp only [isUnambiguousPublicBase, Bool.and_eq_true] at h
  exact h.1

/-- A class is its own unambiguous public base unless the hierarchy lists it
as ambiguous with itself. -/
theorem isUnambiguousPublicBase_refl (c : TypeContext) (b : EntityId)
    (h : (b, b) ∉ c.hierarchy.ambiguousBases) :
    c.isUnambiguousPublicBase (class_ b) (class_ b) = true := by
  simp only [isUnambiguousPublicBase, isBaseClass, Bool.and_eq_true]
  refine ⟨ClassHierarchy.reaches_refl _ _ _, ?_⟩
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  exact fun hm => h (List.contains_iff_mem.mp hm)

end TypeContext

/-! ## Pointer conversions used by handler matching ([conv.ptr], [conv.fctptr], [conv.qual]) -/

/-- A function type without its `noexcept-specifier` ([conv.fctptr]/1). -/
def dropNoexcept : CppType → CppType
  | function ret params variadic cv ref _ => function ret params variadic cv ref false
  | t => t

namespace TypeContext

/-- Composition of the conversions [except.handle]/3 permits for pointer and
pointer-to-member handlers, each applied one or more times:

* standard pointer conversions ([conv.ptr]/2, /3): a null pointer, or a
  pointer to `cv D` to a pointer to `cv B` where `B` is an unambiguous
  public base class of `D` (the same `cv`), never to a private, protected or
  ambiguous base;
* function pointer conversion ([conv.fctptr]): dropping `noexcept`;
* qualification conversion ([conv.qual]): adding top-level cv-qualifiers.

A chain of base-class steps followed by qualifier steps is one predicate; a
function-pointer step may be followed by qualifier steps; the conversions
cannot otherwise be interleaved. Pointer-to-member conversions ([conv.mem])
use the same base-class step on the member's class part. -/
def pointerConversion (c : TypeContext) (src to : CppType) : Bool :=
  match src, to with
  | pointer e, pointer t =>
      ((e.ty.isClass && t.ty.isClass && c.isUnambiguousPublicBase t.ty e.ty && e.cv ≤ t.cv) ||
       (t.ty == e.ty && (e.cv == t.cv || (e.ty.isObjectType && e.cv ≤ t.cv))) ||
       (e.ty.isFunction && (t.ty == e.ty || dropNoexcept e.ty == t.ty) && e.cv ≤ t.cv))
  | fundamental .nullptrT, pointer t => t.ty.isObjectType
  | memberPointer _ e, memberPointer _ t =>
      e.ty.isClass && t.ty.isClass && c.isUnambiguousPublicBase t.ty e.ty && e.cv ≤ t.cv
  | _, _ => false

theorem isVoid_fundamental (f : Fundamental) : (fundamental f).isVoid = decide (f = Fundamental.void) := by
  cases f <;> simp [CppType.isVoid]

theorem isObjectType_fundamental (f : Fundamental) :
    (fundamental f).isObjectType = !decide (f = Fundamental.void) := by
  simp [CppType.isObjectType, isVoid_fundamental, CppType.isFunction, CppType.isReference]

/-- Any pointer type converts to itself (a chain of zero steps). -/
theorem pointerConversion_refl (c : TypeContext) (p : QualType)
    (h : ∀ b, (b, b) ∉ c.hierarchy.ambiguousBases) :
    c.pointerConversion (pointer p) (pointer p) = true := by
  cases hp : p.ty with
  | class_ b =>
      have hi : c.isUnambiguousPublicBase (class_ b) (class_ b) = true :=
        isUnambiguousPublicBase_refl c b (h b)
      simp [pointerConversion, CV.le_refl, CppType.isClass, CppType.isObjectType, hp, hi,
        CppType.isFunction, CppType.isReference, dropNoexcept]
  | function _ _ _ _ _ _ =>
      simp [pointerConversion, CV.le_refl, CppType.isClass, CppType.isFunction, CppType.isObjectType,
        hp, dropNoexcept]
  | _ =>
      simp [pointerConversion, CppType.isClass, CppType.isFunction, CppType.isObjectType,
        CppType.isReference, isVoid_fundamental, hp]

/-- Every pointer conversion relates a pointer (or `std::nullptr_t`, or a
pointer to member) to a pointer or pointer to member. -/
theorem pointerConversion_target (c : TypeContext) (src to : CppType)
    (h : c.pointerConversion src to = true) : to.isPointer || to.isMemberPointer := by
  simp only [pointerConversion] at h
  split at h <;> simp_all [CppType.isPointer, CppType.isMemberPointer]

end TypeContext

/-! ## The exception object type ([except.throw]/3, [except.throw]/6) -/

namespace TypeContext

/-- [except.throw]/3: the type `T` of an exception object shall not be an
incomplete type, an abstract class type, or a pointer to an incomplete type
other than (possibly cv-qualified) `void`. -/
def exceptionObjectTypeOK (c : TypeContext) (T : CppType) : Bool :=
  c.isComplete T && !(c.isAbstract T) &&
    match T with
    | pointer p => c.isComplete p.ty || p.ty.isVoid
    | _ => true

/-- [except.throw]/3 as a requirement: violation makes the program ill-formed. -/
def exceptionObjectTypeRequirement (c : TypeContext) (T : CppType) : Requirement where
  holds := c.exceptionObjectTypeOK T = true
  onViolation := .illFormed

/-- [except.throw]/6: copy-initialization of an object of type `T` from an
lvalue of type `const T` shall be well-formed. Scalar types ([dcl.init]/7)
always are; class types need a selected constructor ([class.copy.ctor]). -/
def copyInitFromConstLvalueWellFormed (c : TypeContext) : CppType → Bool
  | fundamental _ => true
  | pointer _ => true
  | memberPointer _ _ => true
  | enum _ => true
  | class_ id => c.copyInitializableClasses.contains id
  | _ => false

/-- [except.throw]/6 for class types: the selected constructor is odr-used
([basic.def.odr]) and the destructor of `T` is potentially invoked
([class.dtor]). Both are consequences of `T` being a class type. -/
def throwOdrUses (copyCtor : EntityId) (T : CppType) : List EntityId :=
  if T.isClass then [copyCtor] else []

/-- The destructors potentially invoked by a throw of an object of type `T`. -/
def throwPotentiallyInvokesDestructor (dtor : EntityId) (T : CppType) : List EntityId :=
  if T.isClass then [dtor] else []

theorem throw_odr_uses_class_iff (copyCtor : EntityId) (T : CppType) :
    (throwOdrUses copyCtor T).isEmpty = !T.isClass := by
  cases T <;> simp [throwOdrUses, CppType.isClass]

end TypeContext

/-! ## Exception-declarations ([except.pre] grammar, [except.handle]/1–3) -/

/-- The `exception-declaration` of a handler ([except.pre]): either `...` or a
declaration of a parameter of type `cv T` or `cv T&` (the optional
attribute-specifier-seq appertains to this parameter, [except.pre]/2). -/
inductive ExceptionDeclaration where
  /-- `...` -/
  | catchAll
  /-- `attribute-specifier-seq opt type-specifier-seq declarator`: declares a
  parameter of type `T` with top-level cv-qualifiers `cv`, either by value
  (`ref = none`) or by reference of the given kind. -/
  | decl (ref : Option RefKind) (cv : CV) (ty : CppType)
  deriving DecidableEq, Inhabited

/-- [except.handle]/2: a handler of type "array of `T`" or of function type
`T` is adjusted to be of type "pointer to `T`". A handler of reference to
array or function type is not of array or function type and is not adjusted
([except.handle]/3 note). -/
def adjustHandlerType (t : CppType) : CppType :=
  match t with
  | array e _ => pointer e
  | function _ _ _ _ _ _ => pointer (.unqual t)
  | _ => t

namespace ExceptionDeclaration

/-- The declared type `T` (before adjustment); `none` for `...`. -/
def declaredType : ExceptionDeclaration → Option CppType
  | catchAll => none
  | decl _ _ ty => some ty

/-- The handler's type after the adjustment of [except.handle]/2 (only a
by-value handler of array or function type is adjusted). -/
def handlerType (d : ExceptionDeclaration) : Option CppType :=
  match d with
  | decl none _ ty => some (adjustHandlerType ty)
  | decl (some _) _ ty => some ty
  | catchAll => none

/-- Whether the handler declares its parameter by reference. -/
def isReference : ExceptionDeclaration → Bool
  | decl (some _) _ _ => true
  | _ => false

/-- Whether the handler declares a parameter that is a separate object (not
a reference to the exception object), [except.handle]/16. -/
def declaresSeparateObject : ExceptionDeclaration → Bool
  | decl none _ _ => true
  | _ => false

/-- [except.pre]/2: the attribute-specifier-seq appertains to the parameter. -/
def attributesAppertainToParameter (d : ExceptionDeclaration) : Bool :=
  d.declaredType.isSome

/-- [except.handle]/6: a `...` handler specifies a match for any exception. -/
def isCatchAll : ExceptionDeclaration → Bool
  | catchAll => true
  | _ => false

end ExceptionDeclaration

namespace TypeContext

/-- [except.handle]/1: the exception-declaration shall not denote an incomplete
type, an abstract class type, or an rvalue reference type, and shall not denote
a pointer or reference to an incomplete type other than "pointer to cv void". -/
def exceptionDeclarationWellFormed (c : TypeContext) (d : ExceptionDeclaration) : Bool :=
  match d with
  | .catchAll => true
  | .decl ref _cv ty =>
      ref != some RefKind.rvalue && c.isComplete ty && !(c.isAbstract ty) &&
      match ty with
      | pointer p => c.isComplete p.ty || p.ty.isVoid
      | _ => true

/-- [except.handle]/1 as a requirement. -/
def exceptionDeclarationRequirement (c : TypeContext) (d : ExceptionDeclaration) : Requirement where
  holds := c.exceptionDeclarationWellFormed d = true
  onViolation := .illFormed

/-- An exception object always has an object type that is not an array or
function type ([expr.throw]/1: arrays and functions decay). -/
def isExceptionObjectType (_c : TypeContext) (E : CppType) : Bool := E.isObjectType && !E.isArray

/-- [except.handle]/3: whether a handler is a match for an exception object
of type `E`. -/
def isMatch (c : TypeContext) (d : ExceptionDeclaration) (E : CppType) : Bool :=
  match d with
  | .catchAll => true
  | .decl ref cv ty =>
      let T := d.handlerType.getD ty
      let byValueOrConstRef := ref.isNone || cv.const
      -- "the handler is of type cv T or cv T& and E and T are the same type (ignoring the top-level cv-qualifiers)"
      (cppTypeEqb T E)
      -- "T is an unambiguous public base class of E"
      || (T.isClass && E.isClass && c.isUnambiguousPublicBase T E)
      -- "the handler is of type cv T or const T& where T is a pointer or pointer-to-member type"
      || (byValueOrConstRef && (T.isPointer || T.isMemberPointer) &&
          (((E.isPointer || E.isMemberPointer) && c.pointerConversion E T) || E.isNullptrT))

/-- A handler of reference to array or function type is never a match for any
exception object ([except.handle]/3 note). -/
theorem isMatch_refToArrayOrFunction_false (c : TypeContext) (cv : CV) (ty : CppType)
    (hty : ty.isArray || ty.isFunction) (E : CppType) (hE : c.isExceptionObjectType E = true) :
    c.isMatch (.decl (some .lvalue) cv ty) E = false := by

  cases ty with
  | array _ _ =>
      simp only [isMatch, ExceptionDeclaration.handlerType, Option.getD_some, CppType.isPointer, CppType.isMemberPointer, CppType.isClass,
        Bool.or_false, Bool.and_false, Bool.false_and, Bool.or_self]
      cases E with
      | array _ _ => simp [isExceptionObjectType, CppType.isObjectType, CppType.isArray] at hE
      | _ => rfl
  | function _ _ _ _ _ _ =>
      simp only [isMatch, ExceptionDeclaration.handlerType, Option.getD_some, CppType.isPointer, CppType.isMemberPointer, CppType.isClass,
        Bool.or_false, Bool.and_false, Bool.false_and, Bool.or_self]
      cases E with
      | function _ _ _ _ _ _ => simp [isExceptionObjectType, CppType.isObjectType, CppType.isFunction] at hE
      | _ => rfl
  | _ => simp [CppType.isArray, CppType.isFunction] at hty

end TypeContext

/-! ## Checks from the examples ([except.throw]/1, [except.handle]/3) -/

/-- The hierarchy of the example in [except.handle]/3: `Overflow`,
`Underflow` and `Zerodivide` derive publicly from `Matherr`. -/
def exampleHierarchy : ClassHierarchy where
  directPublicBases := [(.mk 1, [.mk 0]), (.mk 2, [.mk 0]), (.mk 3, [.mk 0])]
  ambiguousBases := []

/-- `Matherr` of the example. -/
def matherr : CppType := class_ (.mk 0)
/-- `Overflow` of the example. -/
def overflow : CppType := class_ (.mk 1)
/-- `Underflow` of the example. -/
def underflow : CppType := class_ (.mk 2)
/-- `Zerodivide` of the example. -/
def zerodivide : CppType := class_ (.mk 3)

/-- A context with the example hierarchy and no incomplete or abstract
classes; every class is copy-initializable from `const T`. -/
def exampleContext : TypeContext where
  hierarchy := exampleHierarchy
  incompleteClasses := []
  abstractClasses := []
  copyInitializableClasses := [.mk 0, .mk 1, .mk 2, .mk 3]

namespace TypeContext

/-- A context with an incomplete class `X` (id 7) and an abstract class `Abs`
(id 8). -/
def miscContext : TypeContext where
  hierarchy := { directPublicBases := [], ambiguousBases := [] }
  incompleteClasses := [.mk 7]
  abstractClasses := [.mk 8]
  copyInitializableClasses := []

/-- `const char*`. -/
def constCharPtr : CppType := pointer (.mk CV.c (.fundamental Fundamental.char))

/-- A noexcept function type `int() noexcept` and its `int`()-type. -/
def noexceptFn : CppType := function (.unqual (.fundamental Fundamental.int)) [] false {} none true
def throwingFn : CppType := function (.unqual (.fundamental Fundamental.int)) [] false {} none false

end TypeContext

open TypeContext

/-- [except.throw]/1: `throw "Help!"` throws an object of type `const char*`
(after array-to-pointer conversion), which is caught by a handler for
`const char*`. -/
example : exampleContext.isMatch (.decl none {} constCharPtr) constCharPtr = true := by
  decide

/-- [except.throw]/1: `throw Overflow('+', x, 3.45e107)` is caught by a
handler for `Overflow&`. -/
example : exampleContext.isMatch (.decl (some .lvalue) {} overflow) overflow = true := by
  decide

/-- [except.handle]/3 example: the `Overflow` handler catches `Overflow`. -/
example : exampleContext.isMatch (.decl none {} overflow) overflow = true := by decide

/-- [except.handle]/3 example: the `Matherr` handler catches `Matherr`. -/
example : exampleContext.isMatch (.decl none {} matherr) matherr = true := by decide

/-- [except.handle]/3 example: the `Matherr` handler catches `Underflow` and
`Zerodivide` (publicly derived from `Matherr`). -/
example : exampleContext.isMatch (.decl none {} matherr) underflow = true := by decide
example : exampleContext.isMatch (.decl none {} matherr) zerodivide = true := by decide

/-- The `Overflow` handler does not catch `Underflow`. -/
example : exampleContext.isMatch (.decl none {} overflow) underflow = false := by decide

/-- A by-reference handler `Matherr&` catches `Underflow` too. -/
example : exampleContext.isMatch (.decl (some .lvalue) {} matherr) underflow = true := by decide

/-- A handler for a pointer to a base catches a pointer to a derived class
(standard pointer conversion to an unambiguous public base). -/
example : exampleContext.isMatch (.decl none {} (pointer matherr)) (pointer overflow) = true := by
  decide

/-- A qualification conversion: `char*` is caught by a handler for `const char*`. -/
example : exampleContext.isMatch (.decl none {} (pointer (.mk CV.c (.fundamental Fundamental.char))))
    (pointer (.unqual (.fundamental Fundamental.char))) = true := by decide

/-- A function pointer conversion: a pointer to a noexcept function is caught
by a handler for pointer to the (possibly throwing) function type. -/
example : exampleContext.isMatch (.decl none {} (pointer throwingFn)) (pointer noexceptFn) = true := by
  decide

/-- [except.handle]/3 note: a thrown integer literal with value zero has type
`int`, so it does not match a handler of pointer type. -/
example : exampleContext.isMatch (.decl none {} constCharPtr) ((.fundamental Fundamental.int)) = false := by decide

/-- [except.handle]/3, fourth bullet: a handler for a pointer type catches an
exception of type `std::nullptr_t`. -/
example : exampleContext.isMatch (.decl none {} constCharPtr) ((.fundamental Fundamental.nullptrT)) = true := by
  decide

/-- A `const T&` handler (but not a `T&` handler) catches a pointer converted
by a standard pointer conversion. -/
example : exampleContext.isMatch (.decl (some .lvalue) CV.c (pointer matherr)) (pointer overflow) = true := by
  decide
example : exampleContext.isMatch (.decl (some .lvalue) {} (pointer matherr)) (pointer overflow) = false := by
  decide

/-- [except.handle]/3 note: a handler of reference to array type never matches
an exception object of type `const char*`. -/
example : exampleContext.isMatch (.decl (some .lvalue) {} (array (.mk CV.c (.fundamental Fundamental.char)) (some 7)))
    constCharPtr = false := by
  decide

/-- [except.handle]/2: a by-value handler of array or function type is adjusted
to a pointer handler, which then matches `const char*`. -/
example : (ExceptionDeclaration.decl none {} (array (.mk CV.c (.fundamental Fundamental.char)) (some 7))).handlerType = some constCharPtr:= rfl
example : exampleContext.isMatch (.decl none {} (array (.mk CV.c (.fundamental Fundamental.char)) (some 7))) constCharPtr = true := by
  decide
example : exampleContext.isMatch (.decl none {} throwingFn) (pointer noexceptFn) = true := by
  decide

/-- [except.handle]/1: `...` is well-formed. -/
example : miscContext.exceptionDeclarationWellFormed .catchAll = true := by decide

/-- [except.handle]/1: an rvalue reference handler is ill-formed. -/
example : miscContext.exceptionDeclarationWellFormed (.decl (some .rvalue) {} overflow) = false := by
  decide

/-- [except.handle]/1: a handler for an incomplete class type is ill-formed. -/
example : miscContext.exceptionDeclarationWellFormed (.decl none {} (class_ (.mk 7))) = false := by
  decide

/-- [except.handle]/1: a handler for an abstract class type is ill-formed. -/
example : miscContext.exceptionDeclarationWellFormed (.decl none {} (class_ (.mk 8))) = false := by
  decide

/-- [except.handle]/1: a handler for a pointer or reference to an incomplete
type is ill-formed, except for a pointer to (cv) `void`. -/
example : miscContext.exceptionDeclarationWellFormed (.decl none {} (pointer (.unqual (class_ (.mk 7))))) = false := by
  decide
example : miscContext.exceptionDeclarationWellFormed (.decl (some .lvalue) {} (class_ (.mk 7))) = false := by
  decide
example : miscContext.exceptionDeclarationWellFormed (.decl none {} (pointer (.unqual (.fundamental Fundamental.void)))) = true := by
  decide
example : miscContext.exceptionDeclarationWellFormed (.decl none {} (pointer (.mk CV.c (.fundamental Fundamental.void)))) = true := by
  decide

/-- [except.throw]/3: a throw of a pointer to an incomplete class is
ill-formed; a throw of `void*` is fine; a throw of an abstract class is
ill-formed. -/
example : miscContext.exceptionObjectTypeOK (pointer (.unqual (class_ (.mk 7)))) = false := by decide
example : miscContext.exceptionObjectTypeOK (pointer (.unqual (.fundamental Fundamental.void))) = true := by decide
example : miscContext.exceptionObjectTypeOK (class_ (.mk 8)) = false := by decide
example : miscContext.exceptionObjectTypeOK (class_ (.mk 7)) = false := by decide
example : exampleContext.exceptionObjectTypeOK overflow = true := by decide
example : (exampleContext.exceptionObjectTypeRequirement overflow).holds := by
  unfold exceptionObjectTypeRequirement
  rfl

/-- [except.throw]/6: the copy-initialization from `const T` is well-formed
for scalar types such as `const char*` and for the classes of the example. -/
example : exampleContext.copyInitFromConstLvalueWellFormed constCharPtr = true := by decide
example : exampleContext.copyInitFromConstLvalueWellFormed overflow = true := by decide
example : miscContext.copyInitFromConstLvalueWellFormed overflow = false := by decide

/-- [except.throw]/6: only class types odr-use a copy constructor and
potentially invoke a destructor. -/
example : throwOdrUses (.mk 5) constCharPtr = [] := by decide
example : throwOdrUses (.mk 5) overflow = [.mk 5] := by decide
example : throwPotentiallyInvokesDestructor (.mk 6) overflow = [.mk 6] := by decide

/-- [except.spec]/4: a function type's exception specification is its `noexcept-specifier`. -/
example : exceptionSpecOfType noexceptFn = some .nonThrowing := by decide
example : exceptionSpecOfType throwingFn = some .potentiallyThrowing := by decide
example : exceptionSpecOfType constCharPtr = none := by decide

end CppStd.Exceptions.Part01

import CppStd.Core
import CppStd.LibIntro.Part02.Common

/-!
# Library-wide algorithmic, concurrency and class properties
-/

namespace CppStd.LibIntro.Part02

/-! ## [algorithm.stable] Requirements for stable algorithms -/

/-- `a` occurs before `b` in the list (there is an occurrence of `a` that
precedes an occurrence of `b`). -/
def OrderBefore (l : List α) (a b : α) : Prop :=
  ∃ pre mid post, l = pre ++ [a] ++ mid ++ [b] ++ post

/-- Filtering with a predicate preserves the relative order of the kept elements. -/
theorem orderBefore_filter {l : List α} {p : α → Bool} {a b : α} (h : OrderBefore l a b)
    (ha : p a = true) (hb : p b = true) : OrderBefore (l.filter p) a b := by
  obtain ⟨pre, mid, post, rfl⟩ := h
  refine ⟨pre.filter p, mid.filter p, post.filter p, ?_⟩
  simp only [List.filter_append]
  simp [ha, hb]

/-- [algorithm.stable] for sort algorithms: the relative order of equivalent
elements is preserved. A stable sort is a permutation that preserves order. -/
structure StableSort (equiv : α → α → Prop) (input output : List α) : Prop where
  /-- The output is a permutation of the input. -/
  perm : input.Perm output
  /-- Equivalent elements keep their relative order. -/
  order : ∀ a ∈ input, ∀ b ∈ input, OrderBefore input a b → equiv a b → OrderBefore output a b

/-- [algorithm.stable] for remove and copy algorithms: the relative order of
the elements that are not removed is preserved. -/
structure StableRemove (p : α → Bool) (input output : List α) : Prop where
  /-- The output is exactly the elements kept. -/
  kept : output.Perm (input.filter p)
  /-- Kept elements keep their relative order. -/
  order : ∀ a ∈ output, ∀ b ∈ output, OrderBefore input a b → OrderBefore output a b

/-- [algorithm.stable] for merge algorithms: for equivalent elements in the
original two ranges, the elements from the first range (preserving their
original order) precede the elements from the second range (preserving their
original order). -/
structure StableMerge (equiv : α → α → Prop) (xs ys zs : List α) : Prop where
  /-- The output is a permutation of both inputs. -/
  perm : (xs ++ ys).Perm zs
  /-- Equivalent elements: first range precedes second range. -/
  firstBeforeSecond : ∀ a ∈ xs, ∀ b ∈ ys, equiv a b → OrderBefore zs a b
  /-- Order within the first range is preserved. -/
  orderFirst : ∀ a ∈ xs, ∀ b ∈ xs, OrderBefore xs a b → OrderBefore zs a b
  /-- Order within the second range is preserved. -/
  orderSecond : ∀ a ∈ ys, ∀ b ∈ ys, OrderBefore ys a b → OrderBefore zs a b

/-- `List.filter` is a stable remove: it keeps exactly the kept elements in order. -/
theorem stableRemove_filter (p : α → Bool) (l : List α) : StableRemove p l (l.filter p) := by
  refine ⟨List.Perm.refl _, ?_⟩
  intro a ha b hb hab
  exact orderBefore_filter hab (by simpa using (List.mem_filter.mp ha).2)
    (by simpa using (List.mem_filter.mp hb).2)

/-- A stable sort that returns its input unchanged is stable when the input is
already sorted: the permutation is the identity and order is trivially preserved. -/
theorem stableSort_id (equiv : α → α → Prop) (l : List α) : StableSort equiv l l :=
  ⟨List.Perm.refl _, fun _ _ _ _ h _ => h⟩

/-- Merging by concatenation is stable: first-range elements precede second-range
elements and orders are preserved. -/
theorem stableMerge_append (equiv : α → α → Prop) (xs ys : List α) : StableMerge equiv xs ys (xs ++ ys) := by
  refine ⟨List.Perm.refl _, ?_, ?_, ?_⟩
  · intro a ha b hb _
    obtain ⟨xs₁, xs₂, rfl⟩ := List.mem_iff_append.mp ha
    obtain ⟨ys₁, ys₂, rfl⟩ := List.mem_iff_append.mp hb
    exact ⟨xs₁, xs₂ ++ ys₁, ys₂, by simp⟩
  · intro a ha b hb h
    obtain ⟨pre, mid, post, rfl⟩ := h
    exact ⟨pre, mid, post ++ ys, by simp⟩
  · intro a ha b hb h
    obtain ⟨pre, mid, post, rfl⟩ := h
    exact ⟨xs ++ pre, mid, post, by simp⟩
/-! ## [reentrancy] Reentrancy -/

/-- [reentrancy]/1: except where explicitly specified, it is
implementation-defined which functions in the C++ standard library may be
recursively reentered. -/
def ReentrancyChoice := String → Bool

/-- The implementation's choice for each function. -/
def mayReenter (choice : ReentrancyChoice) (f : String) : Bool := choice f

/-- [reentrancy]/2: during the execution of a standard library non-static member
function `F` on an object, if that object is accessed through a glvalue that is
not obtained, directly or indirectly, from the object parameter of `F`, in a
manner that can conflict with any access that `F` is permitted to perform, the
behavior is undefined unless otherwise specified. -/
structure MemberExecution where
  /-- The member function being executed. -/
  fn : String
  /-- Whether the draft explicitly specifies the behavior of this access. -/
  otherwiseSpecified : Bool
  deriving Repr, DecidableEq

/-- An access to the object a member function is executing on. -/
structure ReentrantAccess where
  /-- Whether the glvalue used is obtained, directly or indirectly, from `*this`. -/
  fromThis : Bool
  /-- Whether the access can conflict with an access `F` is permitted to perform. -/
  mayConflict : Bool
  deriving Repr, DecidableEq

/-- The outcome of an access under [reentrancy]/2. -/
def reentrancyOutcome (e : MemberExecution) (a : ReentrantAccess) : Outcome :=
  if a.fromThis then .allowed
  else if a.mayConflict then
    if e.otherwiseSpecified then .behavior .defined else .behavior .undefined
  else .allowed

-- Through `*this`: allowed.
#guard reentrancyOutcome ⟨"push", false⟩ ⟨true, true⟩ = .allowed
-- Through a foreign glvalue, conflicting, not otherwise specified: undefined.
#guard reentrancyOutcome ⟨"push", false⟩ ⟨false, true⟩ = Outcome.behavior BehaviorClass.undefined
-- Not conflicting: allowed.
#guard reentrancyOutcome ⟨"push", false⟩ ⟨false, false⟩ = .allowed

/-- A conflicting foreign access is undefined unless otherwise specified. -/
theorem reentrancyOutcome_conflict {e : MemberExecution} {a : ReentrantAccess}
    (hf : a.fromThis = false) (hc : a.mayConflict = true) :
    reentrancyOutcome e a = if e.otherwiseSpecified then .behavior .defined else .behavior .undefined := by
  simp [reentrancyOutcome, hf, hc]

/-- An access through `*this` is allowed whatever the conflict. -/
theorem reentrancyOutcome_fromThis (e : MemberExecution) (a : ReentrantAccess) (h : a.fromThis = true) :
    reentrancyOutcome e a = .allowed := by simp [reentrancyOutcome, h]

/-! ## [res.on.data.races] Data race avoidance -/

/-- An object of the implementation. -/
structure SharedObject where
  /-- Identifier of the object. -/
  id : Nat
  /-- Whether the object is visible to users (vs. an internal object of the implementation). -/
  visibleToUsers : Bool
  /-- Whether the object is protected against data races (e.g. by a mutex). -/
  raceProtected : Bool
  deriving Repr, DecidableEq

/-- A function of the standard library: the objects reachable via its arguments
(including `this`), via its non-const arguments, and its internal objects. -/
structure LibraryFunction where
  /-- The function's name. -/
  name : String
  /-- Objects accessible directly or indirectly via its arguments, including `this`. -/
  argObjects : List Nat
  /-- Objects accessed via its non-const arguments, including `this`. -/
  nonConstArgObjects : List Nat
  /-- The implementation's internal objects. -/
  internalObjects : List SharedObject
  /-- Whether an internal object has static storage duration. -/
  staticStorage : Nat → Bool

/-- An access performed by a library function. -/
structure Access where
  /-- The object accessed. -/
  obj : Nat
  /-- Whether the object is accessible by threads other than the current thread. -/
  otherThreadAccessible : Bool
  /-- Whether it is a modification. -/
  modifies : Bool
  /-- Whether the object is accessed directly or indirectly via the function's arguments (including `this`). -/
  viaArgs : Bool
  /-- Whether the object is accessed via the function's non-const arguments (including `this`). -/
  viaNonConstArgs : Bool
  /-- Whether the object is accessed indirectly via arguments or elements of container arguments. -/
  viaIndirect : Bool
  /-- Whether the access happens by invoking a function required by the specification on those elements. -/
  invokesSpecifiedFunction : Bool
  deriving Repr, DecidableEq

/-- [res.on.data.races]/2: a function shall not directly or indirectly access
objects accessible by threads other than the current thread unless the objects
are accessed directly or indirectly via the function's arguments, including `this`. -/
def AccessRule2 (a : Access) : Prop := a.otherThreadAccessible = true → a.viaArgs = true

/-- [res.on.data.races]/3: a function shall not directly or indirectly modify
objects accessible by threads other than the current thread unless the objects
are accessed directly or indirectly via the function's non-const arguments, including `this`. -/
def AccessRule3 (a : Access) : Prop :=
  a.otherThreadAccessible = true → a.modifies = true → a.viaNonConstArgs = true

/-- [res.on.data.races]/5: a function shall not access objects indirectly
accessible via its arguments or via elements of its container arguments except by
invoking functions required by its specification on those container elements. -/
def AccessRule5 (a : Access) : Prop := a.viaIndirect = true → a.invokesSpecifiedFunction = true

/-- [res.on.data.races]/1–5: a function is data-race-free when every access it
performs satisfies rules 2, 3 and 5. -/
structure DataRaceFree (f : LibraryFunction) (accesses : List Access) : Prop where
  /-- [res.on.data.races]/2 -/
  rule2 : ∀ a ∈ accesses, AccessRule2 a
  /-- [res.on.data.races]/3 -/
  rule3 : ∀ a ∈ accesses, AccessRule3 a
  /-- [res.on.data.races]/5 -/
  rule5 : ∀ a ∈ accesses, AccessRule5 a

/-- A function whose every access satisfies rules 2, 3 and 5 is data-race-free. -/
theorem dataRaceFree_of_rules (f : LibraryFunction) (accesses : List Access)
    (h2 : ∀ a ∈ accesses, AccessRule2 a) (h3 : ∀ a ∈ accesses, AccessRule3 a)
    (h5 : ∀ a ∈ accesses, AccessRule5 a) : DataRaceFree f accesses :=
  ⟨h2, h3, h5⟩

/-- [res.on.data.races]/4 (note): an implementation cannot use a static-storage
object for internal purposes without synchronization, because such an object is
accessible by other threads; a write to it not via non-const arguments violates rule 3. -/
theorem staticUnsynchronizedWrite_violates {f : LibraryFunction} {o : SharedObject} {a : Access}
    (hstatic : f.staticStorage o.id = true) (hunsync : o.raceProtected = false)
    (hacc : a.obj = o.id) (hwrite : a.modifies = true)
    (hforeign : a.viaArgs = false) (hrule : AccessRule2 a) : a.otherThreadAccessible = false := by
  refine Classical.byContradiction fun hc => ?_
  have h' : a.otherThreadAccessible = true := by
    simp only [Bool.not_eq_false] at hc; exact hc
  have h := hrule h'
  simp [hforeign] at h

/-- [res.on.data.races]/6: operations on iterators obtained by calling a standard
library container or string member function may access the underlying container,
but shall not modify it. -/
structure IteratorOperation where
  /-- Whether the operation accesses the underlying container. -/
  accessesContainer : Bool
  /-- Whether the operation modifies the underlying container. -/
  modifiesContainer : Bool
  deriving Repr, DecidableEq

/-- The rule of [res.on.data.races]/6. -/
def iteratorOpConforming (op : IteratorOperation) : Bool := !op.modifiesContainer

#guard iteratorOpConforming ⟨true, false⟩
#guard !iteratorOpConforming ⟨true, true⟩

/-- [res.on.data.races]/7: implementations may share their own internal objects
between threads if the objects are not visible to users and are protected
against data races. -/
def mayShareBetweenThreads (o : SharedObject) : Bool := !o.visibleToUsers && o.raceProtected

#guard mayShareBetweenThreads ⟨0, false, true⟩
#guard !mayShareBetweenThreads ⟨0, true, true⟩
#guard !mayShareBetweenThreads ⟨0, false, false⟩

/-- [res.on.data.races]/8: unless otherwise specified, standard library functions
shall perform all operations solely within the current thread if those
operations have effects that are visible to users. -/
def ThreadRule8 (otherwiseSpecified : Bool) (visibleToUsers : Bool) (currentThread : Bool) : Bool :=
  !visibleToUsers || currentThread || otherwiseSpecified

#guard ThreadRule8 false true true
#guard !ThreadRule8 false true false
#guard ThreadRule8 false false false
#guard ThreadRule8 true true false

/-- Operations with no user-visible effects may be parallelized. -/
theorem threadRule8_noVisibleEffect (otherwiseSpecified currentThread : Bool) :
    ThreadRule8 otherwiseSpecified false currentThread = true := by simp [ThreadRule8]

/-- A visible effect performed outside the current thread violates the rule unless otherwise specified. -/
theorem threadRule8_visible {otherwiseSpecified : Bool} (hv : visibleToUsers = true) (ht : currentThread = false)
    (h : ThreadRule8 otherwiseSpecified visibleToUsers currentThread = true) : otherwiseSpecified = true := by
  simp only [ThreadRule8, hv, ht, Bool.false_or] at h
  simpa using h

/-! ## [library.class.props] Properties of library classes -/

/-- Whether a class is trivially copyable, standard-layout and implicit-lifetime. -/
structure ClassProperties where
  /-- Trivially copyable ([class.prop]). -/
  triviallyCopyable : Bool
  /-- Standard-layout ([class.prop]). -/
  standardLayout : Bool
  /-- Implicit-lifetime ([class.prop]). -/
  implicitLifetime : Bool
  deriving Repr, DecidableEq

/-- [library.class.props]/1: unless explicitly stated otherwise, it is
unspecified whether a library class is a trivially copyable class, a
standard-layout class, or an implicit-lifetime class. -/
def unspecifiedClassProps (specified : String → Option ClassProperties) (c : String) : Bool :=
  specified c == none

#guard unspecifiedClassProps (fun _ => none) "vector"
#guard !unspecifiedClassProps (fun _ => some ⟨false, false, false⟩) "vector"

/-- For an unspecified class the implementation may choose any property vector. -/
theorem classProps_unspecified {specified : String → Option ClassProperties} {c : String}
    (h : unspecifiedClassProps specified c = true) (p : ClassProperties) :
    specified c ≠ some p := by
  simp [unspecifiedClassProps] at h
  simp [h]

/-! ## [protection.within.classes] Protection within classes -/

/-- [protection.within.classes]/1: it is unspecified whether any function
signature or class described in the library clauses is a friend of another class
in the C++ standard library. -/
def FriendChoice := (String × String) → Bool

/-- Whether the draft explicitly states the friendship. -/
def friendshipUnspecified (explicit : (String × String) → Option Bool) (f c : String) : Bool :=
  explicit (f, c) == none

#guard friendshipUnspecified (fun _ => none) "vector" "allocator"
#guard !friendshipUnspecified (fun _ => some true) "vector" "allocator"

/-- For an unspecified friendship the implementation may choose either way. -/
theorem friendship_choice {explicit : (String × String) → Option Bool} {f c : String}
    (h : friendshipUnspecified explicit f c = true) (b : Bool) :
    ∃ choice : FriendChoice, choice (f, c) = b := ⟨fun _ => b, rfl⟩

/-! ## [derivation] Derived classes -/

/-- A base class subobject. -/
structure BaseSpec where
  /-- The base class name. -/
  cls : String
  /-- Whether the base is declared `virtual`. -/
  virtual : Bool
  deriving Repr, DecidableEq

/-- A class of the implementation: its bases, whether it is `final`, and whether
its name is reserved to the implementation. -/
structure ClassInfo where
  /-- The class name. -/
  name : String
  /-- Direct base classes. -/
  bases : List BaseSpec
  /-- Whether the class is declared `final`. -/
  isFinal : Bool
  /-- Whether the name is reserved to the implementation. -/
  reservedName : Bool
  deriving Repr, DecidableEq

/-- Direct derivation in a set of classes. -/
def HasDirectBase (classes : List ClassInfo) (d : String) (b : BaseSpec) : Prop :=
  ∃ c ∈ classes, c.name = d ∧ b ∈ c.bases

/-- [derivation]/2: an implementation may derive a class directly from a required
base, or indirectly through a hierarchy of base classes with names reserved to
the implementation. -/
inductive DerivesFrom (classes : List ClassInfo) : String → BaseSpec → Prop
  /-- Direct base. -/
  | direct {d : String} {b : BaseSpec} : HasDirectBase classes d b → DerivesFrom classes d b
  /-- Indirect through a reserved-name intermediate class. -/
  | indirect {d m : String} {b bi : BaseSpec} :
      HasDirectBase classes d bi → bi.cls = m →
      (∃ c ∈ classes, c.name = m ∧ c.reservedName = true) →
      DerivesFrom classes m b → DerivesFrom classes d b

/-- An implementation may derive a class directly from a required base. -/
theorem derivesFrom_direct {classes : List ClassInfo} {d : String} {b : BaseSpec}
    (h : HasDirectBase classes d b) : DerivesFrom classes d b := .direct h

/-- An implementation may derive a class indirectly through a reserved-name intermediate. -/
theorem derivesFrom_indirect {classes : List ClassInfo} {d m : String} {b bi : BaseSpec}
    (h : HasDirectBase classes d bi) (hcls : bi.cls = m)
    (hm : ∃ c ∈ classes, c.name = m ∧ c.reservedName = true)
    (hrec : DerivesFrom classes m b) : DerivesFrom classes d b := .indirect h hcls hm hrec

/-- [derivation]/3: in any case every base class described as `virtual` shall be
virtual, every base class not specified as `virtual` shall not be virtual, and
(unless explicitly stated otherwise) types with distinct names are distinct
types (implicit exception for synonyms). -/
def VirtualBasesPreserved (classes : List ClassInfo) (required : String → List BaseSpec) : Prop :=
  ∀ c ∈ classes, ∀ b ∈ required c.name, DerivesFrom classes c.name ⟨b.cls, b.virtual⟩ ∧
    ∀ b' ∈ c.bases, b'.cls = b.cls → b'.virtual = b.virtual

/-- Distinct names denote distinct types, unless described as synonyms. -/
def DistinctNamesDistinctTypes (classes : List ClassInfo) (synonym : String → String → Bool) : Prop :=
  ∀ c₁ ∈ classes, ∀ c₂ ∈ classes, c₂.name ≠ c₁.name → ¬ synonym c₁.name c₂.name → c₁ ≠ c₂

/-- [derivation]/4: all types specified in the C++ standard library shall be
non-`final` unless otherwise specified. -/
def NonFinal (otherwiseSpecified : String → Bool) (c : ClassInfo) : Prop :=
  c.isFinal = true → otherwiseSpecified c.name = true

/-- A class marked `final` without an explicit statement is not conforming. -/
theorem notNonFinal_of_unspecified {otherwiseSpecified : String → Bool} {c : ClassInfo}
    (hf : c.isFinal = true) (h : otherwiseSpecified c.name = false) : ¬ NonFinal otherwiseSpecified c := by
  intro H; have := H hf; rw [h] at this; exact Bool.noConfusion this

/-- Every library class that is not marked `final` is non-final. -/
theorem nonFinal_of_notMarked {otherwiseSpecified : String → Bool} {c : ClassInfo}
    (h : c.isFinal = false) : NonFinal otherwiseSpecified c := by
  intro hf; rw [h] at hf; exact Bool.noConfusion hf

/-- Example classes: `basic_ios` derives from `ios_base` through the reserved
intermediate `__ios_base_impl`. -/
def basicIOS : ClassInfo :=
  { name := "basic_ios", bases := [{ cls := "__ios_base_impl", virtual := false }], isFinal := false, reservedName := false }

/-- The reserved-name intermediate class. -/
def iosBaseImpl : ClassInfo :=
  { name := "__ios_base_impl", bases := [{ cls := "ios_base", virtual := false }], isFinal := true, reservedName := true }

/-- The required base class. -/
def iosBase : ClassInfo := { name := "ios_base", bases := [], isFinal := false, reservedName := false }

/-- The example implementation's class list. -/
def derivationExample : List ClassInfo := [basicIOS, iosBaseImpl, iosBase]

/-- The example derives `basic_ios` from `ios_base` indirectly. -/
theorem derivationExample_indirect :
    DerivesFrom derivationExample "basic_ios" ⟨"ios_base", false⟩ := by
  have h1 : HasDirectBase derivationExample "basic_ios" ⟨"__ios_base_impl", false⟩ :=
    ⟨basicIOS, by simp [derivationExample], rfl, by decide⟩
  have h2 : ∃ c ∈ derivationExample, c.name = "__ios_base_impl" ∧ c.reservedName = true :=
    ⟨iosBaseImpl, by simp [derivationExample], rfl, rfl⟩
  have h3 : HasDirectBase derivationExample "__ios_base_impl" ⟨"ios_base", false⟩ :=
    ⟨iosBaseImpl, by simp [derivationExample], rfl, by decide⟩
  exact derivesFrom_indirect h1 rfl h2 (derivesFrom_direct h3)

/-! ## [res.on.exception.handling] Restrictions on exception handling -/

/-- [res.on.exception.handling]/1: a function can report a failure by throwing an
exception of a type described in its Throws paragraph, or of a type derived from
such a type that would be caught by a handler for the base type. -/
def AllowedException (declared : List String) (derives : String → String → Prop) (thrown : String) : Prop :=
  ∃ b ∈ declared, thrown = b ∨ derives thrown b

/-- The exception types a function may throw. -/
def allowedExceptions (declared : List String) (derives : String → String → Prop) : List String → Prop :=
  fun thrown => ∀ e ∈ thrown, AllowedException declared derives e

/-- An exception of a listed type is allowed. -/
theorem allowedException_of_mem {declared : List String} {derives : String → String → Prop} {e : String}
    (h : e ∈ declared) : AllowedException declared derives e := ⟨e, h, Or.inl rfl⟩

/-- An exception of a type derived from a listed type is allowed. -/
theorem allowedException_of_derives {declared : List String} {derives : String → String → Prop} {e b : String}
    (hb : b ∈ declared) (hd : derives e b) : AllowedException declared derives e := ⟨b, hb, Or.inr hd⟩

/-- [res.on.exception.handling]/2: functions from the C standard library shall
not throw exceptions except when such a function calls a program-supplied
function that throws an exception. -/
structure CFunction where
  /-- The function name. -/
  name : String
  /-- Whether it calls a program-supplied function (`qsort`, `bsearch`). -/
  callsProgramSupplied : Bool
  deriving Repr, DecidableEq

/-- A C function may throw only if it called a program-supplied function that threw. -/
def cFunctionThrows (f : CFunction) (threw : Bool) (programSuppliedThrew : Bool) : Prop :=
  threw → f.callsProgramSupplied = true ∧ programSuppliedThrew = true

-- `qsort` meets the condition: it calls a program-supplied comparison function.
#guard (⟨"qsort", true⟩ : CFunction).callsProgramSupplied
/-- A C function that throws without calling a program-supplied function is not conforming. -/
theorem cFunction_noThrow_of_noCall {f : CFunction} (h : f.callsProgramSupplied = false)
    (hc : cFunctionThrows f true false) : False := by
  have := hc rfl; simp [h] at this

/-- [res.on.exception.handling]/3: destructor operations defined in the C++
standard library shall not throw exceptions; every destructor behaves as if it
had a non-throwing exception specification. -/
def DestructorNoThrow (isDestructor : String → Bool) (mayThrow : String → Bool) : Prop :=
  ∀ d, isDestructor d = true → mayThrow d = false

/-- A class whose destructor throws is not conforming. -/
theorem destructorNoThrow_violated {isDestructor : String → Bool} {mayThrow : String → Bool}
    (d : String) (h : isDestructor d = true) (ht : mayThrow d = true) :
    ¬ DestructorNoThrow isDestructor mayThrow := by
  intro H; have := H d h; rw [ht] at this; exact Bool.noConfusion this

/-- [res.on.exception.handling]/4: functions without a Throws paragraph but with
a potentially-throwing exception specification may throw implementation-defined
exceptions; implementations should report errors by throwing exceptions of or
derived from the standard exception classes. -/
def MayThrowImplDefined (hasThrowsParagraph : Bool) (potentiallyThrowing : Bool) : Bool :=
  !hasThrowsParagraph && potentiallyThrowing

#guard MayThrowImplDefined false true
#guard !MayThrowImplDefined true true
#guard !MayThrowImplDefined false false

/-- A function with a Throws paragraph may not throw implementation-defined
exceptions under this rule. -/
theorem mayThrowImplDefined_requires_noThrowsParagraph {has : Bool} {pt : Bool}
    (h : MayThrowImplDefined has pt = true) : has = false := by
  simp [MayThrowImplDefined] at h; exact h.1

/-- [res.on.exception.handling]/5: an implementation may strengthen the
exception specification for a non-virtual function by adding a non-throwing
exception specification. -/
def mayStrengthenExceptionSpec (isVirtual : Bool) : Bool := !isVirtual

#guard mayStrengthenExceptionSpec false
#guard !mayStrengthenExceptionSpec true

/-- A virtual function's exception specification cannot be strengthened. -/
theorem mayNotStrengthen_virtual (h : mayStrengthenExceptionSpec true = true) : False := by
  simp [mayStrengthenExceptionSpec] at h

/-! ## [res.contract.assertions] Contract assertions -/

/-- [res.contract.assertions]/1: unless specified otherwise, an implementation
may check the specified preconditions and postconditions of a function in the
C++ standard library using contract assertions. -/
def mayCheckWithContracts (otherwiseSpecified : Bool) : Bool := !otherwiseSpecified

#guard mayCheckWithContracts false
#guard !mayCheckWithContracts true

/-! ## [value.error.codes] Value of error codes -/

/-- Where an error reported through an `error_code` originates. -/
inductive ErrorOrigin where
  /-- Originating from the operating system. -/
  | operatingSystem
  /-- Originating outside the operating system. -/
  | other
  deriving Repr, DecidableEq

/-- The category of an `error_code` ([syserr.errcode.overview]). -/
structure ErrorCategory where
  /-- The category's name. -/
  name : String
  /-- Whether it is `system_category()`. -/
  isSystem : Bool
  deriving Repr, DecidableEq

/-- An `error_code` value. -/
structure ErrorCode where
  /-- The `value()` result. -/
  value : Int
  /-- The `category()` result. -/
  category : ErrorCategory
  deriving Repr, DecidableEq

/-- [value.error.codes]/1: `category()` returns `system_category()` for errors
originating from the operating system, or an implementation-defined
`error_category` object for errors originating elsewhere; the implementation
shall define the possible values of `value()` for each category. -/
structure ErrorCodeConforming (categoryFor : ErrorOrigin → ErrorCategory)
    (possibleValues : ErrorCategory → List Int) : Prop where
  /-- Operating-system errors use `system_category()`. -/
  systemCategory : (categoryFor .operatingSystem).isSystem = true
  /-- Other errors use an implementation-defined category. -/
  otherCategory : (categoryFor .other).isSystem = false
  /-- The implementation defines the possible values of each category (at least one). -/
  valuesDefined : ∀ o : ErrorOrigin, (possibleValues (categoryFor o)).length > 0

/-- On POSIX-based systems `system_category()` values should be the `errno` values. -/
def posixErrnoValues : List Int := [1, 2, 4, 9, 12, 13, 17]

/-- A reported `error_code` is valid when its category is the one for its origin
and its value is among the possible values of that category. -/
def ValidReport (categoryFor : ErrorOrigin → ErrorCategory) (possibleValues : ErrorCategory → List Int)
    (o : ErrorOrigin) (e : ErrorCode) : Prop :=
  e.category = categoryFor o ∧ e.value ∈ possibleValues (categoryFor o)

/-- A code built from a possible value of its origin's category is a valid report. -/
theorem validReport_of_mem {categoryFor : ErrorOrigin → ErrorCategory} {possibleValues : ErrorCategory → List Int}
    {o : ErrorOrigin} {v : Int} (hv : v ∈ possibleValues (categoryFor o)) :
    ValidReport categoryFor possibleValues o ⟨v, categoryFor o⟩ := ⟨rfl, hv⟩

/-- An implementation mapping every origin to its category and listing the POSIX
`errno` values as the possible OS values is conforming. -/
def exampleCategoryFor : ErrorOrigin → ErrorCategory
  | .operatingSystem => ⟨"system", true⟩
  | .other => ⟨"generic", false⟩

/-- The possible values in the example. -/
def examplePossibleValues : ErrorCategory → List Int
  | ⟨"system", _⟩ => posixErrnoValues
  | _ => [0, 1, 2]

/-- The example implementation is conforming: reported codes have possible values. -/
theorem errorCodeConforming_example :
    ErrorCodeConforming exampleCategoryFor examplePossibleValues where
  systemCategory := rfl
  otherCategory := rfl
  valuesDefined := by
    intro o; cases o <;> simp [examplePossibleValues, exampleCategoryFor, posixErrnoValues]

/-! ## [lib.types.movedfrom] Moved-from state of library types -/

/-- The state of an object ([defns.valid]). -/
inductive ObjectState where
  /-- A valid but unspecified state. -/
  | validButUnspecified
  /-- A state explicitly specified by the draft. -/
  | specified (description : String)
  deriving Repr, DecidableEq

/-- A move operation on a library type. -/
structure MoveOperation where
  /-- Whether the move is explicitly specified (vs. implicitly generated). -/
  explicitlySpecified : Bool
  /-- Whether the draft specifies the resulting state otherwise. -/
  otherwiseSpecified : Bool
  deriving Repr, DecidableEq

/-- [lib.types.movedfrom]/1: moved-from objects are placed in a valid but
unspecified state unless otherwise specified. -/
def movedFromState (m : MoveOperation) : ObjectState :=
  if m.otherwiseSpecified then .specified "otherwise" else .validButUnspecified

#guard movedFromState ⟨true, false⟩ = .validButUnspecified
#guard movedFromState ⟨false, false⟩ = .validButUnspecified
#guard movedFromState ⟨true, true⟩ ≠ .validButUnspecified

/-- The moved-from state is valid but unspecified unless otherwise specified. -/
theorem movedFromState_valid {m : MoveOperation} (h : m.otherwiseSpecified = false) :
    movedFromState m = .validButUnspecified := by simp [movedFromState, h]

/-- [lib.types.movedfrom]/2: an object of a library type may be move-assigned to
itself; unless otherwise specified, such an assignment places the object in a
valid but unspecified state. -/
def selfMoveState (m : MoveOperation) : ObjectState := movedFromState m

#guard selfMoveState ⟨false, false⟩ = .validButUnspecified

/-- Self move-assignment places the object in a valid but unspecified state unless otherwise specified. -/
theorem selfMoveState_valid {m : MoveOperation} (h : m.otherwiseSpecified = false) :
    selfMoveState m = .validButUnspecified := movedFromState_valid h

end CppStd.LibIntro.Part02

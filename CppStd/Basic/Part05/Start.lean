import CppStd.Core
import CppStd.Basic.Part05.Execution
import CppStd.Basic.Part05.Multithread
import CppStd.Basic.Part05.Races

/-! # [basic.start] and [basic.start.term]: Execution, initialization, termination -/

namespace CppStd.Basic.Part05

/-! ## [basic.start.main]: The `main` function -/

/-- An execution environment ([intro.compliance]). -/
inductive Environment where
  | hosted
  | freestanding
  deriving Repr, DecidableEq, Inhabited

/-- [basic.start.main]/1 (note): in a freestanding environment, startup and
termination are implementation-defined; startup contains the execution of
constructors for non-local objects with static storage duration, and
termination contains the execution of destructors for objects with static
storage duration. -/
structure FreestandingStartup (Obj : Type) (ctorOf dtorOf : Obj → Obj) (isNonLocalStatic : Obj → Bool) where
  startup : List Obj
  termination : List Obj
  /-- Startup contains the execution of constructors for non-local objects
  with static storage duration. -/
  runs_ctor : ∀ o, isNonLocalStatic o → ctorOf o ∈ startup
  /-- Termination contains the execution of destructors for such objects. -/
  runs_dtor : ∀ o, isNonLocalStatic o → dtorOf o ∈ termination

/-- [basic.start.main]/2: an implementation shall not predefine `main`; its type
shall have C++ language linkage and declared return type `int`, but otherwise
its type (the parameters) is implementation-defined. -/
def intType : QualType := .unqual (.fundamental .int)

def ptrToPtrToChar : QualType :=
  .unqual (.pointer (.unqual (.pointer (.unqual (.fundamental .char)))))

/-- The declared type of `main` is conforming: C++ linkage, return type `int`,
and parameters implementation-defined. -/
structure MainType where
  ret : QualType
  params : List QualType
  noexcept : Bool
  /-- Language linkage of `main` is `"C++"`. -/
  cppLinkage : Bool
  ret_int : ret = intType
  cpp : cppLinkage = true

/-- An implementation shall allow both an optionally `noexcept` function of
`()` returning `int` and an optionally `noexcept` function of
`(int, pointer to pointer to char)` returning `int` as the type of `main`. -/
def allowedMainForm (m : MainType) : Prop := m.params = [] ∨ m.params = [intType, ptrToPtrToChar]

theorem allowedMainForm_noParams : allowedMainForm ⟨intType, [], true, true, rfl, rfl⟩ :=
  Or.inl rfl

theorem allowedMainForm_argcArgv :
    allowedMainForm ⟨intType, [intType, ptrToPtrToChar], false, true, rfl, rfl⟩ :=
  Or.inr rfl

/-- [basic.start.main]/3: `argc` shall be the number of arguments passed to the
program; if `argc` is nonzero, arguments are supplied in `argv[0]` through
`argv[argc - 1]` as pointers to the initial characters of null-terminated
multibyte strings, and `argv[0]` represents the name used to invoke the
program or `""`. `argc` is non-negative and `argv[argc]` is 0. -/
structure MainArguments where
  argc : Nat
  argv : Nat → Option String
  /-- `argv[argc]` is 0. -/
  terminator : argv argc = none
  /-- Arguments are supplied up to `argc - 1`. -/
  supplied : ∀ i, i < argc → ∃ s, argv i = some s

/-- Recommended: any further (optional) parameters should be added after
`argv`. -/
def furtherParamsAfterArgv (m : MainType) : Prop :=
  m.params.length > 2 → m.params.take 2 = [intType, ptrToPtrToChar]

theorem furtherParamsAfterArgv_two (m : MainType) (h : m.params.length ≤ 2) :
    furtherParamsAfterArgv m := by
  intro hl
  omega

/-- The scope a name is declared in. -/
inductive Scope where
  | globalScope
  | attachedToNamedModule
  | namespace
  | member
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A declared function. -/
structure FunctionDecl where
  name : String
  scope : Scope
  deleted : Bool
  inline : Bool
  static : Bool
  constexpr : Bool
  consteval : Bool
  coroutine : Bool
  /-- Linkage-specification, if any. -/
  linkageSpec : Option String
  isFunctionTemplate : Bool
  isVariable : Bool
  hasCLanguageLinkage : Bool
  deriving Repr

/-- [basic.start.main]/4: the linkage of `main` is implementation-defined. A
program that defines `main` as deleted or that declares `main` to be
`inline`, `static`, `constexpr`, or `consteval` is ill-formed; `main` shall
not be a coroutine, and shall not be declared with a linkage-specification
other than `"C++"`. -/
def mainFunctionIllFormed (d : FunctionDecl) : Prop :=
  d.name = "main" ∧ d.scope = .globalScope ∧ ¬ d.isFunctionTemplate ∧ ¬ d.isVariable ∧
    (d.deleted ∨ d.inline ∨ d.static ∨ d.constexpr ∨ d.consteval ∨ d.coroutine ∨
      d.linkageSpec ∈ [some "C"])

/-- A program that declares a variable `main` that belongs to the global
scope, a function template `main` that belongs to the global scope, or an
entity named `main` with C language linkage (in any namespace) is ill-formed. -/
def mainEntityIllFormed (d : FunctionDecl) : Prop :=
  d.name = "main" ∧
    ((d.isVariable ∧ d.scope = .globalScope) ∨
      (d.isFunctionTemplate ∧ d.scope = .globalScope) ∨
      (d.hasCLanguageLinkage ∧ d.scope = .namespace))

/-- A conforming `main`: not ill-formed under either rule. -/
def mainConforms (d : FunctionDecl) : Prop := ¬ mainFunctionIllFormed d ∧ ¬ mainEntityIllFormed d

theorem mainConforms_of_ok (d : FunctionDecl) (_h : d.name = "main") (hs : d.scope = .globalScope)
    (ht : ¬ d.isFunctionTemplate ∧ ¬ d.isVariable)
    (hc : ¬ (d.deleted ∨ d.inline ∨ d.static ∨ d.constexpr ∨ d.consteval ∨ d.coroutine ∨
      d.linkageSpec ∈ [some "C"])) : mainConforms d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, ht1, ht2, hf⟩
    rcases hf with hf | hf | hf | hf | hf | hf | hf
    all_goals exact hc (by simp [hf])
  · rintro ⟨_, h | h | h⟩
    · exact ht.2 h.1
    · exact ht.1 h.1
    · rw [hs] at h
      exact absurd h.2 (by simp)

/-- [basic.start.main]/4 example: the name `main` is not otherwise reserved:
member functions, classes and enumerations can be called `main`, as can
entities in other namespaces (an entity in a namespace without C language
linkage is fine). -/
theorem main_in_namespace_ok (d : FunctionDecl) (h : d.name = "main") (hs : d.scope = .namespace)
    (hc : ¬ d.hasCLanguageLinkage) : ¬ mainEntityIllFormed d := by
  simp [mainEntityIllFormed, h, hs, hc]

theorem main_member_ok (d : FunctionDecl) (h : d.name = "main") (hs : d.scope = .member) :
    mainConforms d := by
  simp [mainConforms, mainFunctionIllFormed, mainEntityIllFormed, h, hs]

/-- [basic.start.main]/5: terminating the program without leaving the current
block (e.g., by calling `std::exit(int)`) does not destroy any objects with
automatic storage duration. -/
def TerminatesWithoutLeavingBlock (destroyed : Nat → Bool) (isAutomatic : Nat → Bool) : Prop :=
  ∀ o, isAutomatic o → ¬ destroyed o

/-- [basic.start.main]/5: if `std::exit` is invoked during the destruction of
an object with static or thread storage duration, the program has undefined
behavior. -/
def exitDuringDestruction (dur : StorageDuration) (exits : Bool) : BehaviorClass :=
  if exits ∧ (dur = .static ∨ dur = .thread) then .undefined else .defined

theorem exitDuringDestruction_static (exits : Bool) :
    exitDuringDestruction .static exits = (if exits then .undefined else .defined) := by
  simp [exitDuringDestruction]

theorem exitDuringDestruction_thread (exits : Bool) :
    exitDuringDestruction .thread exits = (if exits then .undefined else .defined) := by
  simp [exitDuringDestruction]

theorem exitDuringDestruction_automatic (exits : Bool) :
    exitDuringDestruction .automatic exits = .defined := by
  simp [exitDuringDestruction]

/-- [basic.start.main]/6: a `return` statement in `main` has the effect of
leaving the `main` function (destroying any objects with automatic storage
duration and evaluating any postcondition assertions of `main`) and calling
`std::exit` with the return value as the argument. -/
inductive MainExit where
  /-- Returned from `main` with the given value. -/
  | return (value : Nat)
  /-- Control flowed off the end of the compound-statement of `main`. -/
  | flowsOffEnd
  deriving Repr, DecidableEq, Inhabited

/-- What happens on each kind of exit from `main`. -/
def MainExit.interpret : MainExit → Nat × Bool × Bool
  | .return v => (v, true, true)
  | .flowsOffEnd => (0, true, true)

/-- Returning from `main` destroys automatic objects, evaluates postcondition
assertions and calls `std::exit` with the return value. -/
theorem MainExit.return_interpret (v : Nat) :
    MainExit.interpret (.return v) = (v, true, true) := rfl

/-- If control flows off the end of the compound-statement of `main`, the
effect is equivalent to a `return` with operand `0` (see also [except.handle]). -/
theorem MainExit.flowsOffEnd_eq_return_zero :
    MainExit.interpret .flowsOffEnd = MainExit.interpret (.return 0) := rfl

/-! ## [basic.start.static]: Static initialization -/

/-- [basic.start.static]/1: variables with static storage duration are
initialized as a consequence of program initiation; variables with thread
storage duration are initialized as a consequence of thread execution. -/
inductive InitCause where
  | programInitiation
  | threadExecution
  deriving Repr, DecidableEq, Inhabited

def initCauseOf : StorageDuration → InitCause
  | .static => .programInitiation
  | .thread => .threadExecution
  | _ => .programInitiation

theorem initCauseOf_static : initCauseOf .static = .programInitiation := rfl
theorem initCauseOf_thread : initCauseOf .thread = .threadExecution := rfl

/-- Kinds of initialization of a variable with static or thread storage
duration. -/
inductive InitializationKind where
  /-- Constant initialization ([expr.const.init]). -/
  | constant
  /-- Zero-initialization ([dcl.init]). -/
  | zero
  /-- Dynamic initialization: anything else. -/
  | dynamic
  deriving Repr, DecidableEq, Inhabited

/-- [basic.start.static]/2: constant initialization is performed if the
variable is constant-initialized; otherwise it is zero-initialized. -/
def initializationKind (constantInitializable : Bool) : InitializationKind :=
  if constantInitializable then .constant else .zero

/-- Together, zero-initialization and constant initialization are called
*static initialization*; all other initialization is *dynamic initialization*. -/
def IsStaticInitialization (k : InitializationKind) : Prop := k ≠ .dynamic

theorem constant_isStatic : IsStaticInitialization .constant := by simp [IsStaticInitialization]
theorem zero_isStatic : IsStaticInitialization .zero := by simp [IsStaticInitialization]
theorem dynamic_notStatic : ¬ IsStaticInitialization .dynamic := fun h => h rfl

/-- The static initialization of a variable is its constant or zero
initialization; a variable that is not constant-initializable is
zero-initialized, i.e. also statically initialized. -/
theorem initializationKind_isStatic (b : Bool) : IsStaticInitialization (initializationKind b) := by
  unfold initializationKind IsStaticInitialization
  cases b <;> simp

/-- A non-block variable with static or thread storage duration. -/
structure StoredVariable where
  loc : Loc
  constantInitializable : Bool
  /-- Whether the variable requires dynamic initialization (is neither
  constant-initializable nor zero-initialized to its final value). -/
  requiresDynamic : Bool
  duration : StorageDuration
  static_or_thread : duration = .static ∨ duration = .thread

/-- Static initialization is used unless dynamic initialization is required. -/
def StoredVariable.initKind (v : StoredVariable) : InitializationKind :=
  if v.requiresDynamic then .dynamic else initializationKind v.constantInitializable

theorem StoredVariable.initKind_of_dynamic (v : StoredVariable) (h : v.requiresDynamic) :
    v.initKind = .dynamic := by simp [initKind, h]

theorem StoredVariable.initKind_of_notDynamic (v : StoredVariable) (h : ¬ v.requiresDynamic) :
    IsStaticInitialization v.initKind := by
  simp only [initKind, h]
  cases v.constantInitializable <;> simp [initializationKind, IsStaticInitialization]

/-- [basic.start.static]/2: all static initialization strongly happens before
any dynamic initialization. -/
structure StaticInitBeforeDynamic (S : Sequencing Action) (σ : Synchronization)
    (vars : List StoredVariable) (initOf : StoredVariable → Action) where
  stronglyBefore : ∀ x ∈ vars, ∀ y ∈ vars, IsStaticInitialization x.initKind →
      y.initKind = .dynamic → StronglyHappensBefore S σ (initOf x) (initOf y)

/-- Static initialization of a statically initialized variable precedes the
dynamic initialization of every variable requiring it. -/
theorem StaticInitBeforeDynamic.of_requiresDynamic {S σ vars initOf}
    (h : StaticInitBeforeDynamic S σ vars initOf) {x y : StoredVariable} (hx : x ∈ vars)
    (hy : y ∈ vars) (hx' : ¬ x.requiresDynamic) (hy' : y.requiresDynamic) :
    StronglyHappensBefore S σ (initOf x) (initOf y) :=
  h.stronglyBefore x hx y hy (x.initKind_of_notDynamic hx') (y.initKind_of_dynamic hy')

/-- [basic.start.static]/3: an implementation is permitted to perform the
initialization of a variable with static or thread storage duration as a
static initialization even if such initialization is not required to be done
statically, provided that the dynamic version of the initialization does not
change the value of any other object of static or thread storage duration
prior to its initialization, and the static version of the initialization
produces the same value in the initialized variable as would be produced by
the dynamic initialization if all variables not required to be initialized
statically were initialized dynamically. -/
structure MayInitializeStatically (Obj : Type) (initialValue : Obj → Nat)
    (valueAfterDynamic : Obj → Obj → Nat) (others : Obj → List Obj)
    (dynamicVersion staticVersion : Obj → Nat) where
  /-- The dynamic version does not change the value of any other object of
  static or thread storage duration prior to its initialization. -/
  noChange : ∀ x y, y ∈ others x → valueAfterDynamic x y = initialValue y
  /-- The static version produces the same value as would the dynamic
  initialization if all variables not required to be initialized statically
  were initialized dynamically. -/
  sameValue : ∀ x, staticVersion x = dynamicVersion x

/-- [basic.start.static]/3 example: `inline double fd() { return 1.0; }
extern double d1; double d2 = d1; double d1 = fd();`. Both `d1` and `d2` can
be initialized either statically or dynamically. -/
def d1Value (d1Static : Bool) : Nat := if d1Static then 1 else 0

/-- The value `d2` is initialized to: `d2 = d1` reads `d1`'s value at the
point of `d2`'s initialization. -/
def d2Value (d1Static d2Static : Bool) : Nat :=
  -- If `d2` is initialized statically, the static version must produce the
  -- value the dynamic version would (which reads a zero-initialized `d1`).
  if d2Static then 0
  -- If `d2` is initialized dynamically, it reads `d1`, which is fully
  -- initialized only if `d1` was initialized statically.
  else d1Value d1Static

theorem d2_d1Static_d2Dynamic (h1 : d1Static = true) (h2 : d2Static = false) :
    d2Value d1Static d2Static = 1 := by
  simp [d2Value, d1Value, h1, h2]

theorem d2_other_cases (h : ¬ (d1Static = true ∧ d2Static = false)) :
    d2Value d1Static d2Static = 0 := by
  simp only [d2Value]
  cases h1 : d1Static with
  | false => simp [d1Value]
  | true =>
    have h2 : d2Static = true := by
      cases h2 : d2Static with
      | true => rfl
      | false => exact absurd ⟨h1, h2⟩ h
    simp [h2]

/-! ## [basic.start.dynamic]: Dynamic initialization of non-block variables -/

/-- [basic.start.dynamic]/1: dynamic initialization of a non-block variable
with static storage duration is unordered if the variable is an implicitly or
explicitly instantiated specialization, partially-ordered if it is an inline
variable that is not such a specialization, and otherwise ordered. -/
inductive DynInitOrder where
  | unordered
  | partiallyOrdered
  | ordered
  deriving Repr, DecidableEq, Inhabited

def dynInitOrder (isInstantiatedSpecialization isInline : Bool) : DynInitOrder :=
  if isInstantiatedSpecialization then .unordered else if isInline then .partiallyOrdered else .ordered

theorem instantiatedSpecialization_unordered : dynInitOrder true false = .unordered := by
  simp [dynInitOrder]

/-- Note: a non-inline explicit specialization of a templated variable has
ordered initialization (an explicit specialization is not an instantiated
specialization). -/
theorem nonInlineExplicitSpecialization_ordered : dynInitOrder false false = .ordered := by
  simp [dynInitOrder]

theorem inlineNotSpecialization_partiallyOrdered : dynInitOrder false true = .partiallyOrdered := by
  simp [dynInitOrder]

/-- [basic.start.dynamic]/2: a declaration `D` is *appearance-ordered* before a
declaration `E` if `D` appears in the same translation unit as `E`, or the
translation unit containing `E` has an interface dependency on the translation
unit containing `D`, in either case prior to `E`. -/
structure TranslationUnit where
  decls : List Nat
  interfaceDeps : List Nat
  deriving Repr

def AppearanceOrdered (tuOf : Nat → Nat) (posOf : Nat → Nat) (tus : Nat → TranslationUnit)
    (D E : Nat) : Prop :=
  posOf D < posOf E ∧
    (tuOf D = tuOf E ∨ tuOf D ∈ (tus (tuOf E)).interfaceDeps)

theorem appearanceOrdered_sameTU {tuOf posOf tus D E} (h : tuOf D = tuOf E) (hp : posOf D < posOf E) :
    AppearanceOrdered tuOf posOf tus D E := ⟨hp, Or.inl h⟩

theorem appearanceOrdered_viaDependency {tuOf posOf tus D E}
    (h : tuOf D ∈ (tus (tuOf E)).interfaceDeps) (hp : posOf D < posOf E) :
    AppearanceOrdered tuOf posOf tus D E := ⟨hp, Or.inr h⟩

/-- The result of the ordering rules of [basic.start.dynamic]/3. -/
inductive DynInitResult where
  /-- Sequenced before (same thread, ordered). -/
  | sequencedBefore
  /-- Strongly happens before. -/
  | stronglyHappensBefore
  /-- Unspecified threads; unsequenced if same thread. -/
  | unspecifiedUnsequenced
  /-- Indeterminately sequenced. -/
  | indeterminatelySequenced
  deriving Repr, DecidableEq, Inhabited

/-- [basic.start.dynamic]/3: dynamic initialization of non-block variables `V`
and `W` with static storage duration is ordered: if `V` and `W` have ordered
initialization and `V` is appearance-ordered before `W`, or `V` has
partially-ordered initialization, `W` does not have unordered initialization
and every definition `E` of `W` has a definition `D` of `V` appearance-ordered
before `E`, then sequenced before (if no other thread is started or same TU)
or strongly happens before; otherwise, if a thread other than the main thread
is started before either is initialized, the initializations occur in
unspecified threads (unsequenced if in the same thread); otherwise they are
indeterminately sequenced. -/
def dynInitResult (_V _W : Nat) (orderV orderW : DynInitOrder) (appearanceOrdered : Bool)
    (otherThreadStarted : Bool) (sameTU : Bool) : DynInitResult :=
  if (orderV = .ordered ∧ orderW = .ordered ∧ appearanceOrdered) ∨
      (orderV = .partiallyOrdered ∧ orderW ≠ .unordered ∧ appearanceOrdered) then
    if ¬ otherThreadStarted ∨ (orderV = .ordered ∧ orderW = .ordered ∧ sameTU) then
      .sequencedBefore
    else .stronglyHappensBefore
  else if otherThreadStarted then .unspecifiedUnsequenced
  else .indeterminatelySequenced

theorem dynInitResult_ordered_noThread (_V _W : Nat) : dynInitResult V W .ordered .ordered true false true = .sequencedBefore := by
  simp [dynInitResult]

theorem dynInitResult_ordered_withThread (_V _W : Nat) : dynInitResult V W .ordered .ordered true true false = .stronglyHappensBefore := by
  simp [dynInitResult]

theorem dynInitResult_thread_started (_V _W : Nat) : dynInitResult V W .unordered .ordered false true false = .unspecifiedUnsequenced := by
  simp [dynInitResult]

theorem dynInitResult_indeterminate (_V _W : Nat) : dynInitResult V W .unordered .ordered false false false = .indeterminatelySequenced := by
  simp [dynInitResult]

/-- Note: this definition permits initialization of a sequence of ordered
variables concurrently with another sequence: two variables with unordered
initialization (from different sequences) are unsequenced when another thread
has been started. -/
theorem two_sequences_concurrent : dynInitResult 0 1 .unordered .unordered false true false = .unspecifiedUnsequenced := by
  simp [dynInitResult]

/-- [basic.start.dynamic]/4: a *non-initialization odr-use* is an odr-use not
caused directly or indirectly by the initialization of a non-block static or
thread storage duration variable. -/
def NonInitializationOdrUse (causedByInit : Bool) : Prop := ¬ causedByInit

/-- [basic.start.dynamic]/5: it is implementation-defined whether the dynamic
initialization of a non-block non-inline variable with static storage duration
is sequenced before the first statement of `main` or is deferred. If deferred,
it strongly happens before any non-initialization odr-use of any non-inline
function or non-inline variable defined in the same translation unit as the
variable to be initialized. -/
inductive DynInitTiming where
  /-- Sequenced before the first statement of `main` (or of the thread's
  initial function). -/
  | beforeEntry
  /-- Deferred to an implementation-defined thread and program point. -/
  | deferred
  deriving Repr, DecidableEq, Inhabited

/-- Whether a use is a non-initialization odr-use and whether the entity used
is non-inline. -/
structure OdrUse where
  /-- The entity used. -/
  entity : Nat
  /-- The translation unit of the entity. -/
  tu : Nat
  nonInitialization : Bool
  nonInline : Bool
  deriving Repr

/-- If deferred, the initialization strongly happens before any
non-initialization odr-use of any non-inline function or non-inline variable
defined in the same translation unit as the variable to be initialized. -/
structure DeferredInit (S : Sequencing Action) (σ : Synchronization) (initOf : Nat → Action)
    (useOf : OdrUse → Action) (tuOfVar : Nat) where
  before_use : ∀ u : OdrUse, u.nonInitialization → u.nonInline → u.tu = tuOfVar →
      StronglyHappensBefore S σ (initOf tuOfVar) (useOf u)

/-- Recommended: an implementation should choose the threads and points for
deferred dynamic initialization in a way that allows the programmer to avoid
deadlocks: no two deferred initializations at the chosen points lock objects
in opposite orders. -/
def AvoidsDeadlocks (points : List Nat) (locksBefore : Nat → Nat → Prop) : Prop :=
  ∀ a ∈ points, ∀ b ∈ points, locksBefore a b → ¬ locksBefore b a

/-- The implementation-defined choices of [basic.start.dynamic]/5–7: in which
threads and at which points deferred dynamic initialization occurs. -/
structure DynamicInitImplementation where
  /-- Whether the dynamic initialization of a non-block non-inline variable
  with static storage duration is sequenced before the first statement of
  `main` or is deferred. -/
  nonInlineStaticTiming : DynInitTiming
  /-- Whether the dynamic initialization of a non-block inline variable with
  static storage duration is sequenced before the first statement of `main`
  or is deferred. -/
  inlineStaticTiming : DynInitTiming
  /-- Whether the dynamic initialization of a non-block non-inline variable
  with thread storage duration is sequenced before the first statement of the
  initial function of a thread or is deferred. -/
  threadLocalTiming : DynInitTiming
  /-- The threads in which deferred dynamic initialization occurs. -/
  deferredThreads : List Nat
  /-- The points in the program at which deferred dynamic initialization
  occurs. -/
  deferredPoints : List Nat
  /-- Deferred initialization happens at some stated program point. -/
  deferred : nonInlineStaticTiming = .deferred → deferredPoints ≠ []

/-- [basic.start.dynamic]/5 example: it is implementation-defined whether
either `a` or `b` is initialized before `main` is entered or delayed until
first odr-use. Whether `b` is initialized before its use in `A::A`. -/
def bInitializedBeforeUseInA (aBeforeMain : Bool) : Option Bool :=
  if aBeforeMain then none else some true

/-- If `a` is initialized before `main` is entered, it is not guaranteed that
`b` will be initialized before it is odr-used by the initialization of `a`
(both possibilities remain). -/
theorem bInitialized_beforeMain_unspecified : bInitializedBeforeUseInA true = none := by
  simp [bInitializedBeforeUseInA]

/-- If `a` is initialized at some point after the first statement of `main`,
`b` will be initialized prior to its use in `A::A`. -/
theorem bInitialized_afterMain : bInitializedBeforeUseInA false = some true := by
  simp [bInitializedBeforeUseInA]

/-- [basic.start.dynamic]/6: it is implementation-defined whether the dynamic
initialization of a non-block inline variable with static storage duration is
sequenced before the first statement of `main` or is deferred; if deferred, it
strongly happens before any non-initialization odr-use of that variable. -/
structure DeferredInlineInit (S : Sequencing Action) (σ : Synchronization) (initOf : Nat → Action)
    (useOf : OdrUse → Action) where
  before_use : ∀ v : Nat, ∀ u : OdrUse, u.entity = v → u.nonInitialization →
      StronglyHappensBefore S σ (initOf v) (useOf u)

/-- [basic.start.dynamic]/7: it is implementation-defined whether the dynamic
initialization of a non-block non-inline variable with thread storage duration
is sequenced before the first statement of the initial function of a thread
or is deferred; if deferred, the initialization associated with the entity
for thread `t` is sequenced before the first non-initialization odr-use by
`t` of any non-inline variable with thread storage duration and dynamic
initialization defined in the same translation unit. -/
structure DeferredThreadInit (S : Sequencing Action) (initOf : Nat → Nat → Action)
    (useOf : Nat → OdrUse → Action) (tuOfVar : Nat) where
  before_use : ∀ (t v : Nat) (u : OdrUse), u.nonInitialization → u.nonInline → u.tu = tuOfVar →
      S.Seq (initOf v t) (useOf t u)

/-- [basic.start.dynamic]/8: if the initialization of a non-block variable
with static or thread storage duration exits via an exception, the function
`std::terminate` is called. -/
def initExitsViaException (dur : StorageDuration) (nonBlock : Bool) (exitsViaException : Bool) :
    Bool :=
  if (dur = .static ∨ dur = .thread) ∧ nonBlock ∧ exitsViaException then true else false

theorem initExitsViaException_calls_terminate : initExitsViaException .static true true = true := by
  simp [initExitsViaException]

/-! ## [basic.start.term]: Termination -/

/-- Strongly happens before, for any event type: sequenced, or related by a
given happens-before relation. -/
def StronglyHappensBeforeE (S : Sequencing α) (hb : α → α → Prop) (a b : α) : Prop :=
  S.Seq a b ∨ hb a b

/-- An event during termination. -/
inductive TermEvent where
  /-- Call to `std::exit`. -/
  | exitCall
  /-- Destruction of a complete object with the given storage duration and
  constant destruction flag. -/
  | destruction (id : Nat) (dur : StorageDuration) (constantDestruction : Bool) (thread : Nat)
  /-- Call to a function registered with `std::atexit`. -/
  | atexitCall (id : Nat)
  /-- Release of the storage for an object with thread storage duration. -/
  | releaseThreadStorage (thread : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [basic.start.term]/1: constructed complete objects with static storage
duration are destroyed and functions registered with `std::atexit` are called
as part of a call to `std::exit`; the call to `std::exit` is sequenced before
the destructions and calls to registered functions. Note: returning from `main`
invokes `std::exit`. -/
def TermEvent.destructsStatic : TermEvent → Bool
  | .destruction _ .static _ _ => true
  | _ => false

def TermEvent.isAtexitCall : TermEvent → Bool
  | .atexitCall _ => true
  | _ => false

structure ExitSequencing (S : Sequencing TermEvent) where
  exit_first : ∀ e : TermEvent, e.destructsStatic ∨ e.isAtexitCall → S.Seq .exitCall e

/-- [basic.start.term]/2: constructed complete objects with thread storage
duration within a given thread are destroyed as a result of returning from the
initial function of that thread and as a result of that thread calling
`std::exit`; their destruction is sequenced before releasing the storage for
any object with thread storage duration within that thread, and strongly
happens before destroying any object with static storage duration. -/
structure ThreadDestructionOrder (S : Sequencing TermEvent) (hb : TermEvent → TermEvent → Prop) where
  before_release : ∀ t c, S.Seq (.destruction c .thread false t) (.releaseThreadStorage t)
  before_static : ∀ t c c', StronglyHappensBeforeE S hb (.destruction c .thread false t)
      (.destruction c' .static false 0)

/-- [basic.start.term]/3: the destruction of a complete object with thread
storage duration within a given thread and having constant destruction is
sequenced after the destruction of any other complete object with thread
storage duration within the thread; likewise for static storage duration, and
after any call to a function passed to `std::atexit`. -/
structure ConstantDestructionLast (S : Sequencing TermEvent) where
  thread : ∀ t c c', S.Seq (.destruction c' .thread false t) (.destruction c .thread true t)
  static : ∀ c c', S.Seq (.destruction c' .static false 0) (.destruction c .static true 0)
  after_atexit : ∀ c f, S.Seq (.atexitCall f) (.destruction c .static true 0)

/-- [basic.start.term]/4: if the deemed construction of a complete object with
static storage duration strongly happens before that of another, the completion
of the destruction of the second is sequenced before the initiation of the
destruction of the first; likewise (sequenced) for thread storage duration. -/
structure ReverseDestructionOrder (S : Sequencing TermEvent) (hb : TermEvent → TermEvent → Prop)
    (constructionOf : Nat → Nat → TermEvent) where
  static : ∀ c c', StronglyHappensBeforeE S hb (constructionOf c 0) (constructionOf c' 0) →
      S.Seq (.destruction c' .static false 0) (.destruction c .static false 0)
  thread : ∀ t c c', StronglyHappensBeforeE S hb (constructionOf c t) (constructionOf c' t) →
      S.Seq (.destruction c' .thread false t) (.destruction c .thread false t)

/-- The sequencing rules in the remainder of this subclause apply only to
complete objects not having constant destruction: every event they constrain
is a destruction of an object without constant destruction. -/
def withoutConstantDestruction : TermEvent → Bool
  | .destruction _ _ false _ => true
  | _ => false

theorem ReverseDestructionOrder.only_nonConstant {S : Sequencing TermEvent} {hb : TermEvent → TermEvent → Prop}
    {constructionOf : Nat → Nat → TermEvent} (_h : ReverseDestructionOrder S hb constructionOf)
    (e : TermEvent) (he : ∃ c c', e = .destruction c' .static false 0 ∨ e = .destruction c .static false 0) :
    withoutConstantDestruction e = true := by
  rcases he with ⟨c, c', rfl | rfl⟩ <;> rfl

/-- Destruction order: the reverse of the order of deemed construction. -/
def destructionOrderOf (k : InitializationKind) (constructionOrder : List Nat) : List Nat :=
  match k with
  | .constant | .zero | .dynamic => constructionOrder.reverse

/-- If an object is initialized statically, the object is destroyed in the
same order as if the object was dynamically initialized. -/
theorem destructionOrderOf_static_eq_dynamic (constructionOrder : List Nat) :
    destructionOrderOf .constant constructionOrder = destructionOrderOf .dynamic constructionOrder := rfl

theorem destructionOrderOf_reverse (constructionOrder : List Nat) :
    destructionOrderOf .dynamic constructionOrder = constructionOrder.reverse := rfl

/-- Objects of the example program of [basic.start.term]/4. -/
inductive ExampleObj where
  /-- Element `i` of the array `a`. -/
  | elem (i : Nat)
  /-- The static local `dt` constructed in `~Temp`. -/
  | dt
  /-- The `BTemp` temporary bound to element `i`. -/
  | btemp (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [basic.start.term]/4 example: in the program with `A a[] = { (Temp(),
BTemp()), BTemp() }` of static storage duration, the elements of `a` are
destroyed, followed by `dt`, and finally by the two `BTemp` objects. -/
def exampleStaticDestruction : List ExampleObj := [.elem 1, .elem 0, .dt, .btemp 1, .btemp 0]

/-- If the array `a` were an object with automatic storage duration, the
`BTemp` temporaries would be destroyed as each element of the array is
destroyed. -/
def exampleAutomaticDestruction : List ExampleObj := [.elem 1, .btemp 1, .elem 0, .btemp 0]

/-- In the static-storage-duration case every element precedes `dt`, and
`dt` precedes every `BTemp`. -/
theorem exampleStatic_order : ∀ i < 2,
    exampleStaticDestruction.idxOf (.elem i) < exampleStaticDestruction.idxOf .dt ∧
      exampleStaticDestruction.idxOf .dt < exampleStaticDestruction.idxOf (.btemp i) ∧
      exampleStaticDestruction.idxOf (.btemp i) < exampleStaticDestruction.length := by
  decide

/-- In the automatic-storage-duration case each `BTemp` temporary is destroyed
immediately after its element, before the next element. -/
theorem exampleAutomatic_order : ∀ i < 2,
    exampleAutomaticDestruction.idxOf (.elem i) + 1 = exampleAutomaticDestruction.idxOf (.btemp i) := by
  decide

/-- If the destruction of an object with static or thread storage duration
exits via an exception, the function `std::terminate` is called. -/
def destructionExitsViaException (dur : StorageDuration) (exitsViaException : Bool) : Bool :=
  (dur = .static ∨ dur = .thread) ∧ exitsViaException

theorem destructionExitsViaException_terminate : destructionExitsViaException .static true = true := by
  simp [destructionExitsViaException]

/-- [basic.start.term]/5: if a function contains a block variable of static or
thread storage duration that has been destroyed and the function is called
during the destruction of an object with static or thread storage duration,
the program has undefined behavior if the flow of control passes through the
definition of the previously destroyed block variable. -/
def useAfterDestructionUB (dur : StorageDuration) (passesThrough : Bool) : BehaviorClass :=
  if (dur = .static ∨ dur = .thread) ∧ passesThrough then .undefined else .defined

theorem useAfterDestructionUB_static (passesThrough : Bool) :
    useAfterDestructionUB .static passesThrough = (if passesThrough then .undefined else .defined) := by
  simp [useAfterDestructionUB]

/-- Note: likewise, the behavior is undefined if the block variable is used
indirectly (e.g., through a pointer) after its destruction: an indirect use
passes through the definition of the variable. -/
theorem useAfterDestructionUB_of_indirect (dur : StorageDuration) (indirectUse passesThrough : Bool)
    (h : indirectUse → passesThrough) (hd : dur = .static ∨ dur = .thread) (hu : indirectUse) :
    useAfterDestructionUB dur passesThrough = .undefined := by
  simp only [useAfterDestructionUB, hd, true_and, h hu]
  simp

/-- [basic.start.term]/6: if the deemed construction of a complete object with
static storage duration strongly happens before a call to `std::atexit`, the
call to the function passed to `std::atexit` is sequenced before the
initiation of the destruction of the object; if a call to `std::atexit`
strongly happens before the deemed construction, the completion of the
destruction of the object is sequenced before the call; if one `atexit` call
strongly happens before another, the function passed to the second is
sequenced before the function passed to the first. -/
structure AtexitOrdering (S : Sequencing TermEvent) (hb : TermEvent → TermEvent → Prop)
    (constructionOf : Nat → TermEvent) (registrationOf : Nat → TermEvent) where
  ctor_before_atexit : ∀ c f, StronglyHappensBeforeE S hb (constructionOf c) (registrationOf f) →
      S.Seq (.atexitCall f) (.destruction c .static false 0)
  atexit_before_ctor : ∀ c f, StronglyHappensBeforeE S hb (registrationOf f) (constructionOf c) →
      S.Seq (.destruction c .static false 0) (.atexitCall f)
  atexit_before_atexit : ∀ f g, StronglyHappensBeforeE S hb (registrationOf f) (registrationOf g) →
      S.Seq (.atexitCall g) (.atexitCall f)

/-- [basic.start.term]/7: if there is a use of a standard library object or
function not permitted within signal handlers that does not happen before
completion of destruction of objects with static storage duration and
execution of `std::atexit` registered functions, the program has undefined
behavior. -/
def useAfterStaticDestructionUB (notPermittedInHandler : Bool) (happensBeforeCompletion : Bool) :
    BehaviorClass :=
  if notPermittedInHandler ∧ ¬ happensBeforeCompletion then .undefined else .defined

theorem useAfterStaticDestructionUB_of_notBefore (happensBeforeCompletion : Bool)
    (h : ¬ happensBeforeCompletion) : useAfterStaticDestructionUB true happensBeforeCompletion = .undefined := by
  cases hb : happensBeforeCompletion with
  | true => exact absurd hb h
  | false => simp [useAfterStaticDestructionUB]

/-- Note: terminating every thread before a call to `std::exit` or the exit
from `main` is sufficient, but not necessary, to satisfy these requirements. -/
def allThreadsTerminatedBeforeExit (threads : List Nat) (terminated : Nat → Bool) : Prop :=
  ∀ t ∈ threads, terminated t

/-- Whether every use (in the list `uses`, by the thread `thread u`) happens
before completion of the destruction of static-storage-duration objects and
the `std::atexit` registered functions: it does if its thread has terminated. -/
def happensBeforeCompletionOf (uses : List Nat) (thread : Nat → Nat) (terminated : Nat → Bool) :
    Bool := uses.all (fun u => terminated (thread u))

/-- Terminating every thread before a call to `std::exit` or the exit from
`main` is sufficient to satisfy these requirements. -/
theorem allThreadsTerminated_sufficient {threads : List Nat} {terminated : Nat → Bool}
    {uses : List Nat} {thread : Nat → Nat} (notPermitted : Bool)
    (h : allThreadsTerminatedBeforeExit threads terminated)
    (hmem : ∀ u ∈ uses, thread u ∈ threads) :
    useAfterStaticDestructionUB notPermitted (happensBeforeCompletionOf uses thread terminated) = .defined := by
  have : happensBeforeCompletionOf uses thread terminated = true := by
    simp [happensBeforeCompletionOf, List.all_eq_true]
    intro u hu
    exact h (thread u) (hmem u hu)
  rw [this]
  simp [useAfterStaticDestructionUB]

/-- [basic.start.term]/8: calling `std::abort()` terminates the program
without executing any destructors and without calling the functions passed to
`std::atexit()` or `std::at_quick_exit()`. -/
def abortEvents : List TermEvent := []

theorem abort_no_destructors : ∀ e ∈ abortEvents, e.destructsStatic = false := by
  intro e h
  simp [abortEvents] at h

theorem abort_no_atexit : ∀ e ∈ abortEvents, e.isAtexitCall = false := by
  intro e h
  simp [abortEvents] at h

end CppStd.Basic.Part05

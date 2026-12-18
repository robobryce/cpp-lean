import CppStd.Core
import CppStd.Support.Part02.SrcLoc

/-!
# [support.contract] Contract-violation handling
-/

namespace CppStd.Support.Part02

/-! ## [contracts.syn] Header `<contracts>` synopsis -/

/-- The declarations of `<contracts>` ([contracts.syn]); all freestanding. -/
inductive ContractsSynEntity where
  /-- `enum class assertion_kind : unspecified { pre = 1, post = 2, assert = 3 };` -/
  | assertion_kind
  /-- `enum class evaluation_semantic : unspecified { ignore = 1, observe = 2, enforce = 3, quick_enforce = 4 };` -/
  | evaluation_semantic
  /-- `enum class detection_mode : unspecified { predicate_false = 1, evaluation_exception = 2 };` -/
  | detection_mode
  /-- `class contract_violation { ... }`. -/
  | contract_violation
  /-- `void invoke_default_contract_violation_handler(const contract_violation&);` -/
  | invoke_default_contract_violation_handler
  /-- `namespace controls { inline constexpr unspecified enforced = unspecified; }` -/
  | controls_enforced
  deriving Repr, DecidableEq, Inhabited

/-- [contracts.syn]: the synopsis, in order. -/
def contractsSynopsis : List ContractsSynEntity :=
  [.assertion_kind, .evaluation_semantic, .detection_mode, .contract_violation,
    .invoke_default_contract_violation_handler, .controls_enforced]

#guard contractsSynopsis.length == 6

/-- The members of `contract_violation` as listed in [contracts.syn]. -/
inductive ContractViolationMember where
  /-- Deleted copy constructor. -/
  | copyCtor
  /-- Deleted copy assignment. -/
  | assign
  /-- Destructor; `see below` whether it is virtual. -/
  | dtor
  /-- `const char* comment() const noexcept;` -/
  | comment
  /-- `contracts::detection_mode detection_mode() const noexcept;` -/
  | detection_mode
  /-- `bool is_terminating() const noexcept;` -/
  | is_terminating
  /-- `assertion_kind kind() const noexcept;` -/
  | kind
  /-- `source_location location() const noexcept;` -/
  | location
  /-- `evaluation_semantic semantic() const noexcept;` -/
  | semantic
  deriving Repr, DecidableEq, Inhabited

/-- Whether the member is deleted. -/
def ContractViolationMember.isDeleted : ContractViolationMember → Bool
  | .copyCtor | .assign => true
  | _ => false

/-- Whether the member is a `const noexcept` observer. -/
def ContractViolationMember.isObserver : ContractViolationMember → Bool
  | .comment | .detection_mode | .is_terminating | .kind | .location | .semantic => true
  | _ => false

/-- [contracts.syn]: the class synopsis, in order; there is no
user-accessible constructor. -/
def contractViolationSynopsis : List ContractViolationMember :=
  [.copyCtor, .assign, .dtor, .comment, .detection_mode, .is_terminating, .kind, .location, .semantic]

#guard contractViolationSynopsis.length == 9
#guard (contractViolationSynopsis.filter ContractViolationMember.isDeleted) == [.copyCtor, .assign]
#guard (contractViolationSynopsis.filter ContractViolationMember.isObserver).length == 6
#guard (contractViolationSynopsis.all fun m => m == .copyCtor || m == .assign || m == .dtor || m.isObserver)

/-- [contracts.syn]: `std::contracts::controls::enforced` is an
implementation-provided constant of unspecified type and value, which a
contract assertion's `enforced` id-expression shall denote
([basic.contract.control]). -/
structure ContractControls where
  /-- The unspecified type of `enforced`. -/
  Enforced : Type
  /-- The constant `std::contracts::controls::enforced`. -/
  enforced : Enforced
  /-- [basic.contract.control]/1: the `enforced` id-expression shall denote
  this constant and be neither type- nor value-dependent. -/
  denotes : Prop

/-! ## [support.contract.enum] Enumations -/

/-- [support.contract.enum]/2: `std::contracts::assertion_kind`. -/
inductive AssertionKind where
  /-- `pre = 1`: a precondition assertion. -/
  | pre
  /-- `post = 2`: a postcondition assertion. -/
  | post
  /-- `assert = 3`: an `assertion-statement`. -/
  | assert_
  deriving Repr, DecidableEq, Inhabited

/-- The enumerator values. -/
def AssertionKind.value : AssertionKind → Nat
  | .pre => 1 | .post => 2 | .assert_ => 3

/-- The names of the enumerators. -/
def AssertionKind.name : AssertionKind → String
  | .pre => "pre" | .post => "post" | .assert_ => "assert"

/-- Table [support.contract.enum.kind]: the meanings of the enumerators of
`assertion_kind`, which correspond to the syntactic forms of a contract
assertion ([basic.contract.general]). -/
inductive AssertionMeaning where
  /-- A precondition assertion. -/
  | preconditionAssertion
  /-- A postcondition assertion. -/
  | postconditionAssertion
  /-- An `assertion-statement`. -/
  | assertionStatement
  deriving Repr, DecidableEq, Inhabited

def assertionKindTable : List (AssertionKind × AssertionMeaning) :=
  [(.pre, .preconditionAssertion), (.post, .postconditionAssertion), (.assert_, .assertionStatement)]

#guard assertionKindTable.map (·.1.value) == [1, 2, 3]

/-- [support.contract.enum]/3: `std::contracts::evaluation_semantic`. -/
inductive EvaluationSemantic where
  /-- `ignore = 1`. -/
  | ignore
  /-- `observe = 2`. -/
  | observe
  /-- `enforce = 3`. -/
  | enforce
  /-- `quick_enforce = 4`. -/
  | quick_enforce
  deriving Repr, DecidableEq, Inhabited

/-- The enumerator values. -/
def EvaluationSemantic.value : EvaluationSemantic → Nat
  | .ignore => 1 | .observe => 2 | .enforce => 3 | .quick_enforce => 4

/-- The names of the enumerators. -/
def EvaluationSemantic.name : EvaluationSemantic → String
  | .ignore => "ignore" | .observe => "observe" | .enforce => "enforce" | .quick_enforce => "quick_enforce"

/-- Table [support.contract.enum.semantic]. -/
inductive SemanticMeaning where
  /-- Ignore evaluation semantic. -/
  | ignoreSemantic
  /-- Observe evaluation semantic. -/
  | observeSemantic
  /-- Enforce evaluation semantic. -/
  | enforceSemantic
  /-- Quick-enforce evaluation semantic. -/
  | quickEnforceSemantic
  deriving Repr, DecidableEq, Inhabited

def evaluationSemanticTable : List (EvaluationSemantic × SemanticMeaning) :=
  [(.ignore, .ignoreSemantic), (.observe, .observeSemantic), (.enforce, .enforceSemantic),
    (.quick_enforce, .quickEnforceSemantic)]

#guard evaluationSemanticTable.map (·.1.value) == [1, 2, 3, 4]

/-- [basic.contract.eval]/1: the evaluation semantics with which a
contract assertion may be evaluated; observe, enforce and quick-enforce are
checking semantics, and enforce and quick-enforce are terminating semantics. -/
def EvaluationSemantic.isChecking : EvaluationSemantic → Bool
  | .ignore => false
  | _ => true

/-- [basic.contract.eval]/1: enforce and quick-enforce are the terminating
semantics. -/
def EvaluationSemantic.isTerminating : EvaluationSemantic → Bool
  | .enforce | .quick_enforce => true
  | _ => false

#guard EvaluationSemantic.enforce.isTerminating = true
#guard EvaluationSemantic.quick_enforce.isTerminating = true
#guard EvaluationSemantic.ignore.isTerminating = false
#guard EvaluationSemantic.observe.isTerminating = false

/-- [support.contract.enum]/4: `std::contracts::detection_mode`. -/
inductive DetectionMode where
  /-- `predicate_false = 1`: the predicate of the contract assertion
  evaluated to `false` or would have evaluated to `false`. -/
  | predicate_false
  /-- `evaluation_exception = 2`: an uncaught exception occurred during
  evaluation of the contract assertion. -/
  | evaluation_exception
  deriving Repr, DecidableEq, Inhabited

/-- The enumerator values. -/
def DetectionMode.value : DetectionMode → Nat
  | .predicate_false => 1 | .evaluation_exception => 2

/-- The names of the enumerators. -/
def DetectionMode.name : DetectionMode → String
  | .predicate_false => "predicate_false" | .evaluation_exception => "evaluation_exception"

/-- Table [support.contract.enum.detection]: the manners in which a contract
violation can be identified ([basic.contract.eval]). -/
inductive DetectionMeaning where
  /-- The predicate of the contract assertion evaluated to `false` or would
  have evaluated to `false`. -/
  | predicateFalse
  /-- An uncaught exception occurred during evaluation of the contract
  assertion. -/
  | evaluationException
  deriving Repr, DecidableEq, Inhabited

def detectionModeTable : List (DetectionMode × DetectionMeaning) :=
  [(.predicate_false, .predicateFalse), (.evaluation_exception, .evaluationException)]

#guard detectionModeTable.map (·.1.value) == [1, 2]

/-- The underlying type of each enumeration is unspecified; the enumerators
have the listed values, and implementation-defined enumerators are
recommended to have a minimum value of 1000 ([support.contract.enum]/1). -/
structure ContractEnumImpl where
  /-- Values of implementation-defined enumerators of `assertion_kind`, if
  any. -/
  extraAssertionKind : List Nat
  /-- Values of implementation-defined enumerators of `evaluation_semantic`. -/
  extraEvaluationSemantic : List Nat
  /-- Values of implementation-defined enumerators of `detection_mode`. -/
  extraDetectionMode : List Nat
  /-- [support.contract.enum]/1 (Recommended): at least 1000. -/
  extra_ge_1000 : (∀ v ∈ extraAssertionKind, 1000 ≤ v) ∧ (∀ v ∈ extraEvaluationSemantic, 1000 ≤ v) ∧
    ∀ v ∈ extraDetectionMode, 1000 ≤ v

/-- [support.contract.enum]/1: the recommendation in the form of a
predicate on an implementation that provides extra enumerators. -/
def extraEnumeratorsRecommended (vs : List Nat) : Prop := ∀ v ∈ vs, 1000 ≤ v

/-- The listed enumerators of each enumeration have distinct values. -/
theorem AssertionKind.value_inj {a b : AssertionKind} (h : a.value = b.value) : a = b := by
  cases a <;> cases b <;> simp [AssertionKind.value] at h ⊢ <;> exact absurd h (by decide)

theorem EvaluationSemantic.value_inj {a b : EvaluationSemantic} (h : a.value = b.value) : a = b := by
  cases a <;> cases b <;> simp [EvaluationSemantic.value] at h ⊢ <;> exact absurd h (by decide)

theorem DetectionMode.value_inj {a b : DetectionMode} (h : a.value = b.value) : a = b := by
  cases a <;> cases b <;> simp [DetectionMode.value] at h ⊢ <;> exact absurd h (by decide)

/-! ## [support.contract.violation] Class `contract_violation` -/

/-- [support.contract.violation]/1: the state of a `contract_violation`
object, which represents a contract violation detected during the evaluation
of a contract assertion with a particular evaluation semantic. -/
structure ContractViolation where
  /-- [support.contract.violation]/2: the comment, an implementation-defined
  null-terminated multibyte string in the ordinary literal encoding. -/
  comment : String
  /-- The manner in which the violation was identified. -/
  detectionMode : DetectionMode
  /-- The evaluation semantic with which the assertion was evaluated. -/
  semantic : EvaluationSemantic
  /-- The syntactic form of the violated assertion. -/
  kind : AssertionKind
  /-- The source location, an implementation-defined value. -/
  location : SourceLocation
  deriving Repr, DecidableEq, Inhabited

/-- [support.contract.violation]/1: objects of this type can be created only
by the implementation: the synopsis has no user-accessible constructor and the
copy operations are deleted, so the only way to obtain one is as the
argument of a handler. -/
theorem contractViolation_not_user_constructible :
    (contractViolationSynopsis.all fun m => m == .copyCtor || m == .assign || m == .dtor ||
      ContractViolationMember.isObserver m) ∧
      (contractViolationSynopsis.filter ContractViolationMember.isDeleted) == [.copyCtor, .assign] :=
  ⟨by decide, rfl⟩

/-- [support.contract.violation]/1: whether the destructor is virtual is
implementation-defined. -/
structure ContractViolationImpl where
  /-- Whether `~contract_violation()` is virtual. -/
  dtorVirtual : Bool

/-- [support.contract.violation]/3 (Recommended): the string returned should
contain a textual representation of the predicate of the violated contract
assertion, or be empty if storing one is undesired; it may be truncated,
reformatted or summarized, before or after preprocessing. -/
def commentRecommended (isTextOfPredicate : String → Prop) (v : ContractViolation) : Prop :=
  v.comment = "" ∨ isTextOfPredicate v.comment

/-- [support.contract.violation]/4 (Returns): the enumerator value
corresponding to the manner in which the contract violation was identified. -/
def ContractViolation.detection_mode (v : ContractViolation) : DetectionMode := v.detectionMode

/-- [support.contract.violation]/5 (Returns): `true` if the evaluation
semantic is a terminating semantic ([basic.contract.eval]); otherwise
`false`. -/
def ContractViolation.is_terminating (v : ContractViolation) : Bool := v.semantic.isTerminating

/-- [support.contract.violation]/6 (Returns): the enumerator value
corresponding to the syntactic form of the violated contract assertion. -/
def ContractViolation.kindOf (v : ContractViolation) : AssertionKind := v.kind

/-- [support.contract.violation]/7 (Returns): a `source_location` object with
an implementation-defined value. -/
def ContractViolation.locationOf (v : ContractViolation) : SourceLocation := v.location

/-- [support.contract.violation]/8 (Recommended): the value should be a
default-constructed `source_location` or a value identifying the violated
assertion; when possible, for a precondition the source location of the
function invocation should be returned, otherwise the location of the
assertion. -/
inductive LocationSite where
  /-- A default-constructed `source_location`. -/
  | default
  /-- The location of the function invocation. -/
  | invocation
  /-- The location of the contract assertion. -/
  | assertion
  deriving Repr, DecidableEq, Inhabited

def locationRecommended (siteOf : SourceLocation → LocationSite) (v : ContractViolation) : Prop :=
  match v.kind with
  | .pre => siteOf v.location = .default ∨ siteOf v.location = .invocation ∨ siteOf v.location = .assertion
  | _ => siteOf v.location = .default ∨ siteOf v.location = .assertion

/-- [support.contract.violation]/9 (Returns): the enumerator value
corresponding to the evaluation semantic with which the violated contract
assertion was evaluated. -/
def ContractViolation.semanticOf (v : ContractViolation) : EvaluationSemantic := v.semantic

/- `is_terminating` depends only on the semantic: an `enforce` or
`quick_enforce` violation terminates. -/
#guard (ContractViolation.mk "" .predicate_false .quick_enforce .pre SourceLocation.default).is_terminating = true
#guard (ContractViolation.mk "" .evaluation_exception .observe .assert_ SourceLocation.default).is_terminating = false
#guard (ContractViolation.mk "" .predicate_false .ignore .post SourceLocation.default).kindOf == .post

/-! ## [support.contract.invoke] Invoke default handler -/

/-- The effect of invoking a contract-violation handler is owned by
[basic.contract.handler]; modelled as an abstract outcome. -/
inductive Outcome where
  /-- The handler returned normally. -/
  | returned
  /-- The handler terminated execution. -/
  | terminated
  deriving Repr, DecidableEq, Inhabited

/-- The default contract-violation handler of [basic.contract.handler],
as a function of the violation it is passed. -/
abbrev DefaultContractHandler := ContractViolation → Outcome

/-- [support.contract.invoke]/1 (Effects): invokes the default
contract-violation handler ([basic.contract.handler]) with the argument `v`. -/
def invokeDefaultContractViolationHandler (h : DefaultContractHandler) (v : ContractViolation) :
    Outcome := h v

end CppStd.Support.Part02

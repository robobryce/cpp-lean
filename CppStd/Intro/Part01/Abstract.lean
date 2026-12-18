import CppStd.Intro.Part01.Compliance
import CppStd.Intro.Part01.Defs.Library

/-!
# [intro.abstract]: the abstract machine
-/

namespace CppStd.Intro.Part01

/-! ## The parameterized nondeterministic abstract machine -/

/-- An aspect or operation of the abstract machine that is a parameter of the
machine: described as implementation-defined behavior or as a property of the
implementation. -/
structure MachineAspect where
  /-- Name of the aspect (e.g. `sizeof(int)`, padding in class types). -/
  name : String
  /-- Whether it is implementation-defined behavior (otherwise a property of
  the implementation). -/
  implementationDefined : Bool
  deriving Repr, DecidableEq, Inhabited

/-- An execution of a program on an input: a sequence of operations. -/
structure Execution where
  /-- The operations performed, in order. -/
  operations : List String
  /-- Indices of operations whose execution is undefined behavior. -/
  undefinedOps : List Nat
  /-- Indices of observable checkpoints. -/
  checkpoints : List Nat
  /-- Indices of operations whose execution has erroneous behavior. -/
  erroneousOps : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- The semantic descriptions of this document define a parameterized
nondeterministic abstract machine ([intro.abstract] (1.1)). -/
structure AbstractMachine where
  /-- The parameters of the machine. -/
  parameters : List MachineAspect
  /-- For each program and input, the possible executions. -/
  possibleExecutions : String → String → List Execution

/-- An execution with no undefined operation. -/
def Execution.hasNoUndefined (e : Execution) : Bool := e.undefinedOps.isEmpty

/-- An instance of the abstract machine: a particular resolution of the
nondeterministic choices. -/
structure Instance where
  /-- The machine of which this is an instance. -/
  machine : AbstractMachine
  /-- The execution chosen for each program and input. -/
  choose : String → String → Execution
  /-- The chosen execution is one of the possible executions. -/
  choose_mem : ∀ p i, choose p i ∈ machine.possibleExecutions p i

/-- Every instance executes one of the possible executions. -/
theorem Instance.choose_possible (I : Instance) (p i : String) :
    I.choose p i ∈ I.machine.possibleExecutions p i := I.choose_mem p i

/-! ## The as-if rule -/

/-- The observable behavior of an execution: its observable operations. -/
def Execution.observable (e : Execution) : List String := e.operations

/-- An implementation emulates the observable behavior of the abstract
machine: for every program and input, the implementation's observable behavior
equals that of some possible execution of the corresponding instance (the
``as-if'' rule, [intro.abstract] (1.1)). -/
def AsIf (impl : String → String → List String) (I : Instance) : Prop :=
  ∀ p i, ∃ e ∈ I.machine.possibleExecutions p i, impl p i = e.observable

/-- An implementation that behaves like an instance conforms to the as-if rule. -/
theorem asIf_of_instance (I : Instance) : AsIf (fun p i => (I.choose p i).observable) I :=
  fun p i => ⟨I.choose p i, I.choose_mem p i, rfl⟩

/-- The as-if rule permits disregarding a requirement when the result is
indistinguishable by observable behavior. In the model, an implementation may
skip evaluating a subexpression whose value is not used and that produces no
observable effect: adding the literal `0` has no more effects than evaluating
the operand alone. -/
theorem effects_add_zero (a : AExpr) :
    AExpr.effects (AExpr.add a (AExpr.lit 0)) = AExpr.effects a := by
  simp only [AExpr.effects, List.append_nil]

/-- A literal produces no observable effects, so it need not be evaluated. -/
theorem effects_lit (n : Int) : AExpr.effects (AExpr.lit n) = [] := rfl

/-- A pure expression (no calls, no throws) has no observable effects. -/
theorem effects_pure {a : AExpr} (h : AExpr.potentiallyThrowing a = false) : AExpr.effects a = [] := by
  induction a with
  | lit _ => rfl
  | var _ => rfl
  | add x y ihx ihy =>
    simp only [AExpr.potentiallyThrowing, Bool.or_eq_false_iff] at h
    rw [AExpr.effects, ihx h.1, ihy h.2, List.append_nil]
  | call _ _ => simp [AExpr.potentiallyThrowing] at h
  | throwE _ _ => simp [AExpr.potentiallyThrowing] at h

/-- Conversely, an expression with observable effects (a call or a throw) is
potentially-throwing. -/
theorem potentiallyThrowing_of_effects {a : AExpr} (h : AExpr.effects a ≠ []) :
    AExpr.potentiallyThrowing a = true := by
  induction a with
  | lit _ => simp [AExpr.effects] at h
  | var _ => simp [AExpr.effects] at h
  | add x y ihx ihy =>
    simp only [AExpr.potentiallyThrowing, Bool.or_eq_true, AExpr.effects] at h ⊢
    cases hx : AExpr.effects x with
    | nil => exact Or.inr (ihy (by rw [hx] at h; simpa using h))
    | cons _ _ => exact Or.inl (ihx (fun hnil => by rw [hnil] at hx; simp at hx))
  | call _ _ => rfl
  | throwE _ _ => rfl

/-! ## Implementation-defined behavior and the corresponding instance -/

/-- Documentation of the implementation-defined aspects of the machine. -/
structure ImplementationDefinedDocumentation where
  /-- The aspects documented. -/
  documented : List MachineAspect
  /-- Every documented aspect is implementation-defined. -/
  allImplementationDefined : ∀ a ∈ documented, a.implementationDefined = true

/-- [intro.abstract] (1.2): for implementation-defined behavior, each
implementation shall include documentation describing its characteristics and
behavior in these respects; such documentation shall define the instance of the
abstract machine that corresponds to that implementation (the ``corresponding
instance''). -/
structure CorrespondingInstance where
  /-- The implementation's documentation. -/
  documentation : ImplementationDefinedDocumentation
  /-- The instance defined by the documentation. -/
  inst : Instance
  /-- Every parameter of the machine that is implementation-defined is
  documented. -/
  documents_parameters : ∀ a ∈ inst.machine.parameters, a.implementationDefined = true →
    a ∈ documentation.documented

/-- Every documented aspect is implementation-defined. -/
theorem CorrespondingInstance.implementationDefined_of_mem {C : CorrespondingInstance}
    {a : MachineAspect} (h : a ∈ C.documentation.documented) : a.implementationDefined = true :=
  C.documentation.allImplementationDefined a h

/-- Contrapositive: a parameter of the machine that the documentation does not
describe is not implementation-defined behavior (it is a property of the
implementation). -/
theorem CorrespondingInstance.not_implementationDefined_of_not_mem {C : CorrespondingInstance}
    {a : MachineAspect} (ha : a ∈ C.inst.machine.parameters)
    (hd : a ∉ C.documentation.documented) : a.implementationDefined = false := by
  cases h : a.implementationDefined with
  | true => exact absurd (C.documents_parameters a ha h) hd
  | false => rfl

/-! ## Unspecified behavior and nondeterminism -/

/-- A set of allowable behaviors for an operation described as unspecified. -/
structure AllowableBehaviors where
  /-- The allowable behaviors. -/
  behaviors : List String
  /-- Where possible, this document defines a set of allowable behaviors; it is
  not empty. -/
  nonempty : behaviors ≠ []

/-- An unspecified operation with allowable behaviors. -/
def unspecified_example : AllowableBehaviors :=
  { behaviors := ["left-to-right", "right-to-left"], nonempty := by decide }

/-- The order of evaluation of arguments in a function call is unspecified
([expr.call]): there is more than one allowable behavior. -/
theorem unspecified_example_length : unspecified_example.behaviors.length = 2 := by decide

/-- Nondeterminism: an instance of the abstract machine can have more than one
possible execution for a given program and input. -/
def NondeterministicAt (M : AbstractMachine) (p i : String) : Prop :=
  ∃ e₁ ∈ M.possibleExecutions p i, ∃ e₂ ∈ M.possibleExecutions p i, e₁ ≠ e₂

/-- A machine with two possible executions at some program is nondeterministic
there. -/
theorem nondeterministicAt_of_two {M : AbstractMachine} {p i : String} {e₁ e₂ : Execution}
    (h₁ : e₁ ∈ M.possibleExecutions p i) (h₂ : e₂ ∈ M.possibleExecutions p i)
    (hne : e₁ ≠ e₂) : NondeterministicAt M p i := ⟨e₁, h₁, e₂, h₂, hne⟩

/-! ## Observable checkpoints and the defined prefix -/

/-- `a` happens before `b` in an execution: `a` occurs earlier. -/
def Execution.happensBefore (e : Execution) (a b : Nat) : Prop := a < b

/-- The defined prefix of an execution ([intro.abstract] (1.5)): the operations
`O` for which for every undefined operation `U` there is an observable
checkpoint `C` such that `O` happens before `C` and `C` happens before `U`. -/
def Execution.definedPrefix (e : Execution) : List Nat :=
  (List.range e.operations.length).filter (fun o =>
    e.undefinedOps.all (fun u => e.checkpoints.any (fun c => o < c && c < u)))

/-- An operation is in the defined prefix exactly under the defining condition. -/
theorem mem_definedPrefix_iff {e : Execution} {o : Nat} :
    o ∈ e.definedPrefix ↔ o < e.operations.length ∧
      ∀ u ∈ e.undefinedOps, ∃ c ∈ e.checkpoints, o < c ∧ c < u := by
  simp only [Execution.definedPrefix, List.mem_filter, List.mem_range, List.all_eq_true,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- If the execution contains no undefined operation, every operation belongs to
the defined prefix. -/
theorem mem_definedPrefix_of_no_undefined {e : Execution} (h : e.undefinedOps = [])
    {o : Nat} (ho : o < e.operations.length) : o ∈ e.definedPrefix := by
  rw [mem_definedPrefix_iff]
  exact ⟨ho, fun u hu => absurd hu (by simp [h])⟩

/-- An operation after every checkpoint that precedes an undefined operation
with no checkpoint between is not in the defined prefix. -/
theorem not_mem_definedPrefix_of_no_checkpoint {e : Execution} {u : Nat}
    (hu : u ∈ e.undefinedOps) {o : Nat}
    (h : ∀ c ∈ e.checkpoints, ¬ (o < c ∧ c < u)) : o ∉ e.definedPrefix := by
  rw [mem_definedPrefix_iff]
  rintro ⟨_, h₂⟩
  obtain ⟨c, hc, hlt⟩ := h₂ u hu
  exact h c hc hlt

/-- Conformance to the abstract machine ([intro.abstract] (1.5)): a conforming
implementation executing a well-formed program shall produce the observable
behavior of the defined prefix of one of the possible executions of the
corresponding instance with the same program and the same input. -/
def ProducesDefinedPrefix (impl : String → String → List String) (I : Instance) : Prop :=
  ∀ p i, ∃ e ∈ I.machine.possibleExecutions p i,
    impl p i = (e.definedPrefix.map (fun o => e.operations.getD o ""))

/-- Selecting each operation of a list by its index yields the list itself. -/
theorem map_getD_range (l : List String) :
    (List.range l.length).map (fun o => l.getD o "") = l := by
  have helper : ∀ (n : Nat) (l : List String), n ≤ l.length →
      (List.range n).map (fun o => l.getD o "") = List.take n l := by
    intro n
    induction n with
    | zero => intro l _; simp
    | succ n ih =>
      intro l h
      rw [List.range_succ, List.map_append, ih l (by omega), List.take_add_one]
      cases h' : l[n]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h') (by omega)
      | some a => simp [h']
  rw [helper l.length l (Nat.le_refl _), List.take_length]

/-- If the execution contains no undefined operation, its defined prefix is the
whole execution: every operation is in the defined prefix. -/
theorem definedPrefix_eq_range_of_no_undefined {e : Execution} (hu : e.undefinedOps = []) :
    e.definedPrefix = List.range e.operations.length := by
  unfold Execution.definedPrefix
  rw [hu, List.filter_eq_self]
  intro o _
  simp

/-- If every possible execution of the corresponding instance contains no
undefined operation, an implementation that produces the defined prefix of a
possible execution emulates the observable behavior of the abstract machine. -/
theorem asIf_of_producesDefinedPrefix {impl : String → String → List String} {I : Instance}
    (h : ProducesDefinedPrefix impl I)
    (hu : ∀ p i e, e ∈ I.machine.possibleExecutions p i → e.undefinedOps = []) : AsIf impl I := by
  intro p i
  obtain ⟨e, hmem, heq⟩ := h p i
  refine ⟨e, hmem, ?_⟩
  rw [heq, definedPrefix_eq_range_of_no_undefined (hu p i e hmem), map_getD_range]
  rfl

/-- An execution whose operations have erroneous behavior permits the
implementation to issue a diagnostic and to terminate the execution. -/
def ErroneousPermitted (r : Reaction) : Prop := r.diagnostics ≥ 0 ∧ r.accepts = true ∨ r.accepts = false

/-- Any reaction is permitted for erroneous behavior. -/
theorem erroneousPermitted (r : Reaction) : ErroneousPermitted r := by
  cases h : r.accepts with
  | true => exact Or.inl ⟨by omega, h⟩
  | false => exact Or.inr h

/-- An execution contains an operation with erroneous behavior. -/
def Execution.hasErroneous (e : Execution) : Bool := !e.erroneousOps.isEmpty

/-- [intro.abstract] (1.6) is a recommendation: an implementation should issue a
diagnostic when an operation with erroneous behavior is executed. -/
def DiagnosticRecommended (r : Reaction) (e : Execution) : Prop :=
  e.hasErroneous → 0 < r.diagnostics

/-- An implementation that issues a diagnostic for an execution containing an
erroneous operation follows the recommendation. -/
theorem diagnosticRecommended_of_pos {r : Reaction} {e : Execution} (h : 0 < r.diagnostics) :
    DiagnosticRecommended r e := fun _ => h

/-- The recommendation is vacuous for an execution without erroneous operations. -/
theorem diagnosticRecommended_of_no_erroneous {r : Reaction} {e : Execution}
    (h : e.erroneousOps = []) : DiagnosticRecommended r e := by
  simp [DiagnosticRecommended, Execution.hasErroneous, h]

/-- An execution with an erroneous operation for which no diagnostic is issued
does not follow the recommendation. -/
theorem not_diagnosticRecommended_of_zero {r : Reaction} (h : r.diagnostics = 0)
    {e : Execution} (he : e.hasErroneous = true) : ¬ DiagnosticRecommended r e := by
  intro hd
  have := hd he
  omega

/-- Note to [intro.abstract] (1.6): an implementation can issue a diagnostic if
it can determine that erroneous behavior is reachable under an
implementation-specific set of assumptions about the program behavior, which
can result in false positives. A diagnostic issued under such assumptions is
permitted even when the behavior is not reachable under the actual program. -/
def MayDiagnoseUnderAssumptions (assumptions : String → Prop) (reachable : Prop) : Prop :=
  reachable ∨ ∃ a, assumptions a

/-- A reachable erroneous behavior may be diagnosed. -/
theorem mayDiagnose_of_reachable {assumptions : String → Prop} {reachable}
    (h : reachable) : MayDiagnoseUnderAssumptions assumptions reachable := Or.inl h

/-- A false positive: an assumption that does not hold still permits the
diagnostic. -/
theorem mayDiagnose_of_assumption {assumptions : String → Prop} {reachable} {a : String}
    (h : assumptions a) : MayDiagnoseUnderAssumptions assumptions reachable := Or.inr ⟨a, h⟩

/-! ## Observable behavior -/

/-- [intro.abstract] (1.7): the following specify the observable behavior of the
program. -/
inductive ObservableBehavior where
  /-- Accesses through volatile glvalues are evaluated strictly according to
  the rules of the abstract machine. -/
  | volatileAccess (g : String)
  /-- Data is delivered to the host environment to be written into files;
  delivering such data is followed by an observable checkpoint. -/
  | fileWrite (data : String)
  /-- The input and output dynamics of interactive devices: prompting output
  is actually delivered before a program waits for input. -/
  | interactiveIO (device : String)
  deriving Repr, DecidableEq, Inhabited

/-- What constitutes an interactive device is implementation-defined. -/
def interactiveDevice : MachineAspect :=
  { name := "interactive device", implementationDefined := true }

/-- Volatile glvalue accesses are observable. -/
theorem observable_volatile (g : String) :
    ObservableBehavior.volatileAccess g ∈ [ObservableBehavior.volatileAccess g] :=
  List.mem_cons_self

/-- Delivering data to a file is followed by an observable checkpoint
([cstdio.syn]). -/
def writeThenCheckpoint : Execution :=
  { operations := ["write", "checkpoint"], undefinedOps := [], checkpoints := [1], erroneousOps := [] }

-- the checkpoint is recorded after the write
#guard writeThenCheckpoint.checkpoints == [1]
example : writeThenCheckpoint.happensBefore 0 1 := Nat.zero_lt_one

theorem fileWrite_followed_by_checkpoint :
    ∃ e : Execution, "write" ∈ e.operations ∧ ∃ c ∈ e.checkpoints,
      e.happensBefore 0 c ∧ "checkpoint" ∈ e.operations :=
  ⟨writeThenCheckpoint, List.mem_cons_self, 1, List.mem_cons_self, Nat.zero_lt_one,
    List.mem_cons.2 (Or.inr List.mem_cons_self)⟩

/-- A volatile glvalue in the model: a glvalue designating an object of
volatile-qualified type. -/
def Glvalue.isVolatile (g : Glvalue) : Bool := g.type.cv.volatile

/-- The observable behavior, if any, caused by an access through a glvalue. -/
def ObservableBehavior.ofGlvalue (g : Glvalue) : Option ObservableBehavior :=
  if g.isVolatile then some (.volatileAccess "volatile object") else none

/-- Every access through a volatile glvalue is an observable behavior. -/
theorem ofGlvalue_of_volatile {g : Glvalue} (h : g.isVolatile = true) :
    ObservableBehavior.ofGlvalue g = some (.volatileAccess "volatile object") := by
  simp [ObservableBehavior.ofGlvalue, h]

/-- An access through a non-volatile glvalue is not, by itself, observable. -/
theorem ofGlvalue_of_not_volatile {g : Glvalue} (h : g.isVolatile = false) :
    ObservableBehavior.ofGlvalue g = none := by
  simp [ObservableBehavior.ofGlvalue, h]

/-- More stringent correspondences between abstract and actual semantics may be
defined by each implementation (note to [intro.abstract] (1.7)). -/
def StringentCorrespondence (impl actual : String → String → List String) : Prop :=
  ∀ p i, impl p i = actual p i

end CppStd.Intro.Part01

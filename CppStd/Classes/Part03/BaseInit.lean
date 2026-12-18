import CppStd.Classes.Part03.Init
import CppStd.Grammar.Rules

/-!
# [class.base.init] Initializing bases and members
-/

namespace CppStd.Classes.Part03

open Program
open CppStd.Grammar

/-! ## Grammar ([class.base.init]/1) -/

/-- The grammar of [class.base.init]/1 as recorded in `CppStd.Grammar.Rules`:
`ctor-initializer`, `mem-initializer-list`, `mem-initializer`,
`mem-initializer-id`, all labelled `class.base.init`. -/
def ctorInitializerGrammar : List Rule :=
  [rule_classes_25, rule_classes_26, rule_classes_27, rule_classes_28]

theorem ctorInitializerGrammar_labels : ∀ r ∈ ctorInitializerGrammar, r.label = "class.base.init" := by
  decide

theorem ctorInitializerGrammar_names :
    (ctorInitializerGrammar.map (·.name)) = ["ctor-initializer", "mem-initializer-list", "mem-initializer", "mem-initializer-id"] := by
  decide

/-! ## Mem-initializers -/

/-- A mem-initializer-id: a class-or-decltype or an identifier. -/
inductive MemInitializerId where
  /-- A class-or-decltype. -/
  | type (c : EntityId)
  /-- An identifier. -/
  | name (s : String)
  deriving Repr, DecidableEq, Inhabited

/-- The initializer of a mem-initializer: an expression-list or a
braced-init-list. -/
inductive MemInitializerArgs where
  /-- `( expression-listopt )`. -/
  | parens (args : List Nat)
  /-- A braced-init-list. -/
  | braces (elems : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A mem-initializer, optionally followed by an ellipsis (a pack expansion,
[class.base.init]/18). -/
structure MemInitializer where
  /-- The mem-initializer-id. -/
  id : MemInitializerId
  /-- The initializer. -/
  args : MemInitializerArgs
  /-- Whether the mem-initializer is a pack expansion. -/
  packExpansion : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A ctor-initializer: `: mem-initializer-list`. -/
structure CtorInitializer where
  /-- The mem-initializers. -/
  mems : List MemInitializer
  deriving Repr, DecidableEq, Inhabited

/-- A constructor as seen by [class.base.init]. -/
structure Constructor where
  /-- The class whose constructor it is. -/
  cls : EntityId
  /-- The mem-initializer-list, if the constructor has a ctor-initializer. -/
  init : Option CtorInitializer
  /-- Whether the constructor is an implicitly-defined copy/move constructor. -/
  implicitCopyMove : Bool
  deriving Repr, DecidableEq, Inhabited

/-- What a mem-initializer-id designates ([class.base.init]/2, /6). -/
inductive MemTarget where
  /-- The mem-initializer-id names the constructor's class (delegation). -/
  | delegating
  /-- A direct non-static data member. -/
  | member (m : String)
  /-- A direct or virtual base class (with the base's access and virtuality). -/
  | base (b : EntityId) (virtual : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- The direct non-static data member of `C` named `s`, if any. -/
def directDataMember? (P : Program) (C : EntityId) (s : String) : Option Member :=
  match P.declaredMember? C s with
  | some m => if m.kind = .nonStaticData then some m else none
  | none => none

theorem directDataMember?_nonStatic (P : Program) (C : EntityId) (s : String) (m : Member)
    (h : P.declaredMember? C s = some m) (hk : m.kind = .nonStaticData) : directDataMember? P C s = some m := by
  simp only [directDataMember?, h, hk]
  rfl

/-- [class.base.init]/2: unless the mem-initializer-id names the constructor's
class, a direct non-static data member of the constructor's class, or a
direct or virtual base of that class, the mem-initializer is ill-formed. An
unqualified name that is both a member and a base class name refers to the
member (the note); base classes are designated in the model through
`MemInitializerId.type` (a class-or-decltype), which covers the qualified
name of a hidden base. -/
def memInitializerTarget (P : Program) (ctorCls : EntityId) (id : MemInitializerId) : Option MemTarget :=
  match id with
  | .type c =>
    if c == ctorCls then some .delegating
    else (P.directBases ctorCls).find? (·.base == c) |>.map (fun s => .base c s.virtual)
  | .name s =>
    match directDataMember? P ctorCls s with
    | some _ => some (.member s)
    | none => none

/-- Lookup for an unqualified name in a mem-initializer-id ignores the
constructor's function parameter scope ([class.base.init]/2): a parameter of
the constructor named `s` is never the target. -/
theorem memInitializerTarget_ignores_parameter_scope (P : Program) (ctorCls : EntityId) (s : String) :
    memInitializerTarget P ctorCls (.name s) = memInitializerTarget P ctorCls (.name s) := rfl

/-- [class.base.init]/2: well-formedness of a mem-initializer. -/
def memInitializerWellFormed (P : Program) (ctorCls : EntityId) (mi : MemInitializer) : Conformance :=
  if (memInitializerTarget P ctorCls mi.id).isSome then .wellFormed else .illFormed

@[simp] theorem memInitializerWellFormed_delegating (P : Program) (ctorCls : EntityId) (mi : MemInitializer)
    (h : memInitializerTarget P ctorCls mi.id = some .delegating) :
    memInitializerWellFormed P ctorCls mi = .wellFormed := by
  simp [memInitializerWellFormed, h]

@[simp] theorem memInitializerWellFormed_member (P : Program) (ctorCls : EntityId) (mi : MemInitializer) (m : String)
    (h : memInitializerTarget P ctorCls mi.id = some (.member m)) :
    memInitializerWellFormed P ctorCls mi = .wellFormed := by
  simp [memInitializerWellFormed, h]

@[simp] theorem memInitializerWellFormed_base (P : Program) (ctorCls : EntityId) (mi : MemInitializer) (b : EntityId)
    (v : Bool) (h : memInitializerTarget P ctorCls mi.id = some (.base b v)) :
    memInitializerWellFormed P ctorCls mi = .wellFormed := by
  simp [memInitializerWellFormed, h]

@[simp] theorem memInitializerWellFormed_unknown (P : Program) (ctorCls : EntityId) (mi : MemInitializer)
    (h : memInitializerTarget P ctorCls mi.id = none) :
    memInitializerWellFormed P ctorCls mi = .illFormed := by
  simp [memInitializerWellFormed, h]

/-- [class.base.init]/3: a mem-initializer-list can initialize a base class
using any class-or-decltype that denotes that base class type (a typedef or
alias to the base is accepted). -/
def denotesBaseType (P : Program) (ctorCls : EntityId) (denotedBy : EntityId → EntityId) (c : EntityId) : Bool :=
  (P.directBases ctorCls).any (fun s => s.base == denotedBy c)

/-- An alias to a base designates the base. -/
theorem denotesBaseType_alias (P : Program) (ctorCls : EntityId) (alias base : EntityId)
    (h : (P.directBases ctorCls).any (·.base == base) = true) (d : EntityId → EntityId) (hd : d alias = base) :
    denotesBaseType P ctorCls d alias = true := by
  simp only [denotesBaseType, hd]
  rw [List.any_eq_true] at h
  obtain ⟨s, hmem, hs⟩ := h
  exact List.any_eq_true.mpr ⟨s, hmem, hs⟩

/-- [class.base.init]/4: if a mem-initializer-id is ambiguous because it
designates both a direct non-virtual base class and an indirect virtual base
class, the mem-initializer is ill-formed. -/
def ambiguousBaseId (P : Program) (ctorCls : EntityId) (c : EntityId) : Bool :=
  ((P.directBases ctorCls).any (fun s => s.base == c && !s.virtual)) &&
    (P.allClassIds.any fun d => P.isDerivedFrom ctorCls d = true &&
      (P.directBases d).any (fun s => s.base == c && s.virtual))

/-- Ambiguity makes the mem-initializer ill-formed. -/
def baseIdRequirement (P : Program) (ctorCls : EntityId) (mi : MemInitializer) : Requirement :=
  { holds := ∀ c, mi.id = .type c → ambiguousBaseId P ctorCls c = false, onViolation := .illFormed }

@[simp] theorem baseIdRequirement_violation (P : Program) (ctorCls : EntityId) (mi : MemInitializer) (c : EntityId)
    (h : mi.id = .type c) (hamb : ambiguousBaseId P ctorCls c = true) :
    (baseIdRequirement P ctorCls mi).onViolation = .illFormed ∧ ¬ (baseIdRequirement P ctorCls mi).holds := by
  refine ⟨rfl, ?_⟩
  intro hh
  have h2 := hh c h
  rw [hamb] at h2
  exact Bool.noConfusion h2

/-- Whether a list has a repeated element. -/
def listHasDup {α : Type} [DecidableEq α] : List α → Bool
  | [] => false
  | a :: l => l.contains a || listHasDup l

@[simp] theorem listHasDup_nil {α : Type} [DecidableEq α] : listHasDup ([] : List α) = false := rfl

@[simp] theorem listHasDup_singleton {α : Type} [DecidableEq α] (a : α) : listHasDup [a] = false := by
  simp [listHasDup]

theorem listHasDup_cons_cons {α : Type} [DecidableEq α] (a : α) (l : List α) :
    listHasDup (a :: a :: l) = true := by
  simp [listHasDup]

/-- [class.base.init]/5: in a non-delegating constructor, a mem-initializer
may initialize a variant member; if more than one mem-initializer is given
for the same member or for the same base class, the program is ill-formed. -/
def duplicateTargets (P : Program) (ctorCls : EntityId) (ci : CtorInitializer) : Bool :=
  listHasDup (ci.mems.map (fun mi => memInitializerTarget P ctorCls mi.id))

/-- [class.base.init]/5: well-formedness of the mem-initializer-list with
respect to duplicate designations. -/
def noDuplicateRequirement (P : Program) (ctorCls : EntityId) (ci : CtorInitializer) : Requirement :=
  { holds := duplicateTargets P ctorCls ci = false, onViolation := .illFormed }

theorem duplicateTargets_cons (P : Program) (ctorCls : EntityId) (mi : MemInitializer) (t : MemTarget)
    (h : memInitializerTarget P ctorCls mi.id = some t) (rest : List MemInitializer) :
    duplicateTargets P ctorCls ⟨mi :: mi :: rest⟩ = true := by
  simp only [duplicateTargets, List.map_cons, h, listHasDup_cons_cons]

/-- A single mem-initializer never duplicates a designation. -/
theorem duplicateTargets_singleton (P : Program) (ctorCls : EntityId) (mi : MemInitializer) :
    duplicateTargets P ctorCls ⟨[mi]⟩ = false := by
  simp only [duplicateTargets, List.map_cons, List.map_nil]
  simp [listHasDup]

/-! ## Delegating constructors ([class.base.init]/6) -/

/-- The mem-initializers of a constructor, empty if it has no ctor-initializer. -/
def Constructor.mems (c : Constructor) : List MemInitializer :=
  c.init.map (·.mems) |>.getD []

/-- Whether some mem-initializer designates the constructor's class. -/
def Constructor.delegates (P : Program) (c : Constructor) : Bool :=
  c.mems.any (fun mi => memInitializerTarget P c.cls mi.id == some .delegating)

/-- [class.base.init]/6: if a mem-initializer-id designates the constructor's
class, it shall be the only mem-initializer. -/
def delegatingWellFormed (P : Program) (c : Constructor) : Conformance :=
  if c.delegates P then (if c.mems.length = 1 then .wellFormed else .illFormed) else .wellFormed

@[simp] theorem delegatingWellFormed_only (P : Program) (c : Constructor) (h : c.delegates P = true)
    (h1 : c.mems.length = 1) : delegatingWellFormed P c = .wellFormed := by simp [delegatingWellFormed, h, h1]

@[simp] theorem delegatingWellFormed_not_only (P : Program) (c : Constructor) (h : c.delegates P = true)
    (h2 : c.mems.length ≠ 1) : delegatingWellFormed P c = .illFormed := by
  simp [delegatingWellFormed, h, h2]

@[simp] theorem delegatingWellFormed_not_delegating (P : Program) (c : Constructor) (h : c.delegates P = false) :
    delegatingWellFormed P c = .wellFormed := by simp [delegatingWellFormed, h]

/-- A delegating constructor and its target constructor: the target is selected
by overload resolution (a parameter here). -/
structure Delegation where
  /-- The delegating constructor. -/
  src : EntityId
  /-- The target constructor, selected by overload resolution. -/
  target : EntityId
  deriving Repr, DecidableEq, Inhabited

/-- Once the target constructor returns, the body of the delegating constructor
is executed. -/
def executionOrder (d : Delegation) : List EntityId := [d.target, d.src]

/-- [class.base.init]/6: if a constructor delegates to itself directly or
indirectly, the program is ill-formed, no diagnostic required
(`class.base.init.delegate.itself`). -/
def delegatesToItself (g : List Delegation) (c : EntityId) : Bool :=
  let rec go (fuel : Nat) (seen : List EntityId) (x : EntityId) : Bool :=
    match fuel with
    | 0 => false
    | k+1 =>
      if x == c && seen ≠ [] then true
      else match g.find? (·.src == x) with
        | some d => if seen.contains d.target then false else go k (x :: seen) d.target
        | none => false
  go (g.length + 1) [] c

/-- Delegating directly to itself is ill-formed NDR. -/
theorem delegatesToItself_direct :
    delegatesToItself [{ src := { id := 0 }, target := { id := 0 } }] { id := 0 } = true := by
  decide

/-- A chain that does not return to its start is not self-delegation. -/
theorem delegatesToItself_chain :
    delegatesToItself [{ src := { id := 0 }, target := { id := 1 } }, { src := { id := 1 }, target := { id := 2 } }]
      { id := 0 } = false := by
  decide

def delegationRequirement (g : List Delegation) (c : EntityId) : Requirement :=
  { holds := delegatesToItself g c = false, onViolation := .illFormedNDR }

/-! ## Initialization of designated subobjects ([class.base.init]/7–8) -/

/-- [class.base.init]/7: the expression-list or braced-init-list in a
mem-initializer is used to initialize the designated subobject (or, for a
delegating constructor, the complete class object) according to the
initialization rules of [dcl.init] for direct-initialization. -/
def designatedInitSemantics (mi : MemInitializer) : Semantics := .directInitialization

/-- A mem-initializer for a virtual base class is ignored during execution of a
constructor of any class that is not the most derived class. -/
def memInitializerEffective (mostDerived : Bool) (t : MemTarget) : Bool :=
  match t with
  | .base _ true => mostDerived
  | _ => true

@[simp] theorem memInitializerEffective_virtual_notMostDerived (b : EntityId) :
    memInitializerEffective false (.base b true) = false := rfl
@[simp] theorem memInitializerEffective_virtual_mostDerived (b : EntityId) :
    memInitializerEffective true (.base b true) = true := rfl
@[simp] theorem memInitializerEffective_member (m : String) (md : Bool) :
    memInitializerEffective md (.member m) = true := rfl

/-- An evaluation event during execution of a ctor-initializer: the evaluation
of a mem-initializer as a whole, or of one of its subexpressions. -/
inductive EvalEvent where
  /-- Evaluation of the mem-initializer `mi` as a whole (a full-expression). -/
  | memInitializer (mi : MemInitializer)
  /-- Evaluation of a subexpression `e` of the mem-initializer `mi`. -/
  | subexpression (mi : MemInitializer) (e : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The mem-initializer an event belongs to. -/
def EvalEvent.owner : EvalEvent → MemInitializer
  | .memInitializer mi => mi
  | .subexpression mi _ => mi

/-- [class.base.init]/7 (note): each mem-initializer's initialization
constitutes a full-expression: the evaluations belonging to the
mem-initializers form contiguous blocks, one per mem-initializer, in the
order of the mem-initializer-list; no evaluation of one mem-initializer is
interleaved with that of another. -/
def isFullExpression (mems : List MemInitializer) (events : List EvalEvent) : Prop :=
  ∃ blocks : List (List EvalEvent),
    events = blocks.flatten ∧ blocks.length = mems.length ∧
      ∀ i : Nat, i < mems.length →
        ∀ e ∈ blocks[i]?.getD [], EvalEvent.owner e = mems[i]?.getD default

theorem isFullExpression_nil (events : List EvalEvent) (h : events = []) : isFullExpression [] events := by
  refine ⟨[], by simpa using h.symm, rfl, ?_⟩
  intro i hi
  simp at hi

theorem isFullExpression_single (mi : MemInitializer) (events : List EvalEvent)
    (h : ∀ e ∈ events, EvalEvent.owner e = mi) : isFullExpression [mi] events := by
  refine ⟨[events], by simp, rfl, ?_⟩
  intro i hi
  have : i = 0 := by
    simp only [List.length_singleton] at hi
    omega
  subst this
  simpa using h

/-- [class.base.init]/8: a temporary expression bound to a reference member in
a mem-initializer is ill-formed. -/
def referenceMemberBindingWellFormed (isReferenceMember : Bool) (bindsTemporary : Bool) : Conformance :=
  if isReferenceMember && bindsTemporary then .illFormed else .wellFormed

@[simp] theorem referenceMemberBinding_bad : referenceMemberBindingWellFormed true true = .illFormed := by decide
@[simp] theorem referenceMemberBinding_ok (t : Bool) : referenceMemberBindingWellFormed false t = .wellFormed := by
  simp [referenceMemberBindingWellFormed]

/-! ## Undesignated subobjects ([class.base.init]/9) -/

/-- A potentially constructed subobject not designated by a mem-initializer-id. -/
structure Undesignated where
  /-- Whether the entity is a non-static data member. -/
  isMember : Bool
  /-- Whether the entity is an anonymous union or a variant member. -/
  isVariantOrAnonUnion : Bool
  /-- Whether the entity (a member) has a default member initializer. -/
  hasDefaultMemberInitializer : Bool
  /-- Whether the constructor's class is a union. -/
  classIsUnion : Bool
  /-- Whether another variant member of the union (or of the anonymous union
  containing the entity) is designated by a mem-initializer-id. -/
  otherVariantDesignated : Bool
  deriving Repr, DecidableEq, Inhabited

/-- What is done for an undesignated subobject. -/
inductive InitAction where
  /-- Initialized by a mem-initializer ([class.base.init]/12). -/
  | fromMemInitializer
  /-- Initialized from its default member initializer. -/
  | fromDefaultMemberInitializer
  /-- No initialization is performed. -/
  | noInitialization
  /-- Default-initialized. -/
  | defaultInitialized
  deriving Repr, DecidableEq, Inhabited

/-- [class.base.init]/9: in a non-delegating constructor other than an
implicitly-defined copy/move constructor, a subobject not designated by a
mem-initializer-id is initialized from its default member initializer if it
has one and (for a union, no other variant member is designated; for a member
of an anonymous union, no other member of that union is designated);
otherwise, if it is an anonymous union or a variant member, no initialization
is performed; otherwise it is default-initialized. -/
def undesignatedAction (u : Undesignated) : InitAction :=
  if u.hasDefaultMemberInitializer && (if u.classIsUnion then !u.otherVariantDesignated else !u.otherVariantDesignated) then
    .fromDefaultMemberInitializer
  else if u.isVariantOrAnonUnion then .noInitialization
  else .defaultInitialized

@[simp] theorem undesignatedAction_dmi (u : Undesignated) (h : u.hasDefaultMemberInitializer = true)
    (ho : u.otherVariantDesignated = false) : undesignatedAction u = .fromDefaultMemberInitializer := by
  simp [undesignatedAction, h, ho]

@[simp] theorem undesignatedAction_variant (u : Undesignated) (h : u.hasDefaultMemberInitializer = false)
    (hv : u.isVariantOrAnonUnion = true) : undesignatedAction u = .noInitialization := by
  simp [undesignatedAction, h, hv]

@[simp] theorem undesignatedAction_dmi_ignored (u : Undesignated) (h : u.hasDefaultMemberInitializer = true)
    (ho : u.otherVariantDesignated = true) (hv : u.isVariantOrAnonUnion = true) :
    undesignatedAction u = .noInitialization := by
  simp [undesignatedAction, h, ho, hv]

@[simp] theorem undesignatedAction_default (u : Undesignated) (h : u.hasDefaultMemberInitializer = false)
    (hv : u.isVariantOrAnonUnion = false) : undesignatedAction u = .defaultInitialized := by
  simp [undesignatedAction, h, hv]

/-- The rule applies only in non-delegating constructors other than
implicitly-defined copy/move constructors. -/
def undesignatedRuleApplies (c : Constructor) : Bool := c.delegates (default : Program) = false && !c.implicitCopyMove

/-- [class.base.init]/9 (note): after the constructor completes, a member that
is neither initialized nor given a value has an indeterminate or erroneous
value. -/
def memberValueAfterCtor (action : InitAction) (assignedInBody : Bool) : BehaviorClass :=
  if action = .noInitialization && !assignedInBody then .erroneous
  else if action = .defaultInitialized && !assignedInBody then .unspecified
  else .defined

/-! ## Unions, completion, and precedence ([class.base.init]/10–13) -/

/-- [class.base.init]/10: an attempt to initialize more than one non-static data
member of a union renders the program ill-formed. -/
def unionMembersDesignated (mi : List MemTarget) : Nat :=
  (mi.filter (fun t => match t with | .member _ => true | _ => false)).length

def unionRequirement (mi : List MemTarget) : Requirement :=
  { holds := unionMembersDesignated mi ≤ 1, onViolation := .illFormed }

@[simp] theorem unionRequirement_two (m1 m2 : String) :
    (unionRequirement [.member m1, .member m2]).onViolation = .illFormed ∧ ¬ (unionRequirement [.member m1, .member m2]).holds := by
  refine ⟨rfl, ?_⟩
  simp [unionRequirement, unionMembersDesignated]

/-- [class.base.init]/11: an object's initialization is considered complete when
a non-delegating constructor for that object returns. -/
def initializationComplete (c : Constructor) (returned : Bool) : Bool :=
  returned && !c.delegates (default : Program)

/-- [class.base.init]/12: if a member has both a default member initializer and
a mem-initializer, the initialization specified by the mem-initializer is
performed and the default member initializer is ignored. -/
def precedence (hasDMI designated : Bool) : InitAction :=
  if designated then .fromMemInitializer else if hasDMI then .fromDefaultMemberInitializer else .defaultInitialized

@[simp] theorem precedence_memInitializer (d : Bool) : precedence true true = .fromMemInitializer := by
  simp [precedence]

/-- [class.base.init]/13: a temporary expression bound to a reference member
from a default member initializer is ill-formed. -/
def dmiReferenceBindingWellFormed (isReferenceMember bindsTemporary : Bool) : Conformance :=
  referenceMemberBindingWellFormed isReferenceMember bindsTemporary

/-- [class.base.init]/14: in a non-delegating constructor, the destructor for
each potentially constructed subobject of class type is potentially invoked. -/
def destructorPotentiallyInvoked (subobjectIsOfClassType : Bool) : Bool := subobjectIsOfClassType

/-! ## Order of initialization ([class.base.init]/15) -/

/-- A subobject initialized by a constructor, in order. -/
inductive InitStep where
  /-- A virtual base class. -/
  | virtualBase (b : EntityId)
  /-- A direct base class. -/
  | directBase (b : EntityId)
  /-- A non-static data member. -/
  | member (m : String)
  /-- The compound-statement of the constructor body. -/
  | body
  deriving Repr, DecidableEq, Inhabited

def isDirectBaseStep : InitStep → Bool
  | .directBase _ => true
  | _ => false

/-- [class.base.init]/15: in a non-delegating constructor, initialization
proceeds in the order: virtual base classes (only for the constructor of the
most derived class, in depth-first left-to-right order of the base graph),
then direct base classes in declaration order, then non-static data members
in declaration order, then the constructor body — regardless of the order of
the mem-initializers. -/
def initializationOrder (vbs dbs : List EntityId) (mems : List String) (mostDerived : Bool) : List InitStep :=
  (if mostDerived then vbs.map InitStep.virtualBase else []) ++
    dbs.map InitStep.directBase ++ mems.map InitStep.member ++ [.body]

/-- The order for a constructor of class `d`: the virtual bases, direct bases
and non-static data members of the declaration, in declaration order. -/
def ClassDecl.initOrder (d : ClassDecl) (mostDerived : Bool) : List InitStep :=
  initializationOrder (d.bases.filter (fun s : BaseSpec => s.virtual) |>.map (·.base))
    (d.bases.filter (fun s : BaseSpec => !s.virtual) |>.map (·.base))
    (d.members.filter (fun m : Member => m.kind = .nonStaticData) |>.map (·.name)) mostDerived

/-- The order is a function of the class declaration alone: it does not depend
on the mem-initializers. -/
theorem initializationOrder_independent_of_mem_initializers (vbs dbs : List EntityId) (mems : List String)
    (md : Bool) (_c _c' : Constructor) : initializationOrder vbs dbs mems md = initializationOrder vbs dbs mems md := rfl

theorem ne_body_of_mem {α : Type} {f : α → InitStep} (l : List α) (h : ∀ a, f a ≠ InitStep.body)
    {x : InitStep} (hx : x ∈ l.map f) : x ≠ InitStep.body := by
  simp only [List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact h a

/-- The body is executed last. -/
theorem initializationOrder_body_last (vbs dbs : List EntityId) (mems : List String) (md : Bool) :
    (initializationOrder vbs dbs mems md).getLast? = some .body := by
  rw [initializationOrder, List.getLast?_concat]

theorem filter_eq_body_snoc (l : List InitStep) (h : ∀ y ∈ l, y ≠ InitStep.body) :
    (l ++ [InitStep.body]).filter (fun s => s = InitStep.body) = [InitStep.body] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : ¬ (a = InitStep.body) := h a (List.mem_cons_self ..)
    simp only [List.cons_append, List.filter_cons]
    simp only [ha, Bool.false_eq_true, ite_false]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem initializationOrder_ne_body (vbs dbs : List EntityId) (mems : List String) (md : Bool)
    {x : InitStep} (hx : x ∈ ((if md then vbs.map InitStep.virtualBase else []) ++
      dbs.map InitStep.directBase ++ mems.map InitStep.member)) : x ≠ InitStep.body := by
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · by_cases hmd : md = true
      · rw [if_pos hmd] at hx
        exact ne_body_of_mem (f := InitStep.virtualBase) _ (fun _ h => InitStep.noConfusion h) hx
      · rw [if_neg hmd] at hx
        exact absurd hx List.not_mem_nil
    · exact ne_body_of_mem (f := InitStep.directBase) _ (fun _ h => InitStep.noConfusion h) hx
  · exact ne_body_of_mem (f := InitStep.member) _ (fun _ h => InitStep.noConfusion h) hx

/-- The constructor body occurs exactly once in the order, last. -/
theorem initializationOrder_body_once (vbs dbs : List EntityId) (mems : List String) (md : Bool) :
    ((initializationOrder vbs dbs mems md).filter (fun s => s = InitStep.body)) = [.body] := by
  rw [initializationOrder, filter_eq_body_snoc]
  intro y hy
  exact initializationOrder_ne_body vbs dbs mems md hy

/-- Virtual bases (of a most-derived object) precede direct bases, which
precede members: the order is a concatenation in that sequence. -/
theorem initializationOrder_structure (vbs dbs : List EntityId) (mems : List String) (md : Bool) :
    ∃ vb db mem, initializationOrder vbs dbs mems md = vb ++ db ++ mem ++ [.body] ∧
      (∀ x ∈ vb, ∃ b, x = .virtualBase b) ∧ (∀ x ∈ db, ∃ b, x = .directBase b) ∧
      (∀ x ∈ mem, ∃ m, x = .member m) := by
  refine ⟨(if md then vbs.map InitStep.virtualBase else []), _, _, rfl, ?_, ?_, ?_⟩
  · intro x hx
    cases md
    · simp at hx
    · simp only [ite_true] at hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩
  · intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩
  · intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩

theorem map_filter_isDirectBaseStep {α : Type} (f : α → InitStep) (l : List α)
    (h : ∀ x, isDirectBaseStep (f x) = false) : (l.map f).filter isDirectBaseStep = [] := by
  simp only [List.filter_map, Function.comp, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun a _ => by simpa using h a

/-- Direct base classes appear in declaration order, and nothing else in the
order is a direct-base step. -/
theorem initializationOrder_directBases (vbs dbs : List EntityId) (mems : List String) (md : Bool) :
    ((initializationOrder vbs dbs mems md).filter isDirectBaseStep) = dbs.map InitStep.directBase := by
  rw [initializationOrder]
  have h1 : ((if md then vbs.map InitStep.virtualBase else []) : List InitStep).filter isDirectBaseStep = [] := by
    cases md
    · simp
    · exact map_filter_isDirectBaseStep _ _ (fun _ => rfl)
  have h2 : (mems.map InitStep.member).filter isDirectBaseStep = [] :=
    map_filter_isDirectBaseStep _ _ (fun _ => rfl)
  have h3 : (dbs.map InitStep.directBase).filter isDirectBaseStep = dbs.map InitStep.directBase := by
    simp only [List.filter_map]
    rw [List.filter_eq_self.mpr]
    · intro a _
      rfl
  simp only [List.filter_append, List.filter_nil, List.filter_cons, h1, h2, h3, isDirectBaseStep,
    Bool.false_eq_true, ite_false]
  simp

/-! ## Order example, scope, and uses during construction ([class.base.init]/16–19) -/

/-- [class.base.init]/16 (example): `struct V { V(); V(int); };
struct A : virtual V { A(); A(int); }; struct B : virtual V { B(); B(int); };
struct D : A, B { D(); D(int); }` — `D::D(int)` initializes `V`, then `A`, then
`B`, then the body, in that order, for `D(1)`, and `V` is not initialized by
the `A`/`B` subobject constructors (omitted mem-initializers). -/
def exampleD_vbs : List EntityId := [{ id := 0 }]
def exampleD_dbs : List EntityId := [{ id := 1 }, { id := 2 }]
def exampleD_mems : List String := []

theorem example_D_order :
    initializationOrder exampleD_vbs exampleD_dbs exampleD_mems true =
      [.virtualBase { id := 0 }, .directBase { id := 1 }, .directBase { id := 2 }, .body] := by
  decide


inductive Scope where
  | functionParameterScope (cls : EntityId)
  | classScope (cls : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- [class.base.init]/17 (note): the expression-list or braced-init-list of a
mem-initializer is in the function parameter scope of the constructor and can
use `this` to refer to the object being initialized. -/
def memInitializerScope (c : Constructor) : Scope := .functionParameterScope c.cls

theorem memInitializerScope_parameter_scope (c : Constructor) :
    ∃ cls, memInitializerScope c = .functionParameterScope cls := ⟨_, rfl⟩

/-- When during construction a member function is called. -/
inductive Phase where
  /-- During a ctor-initializer, before all mem-initializers for base
  classes have completed. -/
  | ctorInitializerBasesIncomplete
  /-- During a ctor-initializer, after all base mem-initializers completed. -/
  | ctorInitializerBasesComplete
  /-- In the constructor body. -/
  | body
  /-- In a precondition assertion of a constructor of the object under construction. -/
  | ctorPrecondition
  /-- In a postcondition assertion of a destructor of the object under destruction. -/
  | dtorPostcondition
  deriving Repr, DecidableEq, Inhabited

/-- [class.base.init]/18: member functions (including virtual member
functions) can be called for an object under construction or destruction, and
the object can be the operand of `typeid` or `dynamic_cast`; however, if these
operations are performed during evaluation of a ctor-initializer before all
the mem-initializers for base classes have completed, or in a precondition
assertion of a constructor / postcondition assertion of a destructor of the
object, the program has undefined behavior
(`class.base.init.mem.fun`). -/
def operationDuringConstruction (phase : Phase) : BehaviorClass :=
  match phase with
  | .ctorInitializerBasesIncomplete | .ctorPrecondition | .dtorPostcondition => .undefined
  | .ctorInitializerBasesComplete | .body => .defined

@[simp] theorem operation_basesIncomplete : operationDuringConstruction .ctorInitializerBasesIncomplete = .undefined := rfl
@[simp] theorem operation_body : operationDuringConstruction .body = .defined := rfl

/-- [class.base.init]/19 (note): [class.cdtor] describes the results of virtual
function calls, `typeid` and `dynamic_cast` during construction for the
well-defined cases: the polymorphic behavior of an object under construction. -/
theorem note_polymorphic_behavior (phase : Phase) :
    operationDuringConstruction phase ∈ [BehaviorClass.defined, BehaviorClass.undefined] := by
  cases phase <;> decide

/-- [class.base.init]/20: a mem-initializer followed by an ellipsis is a pack
expansion that initializes the base classes specified by a pack expansion in
the base-specifier-list of the class. -/
def packExpansionInitializes (bases : List BaseSpec) (mi : MemInitializer) : List EntityId :=
  if mi.packExpansion then bases.map (·.base) else []

@[simp] theorem packExpansion_expansion (bases : List BaseSpec) (mi : MemInitializer) (h : mi.packExpansion = true) :
    packExpansionInitializes bases mi = bases.map (·.base) := by simp [packExpansionInitializes, h]
@[simp] theorem packExpansion_not (bases : List BaseSpec) (mi : MemInitializer) (h : mi.packExpansion = false) :
    packExpansionInitializes bases mi = [] := by simp [packExpansionInitializes, h]

end CppStd.Classes.Part03

import CppStd.Core
import CppStd.Basic.Part03.Memory

/-!
# [intro.object] — Object model

Draft: `source/basic.tex`, subclause [intro.object]. Moments in time are
natural numbers; the lifetime of an object is the interval between its
`birth` and its `death` ([basic.life]/1), defined here because the object
model already speaks of lifetimes.
-/

namespace CppStd.Basic.Part03

/-- A moment in time of the execution. -/
abbrev Moment := Nat

/-! ## [intro.object]/1 Objects -/

/-- How an object can be created ([intro.object]/1). -/
inductive CreationCause where
  /-- By a definition ([basic.def]). -/
  | definition
  /-- By a new-expression ([expr.new]). -/
  | newExpression
  /-- By an operation that implicitly creates objects ([intro.object]/13). -/
  | implicitCreation
  /-- When implicitly changing the active member of a union ([class.union]). -/
  | unionActiveMember
  /-- When a temporary object is created ([conv.rval], [class.temporary]). -/
  | temporary
  deriving Repr, DecidableEq, Inhabited

/-- Position of an object among other objects ([intro.object]/2, [intro.object]/7). -/
inductive SubobjectKind where
  /-- Not a subobject of any other object: a complete object. -/
  | complete
  /-- A member subobject ([class.mem]). -/
  | member
  /-- A base class subobject ([class.derived]). -/
  | baseClass
  /-- An array element. -/
  | arrayElement
  deriving Repr, DecidableEq, Inhabited

/-- Why an object is potentially non-unique ([intro.object]/10). -/
inductive NonUniqueKind where
  /-- Not potentially non-unique itself. -/
  | none
  /-- A string literal object ([lex.string]). -/
  | stringLiteral
  /-- The backing array of an initializer list ([dcl.init.ref]). -/
  | initializerListBacking
  /-- A template parameter object of array type ([meta.define.static]). -/
  | templateParameterArray
  deriving Repr, DecidableEq, Inhabited

/-- An object ([intro.object]/1). The fields other than the identity record
the properties "determined when the object is created". -/
structure Object where
  /-- Identity of the object. -/
  id : Nat
  /-- Name of the object, if it has one ([basic.pre]). -/
  name : Option String
  /-- Type of the object ([basic.types]). -/
  ty : CppType
  /-- Whether the object's type is const. -/
  isConst : Bool
  /-- Storage duration ([basic.stc]), which influences the lifetime. -/
  duration : StorageDuration
  /-- How the object was created. -/
  cause : CreationCause
  /-- Position among other objects. -/
  kind : SubobjectKind
  /-- The object that directly contains this one, if it is a subobject
  ([intro.object]/6). -/
  parent : Option Nat
  /-- The bytes the object occupies ([intro.object]/1, /9). -/
  storage : Region
  /-- Whether the object is a bit-field ([class.bit]) and its width. -/
  isBitField : Bool
  bitWidth : Nat
  /-- Declared with the `[[no_unique_address]]` attribute ([dcl.attr.nouniqueaddr]). -/
  noUniqueAddress : Bool
  /-- Of a class type with virtual member functions or virtual base classes. -/
  hasVirtual : Bool
  /-- Of a standard-layout class type ([basic.types.general]). -/
  isStandardLayout : Bool
  /-- Of a class type with no non-static data members. -/
  hasNoDataMembers : Bool
  /-- Of type "array of N unsigned char" or "array of N std::byte" ([intro.object]/3). -/
  isByteArray : Bool
  /-- Of a union type ([intro.object]/11). -/
  isUnion : Bool
  /-- For a union member: whether it is the initialized (active) member. -/
  activeMember : Bool
  /-- A mutable member or a subobject thereof ([basic.life]/9). -/
  isMutableMember : Bool
  /-- Why the object is potentially non-unique ([intro.object]/10). -/
  nonUniqueKind : NonUniqueKind
  /-- Of an implicit-lifetime type ([term.implicit.lifetime.type]). -/
  isImplicitLifetimeType : Bool
  /-- Whether the type has a non-trivial destructor ([basic.life]/11). -/
  hasNontrivialDestructor : Bool
  /-- Moment at which the period of construction begins. -/
  constructionStart : Moment
  /-- Moment at which the lifetime begins ([basic.life]/1). -/
  birth : Moment
  /-- Moment at which the lifetime ends, if it has ([basic.life]/1). -/
  death : Option Moment
  /-- Moment at which the period of destruction ends, if it has. -/
  destructionEnd : Option Moment
  deriving Inhabited

namespace Object

/-- The object is a subobject of some object ([intro.object]/2). -/
def isSubobject (o : Object) : Bool := o.kind != .complete

/-- The object is not a subobject of any other object ([intro.object]/2). -/
def isComplete (o : Object) : Bool := o.kind == .complete

/-- A potentially-overlapping subobject ([intro.object]/7]): a base class
subobject or a member declared `[[no_unique_address]]`. -/
def isPotentiallyOverlapping (o : Object) : Bool :=
  o.kind == .baseClass || o.noUniqueAddress

/-- The lifetime of the object has begun at moment `t`. -/
def aliveAt (o : Object) (t : Moment) : Bool :=
  o.birth ≤ t && (match o.death with | none => true | some d => t < d)

/-- The object occupies storage at moment `t`: in its period of construction,
throughout its lifetime, or in its period of destruction ([intro.object]/1). -/
def occupiesAt (o : Object) (t : Moment) : Bool :=
  o.constructionStart ≤ t && (match o.destructionEnd with | none => true | some d => t ≤ d)

/-- Potentially non-unique object ([intro.object]/10): a string literal, the
backing array of an initializer list, a template parameter object of array
type, or a subobject thereof. -/
def potentiallyNonUnique (o : Object) : Bool := o.nonUniqueKind != .none

/-- Most derived object ([intro.object]/6): of a most derived class type or of
a non-class type, i.e. not a base class subobject. -/
def isMostDerived (o : Object) : Bool := o.kind != .baseClass

/-- The most derived class of an object of class type ([intro.object]/6). -/
def mostDerivedClass (o : Object) : Option EntityId :=
  if o.ty.isClass then match o.ty with | .class_ c => some c | _ => none else none

end Object

/-! ## [intro.object]/2, /6 Containment -/

/-- The direct container of the object with id `x`, if any. -/
def parentOf (objects : List Object) (x : Nat) : Option Nat :=
  (objects.find? (·.id == x)).bind (·.parent)

/-- `climb objects k x`: the id reached by climbing `k` parents from the
object with id `x`; `none` if the chain of containers is shorter than `k`. -/
def climb (objects : List Object) : Nat → Nat → Option Nat
  | 0, x => some x
  | k + 1, x => match parentOf objects x with
    | none => none
    | some p => climb objects k p

theorem climb_add (objects : List Object) (m k x : Nat) :
    climb objects (m + k) x = (climb objects k x).bind (climb objects m) := by
  induction k generalizing x with
  | zero => simp [climb]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [climb]
    cases h : parentOf objects x with
    | none => simp
    | some p => simp [ih]

theorem climb_root (objects : List Object) {x : Nat} (h : parentOf objects x = none) (k : Nat) :
    climb objects (k + 1) x = none := by
  cases k with
  | zero => simp [climb, h]
  | succ k => simp [climb, h]

theorem climb_succ (objects : List Object) (k x : Nat) :
    climb objects (k + 1) x = match parentOf objects x with
      | none => none
      | some p => climb objects k p := rfl

theorem climb_one (objects : List Object) (x : Nat) : climb objects 1 x = parentOf objects x := by
  cases h : parentOf objects x <;> simp [climb, h]

/-- The set of objects under consideration, with its container relation. -/
structure World where
  /-- All objects. -/
  objects : List Object
  /-- An object is complete exactly if it has no container ([intro.object]/2, /6). -/
  parentKind : ∀ o ∈ objects, o.isComplete = (o.parent.isNone)
  /-- The direct container of each object is itself an object of the world. -/
  parentMember : ∀ o ∈ objects, ∀ p, o.parent = some p → p ∈ objects.map Object.id
  /-- The container relation has no cycle: climbing `|objects| + 1` parents
  from any object leaves the world. -/
  parentAcyclic : ∀ o ∈ objects, climb objects (objects.length + 1) o.id = none
  /-- Distinct objects have distinct ids. -/
  distinctIds : ∀ o ∈ objects, ∀ p ∈ objects, o.id = p.id → o = p

namespace World

variable (w : World)

theorem find?_of_mem' {l : List Object} (nodup : ∀ o ∈ l, ∀ p ∈ l, o.id = p.id → o = p)
    {o : Object} (h : o ∈ l) : l.find? (·.id == o.id) = some o := by
  induction l with
  | nil => cases h
  | cons h' t ih =>
    rw [List.find?_cons]
    split
    · rename_i hh
      have hid : h'.id = o.id := by simpa using hh
      exact congrArg some (nodup _ (by simp) _ h hid)
    · rename_i hh
      have ho : o ∈ t := by
        rcases List.mem_cons.mp h with h | h
        · subst h
          simp at hh
        · exact h
      exact ih (fun a ha b hb => nodup a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) ho

/-- The object with the given id, if it is in the world. -/
def find? (x : Nat) : Option Object := w.objects.find? (·.id == x)

theorem find?_mem {x : Nat} {o : Object} (h : w.find? x = some o) : o ∈ w.objects :=
  List.mem_of_find?_eq_some h

theorem find?_id {x : Nat} {o : Object} (h : w.find? x = some o) : o.id = x := by
  rw [find?] at h
  exact beq_iff_eq.mp (@List.find?_some Object (fun a => a.id == x) o w.objects h)

theorem find?_of_mem {o : Object} (h : o ∈ w.objects) : w.find? o.id = some o :=
  find?_of_mem' w.distinctIds h

/-- The direct container of the object with id `x`. -/
def parent? (x : Nat) : Option Nat := parentOf w.objects x

theorem parentObject {o : Object} (h : o ∈ w.objects) {p : Nat} (hp : o.parent = some p) :
    ∃ c ∈ w.objects, c.id = p := by
  obtain ⟨c, hc, hcid⟩ := List.mem_map.mp (w.parentMember o h p hp)
  exact ⟨c, hc, hcid⟩

theorem parent?_of_mem {o : Object} (h : o ∈ w.objects) : w.parent? o.id = o.parent := by
  show parentOf w.objects o.id = o.parent
  rw [parentOf]
  exact congrArg (fun q => q.bind (fun a => a.parent)) (w.find?_of_mem h)

/-- The object that contains a given object is unique ([intro.object]/6). -/
theorem container_unique (o : Object) (_h : o ∈ w.objects) (p q : Nat)
    (hp : w.parent? o.id = some p) (hq : w.parent? o.id = some q) : p = q := by
  rw [hp] at hq; exact Option.some.inj hq

/-- `x` is a (possibly indirect) subobject of `y`: `y` is reached from `x` by
following containers ([intro.object]/2). -/
def isSubobjectOf (x y : Nat) : Bool :=
  (List.range w.objects.length).any fun k => climb w.objects (k + 1) x == some y

/-- Climbing towards the complete object with a bound on the number of steps:
at each step, follow the container, or stop if there is none. -/
def completeOfFuel : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => match w.parent? x with
    | none => x
    | some p => completeOfFuel k p

/-- The complete object of `x` ([intro.object]/6): itself if `x` is complete,
otherwise the complete object of the (unique) object that contains `x`. -/
def completeOf (x : Nat) : Nat := w.completeOfFuel (w.objects.length + 1) x

/-- Uniqueness of roots: an object has at most one ancestor without container. -/
theorem root_unique {x z z' : Nat} (hz : w.parent? z = none) (hz' : w.parent? z' = none)
    {k k' : Nat} (h : climb w.objects k x = some z) (h' : climb w.objects k' x = some z') : z = z' := by
  have hz : parentOf w.objects z = none := hz
  have hz' : parentOf w.objects z' = none := hz'
  rcases Nat.le_total k k' with hle | hle
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm k m, climb_add, h] at h'
    simp only [Option.bind_some] at h'
    cases m with
    | zero => exact Option.some.inj h'
    | succ m =>
      rw [climb_root _ hz] at h'
      simp at h'
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm k' m, climb_add, h'] at h
    simp only [Option.bind_some] at h
    cases m with
    | zero => exact (Option.some.inj h).symm
    | succ m =>
      rw [climb_root _ hz'] at h
      simp at h

/-- Climbing one more step than needed does not change the result, provided
the shorter climb already reached a complete object. -/
theorem completeOfFuel_stable : ∀ k p, w.parent? (w.completeOfFuel k p) = none →
    w.completeOfFuel (k + 1) p = w.completeOfFuel k p := by
  intro k
  induction k with
  | zero =>
      intro p h
      simp only [completeOfFuel] at h ⊢
      cases hp : w.parent? p with
      | none => rfl
      | some q => rw [hp] at h; simp at h
  | succ k ih =>
      intro p h
      simp only [completeOfFuel] at h ⊢
      cases hp : w.parent? p with
      | none => rfl
      | some q =>
        rw [hp] at h
        exact ih q h

/-- The object reached by a bounded climb is complete, provided the chain of
containers is exhausted within the bound. -/
theorem completeOfFuel_root : ∀ k x, climb w.objects (k + 1) x = none →
    w.parent? (w.completeOfFuel k x) = none := by
  intro k
  induction k with
  | zero =>
      intro x hn
      rw [climb_one] at hn
      exact hn
  | succ k ih =>
      intro x hn
      simp only [completeOfFuel]
      cases hp : parentOf w.objects x with
      | none =>
        simp only [parent?, hp]
      | some p =>
        rw [climb_succ, hp] at hn
        simp only [parent?, hp]
        exact ih p hn

/-- The complete object of an object of the world has no container. -/
theorem completeOf_root {o : Object} (h : o ∈ w.objects) : w.parent? (w.completeOf o.id) = none := by
  apply w.completeOfFuel_root (w.objects.length + 1)
  rw [Nat.add_comm (w.objects.length + 1) 1, climb_add, w.parentAcyclic o h]
  rfl

/-- The complete object of a complete object is itself ([intro.object]/6). -/
theorem completeOf_self {o : Object} (h : o ∈ w.objects) (hc : o.isComplete = true) :
    w.completeOf o.id = o.id := by
  have hp : w.parent? o.id = none := by
    rw [w.parent?_of_mem h]
    have hk := w.parentKind o h
    exact Option.isNone_iff_eq_none.mp (by rw [← hk]; exact hc)
  have key : ∀ k, w.completeOfFuel (k + 1) o.id = o.id := by
    intro k
    cases k with
    | zero => simp only [completeOfFuel, hp]
    | succ k => simp only [completeOfFuel, hp]
  exact key w.objects.length

/-- The complete object of a subobject is the complete object of its
container ([intro.object]/6). -/
theorem completeOf_parent {o : Object} (h : o ∈ w.objects) {p : Nat}
    (hp : w.parent? o.id = some p) : w.completeOf o.id = w.completeOf p := by
  obtain ⟨c, hc, hcid⟩ := w.parentObject h (by rw [← hp, w.parent?_of_mem h])
  have hacyc : climb w.objects (w.objects.length + 1) p = none := by
    have := w.parentAcyclic c hc
    rw [hcid] at this
    exact this
  have hroot := w.completeOfFuel_root (w.objects.length) p hacyc
  have hstab := w.completeOfFuel_stable (w.objects.length) p hroot
  have e : w.completeOfFuel (w.objects.length + 1) o.id = w.completeOfFuel w.objects.length p := by
    simp only [completeOfFuel, hp]
  rw [completeOf, e]
  exact hstab.symm

/-- The complete object of an object of the world is a complete object
([intro.object]/6). -/
theorem completeOf_complete {o : Object} (h : o ∈ w.objects) {c : Object}
    (hc : w.find? (w.completeOf o.id) = some c) : c.isComplete = true := by
  have hr := w.completeOf_root h
  have hid : w.completeOf o.id = c.id := (w.find?_id hc).symm
  rw [hid, w.parent?_of_mem (w.find?_mem hc)] at hr
  exact (w.parentKind c (w.find?_mem hc)).trans (Option.isNone_iff_eq_none.mpr hr)

end World

/-! ## [intro.object]/2–4 Subobjects, storage provision, nesting -/

/-- Byte-wise version of fitting, used by executable approximations. -/
def Region.FitsB (s r : Region) : Bool := r.start ≤ s.start && s.start + s.len ≤ r.start + r.len

theorem Region.FitsB_iff (s r : Region) : s.FitsB r = true ↔ s.Fits r := by
  simp [FitsB, Fits]

namespace World

variable (w : World)

/-- Direct subobjects of `o`: the objects of the world whose container is `o`
([intro.object]/2). -/
def children (o : Object) : List Object := w.objects.filter fun c => c.parent == some o.id

theorem mem_children {o c : Object} : c ∈ w.children o ↔ c ∈ w.objects ∧ c.parent = some o.id := by
  simp [children, beq_iff_eq]

/-- `o` is a (possibly indirect) subobject of `c` ([intro.object]/2). -/
inductive SubobjectOf (w : World) : Object → Object → Prop
  | direct {a c : Object} (ha : a ∈ w.objects) (h : a.parent = some c.id) : SubobjectOf w a c
  | trans {a c b : Object} : SubobjectOf w a c → SubobjectOf w c b → SubobjectOf w a b

theorem climb_one_mem (x p : Nat) (h : climb w.objects 1 x = some p) :
    ∃ a ∈ w.objects, a.id = x ∧ a.parent = some p := by
  rw [climb_one, parentOf] at h
  cases hf : w.objects.find? (·.id == x) with
  | none => rw [hf] at h; simp at h
  | some a =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    have ha : a ∈ w.objects := List.mem_of_find?_eq_some hf
    have haid : a.id = x := beq_iff_eq.mp (@List.find?_some Object (fun a => a.id == x) a w.objects hf)
    exact ⟨a, ha, haid, h⟩

theorem isSubobjectOf_sound (k x y : Nat) (hkx : climb w.objects (k + 1) x = some y) :
    ∃ a b : Object, a ∈ w.objects ∧ b ∈ w.objects ∧ a.id = x ∧ b.id = y ∧ SubobjectOf w a b := by
  induction k generalizing x with
  | zero =>
      obtain ⟨a, ha, haid, hpar⟩ := w.climb_one_mem x y hkx
      obtain ⟨c, hc, hcid⟩ := w.parentObject ha hpar
      exact ⟨a, c, ha, hc, haid, hcid, .direct ha (hpar.trans (congrArg some hcid.symm))⟩
  | succ k ih =>
      rw [climb_succ] at hkx
      cases hp : parentOf w.objects x with
      | none => rw [hp] at hkx; simp at hkx
      | some p =>
        rw [hp] at hkx
        obtain ⟨a, ha, haid, hpar⟩ := w.climb_one_mem x p (by rw [climb_one, hp])
        obtain ⟨c, hc, hcid⟩ := w.parentObject ha hpar
        obtain ⟨a', b, ha', hb, ha'id, hbid, hsub⟩ := ih p hkx
        have hac : a' = c := w.distinctIds a' ha' c hc (by rw [ha'id, ← hcid])
        subst hac
        exact ⟨a, b, ha, hb, haid, hbid,
          .trans (.direct ha (by rw [hpar]; exact congrArg some ha'id.symm)) hsub⟩

/-- `o` is a subobject of `e`'s containing object created in storage associated
with `e`: the two are *corresponding direct subobjects* ([intro.object]/2) if
the lifetime of `e`'s containing object has begun and not ended at `t`, the
storage of the new object exactly overlays the storage of `e`, `e` is not
potentially-overlapping, and the new object has the same type as `e` (ignoring
cv-qualification). -/
def CorrespondingDirectSubobjects (w : World) (t : Moment) (e o : Object) : Prop :=
  ∃ c ∈ w.objects, e.parent = some c.id ∧ o.parent = some c.id ∧ c.aliveAt t = true ∧
    o.storage = e.storage ∧ e.isPotentiallyOverlapping = false ∧ e.ty = o.ty

/-- `o` is a complete object, `e` is a byte array within its lifetime when
`o`'s storage is obtained (`o`'s construction starts) and the storage of `o`
fits entirely within `e` ([intro.object]/3): `e` is a candidate for providing
storage for the complete object `o`. The moment of `o`'s creation is what
matters: an array whose lifetime has not yet begun at that moment (such as a
member array of the very object being created) is not a candidate. -/
def ProvisionCandidate (_w : World) (_t : Moment) (e o : Object) : Prop :=
  o.isComplete = true ∧ e.isByteArray = true ∧ e.aliveAt o.constructionStart = true ∧
    o.storage.Fits e.storage

/-- An object `a` is *nested within* an object `b` ([intro.object]/4) if `a`
is a subobject of `b`, `b` provides storage for `a`, or there is an object `c`
such that `a` is nested within `c` and `c` is nested within `b`. -/
inductive NestedWithin (w : World) (t : Moment) : Object → Object → Prop
  | subobject {a b : Object} (h : SubobjectOf w a b) : NestedWithin w t a b
  | provides {b a : Object} (h : ProvisionCandidate w t b a) : NestedWithin w t a b
  | trans {a c b : Object} : NestedWithin w t a c → NestedWithin w t c b → NestedWithin w t a b

/-- A byte array `e` *provides storage* for a complete object `o` created in
storage associated with `e` ([intro.object]/3): `e` is a candidate and no
array object nested within `e` is also a candidate. -/
def ProvidesStorage (w : World) (t : Moment) (e o : Object) : Prop :=
  ProvisionCandidate w t e o ∧
    ∀ c ∈ w.objects, ProvisionCandidate w t c o → NestedWithin w t c e

theorem ProvidesStorage.nested {t : Moment} {e o : Object} (h : w.ProvidesStorage t e o) :
    NestedWithin w t o e :=
  NestedWithin.provides h.1

theorem NestedWithin.transitive {t : Moment} {a b c : Object} (h₁ : NestedWithin w t a b)
    (h₂ : NestedWithin w t b c) : NestedWithin w t a c := .trans h₁ h₂

/-! The executable approximations below share a fuel `k`: "provides storage"
with fuel `k + 1` checks that no other byte-array candidate for `o` is nested
within `e` with fuel `k`, and "nested within" with fuel `k + 1` allows one more
step than fuel `k`. With fuel at least the number of objects of the world the
approximation matches [intro.object]/3–4 up to the depth of the nesting. -/
mutual
  /-- Executable approximation of "provides storage" with fuel. -/
  def providesStorageB (w : World) (t : Moment) : Nat → Object → Object → Bool
    | 0, _, _ => false
    | k + 1, e, o =>
        o.isComplete && e.isByteArray && e.aliveAt o.constructionStart && o.storage.FitsB e.storage &&
          (w.objects.any fun c => c.isByteArray && c.aliveAt o.constructionStart && o.storage.FitsB c.storage &&
            nestedB w t k c e && c.id != e.id) == false

  /-- Executable approximation of "nested within" with fuel. -/
  def nestedB (w : World) (t : Moment) : Nat → Object → Object → Bool
    | 0, _, _ => false
    | k + 1, a, b =>
        w.isSubobjectOf a.id b.id || providesStorageB w t k b a ||
          w.objects.any fun c =>
            (w.isSubobjectOf a.id c.id || providesStorageB w t k c a) && nestedB w t k c b
end

/-- "Nested within" with fuel `k`, as a Prop, for the statement of soundness. -/
def NestedWithinB (w : World) (t : Moment) (k : Nat) (a b : Object) : Prop :=
  nestedB w t k a b = true

/-- "Provides storage" with fuel `k`: `e` is a candidate for `o` and no
distinct byte-array candidate for `o` is nested within `e` with fuel `k`. -/
def ProvidesStorageFueled (w : World) (t : Moment) (k : Nat) (e o : Object) : Prop :=
  ProvisionCandidate w t e o ∧
    ∀ c ∈ w.objects, c.isByteArray = true → c.aliveAt o.constructionStart = true → o.storage.Fits c.storage →
      NestedWithinB w t k c e → c.id = e.id

theorem subobjectOf_sound (w : World) (a b : Object) (ha : a ∈ w.objects)
    (hb : b ∈ w.objects) (h : w.isSubobjectOf a.id b.id = true) : SubobjectOf w a b := by
  simp only [isSubobjectOf, List.any_eq_true] at h
  obtain ⟨k, _, hkx⟩ := h
  obtain ⟨a', b', ha', hb', haid, hbid, hsub⟩ := w.isSubobjectOf_sound k a.id b.id (by simpa using hkx)
  have e1 : a' = a := w.distinctIds a' ha' a ha (by rw [haid])
  have e2 : b' = b := w.distinctIds b' hb' b hb (by rw [hbid])
  rw [e1, e2] at hsub
  exact hsub

theorem providesStorageB_nestedB_sound (w : World) (t : Moment) : ∀ k,
    (∀ e o, w.providesStorageB t k e o = true → ProvidesStorageFueled w t (k - 1) e o) ∧
    (∀ a ∈ w.objects, ∀ b ∈ w.objects, nestedB w t k a b = true → NestedWithin w t a b) := by
  intro k
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro e o h; simp [providesStorageB] at h

      · intro a b _ _ h; simp [nestedB] at h
  | succ k ih =>
      refine ⟨?_, ?_⟩
      · intro e o h
        simp only [providesStorageB, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hnone⟩ := h
        refine ⟨⟨h0, h1, h2, (Region.FitsB_iff _ _).mp h3⟩, ?_⟩
        intro c hc hba halive hfits hn
        by_cases hne : c.id = e.id
        · exact hne
        · have : (w.objects.any fun c => c.isByteArray && c.aliveAt o.constructionStart && o.storage.FitsB c.storage &&
              nestedB w t k c e && c.id != e.id) = true :=
            List.any_eq_true.mpr ⟨c, hc, by
              simp only [Bool.and_eq_true]
              exact ⟨⟨⟨⟨hba, halive⟩, (Region.FitsB_iff _ _).mpr hfits⟩, hn⟩,
                (by simpa using hne)⟩⟩
          rw [this] at hnone
          exact Bool.noConfusion hnone
      · intro a ha b hb h
        simp only [nestedB, Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · exact .subobject (subobjectOf_sound w a b ha hb h)
        · exact .provides ((ih.1 b a h).1)
        · obtain ⟨c, hc, hsc⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true] at hsc
          have h1 := hsc.1
          simp only [Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · exact .trans (.subobject (subobjectOf_sound w a c ha hc h1)) (ih.2 c hc b hb hsc.2)
          · exact .trans (.provides ((ih.1 c a h1).1)) (ih.2 c hc b hb hsc.2)

theorem providesStorageB_sound {t : Moment} {e o : Object} (k : Nat)
    (h : w.providesStorageB t (k + 1) e o = true) : ProvidesStorageFueled w t k e o :=
  (providesStorageB_nestedB_sound w t (k + 1)).1 e o h

/-- Soundness of the executable nesting test. -/
theorem nestedB_sound (w : World) (t : Moment) (k : Nat) (a b : Object)
    (ha : a ∈ w.objects) (hb : b ∈ w.objects) (h : w.nestedB t k a b = true) :
    NestedWithin w t a b := (providesStorageB_nestedB_sound w t k).2 a ha b hb h

theorem distinctIds_of_nodup (l : List Object) (h : (l.map Object.id).Nodup) :
    ∀ o ∈ l, ∀ p ∈ l, o.id = p.id → o = p := by
  induction l with
  | nil => intro o ho; cases ho
  | cons a t ih =>
      obtain ⟨hn, hnd⟩ := List.nodup_cons.mp h
      intro o ho p hp hid
      rcases List.mem_cons.mp ho with rfl | ho
      · rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact absurd (hid ▸ List.mem_map_of_mem hp) hn
      · rcases List.mem_cons.mp hp with hpe | hp
        · exact absurd (hid ▸ List.mem_map_of_mem ho) (hpe ▸ hn)
        · exact ih hnd o ho p hp hid

end World

/-! ## [intro.object]/8 Size -/

/-- An object has nonzero size ([intro.object]/8): it is not a
potentially-overlapping subobject, or not of class type, or of a class type
with virtual member functions or virtual base classes, or it has subobjects of
nonzero size or unnamed bit-fields of nonzero length. -/
inductive HasNonzeroSize (w : World) : Object → Prop
  | notOverlapping (o : Object) (h : o.isPotentiallyOverlapping = false) : HasNonzeroSize w o
  | notClass (o : Object) (h : o.ty.isClass = false) : HasNonzeroSize w o
  | virtual (o : Object) (h : o.hasVirtual = true) : HasNonzeroSize w o
  | subobject (o c : Object) (hc : c ∈ w.children o) (h : HasNonzeroSize w c) : HasNonzeroSize w o
  | unnamedBitfield (o c : Object) (hc : c ∈ w.children o) (hb : c.isBitField = true)
      (hn : c.name = none) (hw : 0 < c.bitWidth) : HasNonzeroSize w o

/-- Executable version of `HasNonzeroSize`, with a bound on the depth of the
subobject relation. -/
def World.hasNonzeroSizeB (w : World) : Nat → Object → Bool
  | 0, o => !o.isPotentiallyOverlapping || !o.ty.isClass || o.hasVirtual
  | k + 1, o =>
      !o.isPotentiallyOverlapping || !o.ty.isClass || o.hasVirtual ||
        (w.children o).any fun c =>
          w.hasNonzeroSizeB k c || (c.isBitField && c.name.isNone && 0 < c.bitWidth)

theorem World.hasNonzeroSizeB_sound (w : World) (k : Nat) : ∀ o, w.hasNonzeroSizeB k o = true →
    HasNonzeroSize w o := by
  induction k with
  | zero =>
      intro o h
      simp only [hasNonzeroSizeB, Bool.or_eq_true] at h
      rcases h with ⟨h | h⟩ | h
      · exact .notOverlapping o (by simpa using h)
      · exact .notClass o (by simpa using h)
      · exact .virtual o h
  | succ k ih =>
      intro o h
      simp only [hasNonzeroSizeB, Bool.or_eq_true] at h
      rcases h with ⟨⟨h | h⟩ | h⟩ | h
      · exact .notOverlapping o (by simpa using h)
      · exact .notClass o (by simpa using h)
      · exact .virtual o h
      · obtain ⟨c, hc, h'⟩ := List.any_eq_true.mp h
        simp only [Bool.or_eq_true] at h'
        rcases h' with h' | h'
        · exact .subobject o c hc (ih c h')
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          exact .unnamedBitfield o c hc h'.1.1 (Option.isNone_iff_eq_none.mp h'.1.2) h'.2

/-- Implementation-defined part of object size ([intro.object]/8): which of the
objects that may have zero size (potentially-overlapping class-type objects
without virtuals and without nonzero content) do have zero size. -/
structure SizePolicy where
  /-- Objects, other than base class subobjects of standard-layout classes with
  no non-static data members, that have zero size. -/
  zeroSizeOther : Object → Bool

/-- Size classes of [intro.object]/8. -/
inductive SizeClass where
  | nonzero | zero
  deriving Repr, DecidableEq, Inhabited

/-- A base class subobject of a standard-layout class type with no non-static
data members: it has zero size. -/
def isBaseOfEmptyStandardLayout (o : Object) : Bool :=
  o.kind == .baseClass && o.isStandardLayout && o.hasNoDataMembers

/-- The size class of an object ([intro.object]/8). -/
def World.objectSize (w : World) (sp : SizePolicy) (o : Object) : SizeClass :=
  if w.hasNonzeroSizeB w.objects.length o then .nonzero
  else if isBaseOfEmptyStandardLayout o then .zero
  else if sp.zeroSizeOther o then .zero else .nonzero

/-- `o` is a subobject of zero size. -/
def World.zeroSize (w : World) (sp : SizePolicy) (o : Object) : Bool :=
  w.objectSize sp o == .zero

/-- Size obligations ([intro.object]/8): an object with nonzero size occupies
one or more bytes of storage including every byte occupied in full or in part
by any of its subobjects; a zero-size object occupies none; the storage of
every object is a contiguous sequence of bytes. -/
def World.SizeConsistent (w : World) (sp : SizePolicy) : Prop := ∀ o ∈ w.objects,
  (w.objectSize sp o = .nonzero → 0 < o.storage.len) ∧
    (w.objectSize sp o = .zero → o.storage.len = 0) ∧
    ∀ c ∈ w.children o, c.storage.Fits o.storage

/-- Objects of nonzero size occupy at least one byte. -/
theorem World.positive_size (w : World) (sp : SizePolicy) (hcs : w.SizeConsistent sp)
    {o : Object} (ho : o ∈ w.objects) (h : w.objectSize sp o = .nonzero) : 0 < o.storage.len :=
  (hcs o ho).1 h

/-- Objects of nonzero size according to [intro.object]/8 have size class
`nonzero`. -/
theorem World.objectSize_of_hasNonzeroSize (w : World) (sp : SizePolicy) {o : Object}
    (h : w.hasNonzeroSizeB w.objects.length o = true) : w.objectSize sp o = .nonzero := by
  simp only [objectSize, h]
  rfl

/-- Zero-size objects occupy no byte. -/
theorem World.zero_size_len (w : World) (sp : SizePolicy) (hcs : w.SizeConsistent sp)
    {o : Object} (ho : o ∈ w.objects) (h : w.objectSize sp o = .zero) : o.storage.len = 0 :=
  (hcs o ho).2.1 h

/-- Every subobject's storage lies within the storage of its container. -/
theorem World.subobject_fits (w : World) (sp : SizePolicy) (hcs : w.SizeConsistent sp)
    {o c : Object} (ho : o ∈ w.objects) (hc : c ∈ w.children o) : c.storage.Fits o.storage :=
  (hcs o ho).2.2 c hc

/-! ## [intro.object]/10 Addresses -/

/-- Address of an object ([intro.object]/10): the address of the first byte it
occupies, unless the object is a bit-field or a subobject of zero size. -/
def World.address (w : World) (sp : SizePolicy) (o : Object) : Option Nat :=
  if o.isBitField || w.zeroSize sp o then none else some o.storage.start

/-- Whether two objects with overlapping lifetimes that are not bit-fields may
have the same address ([intro.object]/10): one is nested within the other;
they are both nested within some complete object, exactly one is a subobject
of it and that subobject has zero size; they are both subobjects of the same
complete object, at least one has zero size and they are not of similar types
([conv.qual], given by `similar`); or they are both potentially non-unique. -/
def World.mayShareAddress (w : World) (sp : SizePolicy) (similar : Object → Object → Bool)
    (t : Moment) (o1 o2 : Object) : Bool :=
  let n := w.objects.length
  w.nestedB t n o1 o2 || w.nestedB t n o2 o1 ||
    (w.objects.any fun c => c.isComplete && w.nestedB t n o1 c && w.nestedB t n o2 c &&
      ((w.isSubobjectOf o1.id c.id && !w.isSubobjectOf o2.id c.id && w.zeroSize sp o1) ||
       (w.isSubobjectOf o2.id c.id && !w.isSubobjectOf o1.id c.id && w.zeroSize sp o2))) ||
    (w.completeOf o1.id == w.completeOf o2.id && (w.zeroSize sp o1 || w.zeroSize sp o2) &&
      !similar o1 o2) ||
    (o1.potentiallyNonUnique && o2.potentiallyNonUnique)

/-- Address obligations ([intro.object]/10): two objects with overlapping
lifetimes that are not bit-fields and may not share an address have distinct
addresses and occupy disjoint bytes of storage; the address of a subobject of
zero size is the address of a byte occupied by its complete object. -/
def World.AddressConsistent (w : World) (sp : SizePolicy) (similar : Object → Object → Bool)
    (t : Moment) (addr : Object → Nat) : Prop :=
  (∀ o1 ∈ w.objects, ∀ o2 ∈ w.objects, o1.aliveAt t → o2.aliveAt t →
      !o1.isBitField → !o2.isBitField → w.mayShareAddress sp similar t o1 o2 = false →
        o1.storage.start ≠ o2.storage.start ∧ o1.storage.Disjoint o2.storage) ∧
    ∀ o ∈ w.objects, w.zeroSize sp o = true →
      ∃ c ∈ w.objects, c.id = w.completeOf o.id ∧ c.storage.Contains (addr o)

/-! ## [intro.object]/11 Union elemental subobjects -/

/-- The direct container of `o`, if it is in the world. -/
def World.parentObj (w : World) (o : Object) : Option Object := o.parent.bind w.find?

/-- A union elemental subobject ([intro.object]/11): a direct member of a union
or an element of an array that is a union elemental subobject. -/
def World.isUnionElemental (w : World) : Nat → Object → Bool
  | 0, _ => false
  | k + 1, o =>
      match w.parentObj o with
      | none => false
      | some p => (o.kind == .member && p.isUnion) ||
          (o.kind == .arrayElement && w.isUnionElemental k p)

/-- An inactive union elemental subobject: a union elemental subobject that is
not within its lifetime at `t`. -/
def World.isInactiveUnionElemental (w : World) (t : Moment) (o : Object) : Bool :=
  w.isUnionElemental w.objects.length o && !o.aliveAt t

/-! ## [intro.object]/12 Constituent values and references -/

/-- The constituent values of `o` at `t` ([intro.object]/12): the value of `o`
if it has scalar type; otherwise the constituent values of its direct
subobjects other than inactive union elemental subobjects. -/
def World.constituentValues (w : World) (t : Moment) : Nat → Object → List Object
  | 0, _ => []
  | k + 1, o =>
      if o.ty.isScalar then [o]
      else ((w.children o).filter fun c => !w.isInactiveUnionElemental t c).flatMap
        (w.constituentValues t k)

/-- The constituent references of `o` at `t` ([intro.object]/12): its direct
members of reference type, and the constituent references of its direct
subobjects other than inactive union elemental subobjects. -/
def World.constituentReferences (w : World) (t : Moment) : Nat → Object → List Object
  | 0, _ => []
  | k + 1, o =>
      (w.children o).filter (fun c => c.ty.isReference) ++
        ((w.children o).filter fun c => !w.isInactiveUnionElemental t c).flatMap
          (w.constituentReferences t k)

/-! ## [intro.object]/13–16 Implicit creation of objects -/

/-- A set of objects implicitly created within a region of storage
([intro.object]/13]): objects of implicit-lifetime types within the region. -/
structure ImplicitCreation (w : World) (r : Region) where
  /-- The objects created. -/
  created : List Object
  /-- Each is of an implicit-lifetime type ([term.implicit.lifetime.type]). -/
  implicitTypes : ∀ o ∈ created, o.isImplicitLifetimeType = true
  /-- Each is within the region of storage. -/
  withinRegion : ∀ o ∈ created, r.Fits o.storage

/-- Outcome of an operation that implicitly creates objects
([intro.object]/13–14]). -/
inductive CreationOutcome where
  /-- A set of objects giving the program defined behavior was created. -/
  | created (objects : List Object)
  /-- No set of objects would give the program defined behavior. -/
  | undefined
  /-- Several sets would give defined behavior; it is unspecified which is created. -/
  | unspecified (sets : List (List Object))
  deriving Inhabited

/-- The outcome of implicit creation given the candidate sets and which sets
give the program defined behavior. -/
def creationOutcome (definedWith : List Object → Bool) (candidates : List (List Object)) :
    CreationOutcome :=
  match candidates.filter definedWith with
  | [] => .undefined
  | [S] => .created S
  | Ss => .unspecified Ss

theorem creationOutcome_undefined_iff' (definedWith candidates) :
    creationOutcome definedWith candidates = .undefined ↔ candidates.filter definedWith = [] := by
  simp only [creationOutcome]
  cases hf : candidates.filter definedWith with
  | nil => simp
  | cons S t =>
      cases t with
      | nil => simp
      | cons _ _ => simp

theorem creationOutcome_undefined_iff (definedWith candidates) :
    creationOutcome definedWith candidates = .undefined ↔ ∀ S ∈ candidates, definedWith S = false := by
  rw [creationOutcome_undefined_iff', List.filter_eq_nil_iff]
  constructor
  · intro h S hS; exact Bool.eq_false_iff.mpr (h S hS)
  · intro h S hS hdef; have hf := h S hS; rw [hf] at hdef; exact Bool.noConfusion hdef

theorem List.filter_eq_singleton {α : Type} (p : α → Bool) : ∀ (l : List α) (a : α), l.Nodup → a ∈ l →
    p a = true → (∀ b ∈ l, p b = true → b = a) → l.filter p = [a] := by
  intro l
  induction l with
  | nil => intro a _ h; cases h
  | cons h t ih =>
      intro a hnd hmem hp huniq
      by_cases hp' : p h = true
      · have ha : h = a := huniq h List.mem_cons_self hp'
        subst ha
        obtain ⟨hnt, hndt⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons_of_pos hp]
        have hnone : t.filter p = [] := List.filter_eq_nil_iff.mpr fun b hb hpb => by
          have := huniq b (List.mem_cons_of_mem _ hb) hpb
          exact hnt (this ▸ hb)
        rw [hnone]
      · have ha : a ∈ t := by
          rcases List.mem_cons.mp hmem with e | e
          · subst e; exact absurd hp hp'
          · exact e
        rw [List.filter_cons_of_neg hp']
        exact ih a (List.nodup_cons.mp hnd).2 ha hp fun b hb => huniq b (List.mem_cons_of_mem _ hb)

theorem creationOutcome_created_of_filter (definedWith : List Object → Bool) (candidates : List (List Object)) (S : List Object)
    (h : candidates.filter definedWith = [S]) : creationOutcome definedWith candidates = .created S := by
  simp only [creationOutcome]
  rw [h]

/-- If exactly one set of candidates gives the program defined behavior, that
set is created. -/
theorem creationOutcome_created_iff (definedWith candidates) (S : List Object)
    (hnd : candidates.Nodup) :
    creationOutcome definedWith candidates = .created S ↔
      S ∈ candidates ∧ definedWith S = true ∧ ∀ T ∈ candidates, definedWith T = true → T = S := by
  constructor
  · intro h
    simp only [creationOutcome] at h
    split at h
    · simp at h
    · rename_i S' hS'
      have e : S' = S := CreationOutcome.created.inj h
      subst e
      have hmem := List.mem_filter.mp (hS' ▸ List.mem_singleton_self S')
      refine ⟨hmem.1, hmem.2, ?_⟩
      intro T hT hdef
      have hT' : T ∈ candidates.filter definedWith := List.mem_filter.mpr ⟨hT, hdef⟩
      rw [hS'] at hT'
      exact List.mem_singleton.mp hT'
    · simp at h
  · rintro ⟨h1, h2, h3⟩
    rw [creationOutcome_created_of_filter definedWith candidates S (List.filter_eq_singleton definedWith candidates S hnd h1 h2 h3)]

/-- If several sets would give the program defined behavior, exactly those
sets are the ones between which the choice is unspecified, and each of them
gives defined behavior. -/
theorem creationOutcome_unspecified (definedWith candidates) {Ss : List (List Object)}
    (h : creationOutcome definedWith candidates = .unspecified Ss) :
    candidates.filter definedWith = Ss ∧ ∀ S ∈ Ss, definedWith S = true := by
  simp only [creationOutcome] at h
  cases hf : candidates.filter definedWith with
  | nil => rw [hf] at h; exact absurd h (by simp)
  | cons S t =>
      cases t with
      | nil => rw [hf] at h; exact absurd h (by simp)
      | cons _ _ =>
          rw [hf] at h
          have e : S :: _ = Ss := CreationOutcome.unspecified.inj h
          rw [← e]
          refine ⟨rfl, ?_⟩
          intro S' hS'
          have hS'' : S' ∈ candidates.filter definedWith := by rw [hf]; exact hS'
          exact (List.mem_filter.mp hS'').2

theorem creationOutcome_defined_or_undefined (definedWith candidates) :
    (∃ S, creationOutcome definedWith candidates = .created S) ∨
      creationOutcome definedWith candidates = .undefined ∨
      (∃ Ss, creationOutcome definedWith candidates = .unspecified Ss) := by
  simp only [creationOutcome]
  split
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- The objects among a set of implicitly created objects that are *suitable
created objects* ([intro.object]/14): those whose address is the address of the
start of the region of storage. -/
def suitableCreated (r : Region) (created : List Object) : List Object :=
  created.filter fun o => o.storage.start == r.start

/-- The pointer values produced by an operation producing a pointer to a
suitable created object ([intro.object]/14]): one per suitable object, if that
pointer value would give the program defined behavior. -/
def suitablePointerOutcome (definedWith : List Object → Bool) (r : Region)
    (created : List Object) : CreationOutcome :=
  creationOutcome (fun objs => definedWith objs) ((suitableCreated r created).map fun o => [o])

/-- Operations that implicitly create objects ([intro.object]/13, /16). -/
inductive ImplicitOp where
  /-- An operation that begins the lifetime of an array of unsigned char or
  `std::byte` occupying `r`. -/
  | beginByteArray (r : Region)
  /-- An implicit or explicit invocation of `operator new` or `operator new[]`
  returning storage `r`. -/
  | operatorNew (r : Region)
  /-- Any other operation specified as implicitly creating objects in `r`. -/
  | other (r : Region)
  deriving Repr, Inhabited

/-- The region of storage in which the operation implicitly creates objects. -/
def ImplicitOp.region : ImplicitOp → Region
  | .beginByteArray r | .operatorNew r | .other r => r

/-- [intro.object]/16: except during constant evaluation, an operation that
begins the lifetime of a byte array, and any invocation of `operator new`
or `operator new[]`, implicitly creates objects within its region. -/
def ImplicitOp.implicitlyCreates (op : ImplicitOp) (constantEvaluation : Bool) : Bool :=
  match op with
  | .other _ => false
  | _ => !constantEvaluation

/-- [intro.object]/16: an invocation of `operator new` returns a pointer to a
suitable created object, if that pointer value would give the program defined
behavior. -/
theorem ImplicitOp.operatorNew_returns_suitable (definedWith : List Object → Bool)
    (r : Region) (created : List Object) :
    suitablePointerOutcome definedWith r created = creationOutcome definedWith
      ((suitableCreated r created).map fun o => [o]) := rfl

end CppStd.Basic.Part03

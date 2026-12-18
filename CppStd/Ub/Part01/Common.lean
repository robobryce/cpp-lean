import CppStd.Core

/-!
# Shared model for Annex [ub] (Core undefined behavior), part 1

Every entry of the annex states that a particular circumstance makes the
behavior undefined. This module supplies the vocabulary in which the
circumstances are expressed: the entries themselves, a small model of objects
and their lifetimes, pointer values, glvalues and a class hierarchy. Where a
notion is defined elsewhere in the draft and is not in `CppStd.Core`, a
minimal local definition is given and its owning subclause cited.
-/

namespace CppStd.Ub.Part01

/-! ## Entries of the annex ([ub.general]) -/

/-- Chapters of the draft from `intro` through the last core chapter, whose
explicitly stated undefined behavior the annex documents ([ub.general]/1). -/
def coreChapters : List String :=
  ["intro", "lex", "basic", "expr", "stmt", "dcl", "class", "over", "templates",
   "exceptions", "cpp"]

/-- The phrases with which the body of the draft calls out undefined behavior
([ub.general]/1). -/
def ubPhrases : List String :=
  ["is undefined", "the behavior is undefined", "the behavior of the program is undefined",
   "has undefined behavior", "have undefined behavior", "result has undefined behavior",
   "results in undefined behavior"]

/-- One entry of Annex [ub]: a cross-reference `source` to the subclause of the
body that states the behavior, the subclause `section` of the annex in which the
entry appears, and a summary `circumstance` of when the behavior is undefined.
The consequence of every entry is `BehaviorClass.undefined`. -/
structure UBEntry where
  /-- Subclause label of the draft that the entry documents; the annex's own
  label for the entry is `ub:<source>`. -/
  source : String
  /-- Label of the annex subclause containing the entry. -/
  annexSection : String
  /-- The circumstances under which the behavior is undefined. -/
  circumstance : Prop

/-- The behavior of a program under the circumstances of an entry is
undefined. -/
def UBEntry.undefined (e : UBEntry) (_h : e.circumstance) : BehaviorClass :=
  .undefined

/-- The subclauses of the annex, in order. -/
def annexSections : List String :=
  ["ub.basic", "ub.expr", "ub.stmt", "ub.dcl", "ub.class", "ub.temp", "ub.except"]

/-- An entry is *documented by the annex* if it lies in one of the annex's
subclauses. Undefined behavior that is implicit in the draft is not covered by
any entry ([ub.general]/1). -/
def Documented (e : UBEntry) : Prop := e.annexSection ∈ annexSections

/-! ## Storage, objects and lifetimes ([intro.object], [basic.life]) -/

/-- A region of storage ([basic.memory]): a byte address and a size. -/
structure Region where
  /-- Address of the first byte. -/
  addr : Nat
  /-- Size in bytes. -/
  size : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Lifetime status of an object ([basic.life]/1). -/
inductive Lifetime where
  /-- The lifetime has not begun. -/
  | notStarted
  /-- Within lifetime. -/
  | within
  /-- The lifetime has ended. -/
  | ended
  deriving Repr, DecidableEq, Inhabited

/-- An object is an *instance of a type* created in storage ([intro.object]). -/
structure Object where
  /-- Identity of the object. -/
  id : Nat
  /-- Type of the object. -/
  ty : CppType
  /-- cv-qualification of the object's type as defined ([dcl.type.cv]). -/
  cv : CV
  /-- Storage the object occupies. -/
  storage : Region
  /-- Alignment requirement of its type ([basic.align]). -/
  align : Nat
  /-- Status of the object's lifetime ([basic.life]). -/
  lifetime : Lifetime
  /-- The object providing storage for this one, if it is nested ([intro.object]/8):
  `some p` for a subobject or an object created in `p`'s storage. -/
  nestedIn : Option Nat
  deriving Inhabited

namespace Object

/-- The object's address. -/
def addr (o : Object) : Nat := o.storage.addr
/-- The object's size in bytes. -/
def size (o : Object) : Nat := o.storage.size

/-- `[basic.align]/1`: the object is created in storage that meets the
alignment requirement of its type. -/
def meetsAlignment (o : Object) : Bool := o.addr % o.align == 0

/-- The storage of two objects is disjoint ([intro.object]). -/
def disjoint (a b : Object) : Bool :=
  a.addr + a.size ≤ b.addr || b.addr + b.size ≤ a.addr

/-- `a` is nested within `b` ([intro.object]/8): `a` is a subobject of `b`,
`b` provides storage for `a`, or this holds transitively through some object. -/
inductive NestedIn : List Object → Nat → Nat → Prop where
  | refl (objs : List Object) (a : Nat) : NestedIn objs a a
  | step (objs : List Object) (a b c : Nat) (o : Object) (ho : o ∈ objs)
      (ha : o.id = a) (hn : o.nestedIn = some c) (h : NestedIn objs c b) :
      NestedIn objs a b

/-- Two objects in a set of implicitly created objects must be nested or have
disjoint storage ([intro.object]). -/
def NestedOrDisjoint (objs : List Object) (a b : Object) : Prop :=
  NestedIn objs a.id b.id ∨ NestedIn objs b.id a.id ∨ Object.disjoint a b = true

end Object

/-! ## Types: minimal local definitions -/

/-! ## Type equality -/

mutual
  /-- Structural equality check on `QualType`. -/
  def QualType.beq : QualType → QualType → Bool
    | .mk c1 t1, .mk c2 t2 => c1 == c2 && CppType.beq t1 t2

  /-- Structural equality check on `CppType`. -/
  def CppType.beq : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer p, .pointer q => QualType.beq p q
    | .reference k1 r1, .reference k2 r2 => k1 == k2 && QualType.beq r1 r2
    | .array e1 b1, .array e2 b2 => b1 == b2 && QualType.beq e1 e2
    | .function r1 p1 v1 c1 q1 n1, .function r2 p2 v2 c2 q2 n2 =>
      QualType.beq r1 r2 && paramsBeq p1 p2 && v1 == v2 && c1 == c2 && q1 == q2 && n1 == n2
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c1 m1, .memberPointer c2 m2 => c1 == c2 && QualType.beq m1 m2
    | _, _ => false

  /-- Pointwise comparison of two parameter-type lists. -/
  def paramsBeq : List QualType → List QualType → Bool
    | [], [] => true
    | a :: as, b :: bs => QualType.beq a b && paramsBeq as bs
    | _, _ => false

  /-- Size of a qualified type. -/
  def QualType.sizeOf' : QualType → Nat
    | .mk _ t => 1 + CppType.sizeOf' t

  /-- Size of a type. -/
  def CppType.sizeOf' : CppType → Nat
    | .fundamental _ => 1
    | .pointer p => 1 + QualType.sizeOf' p
    | .reference _ r => 1 + QualType.sizeOf' r
    | .array e _ => 1 + QualType.sizeOf' e
    | .function r p _ _ _ _ => 1 + QualType.sizeOf' r + paramsSize p
    | .class_ _ | .enum _ => 1
    | .memberPointer _ m => 1 + QualType.sizeOf' m

  /-- Size of a parameter-type list. -/
  def paramsSize : List QualType → Nat
    | [] => 1
    | a :: as => 1 + QualType.sizeOf' a + paramsSize as
end

instance : BEq QualType := ⟨QualType.beq⟩
instance : BEq CppType := ⟨CppType.beq⟩

/-- Strong induction on the size of a type. -/
theorem CppType.sizeInd {p : CppType → Prop}
    (h : ∀ a, (∀ b, CppType.sizeOf' b < CppType.sizeOf' a → p b) → p a) (a : CppType) : p a :=
  h a (fun b _ => CppType.sizeInd h b)
  termination_by sizeOf' a

/-- `CppType.beq` is equality (proved by mutual induction on the type and its
parameter lists). -/
theorem CppType.beq_iff : ∀ a b : CppType, (CppType.beq a b) = true ↔ a = b := by
  refine fun a => CppType.rec
    (motive_1 := fun q => ∀ c, QualType.beq q c = true ↔ q = c)
    (motive_2 := fun t => ∀ b, CppType.beq t b = true ↔ t = b)
    (motive_3 := fun l => ∀ l', paramsBeq l l' = true ↔ l = l') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro c1 t1 ih q
    cases q with
    | mk c2 t2 =>
      simp only [QualType.beq, QualType.mk.injEq, Bool.and_eq_true]
      exact and_congr (by simp) (ih t2)
  · intro f b; cases b <;> simp [CppType.beq]
  · intro k r b; cases b <;> simp [CppType.beq, r]
  · intro k r ihr b; cases b <;> simp [CppType.beq, ihr]
  · intro r p v b; cases b <;> simp [CppType.beq, v] <;> exact iff_of_eq (propext And.comm)
  · intro r p v c q n ihr ihp b; cases b <;>
      simp [CppType.beq, ihr, ihp, and_assoc, and_comm, and_left_comm]
  · intro c b; cases b <;> simp [CppType.beq]
  · intro c b; cases b <;> simp [CppType.beq]
  · intro c m ihm b; cases b <;> simp [CppType.beq, ihm]
  · intro l'; cases l' <;> simp [paramsBeq]
  · intro head tail ihh iht l'
    cases l' with
    | nil => simp [paramsBeq]
    | cons h' t' =>
      cases head with | mk ch th => cases h' with | mk ch' th' =>
      simp only [paramsBeq, Bool.and_eq_true, List.cons.injEq, QualType.beq, QualType.mk.injEq]
      have key := ihh (QualType.mk ch' th')
      simp only [Bool.and_eq_true, QualType.beq, QualType.mk.injEq] at key
      exact ⟨fun h => ⟨key.mp h.1, (iht t').mp h.2⟩, fun h => ⟨key.mpr h.1, (iht t').mpr h.2⟩⟩

/-- `QualType.beq` is equality. -/
theorem QualType.beq_iff : ∀ a b : QualType, (QualType.beq a b) = true ↔ a = b := by
  intro a b
  cases a with | mk c1 t1 => cases b with | mk c2 t2 =>
  simp [QualType.beq, CppType.beq_iff]

@[simp] theorem CppType.beq_refl (a : CppType) : (CppType.beq a a) = true :=
  (CppType.beq_iff a a).2 rfl

@[simp] theorem QualType.beq_refl (a : QualType) : (QualType.beq a a) = true :=
  (QualType.beq_iff a a).2 rfl

instance : ReflBEq CppType := ⟨fun {a} => CppType.beq_refl a⟩
instance : ReflBEq QualType := ⟨fun {a} => QualType.beq_refl a⟩
instance : LawfulBEq CppType := ⟨fun h => (CppType.beq_iff _ _).mp h⟩
instance : LawfulBEq QualType := ⟨fun h => (QualType.beq_iff _ _).mp h⟩

/-- Whether a type is an *implicit-lifetime type* ([basic.types.general]/3,
[basic.life]): scalar types, implicit-lifetime class types, and arrays of
those. Whether a class is an implicit-lifetime class ([class.prop]) is given
by `implicitLifetimeClasses`. -/
def isImplicitLifetimeType (implicitLifetimeClasses : EntityId → Bool) :
    QualType → Bool
  | .mk _ t => match t with
    | .fundamental _ => true
    | .pointer _ => true
    | .memberPointer _ _ => true
    | .enum _ => true
    | .class_ c => implicitLifetimeClasses c
    | .array e _ => isImplicitLifetimeType implicitLifetimeClasses e
    | .reference _ _ | .function _ _ _ _ _ _ => false

/-- Minimal local definition of *similar types* ([conv.qual]/4): same
cv-qualification and either the same type, or both arrays (with the same bound
or one of unknown bound) of similar element types, or both pointers to similar
types, or both pointers to members of the same class to similar types. -/
def Similar : QualType → QualType → Bool
  | .mk c1 t1, .mk c2 t2 =>
    c1 == c2 && match t1, t2 with
      | .array e1 b1, .array e2 b2 => (b1 == b2 || b1.isNone || b2.isNone) && Similar e1 e2
      | .pointer p1, .pointer p2 => Similar p1 p2
      | .memberPointer c1 m1, .memberPointer c2 m2 => c1 == c2 && Similar m1 m2
      | t1, t2 => t1 == t2

/-- *Corresponding signed/unsigned types* ([basic.fundamental]): the same type
or the type obtained by `toUnsigned`/`toSigned`. -/
def correspondingSignedOrUnsigned (a b : CppType) : Bool :=
  match a, b with
  | .fundamental f, .fundamental g => f == g || f.toUnsigned == g || f.toSigned == g
  | _, _ => a == b

/-- Minimal local definition of *type-accessible* ([basic.lval]/2): `T_ref` is
similar to the dynamic type, to its corresponding signed or unsigned type, or
to `char`, `unsigned char` or `std::byte`. -/
def TypeAccessible (Tobj : CppType) (Tref : QualType) : Bool :=
  let unqualOf (t : CppType) : QualType := .mk {} t
  Similar (unqualOf Tobj) Tref ||
  (match Tobj with
    | .fundamental f =>
      Similar (unqualOf (.fundamental f.toSigned)) Tref ||
      Similar (unqualOf (.fundamental f.toUnsigned)) Tref
    | _ => false) ||
  Similar (unqualOf (.fundamental .char)) Tref ||
  Similar (unqualOf (.fundamental .unsignedChar)) Tref

/-- Two function types are *call-compatible* ([expr.call]/3) if they are the
same type or "pointer to `func`" converts to "pointer to `call`" by a function
pointer conversion ([conv.fctptr]): dropping `noexcept`. -/
def CallCompatible (call func : CppType) : Bool :=
  call == func ||
  match call, func with
  | .function r₁ ps v c q _, .function r₂ ps' v' c' q' _ =>
    r₁ == r₂ && ps == ps' && v == v' && c == c' && q == q'
  | _, _ => false

/-- A list of types is structurally equal to itself. -/
theorem List_beq_refl (l : List QualType) : (l == l) = true := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    show (a == a && (as == as)) = true
    rw [ih]
    show ((a == a) && true) = true
    rw [Bool.and_true]
    show (QualType.beq a a) = true
    exact QualType.beq_refl a

/-- Dropping `noexcept` is a function pointer conversion ([conv.fctptr]). -/
theorem callCompatible_noexcept (r ps v c q) :
    CallCompatible (.function r ps v c q false) (.function r ps v c q true) = true := by
  simp only [CallCompatible, Bool.or_eq_true]
  refine Or.inr ?_
  rw [show (r == r) = true from QualType.beq_refl r, show (ps == ps) = true from List_beq_refl ps]
  simp

/-- Any function type is call-compatible with itself. -/
theorem callCompatible_refl (f : CppType) : CallCompatible f f = true := by
  simp only [CallCompatible, Bool.or_eq_true]
  exact Or.inl (CppType.beq_refl f)

/-! ## Pointer values and glvalues ([basic.compound], [basic.lval]) -/

/-- A pointer value ([basic.compound]/2): a null pointer (`addr = none`), or an
address together with the pointee type of the pointer. -/
structure PtrVal where
  /-- `none` is a null pointer value; otherwise the address. -/
  addr : Option Nat
  /-- Pointee type of the pointer. -/
  ty : QualType
  deriving Inhabited

/-- A glvalue ([basic.lval]): an expression that identifies an object or
function. -/
structure Glvalue where
  /-- The object identified. -/
  refersTo : Nat
  /-- Type of the expression. -/
  ty : QualType
  deriving Inhabited

/-- `a` is nested within `b` through the objects present: `a` is a subobject of
`b`, or `b` provides storage for `a` (so `b` is of class or array type),
transitively ([intro.object]/8). -/
inductive NestedIn (objs : List Object) : Object → Object → Prop where
  | refl (a : Object) : NestedIn objs a a
  | step {x y z : Object} (o : Object) (ho : o ∈ objs) (hox : o = x) (hn : o.nestedIn = some y.id)
      (hc : y.ty.isArray || y.ty.isClass) (h : NestedIn objs y z) : NestedIn objs x z

/-- Nesting ends in a container: if `b` is not of class or array type, the only
object nested within it is itself. -/
theorem NestedIn.eq_of_not_container {objs : List Object} {a b : Object}
    (hb : !(b.ty.isArray || b.ty.isClass) = true) (h : NestedIn objs a b) : a = b := by
  induction h with
  | refl => rfl
  | step o ho hox hn hc h ih =>
    rw [ih hb] at hc
    simp [hc] at hb

/-! ## Class hierarchies ([class.derived], [class.lookup]) -/

/-- A base class edge: `base` is a direct base of `derived`; `virtual` if it is
a virtual base. -/
structure BaseEdge where
  /-- The derived class. -/
  derived : EntityId
  /-- The base class. -/
  base : EntityId
  /-- Virtual base. -/
  virtual : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A class hierarchy given as a list of direct-base edges together with a
depth function that decreases along edges (so the hierarchy is acyclic). -/
structure ClassHierarchy where
  /-- Direct base class edges. -/
  edges : List BaseEdge
  /-- Depth of a class: strictly greater than that of each of its bases. -/
  depth : EntityId → Nat
  /-- Depth decreases along every edge. -/
  depth_lt : ∀ e ∈ edges, depth e.base < depth e.derived

/-- A hierarchy with no edges: no class has a base. -/
def ClassHierarchy.empty : ClassHierarchy where
  edges := []
  depth := fun _ => 0
  depth_lt := by simp

/-- Build a hierarchy from edges and a depth assignment; the `depth_lt` proof is
discharged over the finite edge list. -/
def ClassHierarchy.mk' (edges : List BaseEdge) (depth : EntityId → Nat)
    (h : edges.all (fun e => depth e.base < depth e.derived) = true) : ClassHierarchy where
  edges := edges
  depth := depth
  depth_lt := by
    intro e he
    have := (List.all_eq_true.mp h) e he
    simpa using this

namespace ClassHierarchy

/-- Direct bases of `a`. -/
def directBases (h : ClassHierarchy) (a : EntityId) : List EntityId :=
  (h.edges.filter fun e => e.derived == a).map (·.base)

/-- Every direct base is given by an edge. -/
theorem mem_directBases {h : ClassHierarchy} {a b : EntityId}
    (hb : b ∈ h.directBases a) : ∃ e ∈ h.edges, e.derived = a ∧ e.base = b := by
  simp only [directBases, List.mem_map, List.mem_filter] at hb
  obtain ⟨e, ⟨he, h₁⟩, h₂⟩ := hb
  exact ⟨e, he, by simpa using h₁, h₂⟩

/-- Every edge contributes its base to the direct bases of its derived class. -/
theorem mem_directBases_of_edge {h : ClassHierarchy} {e : BaseEdge} (he : e ∈ h.edges) :
    e.base ∈ h.directBases e.derived := by
  simp only [directBases, List.mem_map, List.mem_filter]
  exact ⟨e, ⟨he, beq_self_eq_true e.derived⟩, rfl⟩

end ClassHierarchy

/-- `IsBaseOf h a b`: `b` is a base class of `a` ([class.derived]/2). -/
inductive IsBaseOf (h : ClassHierarchy) : EntityId → EntityId → Prop where
  /-- A direct base. -/
  | direct (e : BaseEdge) (he : e ∈ h.edges) : IsBaseOf h e.derived e.base
  /-- Transitivity. -/
  | trans {a b c : EntityId} : IsBaseOf h a b → IsBaseOf h b c → IsBaseOf h a c

/-- Base classes are strictly shallower than the derived class. -/
theorem IsBaseOf.depth_lt {h : ClassHierarchy} {a b : EntityId} (hb : IsBaseOf h a b) :
    h.depth b < h.depth a := by
  induction hb with
  | direct e he => exact h.depth_lt e he
  | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₂ ih₁

/-- A base class is a direct base of `a`, or reached from one. -/
theorem IsBaseOf.exists_direct {h : ClassHierarchy} {a b : EntityId} (hb : IsBaseOf h a b) :
    ∃ d, d ∈ h.directBases a ∧ (d = b ∨ IsBaseOf h d b) := by
  induction hb with
  | direct e he =>
    exact ⟨e.base, ClassHierarchy.mem_directBases_of_edge he, Or.inl rfl⟩
  | trans h₁ h₂ ih₁ _ =>
    obtain ⟨d, hd, hdb⟩ := ih₁
    exact ⟨d, hd, Or.inr (hdb.elim (fun h => h ▸ h₂) (fun h => IsBaseOf.trans h h₂))⟩

/-- Strong induction on natural numbers. -/
theorem Nat.strongRec {p : Nat → Prop} (h : ∀ n, (∀ m, m < n → p m) → p n) (n : Nat) : p n :=
  h n (fun m _ => Nat.strongRec h m)
  termination_by n

/-- One step of the reachability iteration: the direct bases of `a`, together
with what `f` assigns to each of them. -/
def baseStep (h : ClassHierarchy) (f : EntityId → List EntityId) (a : EntityId) : List EntityId :=
  (h.edges.filter fun e => e.derived == a).flatMap (fun e => e.base :: f e.base)

theorem mem_baseStep {h : ClassHierarchy} {f : EntityId → List EntityId} {a b : EntityId} :
    b ∈ baseStep h f a ↔ ∃ e ∈ h.edges, e.derived = a ∧ (b = e.base ∨ b ∈ f e.base) := by
  simp only [baseStep, List.mem_flatMap, List.mem_filter, List.mem_cons, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, hd⟩, hb⟩
    exact ⟨e, he, hd, hb⟩
  · rintro ⟨e, he, hd, hb⟩
    exact ⟨e, ⟨he, hd⟩, hb⟩

theorem baseStep_mono {h : ClassHierarchy} {f g : EntityId → List EntityId}
    (hfg : ∀ x b, b ∈ f x → b ∈ g x) (a : EntityId) :
    ∀ b ∈ baseStep h f a, b ∈ baseStep h g a := by
  intro b hb
  obtain ⟨e, he, hd, hb⟩ := mem_baseStep.mp hb
  exact mem_baseStep.mpr ⟨e, he, hd, hb.imp id (fun hb' => hfg e.base b hb')⟩

/-- Iterating `baseStep` `n` times from the empty family. -/
def bases (h : ClassHierarchy) : Nat → EntityId → List EntityId
  | 0, _ => []
  | n + 1, a => baseStep h (bases h n) a

theorem bases_succ (h : ClassHierarchy) (n : Nat) (a : EntityId) :
    bases h (n + 1) a = baseStep h (bases h n) a := rfl

/-- More iterations find more base classes. -/
theorem bases_succ_mono (h : ClassHierarchy) (n : Nat) (a : EntityId) :
    ∀ b ∈ bases h n a, b ∈ bases h (n + 1) a := by
  induction n generalizing a with
  | zero => intro b hb; simp [bases] at hb
  | succ n ih =>
    intro b hb
    rw [bases_succ] at hb ⊢
    exact baseStep_mono (fun x b hb' => ih x b hb') a b hb

theorem bases_mono {h : ClassHierarchy} {n m : Nat} (hnm : n ≤ m) (a : EntityId) :
    ∀ b ∈ bases h n a, b ∈ bases h m a := by
  induction hnm with
  | refl => exact fun b hb => hb
  | step _ ih => exact fun b hb => bases_succ_mono h _ a b (ih b hb)

/-- Everything found by the iteration is a base class. -/
theorem bases_sound (h : ClassHierarchy) (n : Nat) (a : EntityId) :
    ∀ b ∈ bases h n a, IsBaseOf h a b := by
  induction n generalizing a with
  | zero => intro b hb; simp [bases] at hb
  | succ n ih =>
    intro b hb
    rw [bases_succ] at hb
    obtain ⟨e, he, hd, hb⟩ := mem_baseStep.mp hb
    rcases hb with rfl | hb
    · rw [← hd]; exact IsBaseOf.direct e he
    · rw [← hd]; exact IsBaseOf.trans (IsBaseOf.direct e he) (ih e.base b hb)

/-- What the iteration finds for a direct base is found for the derived class
one step later. -/
theorem directBases_incl (h : ClassHierarchy) (n : Nat) {a d : EntityId}
    (hd : d ∈ h.directBases a) : ∀ b ∈ bases h n d, b ∈ bases h (n + 1) a := by
  intro b hb
  obtain ⟨e, he, hda, hde⟩ := ClassHierarchy.mem_directBases hd
  rw [bases_succ]
  rw [← hde] at hb
  exact mem_baseStep.mpr ⟨e, he, hda, Or.inr hb⟩

/-- A direct base is a base class. -/
theorem directBases_isBaseOf {h : ClassHierarchy} {a b : EntityId}
    (hb : b ∈ h.directBases a) : IsBaseOf h a b := by
  obtain ⟨e, he, h₁, h₂⟩ := ClassHierarchy.mem_directBases hb
  rw [← h₁, ← h₂]
  exact IsBaseOf.direct e he

/-- A direct base of `a` is found in the first iteration. -/
theorem directBases_base (h : ClassHierarchy) (n : Nat) {a d : EntityId}
    (hd : d ∈ h.directBases a) : d ∈ bases h (n + 1) a := by
  obtain ⟨e, he, hda, hde⟩ := ClassHierarchy.mem_directBases hd
  rw [bases_succ, ← hde]
  exact mem_baseStep.mpr ⟨e, he, hda, Or.inl rfl⟩

/-- Every base class of `a` is found within `depth a + 1` iterations. -/
theorem bases_complete (h : ClassHierarchy) (n : Nat) : ∀ a : EntityId, h.depth a ≤ n →
    ∀ b, IsBaseOf h a b → b ∈ bases h n a := by
  induction n using Nat.strongRec with
  | _ =>
    rename_i ih
    intro a ha b hb
    rename_i n
    obtain ⟨d, hd, hdb⟩ := hb.exists_direct
    have hlt : h.depth d < h.depth a := IsBaseOf.depth_lt (directBases_isBaseOf hd)
    rcases hdb with rfl | hmem
    · have h1 : 1 ≤ n := by omega
      exact bases_mono h1 a d (directBases_base h 0 hd)
    · have key : b ∈ bases h (h.depth d) d :=
        ih (h.depth d) (by omega) d (Nat.le_refl _) b hmem
      have hstep : h.depth d + 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [bases_succ]
      have hdm : h.depth d ≤ m := by omega
      exact directBases_incl h m hd b (bases_mono hdm d b key)

/-- `b` is a base class of `a`, as a decidable test. -/
def isBaseOf (h : ClassHierarchy) (a b : EntityId) : Bool :=
  decide (b ∈ bases h (h.depth a + 1) a)

theorem isBaseOf_iff (h : ClassHierarchy) (a b : EntityId) :
    isBaseOf h a b = true ↔ IsBaseOf h a b := by
  simp only [isBaseOf, decide_eq_true_eq]
  constructor
  · intro hb; exact bases_sound h _ a b hb
  · intro hb; exact bases_complete h _ a (Nat.le_succ _) b hb

/-- `b` is `a` itself or a base class of `a`. -/
def isBaseOrSelf (h : ClassHierarchy) (a b : EntityId) : Bool :=
  a == b || isBaseOf h a b

theorem isBaseOrSelf_iff (h : ClassHierarchy) (a b : EntityId) :
    isBaseOrSelf h a b = true ↔ a = b ∨ IsBaseOf h a b := by
  simp only [isBaseOrSelf, Bool.or_eq_true, beq_iff_eq, isBaseOf_iff]

/-- `b` is a *virtual base class* of `a`: some virtual edge leads to `b` from
`a` or from one of its base classes. -/
def isVirtualBaseOf (h : ClassHierarchy) (a b : EntityId) : Bool :=
  h.edges.any fun e =>
    e.virtual && e.base == b && (e.derived == a || isBaseOf h a e.derived)

/-- The classes that are a base of either `a` or `b`: used for multiple
inheritance, where a pointer to member of `D` can be converted to a pointer
to member of a class containing the member. -/
def isBaseOfEither (h : ClassHierarchy) (a b c : EntityId) : Bool :=
  isBaseOf h a c || isBaseOf h b c

/-- The abstract program state: the objects that exist, the regions of storage
that have been released, and the class hierarchy. -/
structure State where
  /-- Objects that currently exist. -/
  objects : List Object
  /-- Storage that has been released by a deallocation ([basic.stc.dynamic.deallocation]). -/
  freed : List Region
  /-- The class hierarchy ([class.derived]) of the program. -/
  hierarchy : ClassHierarchy

instance : Inhabited State := ⟨⟨[], [], ClassHierarchy.empty⟩⟩

end CppStd.Ub.Part01

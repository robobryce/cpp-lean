import CppStd.Expressions.Part03.DynamicCast

/-!
# [expr.dynamic.cast] Casts during construction and destruction

The note under [expr.dynamic.cast]/1 refers to [class.cdtor]/4: when
`dynamic_cast<T>(v)` is used on an object under construction or destruction
(or on a subobject of it), the object under construction or destruction is
treated as the most derived object; `v` is treated as if it had its dynamic
type only within that object.
-/

namespace CppStd.Expressions.Part03

/-- Whether an object is under construction or destruction and, if so, which
subobject of the most derived object it is ([class.cdtor]/4). -/
inductive CtorPhase where
  /-- No enclosing object under construction or destruction is taken into
  account. -/
  | none
  /-- The subobject at path `p` is under construction. -/
  | constructing (p : ClassGraph.SubobjectPath)
  /-- The subobject at path `p` is being destroyed. -/
  | destroying (p : ClassGraph.SubobjectPath)
  deriving Repr, DecidableEq, Inhabited

/-- The phase's subobject, if any. -/
def CtorPhase.path? : CtorPhase → Option ClassGraph.SubobjectPath
  | .none => Option.none
  | .constructing p | .destroying p => some p

/-- [class.cdtor]/4: the facts seen by the runtime check while `p` is under
construction or destruction. If the subobject `v` points or refers to lies
within `p`, the object at `p` is the most derived object and the subobject
is identified by its path from there; otherwise the real facts apply. -/
def DynFacts.effective (f : DynFacts) (ph : CtorPhase) : DynFacts :=
  match ph with
  | .none => f
  | .constructing p | .destroying p =>
    if isPrefix p f.path then ⟨(ClassGraph.pathClass? p).getD f.mostDerived, f.path.drop p.length⟩
    else f

/-- Outside construction and destruction the real facts apply. -/
theorem DynFacts.effective_none (f : DynFacts) : f.effective .none = f := rfl

/-- While the subobject `p` is under construction and `v` points or refers
inside it, the object at `p` is the most derived object. -/
theorem DynFacts.effective_constructing (f : DynFacts) (p : ClassGraph.SubobjectPath)
    (hp : isPrefix p f.path = true) :
    f.effective (.constructing p) = ⟨(ClassGraph.pathClass? p).getD f.mostDerived, f.path.drop p.length⟩ := by
  simp only [DynFacts.effective, hp, reduceIte]

/-- While the subobject `p` is being destroyed and `v` points or refers
inside it, the object at `p` is the most derived object. -/
theorem DynFacts.effective_destroying (f : DynFacts) (p : ClassGraph.SubobjectPath)
    (hp : isPrefix p f.path = true) :
    f.effective (.destroying p) = ⟨(ClassGraph.pathClass? p).getD f.mostDerived, f.path.drop p.length⟩ := by
  simp only [DynFacts.effective, hp, reduceIte]

/-- If `v` points or refers outside `p`, the real facts apply. -/
theorem DynFacts.effective_outside (f : DynFacts) (p : ClassGraph.SubobjectPath)
    (hp : isPrefix p f.path = false) (ph : CtorPhase) (h : ph = .constructing p ∨ ph = .destroying p) :
    f.effective ph = f := by
  cases h with
  | inl h => rw [h]; simp only [DynFacts.effective, hp, Bool.false_eq_true, if_false]
  | inr h => rw [h]; simp only [DynFacts.effective, hp, Bool.false_eq_true, if_false]

/-- The subobject `v` points or refers to is the same object in both views:
its absolute path is the path of the object under construction followed by
the relative path seen by the runtime check. -/
theorem DynFacts.effective_path (f : DynFacts) (p : ClassGraph.SubobjectPath) (hp : isPrefix p f.path = true) :
    p ++ (f.effective (.constructing p)).path = f.path := by
  rw [f.effective_constructing p hp]
  obtain ⟨t, ht⟩ := (isPrefix_iff p f.path).mp hp
  rw [← ht]
  simp only [List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]

/-- [class.cdtor]/4: a downcast from the object under construction or
destruction to a class `c` that is not a subobject of it fails the runtime
check, even if the most derived object has such a subobject. -/
theorem runtimeCheck_noSubobject (g : ClassGraph) (md : EntityId) (p : ClassGraph.SubobjectPath) (c : EntityId)
    (h : ∀ q ∈ g.subobjects md, ClassGraph.pathClass? q ≠ some c) :
    runtimeCheck g md p c = none := by
  have h1 : g.derivedFrom md p c = [] := by
    simp only [ClassGraph.derivedFrom, List.filter_eq_nil_iff]
    intro q hq
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact fun hq' => h q hq hq'.2
  have h2 : ((g.subobjects md).filter fun q => ClassGraph.pathClass? q == some c) = [] := by
    simp only [List.filter_eq_nil_iff]
    intro q hq
    simp only [beq_iff_eq]
    exact h q hq
  simp only [runtimeCheck, ClassGraph.rule1, h1, ClassGraph.rule2]
  split <;> simp [h2]

/-- [class.cdtor]/4: under construction or destruction of `p`, a cast of
`v` to a class not contained in `p` fails the runtime check. -/
theorem runtimeCheck_effective_fails (g : ClassGraph) (f : DynFacts) (p : ClassGraph.SubobjectPath)
    (hp : isPrefix p f.path = true) (c : EntityId)
    (h : ∀ q ∈ g.subobjects ((ClassGraph.pathClass? p).getD f.mostDerived),
      ClassGraph.pathClass? q ≠ some c) :
    runtimeCheck g (f.effective (.constructing p)).mostDerived (f.effective (.constructing p)).path c = none := by
  rw [f.effective_constructing p hp]
  exact runtimeCheck_noSubobject g _ _ c h

/-- Destruction behaves as construction. -/
theorem runtimeCheck_effective_fails_dtor (g : ClassGraph) (f : DynFacts) (p : ClassGraph.SubobjectPath)
    (hp : isPrefix p f.path = true) (c : EntityId)
    (h : ∀ q ∈ g.subobjects ((ClassGraph.pathClass? p).getD f.mostDerived),
      ClassGraph.pathClass? q ≠ some c) :
    runtimeCheck g (f.effective (.destroying p)).mostDerived (f.effective (.destroying p)).path c = none := by
  rw [f.effective_destroying p hp]
  exact runtimeCheck_noSubobject g _ _ c h

/-! ## Example -/

/-- `B` (2) is a polymorphic base of `X` (1); `Y` (3) derives from `X` and
from `C` (4). -/
def CtorGraph : ClassGraph where
  classList := [cls 1, cls 2, cls 3, cls 4]
  info := fun c =>
    match c.id with
    | 1 => { bases := [⟨cls 2, .publ, false⟩], polymorphic := true }
    | 2 => { polymorphic := true }
    | 3 => { bases := [⟨cls 1, .publ, false⟩, ⟨cls 4, .publ, false⟩], polymorphic := true }
    | _ => {}

/-- A most derived `Y` object (class 3) whose `B` subobject is at path
`[3, 1, 2]`. -/
def ctorFacts : DynFacts := ⟨cls 3, [cls 3, cls 1, cls 2]⟩

/- Outside construction, `dynamic_cast<C*>(v)` on the `B` subobject of a
`Y` object finds the `C` subobject `[3, 4]` ([expr.dynamic.cast]/9, second
bullet). -/
#guard runtimeCheck CtorGraph ctorFacts.mostDerived ctorFacts.path (cls 4) == some [cls 3, cls 4]

/- While the `X` subobject `[3, 1]` is under construction the same cast
fails: the object under construction has no `C` subobject. -/
#guard (runtimeCheck CtorGraph (ctorFacts.effective (.constructing [cls 3, cls 1])).mostDerived
  (ctorFacts.effective (.constructing [cls 3, cls 1])).path (cls 4)).isNone

/- The effective facts while `[3, 1]` is under construction. -/
#guard (ctorFacts.effective (.constructing [cls 3, cls 1])).mostDerived == cls 1
#guard (ctorFacts.effective (.constructing [cls 3, cls 1])).path == [cls 2]
#guard (ctorFacts.effective (.destroying [cls 3, cls 4])).path == ctorFacts.path
#guard (ctorFacts.effective (.destroying [cls 3, cls 4])).mostDerived == cls 3

/-- The cast fails by the general theorem: `X` has no `C` subobject. -/
example : runtimeCheck CtorGraph (ctorFacts.effective (.constructing [cls 3, cls 1])).mostDerived
    (ctorFacts.effective (.constructing [cls 3, cls 1])).path (cls 4) = none := by
  have hsub : CtorGraph.subobjects (cls 1) = [[cls 1], [cls 1, cls 2]] := by decide
  refine runtimeCheck_effective_fails CtorGraph ctorFacts _ (by decide) (cls 4) ?_
  simp only [ClassGraph.pathClass?, CtorPhase.path?, Option.get!_some, Option.getD_some, hsub]
  decide

end CppStd.Expressions.Part03

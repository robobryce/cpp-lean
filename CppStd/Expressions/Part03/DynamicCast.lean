import CppStd.Expressions.Part03.PostIncr

/-!
# [expr.dynamic.cast] Dynamic cast
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard rules.find? "dynamic-cast-expression" == some ⟨"dynamic-cast-expression", "expr.dynamic.cast",
  [[.t "dynamic_cast", .t "<", .nt "type-id", .t ">", .t "(", .nt "expression", .t ")"]]⟩

/-! The target type `T` of a `dynamic_cast` ([expr.dynamic.cast]/1): a pointer
or reference to a complete class type, or pointer to `cv void`. -/
inductive DynCastTarget where
  /-- Pointer to `cv C`. -/
  | ptr (cv : CV) (c : EntityId)
  /-- Pointer to `cv void`. -/
  | ptrVoid (cv : CV)
  /-- Lvalue reference to `cv C`. -/
  | lvalRef (cv : CV) (c : EntityId)
  /-- Rvalue reference to `cv C`. -/
  | rvalRef (cv : CV) (c : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- The class to which the target points or refers, if any ([expr.dynamic.cast]/9). -/
def DynCastTarget.class? : DynCastTarget → Option EntityId
  | .ptr _ c | .lvalRef _ c | .rvalRef _ c => some c
  | .ptrVoid _ => none

/-- The target cv-qualification. -/
def DynCastTarget.cv : DynCastTarget → CV
  | .ptr cv _ | .ptrVoid cv | .lvalRef cv _ | .rvalRef cv _ => cv

/-- Why a `dynamic_cast` is ill-formed. -/
inductive DynCastError where
  /-- `T` is not a pointer or reference to a complete class type, nor
  pointer to `cv void`. -/
  | badTarget
  /-- `T` names an incomplete class. -/
  | incompleteTargetClass
  /-- The cast casts away constness ([expr.const.cast]). -/
  | castsAwayConstness
  /-- `T` is a pointer type but `v` is not a prvalue of pointer to complete
  class type; or `T` is a reference type and `v` is not of the required
  category / of complete class type. -/
  | badOperand
  /-- Upcast ([expr.dynamic.cast]/5): `B` is an inaccessible or ambiguous
  base class of `D`. -/
  | inaccessibleOrAmbiguousBase (B D : EntityId)
  /-- Downcast or cross-cast ([expr.dynamic.cast]/6): `v` is not a pointer to
  or glvalue of a polymorphic type. -/
  | notPolymorphic
  deriving Repr, DecidableEq, Inhabited

/-- The operand `v` of a `dynamic_cast`, with its value category and static
class type available. -/
structure DynOperand where
  /-- The expression `v`. -/
  expr : Expr
  /-- The static type of `v` is pointer to `cv U` (then `pointer = true` and
  `staticClass = some U`) or `cv U` (a glvalue). -/
  pointer : Bool
  staticClass : Option EntityId
  /-- `v` is a null pointer value (only meaningful for a pointer operand). -/
  isNull : Bool
  deriving Inhabited

/-- [expr.dynamic.cast]/2: the value category of the result. -/
def DynCastTarget.resultCategory : DynCastTarget → ValueCategory
  | .ptr _ _ | .ptrVoid _ => .prvalue
  | .lvalRef _ _ => .lvalue
  | .rvalRef _ _ => .xvalue

/-- The type of the result. -/
def DynCastTarget.resultType : DynCastTarget → QualType
  | .ptr cv c => .mk cv (.pointer (.mk {} (.class_ c)))
  | .ptrVoid cv => .mk cv (.pointer (.mk {} (.fundamental .void)))
  | .lvalRef cv c => .mk {} (.reference .lvalue (.mk cv (.class_ c)))
  | .rvalRef cv c => .mk {} (.reference .rvalue (.mk cv (.class_ c)))

/-- Pointwise "no less cv-qualified", as a decision procedure. -/
def CVList.LEB (a b : List CV) : Bool := (a.zip b).all fun p => p.1 ≤ p.2

theorem CVList.LEB_iff (a b : List CV) : CVList.LEB a b = true ↔ CVList.LE a b := by
  induction a generalizing b with
  | nil => simp [CVList.LEB, CVList.LE]
  | cons x xs ih =>
    cases b with
    | nil => simp [CVList.LEB, CVList.LE]
    | cons y ys =>
      rw [CVList.LEB, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hxy, h⟩ i u v hu hv
        match i, hu, hv with
        | 0, rfl, rfl => exact hxy
        | i + 1, hu, hv =>
          rw [List.getElem?_cons_succ] at hu hv
          have h' : CVList.LEB xs ys = true := h
          exact (ih ys).mp h' i u v hu hv
      · intro h
        have h' : CVList.LEB xs ys = true := (ih ys).mpr fun i u v hu hv =>
          h (i + 1) u v (by rw [List.getElem?_cons_succ]; exact hu) (by rw [List.getElem?_cons_succ]; exact hv)
        exact ⟨h 0 x y rfl rfl, h'⟩

/-- Negation form of `LEB_iff`. -/
theorem CVList.not_LE_iff (a b : List CV) : ¬ CVList.LE a b ↔ CVList.LEB a b = false := by
  rw [← CVList.LEB_iff a b]
  simp only [Bool.not_eq_true]

/-- Negation form of `beqQualType`, given that it decides equality. -/
theorem not_beqQualType (T1 T2 : QualType) (hb : beqQualType T1 T2 = true ↔ T1 = T2) :
    ¬ (T1 = T2) ↔ beqQualType T1 T2 = false := by
  rw [← hb]
  simp only [Bool.not_eq_true]

/-- Boolean decision of "casts away constness". -/
def castsAwayConstnessB (T1 T2 : QualType) : Bool :=
  !beqQualType T1 T2 && ((qualLevels T1).length == (qualLevels T2).length) && !CVList.LEB (qualCVs T1) (qualCVs T2)

/-- The boolean decision agrees with [expr.const.cast]/6, given that
`beqQualType` decides type equality (see `Common.lean`). -/
theorem castsAwayConstnessB_iff (T1 T2 : QualType) (hb : beqQualType T1 T2 = true ↔ T1 = T2) :
    castsAwayConstnessB T1 T2 = true ↔ CastsAwayConstness T1 T2 := by
  rw [castsAwayConstness_iff]
  simp [castsAwayConstnessB, Bool.and_eq_true, beq_iff_eq, and_assoc, ← not_beqQualType T1 T2 hb,
    ← CVList.not_LE_iff]

/-- [expr.dynamic.cast]/2: the operand requirements for each target form. -/
def DynOperand.operandOk (T : DynCastTarget) (v : DynOperand) : Bool :=
  match T with
  | .ptr _ _ | .ptrVoid _ => v.pointer && v.staticClass.isSome
  | .lvalRef _ _ => !v.pointer && v.staticClass.isSome && v.expr.isLvalue
  | .rvalRef _ _ => !v.pointer && v.staticClass.isSome && v.expr.isGlvalue

/-- The upcast case of [expr.dynamic.cast]/5: `T` points or refers to `B`,
`v` has type `cv2 D` (or pointer to it), and `B` is a base class of `D`; the
program is ill-formed if `B` is an inaccessible or ambiguous base of `D`. -/
def upcastCheck (E : Env) (c d : EntityId) : Except DynCastError Unit :=
  if E.graph.isAccessibleBase c d && !E.graph.isAmbiguousBase c d then return ()
  else throw (.inaccessibleOrAmbiguousBase c d)

/-- [expr.dynamic.cast]/1–2, /5, /6: well-formedness of `dynamic_cast<T>(v)`. -/
def checkDynamicCast (E : Env) (T : DynCastTarget) (v : DynOperand) : Except DynCastError Unit :=
  if castsAwayConstnessB v.expr.ty T.resultType then throw .castsAwayConstness
  else
    if !(T.class?.all E.graph.isComplete) then throw .incompleteTargetClass
    else if !(v.operandOk T) then throw .badOperand
    else
      match v.staticClass, T.class? with
      | some d, some c =>
        if d == c then return ()
        else if E.graph.isBase c d then upcastCheck E c d
        else if E.graph.isPolymorphic d then return ()
        else throw .notPolymorphic
      | _, _ => return ()

/-- The check never fails for a well-formed upcast to an unambiguous
accessible base. -/
theorem checkDynamicCast_upcast (E : Env) (cv : CV) (c d : EntityId)
    (hc : E.graph.isComplete c = true) (hacc : E.graph.isAccessibleBase c d = true)
    (hun : E.graph.isAmbiguousBase c d = false) (hb : E.graph.isBase c d = true)
    (hnc : castsAwayConstnessB (.mk {} (.pointer (.mk {} (.class_ d)))) (DynCastTarget.ptr cv c).resultType = false)
    (v : DynOperand) (hv : v.operandOk (DynCastTarget.ptr cv c) = true) (hd : v.staticClass = some d)
    (ht : v.expr.ty = .mk {} (.pointer (.mk {} (.class_ d)))) :
    checkDynamicCast E (DynCastTarget.ptr cv c) v = Except.ok () := by
  rw [checkDynamicCast, ht, hnc, DynCastTarget.class?,
    show Option.all E.graph.isComplete (some c) = E.graph.isComplete c from rfl, hc, hv, hd]
  simp only [Bool.not_true, if_false, if_true, Option.some.injEq, reduceIte]
  cases h : d == c with
  | true => simp [h]; rfl
  | false =>
    simp only [h, if_false, hb, if_true, upcastCheck, hacc, hun, if_true]
    rfl

/-- The runtime facts needed by the runtime check ([expr.dynamic.cast]/8–9):
the most derived object's class and the subobject of it that `v` points or
refers to. -/
structure DynFacts where
  /-- The class of the most derived object. -/
  mostDerived : EntityId
  /-- The path, within the most derived object, of the subobject `v` points
  or refers to. -/
  path : ClassGraph.SubobjectPath
  deriving Inhabited

/-- The outcome of a `dynamic_cast` ([expr.dynamic.cast]/10). -/
inductive DynOutcome where
  /-- The result points or refers to the subobject `q`. -/
  | ok (q : ClassGraph.SubobjectPath)
  /-- The operand is a null pointer value: the result is a null pointer
  ([expr.dynamic.cast]/7). -/
  | nullPointer
  /-- The runtime check failed for a pointer target: the result is the null
  pointer value of the required result type. -/
  | failedPointer
  /-- The runtime check failed for a reference target: `std::bad_cast` is
  thrown. -/
  | throwsBadCast
  /-- Undefined behavior ([expr.dynamic.cast]/8): `v` does not point or refer
  to an object within its lifetime similar to its static type. -/
  | undefined
  deriving Repr, DecidableEq, Inhabited

/-- `p` is a prefix of `q`, as a decision procedure for `IsPrefix`. -/
def isPrefix : List EntityId → List EntityId → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

theorem isPrefix_iff (p q : List EntityId) : isPrefix p q = true ↔ p.IsPrefix q := by
  induction p generalizing q with
  | nil => simp [isPrefix]
  | cons a as ih =>
    cases q with
    | nil => simp [isPrefix]
    | cons b bs =>
      rw [isPrefix, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨rfl, h⟩
        obtain ⟨t, ht⟩ := (ih bs).mp h
        exact ⟨t, by simp [ht]⟩
      · rintro ⟨t, ht⟩
        injection ht with h1 h2
        subst h1
        subst h2
        exact ⟨rfl, (ih (as ++ t)).mpr ⟨t, rfl⟩⟩

/-- Paths of the subobjects of the most derived object that have class `c`
and contain the subobject `p` (the `C` objects derived from the subobject
`v` points or refers to, [expr.dynamic.cast]/9). -/
def ClassGraph.derivedFrom (g : ClassGraph) (md : EntityId) (p : ClassGraph.SubobjectPath) (c : EntityId) :
    List ClassGraph.SubobjectPath :=
  (g.subobjects md).filter fun q => isPrefix q p && pathClass? q == some c

/-- Paths of the subobjects of the most derived object that have class `c`
and properly extend the subobject `p` (the `c` base subobjects of the object
`v` points or refers to; an upcast yields a unique one). -/
def ClassGraph.baseSubobjects (g : ClassGraph) (md : EntityId) (p : ClassGraph.SubobjectPath) (c : EntityId) :
    List ClassGraph.SubobjectPath :=
  (g.subobjects md).filter fun q => isPrefix p q && p.length < q.length && pathClass? q == some c

/-- [expr.dynamic.cast]/9 first bullet: `v` points (refers) to a public base
class subobject of a `C` object, and only one object of type `C` is derived
from the subobject pointed (referred) to by `v`: the result is that `C`
object. -/
def ClassGraph.rule1 (g : ClassGraph) (md : EntityId) (p : ClassGraph.SubobjectPath) (c : EntityId) :
    Option ClassGraph.SubobjectPath :=
  match g.derivedFrom md p c with
  | [q] => if g.publicReachable md q p then some q else none
  | _ => none

/-- [expr.dynamic.cast]/9 second bullet: `v` points (refers) to a public
base class subobject of the most derived object, and the type of the most
derived object has a base class of type `C` that is unambiguous and public:
the result is that `C` subobject. -/
def ClassGraph.rule2 (g : ClassGraph) (md : EntityId) (p : ClassGraph.SubobjectPath) (c : EntityId) :
    Option ClassGraph.SubobjectPath :=
  if g.publicReachable md [md] p then
    match (g.subobjects md).filter fun q => pathClass? q == some c with
    | [q] => if g.publicReachable md [md] q then some q else none
    | _ => none
  else none

/-- [expr.dynamic.cast]/9: the runtime check. -/
def runtimeCheck (g : ClassGraph) (md : EntityId) (p : ClassGraph.SubobjectPath) (c : EntityId) :
    Option ClassGraph.SubobjectPath :=
  match g.rule1 md p c with
  | some q => some q
  | none => g.rule2 md p c

/-- The upcast result: the unique subobject of class `c` extending `p`. -/
def upcastPath (g : ClassGraph) (md : EntityId) (p : ClassGraph.SubobjectPath) (c : EntityId) :
    ClassGraph.SubobjectPath :=
  match g.baseSubobjects md p c with
  | [q] => q
  | _ => p

/-- [expr.dynamic.cast]/5, /7, /8, /9, /10: the result of `dynamic_cast<T>(v)`
at run time. A null pointer operand gives a null pointer; `T = cv void*`
gives a pointer to the most derived object; an upcast needs no runtime
check and yields the base subobject; otherwise the runtime check decides,
and a failed check gives the null pointer for a pointer target and throws
`std::bad_cast` for a reference target. -/
def dynCastResult (g : ClassGraph) (T : DynCastTarget) (v : DynOperand) (f : DynFacts) : DynOutcome :=
  match T with
  | .ptrVoid _ => if v.isNull then .nullPointer else .ok [f.mostDerived]
  | .ptr _ c | .lvalRef _ c | .rvalRef _ c =>
    if v.pointer && v.isNull then .nullPointer
    else if v.staticClass == some c then .ok f.path
    else if v.staticClass.isSome && g.isBase c v.staticClass.get! then
      .ok (upcastPath g f.mostDerived f.path c)
    else
      match runtimeCheck g f.mostDerived f.path c with
      | some q => .ok q
      | none => match T with
        | .ptr _ _ => .failedPointer
        | _ => .throwsBadCast

/-- A failed cast to pointer type yields the null pointer value of the result
type ([expr.dynamic.cast]/10). -/
theorem dynCastResult_failed_pointer (g : ClassGraph) (cv : CV) (c : EntityId) (v : DynOperand) (f : DynFacts)
    (hn : v.isNull = false) (hnc : v.staticClass ≠ some c)
    (hnb : ∀ d, v.staticClass = some d → !g.isBase c d = true)
    (hf : runtimeCheck g f.mostDerived f.path c = none) :
    dynCastResult g (.ptr cv c) v f = .failedPointer := by
  rw [dynCastResult]
  cases hs : v.staticClass with
  | none => simp [hn, hf, hs]
  | some d =>
    have hdc : d ≠ c := fun e => hnc (e ▸ hs)
    have hb : g.isBase c d = false := by simpa using hnb d hs
    simp [hn, hdc, hb, hf, hs]

/-- A null pointer operand gives a null pointer of the target type
([expr.dynamic.cast]/7). -/
theorem dynCastResult_null (g : ClassGraph) (cv : CV) (c : EntityId) (v : DynOperand) (f : DynFacts)
    (hn : v.isNull = true) (hp : v.pointer = true) : dynCastResult g (.ptr cv c) v f = .nullPointer := by
  simp [dynCastResult, hn, hp]

/-- A failed cast to reference type throws `std::bad_cast` ([expr.dynamic.cast]/10). -/
theorem dynCastResult_throws (g : ClassGraph) (cv : CV) (c : EntityId) (v : DynOperand) (f : DynFacts)
    (hp : v.pointer = false) (hnc : v.staticClass ≠ some c)
    (hnb : ∀ d, v.staticClass = some d → !g.isBase c d = true)
    (hf : runtimeCheck g f.mostDerived f.path c = none) :
    dynCastResult g (.lvalRef cv c) v f = .throwsBadCast := by
  rw [dynCastResult]
  cases hs : v.staticClass with
  | none => simp [hp, hf, hs]
  | some d =>
    have hdc : d ≠ c := fun e => hnc (e ▸ hs)
    have hb : g.isBase c d = false := by simpa using hnb d hs
    simp [hp, hdc, hb, hf, hs]

/-! ### The example of [expr.dynamic.cast]/5 and cross-casts -/

/-! `struct A { virtual ~A(); }; struct B : A { ... }; struct C : A { ... };
struct D : B, C { ... };` -/
def dynGraph : ClassGraph where
  classList := [cls 1, cls 2, cls 3, cls 4]
  info := fun c =>
    match c.id with
    | 1 => { polymorphic := true }
    | 2 => { bases := [⟨cls 1, .publ, false⟩], polymorphic := true }
    | 3 => { bases := [⟨cls 1, .publ, false⟩], polymorphic := true }
    | 4 => { bases := [⟨cls 2, .publ, false⟩, ⟨cls 3, .publ, false⟩], polymorphic := true }
    | _ => {}

/-! `B` is a base of `D`; `A` is an ambiguous base of `D`. -/
#guard dynGraph.isBase (cls 2) (cls 4)
#guard dynGraph.isAmbiguousBase (cls 1) (cls 4)
#guard !dynGraph.isAmbiguousBase (cls 2) (cls 4)

/-! `dynamic_cast<B*>(dp)` is equivalent to `B* bp = dp;`: an upcast gives the
unique `B` subobject. -/
#guard dynCastResult dynGraph (.ptr {} (cls 2)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 4)))) .prvalue, true, some 4, false⟩
  ⟨4, [4]⟩ == DynOutcome.ok [4, 2]

/-! `dynamic_cast<A*>(pd)`: `A` is an ambiguous base of `D`, so the program
is ill-formed. -/
#guard err? (checkDynamicCast { graph := dynGraph, enumInfo := fun _ => {} } (.ptr {} (cls 1)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 4)))) .prvalue, true, some 4, false⟩) ==
  some (DynCastError.inaccessibleOrAmbiguousBase (cls 1) (cls 4))

/-! `dynamic_cast<D*>(pb)` where `pb` points to the `B` subobject of a `D`
object: the downcast succeeds by the first bullet of the runtime check. -/
#guard dynCastResult dynGraph (.ptr {} (cls 4)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 2)))) .prvalue, true, some 2, false⟩
  ⟨4, [4, 2]⟩ == DynOutcome.ok [4]

/-! The cross-cast `dynamic_cast<C*>(pa)` where `pa` points to the `A`
subobject of `B` in a `D` object: the second bullet gives the `C` subobject. -/
#guard dynCastResult dynGraph (.ptr {} (cls 3)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 1)))) .prvalue, true, some 1, false⟩
  ⟨4, [4, 2, 1]⟩ == DynOutcome.ok [4, 3]

/-! The cross-cast `dynamic_cast<B*>(pa)` from the same `A` subobject: the
first bullet gives the `B` object derived from it. -/
#guard dynCastResult dynGraph (.ptr {} (cls 2)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 1)))) .prvalue, true, some 1, false⟩
  ⟨4, [4, 2, 1]⟩ == DynOutcome.ok [4, 2]

/-! A failed downcast to pointer type yields a null pointer. -/
#guard dynCastResult dynGraph (.ptr {} (cls 4)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 2)))) .prvalue, true, some 2, false⟩
  ⟨2, [2]⟩ == DynOutcome.failedPointer

/-! A failed cast to reference type throws `std::bad_cast`. -/
#guard dynCastResult dynGraph (.lvalRef {} (cls 4)) ⟨Expr.ofType (.mk {} (.class_ 2)) .lvalue, false, some 2, false⟩
  ⟨2, [2]⟩ == DynOutcome.throwsBadCast

/-! A null pointer operand gives a null pointer of the target type. -/
#guard dynCastResult dynGraph (.ptr {} (cls 4)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 2)))) .prvalue, true, some 2, true⟩
  ⟨2, [2]⟩ == DynOutcome.nullPointer

/-! `dynamic_cast<void*>(pv)` gives a pointer to the most derived object. -/
#guard dynCastResult dynGraph (.ptrVoid {}) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 1)))) .prvalue, true, some 1, false⟩
  ⟨4, [4, 2, 1]⟩ == DynOutcome.ok [4]

/-- A graph with no polymorphic classes. -/
def plainGraph : ClassGraph where
  classList := [cls 1, cls 2]
  info := fun c => match c.id with
    | 2 => { bases := [⟨cls 1, .publ, false⟩] }
    | _ => {}

/-! `v` of non-polymorphic static type in a downcast: ill-formed. -/
#guard err? (checkDynamicCast { graph := plainGraph, enumInfo := fun _ => {} }
    (.ptr {} (cls 2)) ⟨Expr.ofType (.mk {} (.pointer (.mk {} (.class_ 1)))) .prvalue, true, some 1, false⟩) ==
  some DynCastError.notPolymorphic

end CppStd.Expressions.Part03

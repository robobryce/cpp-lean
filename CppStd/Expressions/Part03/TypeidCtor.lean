import CppStd.Expressions.Part03.Typeid
import CppStd.Expressions.Part03.DynamicCastCtor

/-!
# [expr.typeid] The `type_info` object's lifetime and casts during construction

The note in [expr.typeid]/1 (the lifetime of the `std::type_info` object
extends to the end of the program; whether its destructor is called is
unspecified) and the note under [expr.typeid]/10 pointing to [class.cdtor].
-/

namespace CppStd.Expressions.Part03

/-! ## The lifetime of the `std::type_info` object ([expr.typeid]/1) -/

/-- Storage durations ([basic.stc]): a `type_info` object has static storage
duration and lives until the end of the program. -/
inductive Lifetime where
  /-- Block storage duration. -/
  | block
  /-- Thread storage duration. -/
  | thread
  /-- Static storage duration: until the end of the program. -/
  | program
  deriving Repr, DecidableEq, Inhabited

instance : LE Lifetime where
  le a b := match a, b with
    | .block, _ => True
    | .thread, .thread | .thread, .program => True
    | .program, .program => True
    | _, _ => False

/-- The `std::type_info` object referred to by a `typeid` expression has a
lifetime that extends to the end of the program. -/
def typeInfoLifetime : Lifetime := .program

/-- The object denoted by `typeid(T)` is alive during any storage duration
of the program: its lifetime is the longest. -/
theorem typeInfo_outlives (d : Lifetime) : d ≤ typeInfoLifetime := by
  cases d with
  | block => trivial
  | thread => trivial
  | program => trivial

/-- Whether the destructor of the `std::type_info` object is called at the
end of the program: unspecified ([expr.typeid]/1). -/
def typeInfoDtorAtExit : BehaviorClass := .unspecified

/-- An implementation's choice at the end of the program. -/
inductive ProgramEnd where
  /-- The `type_info` objects are destroyed. -/
  | destroysTypeInfo
  /-- The `type_info` objects are not destroyed. -/
  | keepsTypeInfo
  deriving Repr, DecidableEq, Inhabited

/-- The behavior of a program end, as classified by the draft: unspecified. -/
def ProgramEnd.behavior : ProgramEnd → BehaviorClass := fun _ => .unspecified

/-- Both program ends are conforming instances of the unspecified behavior:
the draft fixes neither. -/
theorem ProgramEnd_both_unspecified :
    ProgramEnd.destroysTypeInfo.behavior = typeInfoDtorAtExit ∧
      ProgramEnd.keepsTypeInfo.behavior = typeInfoDtorAtExit := ⟨rfl, rfl⟩

/-- The represented type of an outcome, for the examples. -/
def TypeIdOutcome.infoType? : TypeIdOutcome → Option QualType
  | .info T => some T
  | _ => none

/-! ## `typeid` during construction and destruction -/

/-- [class.cdtor]/4: `typeid` of a polymorphic glvalue referring to an object
inside the subobject `p` under construction or destruction yields the class
of `p` (the object under construction or destruction is treated as the most
derived object), not the real most derived class. -/
def typeidResultDuring (E : Env) (o : TypeIdOperand) (isNullDeref : Bool) (f : DynFacts)
    (ph : CtorPhase) : TypeIdOutcome :=
  typeidResult E o isNullDeref (f.effective ph).mostDerived

/-- During construction of `p` containing the operand's object the result
represents the class of `p`. -/
theorem typeidResultDuring_constructing (E : Env) (e : Expr) (c : EntityId)
    (hg : e.isGlvalue = true) (ht : e.ty = .mk {} (.class_ c)) (hp : E.graph.isPolymorphic c = true)
    (f : DynFacts) (p : ClassGraph.SubobjectPath) (hpf : isPrefix p f.path = true) :
    typeidResultDuring E (.expr e) false f (.constructing p) =
      .info (.mk {} (.class_ ((ClassGraph.pathClass? p).getD f.mostDerived))) := by
  rw [typeidResultDuring, f.effective_constructing p hpf]
  simp only [typeidResult, throwsBadTypeId, usesDynamicType, hg, ht, hp, CppType.classId?, QualType.ty]
  simp

/-- Outside the object under construction or destruction the usual rule
applies: the most derived class. -/
theorem typeidResultDuring_outside (E : Env) (e : Expr) (c : EntityId)
    (hg : e.isGlvalue = true) (ht : e.ty = .mk {} (.class_ c)) (hp : E.graph.isPolymorphic c = true)
    (f : DynFacts) (p : ClassGraph.SubobjectPath) (hpf : isPrefix p f.path = false) :
    typeidResultDuring E (.expr e) false f (.destroying p) =
      .info (.mk {} (.class_ f.mostDerived)) := by
  rw [typeidResultDuring, f.effective_outside p hpf (.destroying p) (Or.inr rfl)]
  simp only [typeidResult, throwsBadTypeId, usesDynamicType, hg, ht, hp, CppType.classId?, QualType.ty]
  simp

/- The example graph: while the `X` subobject `[3, 1]` of a `Y` object is
under construction, `typeid` of its `B` subobject names `X`, not `Y`. -/
#guard (typeidResultDuring { graph := CtorGraph, enumInfo := fun _ => { isScoped := false } }
    (.expr (Expr.ofType (.mk {} (CppType.class_ 2)) .lvalue)) false ctorFacts (.constructing [cls 3, cls 1])).infoType?.map (fun T => beqQualType T (.mk {} (CppType.class_ 1)))
  == some true

/- Outside construction the same expression names `Y`. -/
#guard (typeidResultDuring { graph := CtorGraph, enumInfo := fun _ => { isScoped := false } }
    (.expr (Expr.ofType (.mk {} (CppType.class_ 2)) .lvalue)) false ctorFacts .none).infoType?.map (fun T => beqQualType T (.mk {} (CppType.class_ 3)))
  == some true

end CppStd.Expressions.Part03

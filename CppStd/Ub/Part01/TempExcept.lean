import CppStd.Ub.Part01.Class

/-!
# Annex [ub.temp] and [ub.except]: undefined behavior in [temp] and [except]
-/

namespace CppStd.Ub.Part01

/-! ## [ub:temp.inst.inf.recursion] -/

/-- Template arguments of the example, by pointer depth: `0` is `int`, `n+1`
is "pointer to argument `n`". -/
def TArg := Nat

/-- The instantiations that the implicit instantiation of one template
specialization requires, as a relation on (encoded) template arguments. -/
def Requires := Nat → List Nat

/-- [ub:temp.inst.inf.recursion]/1: the result of an infinite recursion in
template instantiation is undefined. -/
def infiniteRecursion (r : Requires) (start : Nat) : Prop :=
  ∃ c : Nat → Nat, c 0 = start ∧ ∀ n, c (n + 1) ∈ r (c n)

/-- The example of [ub:temp.inst.inf.recursion]/2: instantiating `X<T>`
requires `X<T*>`, as the member `a` of type `X<T *>` is needed. -/
def xRequires : Requires := fun n => [n + 1]

theorem xInfiniteRecursion : infiniteRecursion xRequires 0 :=
  ⟨id, rfl, fun _ => List.mem_singleton.2 rfl⟩

/-- No instantiation requires anything of the form `X<T**>` alone; `X<T> *p`
does not instantiate `X<T *>` since a pointer to a class does not require the
class to be complete. -/
def xFiniteRequires : Requires := fun _ => []

theorem xFiniteRequires_noRecursion : ¬ infiniteRecursion xFiniteRequires 0 := by
  rintro ⟨c, h0, h⟩
  have := h 0
  simp [xFiniteRequires] at this

def tempEntries : List UBEntry :=
  [ub "temp.inst.inf.recursion" "ub.temp" (infiniteRecursion xRequires 0)]

theorem tempEntries_section : ∀ e ∈ tempEntries, e.annexSection = "ub.temp" := by
  intro e he
  simp only [tempEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  cases he
  rfl

/-! ## [ub:except.handle.handler.ctor.dtor] -/

/-- Whether a function-try-block belongs to a constructor or to a destructor. -/
inductive CtorKind where
  /-- Function-try-block of a constructor. -/
  | ctor
  /-- Function-try-block of a destructor. -/
  | dtor
  deriving Repr, DecidableEq, Inhabited

/-- [ub:except.handle.handler.ctor.dtor]/1: referring to any non-static member
or base class of an object in the handler of a function-try-block of a
constructor or destructor for that object is undefined. -/
def handlerRefUndefined (_k : CtorKind) (refersToMemberOrBase : Bool) : Bool :=
  refersToMemberOrBase

/-- The phase of the object while the handler runs: before construction for a
constructor's handler, after destruction for a destructor's handler
([except.handle]/3). -/
def handlerPhase : CtorKind → Phase
  | .ctor => .notStarted
  | .dtor => .destroyed

/-- In both cases no member or base class subobject is alive. -/
theorem handlerPhase_not_membersAlive (k : CtorKind) : !(handlerPhase k).membersAlive := by
  cases k <;> decide

/-- The example of [ub:except.handle.handler.ctor.dtor]/2: the handler of
`A() try : x(0 ? 1 : throw 1) { } catch (int) { ... y ... }` refers to the
non-static member `y`. -/
example : handlerRefUndefined .ctor true = true := by decide

/-- Referring to a parameter or a static member in the handler is defined. -/
example : handlerRefUndefined .ctor false = false := by decide

def exceptEntries : List UBEntry :=
  [ub "except.handle.handler.ctor.dtor" "ub.except" (handlerRefUndefined .ctor true = true)]

theorem exceptEntries_section : ∀ e ∈ exceptEntries, e.annexSection = "ub.except" := by
  intro e he
  simp only [exceptEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  cases he
  rfl

end CppStd.Ub.Part01

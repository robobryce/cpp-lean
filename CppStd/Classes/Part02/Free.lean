import CppStd.Classes.Part02.Model

/-!
# [class.free] Allocation and deallocation functions
-/

namespace CppStd.Classes.Part02

/-- `std::size_t` ([support.alloc.size]). -/
def sizeT : CppType := .fundamental .unsignedLongLong

/-- `void*`. -/
def voidPtr : CppType := .pointer (.unqual (.fundamental .void))

/-- [class.free]/1: an allocation function `operator new` or `operator new[]`
declared in a class. -/
def ClassMember.isAllocationFunction (m : ClassMember) : Bool :=
  (m.name == "operator new" || m.name == "operator new[]") && !(m.params == [])

/-- [class.free]/3: a deallocation function `operator delete` or
`operator delete[]` declared in a class. -/
def ClassMember.isDeallocationFunction (m : ClassMember) : Bool :=
  (m.name == "operator delete" || m.name == "operator delete[]") &&
    (m.params[0]?).map (fun p => p.ty == voidPtr) == some true

/-- The ordinary allocation function `operator new(size_t)` ([new.delete.single]). -/
def ClassMember.isOrdinaryAllocation (m : ClassMember) : Bool :=
  m.name == "operator new" && m.params == [.unqual sizeT]

/-- The placement allocation function `operator new(size_t, void*)`. -/
def ClassMember.isPlacementAllocation (m : ClassMember) : Bool :=
  m.name == "operator new" && m.params.length == 2 && m.params[0]? == some (.unqual sizeT)

/-- The array allocation function `operator new[](size_t)`. -/
def ClassMember.isArrayAllocation (m : ClassMember) : Bool :=
  m.name == "operator new[]" && m.params == [.unqual sizeT]

/-- [class.free]/1 and /3: allocation and deallocation functions of a class
are static members, even if not explicitly declared `static`. -/
def ClassMember.isStaticForLookup (m : ClassMember) : Bool :=
  m.isStatic || m.isAllocationFunction || m.isDeallocationFunction

/-- [class.free]/4: since member allocation and deallocation functions are
static, they cannot be virtual. -/
def ClassMember.allocationWellFormed (m : ClassMember) : Prop :=
  (m.isAllocationFunction || m.isDeallocationFunction) → ¬m.isVirtual

instance instFree1 (m : ClassMember) : Decidable m.allocationWellFormed := by
  unfold ClassMember.allocationWellFormed; infer_instance

/-- `struct B { void* operator new(std::size_t, Arena*); };` -/
def bPlacementNew : ClassMember :=
  { name := "operator new", kind := .function, params := [.unqual sizeT, .unqual (.class_ ⟨2⟩)],
    ty := .unqual voidPtr }

/-- `struct D1 : B { };` has no allocation function of its own. -/
def d1 : Class := { id := ⟨3⟩, bases := [{ base := ⟨2⟩ }] }

/-- `struct B { void operator delete(void*, std::size_t); };` -/
def bSizedDelete : ClassMember :=
  { name := "operator delete", kind := .function, params := [.unqual voidPtr, .unqual sizeT] }

/-- `struct D : B { void operator delete(void*); };` -/
def dSizedDelete : ClassMember := { name := "operator delete", kind := .function, params := [.unqual voidPtr] }

/-- [class.free]/1: the allocation function is a static member. -/
example : bPlacementNew.isAllocationFunction := by decide
example : bPlacementNew.isStaticForLookup := by decide
example : bPlacementNew.isPlacementAllocation := by decide
example : !bPlacementNew.isOrdinaryAllocation := by decide

/-- [class.free]/3: the deallocation functions are static members. -/
example : bSizedDelete.isDeallocationFunction := by decide
example : bSizedDelete.isStaticForLookup := by decide
example : dSizedDelete.isDeallocationFunction := by decide

/-- [class.free]/4: an allocation function cannot be virtual. -/
example : ¬({ bPlacementNew with isVirtual := true } : ClassMember).allocationWellFormed := by decide
example : bPlacementNew.allocationWellFormed := by decide

/-- Name lookup for an allocation or deallocation function of a class: the
members of the class itself hide the members of base classes, which hide
those of namespace scope. The search is bounded by a depth so that lookup
always terminates.
-/
def lookupNamedDepth (ct : ClassTable) : Nat → ClassId → String → Option ClassMember
  | 0, _, _ => none
  | d + 1, c, n =>
    match ct.find? c with
    | none => none
    | some cls =>
      match cls.members.filter (fun m => m.name == n) with
      | m :: _ => some m
      | [] => cls.directBases.findSome? (lookupNamedDepth ct d · n)

/-- The example table of [class.free]/2: `class Arena; struct B {...};
struct D1 : B { };`. -/
def freeTable : ClassTable :=
  { classes :=
      [ { id := ⟨2⟩, members := [bPlacementNew] },
        d1 ] }

/-- `new (ap) D1` calls `B::operator new(std::size_t, Arena*)`: lookup in
`D1` finds the inherited placement allocation function. -/
example : (lookupNamedDepth freeTable 2 ⟨3⟩ "operator new").map (·.name) == some "operator new" := by decide

/-- `new D1[i]` calls `::operator new[](std::size_t)`: no `operator new[]`
is declared in `D1` or `B`. -/
example : (lookupNamedDepth freeTable 2 ⟨3⟩ "operator new[]").isNone := by decide

/-- [class.free]/2: `new D1` is an error because `::operator new(std::size_t)`
is hidden by the lookup in `D1`, which finds a non-viable function. -/
def plainNewWellFormed (lookup : Option ClassMember) : Bool :=
  match lookup with
  | none => true
  | some m => m.isOrdinaryAllocation

/-- The lookup result for `new D1`. -/
example : ¬plainNewWellFormed (lookupNamedDepth freeTable 2 ⟨3⟩ "operator new") := by decide

/-- `new D1[i]` is well-formed: nothing hides the global array form. -/
example : plainNewWellFormed (lookupNamedDepth freeTable 2 ⟨3⟩ "operator new[]") := by decide

/-- [class.free]/4 (note): the deallocation function actually called by a
`delete-expression` whose operand is a pointer to a class with a virtual
destructor is chosen by the destructor of the dynamic type of the object. -/
def deallocationForDynamicType (ct : ClassTable) (dynamic : ClassId) : Option ClassMember :=
  lookupNamedDepth ct 4 dynamic "operator delete"

/-- `struct B { virtual ~B(); void operator delete(void*, std::size_t); };
struct D : B { void operator delete(void*); };` -/
def virtualDtorTable : ClassTable :=
  { classes :=
      [ { id := ⟨2⟩, members := [{ name := "~B", kind := .function, isVirtual := true }, bSizedDelete] },
        { id := ⟨3⟩, bases := [{ base := ⟨2⟩ }], members := [dSizedDelete] },
        { id := ⟨4⟩, bases := [{ base := ⟨2⟩ }],
          members :=
            [ { name := "log_deletion", kind := .function },
              { name := "operator delete", kind := .function,
                params := [.unqual (.class_ ⟨4⟩), .unqual (.class_ ⟨5⟩)] } ] } ] }

/-- `delete bp` with `bp` of type `B*` designating a `D`: uses
`D::operator delete(void*)`. -/
example : (deallocationForDynamicType virtualDtorTable ⟨3⟩).map (·.params) == some dSizedDelete.params := by
  decide

/-- With `bp` designating an `E`: uses `E::operator delete(E*, std::destroying_delete_t)`. -/
example : (deallocationForDynamicType virtualDtorTable ⟨4⟩).map (·.params.length) == some 2 := by decide

/-- [class.free]/4 (note): virtual destructors have no effect on the
deallocation function called for an array; `delete[] bp` where `bp` is a
`B*` to an array of `D` has undefined behavior. -/
def arrayDeleteBehavior (staticMatchesDynamic : Bool) : BehaviorClass :=
  if staticMatchesDynamic then .defined else .undefined

example : arrayDeleteBehavior false = .undefined := by decide
example : arrayDeleteBehavior true = .defined := by decide

/-- [class.free]/5: access to the deallocation function is checked statically. -/
def deleteAccessOk (staticAccess : Access) (fromOutside : Bool) : Prop :=
  staticAccess = .pub ∨ ¬fromOutside

instance instFree2 (a : Access) (b : Bool) : Decidable (deleteAccessOk a b) := by
  unfold deleteAccessOk; infer_instance

/-- If `B::operator delete()` had been private, the delete expression on
line "1" would have been ill-formed, even though `D::operator delete` is
executed. -/
example : ¬deleteAccessOk .priv true := by decide
example : deleteAccessOk .prot false := by decide

/-- [class.free]/6 (note): a deallocation function without an explicit
`noexcept-specifier` has a non-throwing exception specification
([except.spec]). -/
def ClassMember.deallocationIsNoexcept (m : ClassMember) : Bool :=
  !m.isDeallocationFunction || (m.hasNoexceptSpec → m.isNoexcept)

example : bSizedDelete.deallocationIsNoexcept := by decide
example : ¬({ bSizedDelete with hasNoexceptSpec := true, isNoexcept := false } : ClassMember).deallocationIsNoexcept := by
  decide

end CppStd.Classes.Part02

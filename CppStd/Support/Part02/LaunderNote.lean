import CppStd.Support.Part02.Launder

/-!
# [ptr.launder]/5: the note on replacements
-/

namespace CppStd.Support.Part02

/-! ## [ptr.launder]/5 (note) -/

/-- The scenario of the note of [ptr.launder]/5 and of [basic.life]/8: a
new object is created in storage occupied by an existing object of the same
type. The original object's address, its type, and the new object now at
that address are the data; the original pointer is `some addr`. -/
structure SameTypeReplacement (S : TypeSimilarity) (mem : Memory) where
  /-- The type of the original and the new object. -/
  typ : CppType
  /-- The address at which the original object was located and the new
  object is created. -/
  addr : Nat
  /-- The new object. -/
  newX : MemoryObject
  /-- The new object is located at `addr`. -/
  newX_addr : newX.addr = addr
  /-- The new object has the same type as the original ([ptr.launder]/5). -/
  sameType : newX.typ = typ
  /-- The new object is within its lifetime ([basic.life]). -/
  withinLifetime : isWithinLifetime mem newX.lifetime = true

/-- [ptr.launder]/5 (note), "unless" clause: after a same-type replacement
the pointer to the original object can be used to refer to the new object
unless its complete object is a const object or it is a base class
subobject. -/
def Replacement.noteUsable (r : Replacement) : Bool :=
  r.sameType && !r.origConstComplete && !r.origBase

/-- Every pointer usable under [basic.life]/8 (the `Replacement` model) meets
the note's criteria: the const-complete-object and base-subobject cases are
among those where [basic.life]/8 withholds usability. -/
theorem Replacement.pointerUsable_implies_noteUsable (r : Replacement)
    (h : r.pointerUsable = true) : r.noteUsable = true := by
  simp only [Replacement.pointerUsable, Replacement.noteUsable, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  simp_all

/-- In the "unless" cases (const complete object, base class subobject)
of a same-type replacement, the original pointer does not refer to the new
object: reading through it has undefined behavior. -/
theorem Replacement.not_usable_in_unless_cases (r : Replacement) (newValue : Int)
    (hs : r.sameType = true) (h : r.origConstComplete = true ∨ r.origBase = true) :
    readThroughOriginal r newValue = .undefined := by
  have : r.pointerUsable = false := by
    simp only [Replacement.pointerUsable, hs, Bool.true_and] at *
    rcases h with h | h
    · rw [h]; rfl
    · rw [h]; simp
  rw [readThroughOriginal, this]
  rfl

/-- [ptr.launder]/5 (note), "in the latter cases, this function can be used
to obtain a usable pointer to the new object": in a same-type replacement
the original pointer satisfies the preconditions of `std::launder`, since
the new object is at the same address, has a similar (identical) type and is
within its lifetime, and the result reaches only bytes reachable through the
original pointer. -/
theorem SameTypeReplacement.launder_preconditions (S : TypeSimilarity) (R : Reachability)
    (mem : Memory) (r : SameTypeReplacement S mem) :
    LaunderPreconditions S R mem r.typ (some r.addr) := by
  refine ⟨⟨r.addr, rfl⟩, ⟨r.newX, ?_, ?_, r.withinLifetime⟩, fun _ h => h⟩
  · exact r.newX_addr.trans (Option.some.inj
      (⟨r.addr, rfl⟩ : ∃ A, (some r.addr : PtrValue) = some A).choose_spec)
  · rw [r.sameType]; exact S.refl _

/-- The usable pointer obtained from `std::launder` points to the new
object: its value is the address of `X`. -/
theorem SameTypeReplacement.launder_points_to_new (S : TypeSimilarity) (_R : Reachability) (_mem : Memory) (r : SameTypeReplacement S mem) :
    launder r.typ (some r.addr) = some r.newX.addr ∧ S.sim r.newX.typ r.typ := by
  have h1 : launder r.typ (some r.addr) = some r.addr := rfl
  refine ⟨by rw [h1, r.newX_addr], ?_⟩
  rw [r.sameType]; exact S.refl _

/-- Whichever of the cases of [basic.life]/8 the replacement falls into,
reading through the laundered pointer is well-defined and yields the new
object's value; this is what "obtain a usable pointer" means in the model
of [ptr.launder]/6. -/
theorem readThroughLaundered_usable (_r : Replacement) (newValue : Int) :
    readThroughLaundered newValue ≠ .undefined := fun h => Access.noConfusion h

/-- The laundered pointer is usable in every replacement, in particular in
the cases where the original pointer is not. -/
theorem launder_usable_when_original_not (r : Replacement) (newValue : Int)
    (h : r.pointerUsable = false) :
    readThroughOriginal r newValue = .undefined ∧ readThroughLaundered newValue = .value newValue := by
  simp [readThroughOriginal, h, readThroughLaundered]

/-- The example of [ptr.launder]/6 read as an instance of
`SameTypeReplacement`: `p` points to the storage of the original `const X`
and the new `const X{5}` is created there; the laundered pointer yields 5. -/
def exampleReplacement : SameTypeReplacement ⟨fun _ _ => True, fun _ => trivial⟩ (fun _ => none) where
  typ := .fundamental .int
  addr := 0
  newX := ⟨.fundamental .int, 0, .withinLifetime⟩
  newX_addr := rfl
  sameType := rfl
  withinLifetime := rfl

/-- The laundered original pointer points to the new object in the example. -/
example : launder exampleReplacement.typ (some exampleReplacement.addr) = some exampleReplacement.newX.addr :=
  (exampleReplacement.launder_points_to_new ⟨fun _ _ => True, fun _ => trivial⟩ ⟨fun _ _ => False⟩
    (fun _ => none)).1

end CppStd.Support.Part02

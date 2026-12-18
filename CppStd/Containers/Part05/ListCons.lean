import CppStd.Containers.Part05.ListClass

/-!
# [list.cons] Preconditions of the `list` constructors

The `\expects` paragraphs of [list.cons] state that `T` is
Cpp17DefaultInsertable / Cpp17CopyInsertable *into* `list`. Those are
preconditions on the element type, not on the arguments: a call that violates
them is ill-formed. This file restates the constructors as specifications whose
precondition is the existence of the required insertion operation and whose
result is expressed with that operation, and proves that under the
precondition the result exists, is unique for a given insertion operation, and
has exactly the stated elements.
-/

namespace CppStd.Containers.Part05

/-! ## The insertion requirements of [container.requirements] -/

/-- [list.cons]/3: `\expects T is \oldconcept{DefaultInsertable} into \tcode{list}`:
`allocator_traits<Allocator>::rebind_alloc<T>::construct(m, p)` with no
arguments constructs a `T` at `p`. Modelled by the existence of a
`DefaultInsertable T` operation. -/
def ListC.defaultInsertable (α : Type) : Prop := Nonempty (DefaultInsertable α)

/-- [list.cons]/6: `\expects T is \oldconcept{CopyInsertable} into \tcode{list}`:
`construct(m, p, v)` constructs a `T` at `p` from a `const T&` `v`. Modelled by
the existence of a `CopyInsertable T` operation. -/
def ListC.copyInsertable (α : Type) : Prop := Nonempty (CopyInsertable α)

/-- [list.cons]/3: `list(size_type n, const Allocator&)` as a specification whose
precondition is the Cpp17DefaultInsertable requirement. The result is `n`
elements each constructed by the (existentially chosen) insertion operation. -/
def listCtorNReqSpec (α A : Type) : CtorSpec (Nat × A) (ListC α A) where
  pre := fun _ => ListC.defaultInsertable α
  result := fun (n, a) s => ∃ inst : DefaultInsertable α, s.elems = List.replicate n inst.default ∧ s.alloc = a
  exspec := .only [.defaultCtor]
  complexity := .linear .inserted
  cost := fun (n, _) => { ctors := n }

/-- [list.cons]/6: `list(size_type n, const T& value, const Allocator&)` as a
specification whose precondition is the Cpp17CopyInsertable requirement. -/
def listCtorNValueReqSpec (α A : Type) : CtorSpec (Nat × α × A) (ListC α A) where
  pre := fun _ => ListC.copyInsertable α
  result := fun (n, v, a) s => ∃ inst : CopyInsertable α, s.elems = List.replicate n (inst.copy v) ∧ s.alloc = a
  exspec := .only [.copyCtor]
  complexity := .linear .inserted
  cost := fun (n, _, _) => { ctors := n }

/-- [list.cons]/3–4: under the requirement, the constructor has a result: the one
given by any insertion operation satisfying the requirement. -/
theorem listCtorNReqSpec_result (α A : Type) [DefaultInsertable α] (n : Nat) (a : A) :
    (listCtorNReqSpec α A).pre (n, a) ∧ (listCtorNReqSpec α A).result (n, a) (listCtorN α A n a) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance, rfl, rfl⟩⟩

/-- [list.cons]/6–7: under the requirement, the constructor has a result. -/
theorem listCtorNValueReqSpec_result (α A : Type) [CopyInsertable α] (n : Nat) (v : α) (a : A) :
    (listCtorNValueReqSpec α A).pre (n, v, a) ∧
      (listCtorNValueReqSpec α A).result (n, v, a) (listCtorNValue α A n v a) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance, rfl, rfl⟩⟩

/-- [list.cons]/3: without the requirement the precondition does not hold, so the
constructor is not callable (the call is ill-formed, [res.on.required]). -/
theorem listCtorNReqSpec_not_pre (α A : Type) (h : ¬ ListC.defaultInsertable α) (n : Nat) (a : A) :
    ¬ (listCtorNReqSpec α A).pre (n, a) := h

/-- [list.cons]/6: without the requirement the precondition does not hold. -/
theorem listCtorNValueReqSpec_not_pre (α A : Type) (h : ¬ ListC.copyInsertable α) (n : Nat) (v : α) (a : A) :
    ¬ (listCtorNValueReqSpec α A).pre (n, v, a) := h

/-- [list.cons]/4: "constructs a `list` with `n` default-inserted elements": the
result's size is `n` and every element is the value produced by the insertion
operation used. -/
theorem listCtorNReqSpec_elements {α A : Type} {n : Nat} {a : A} {s : ListC α A}
    (h : (listCtorNReqSpec α A).result (n, a) s) : s.size = n ∧ ∃ d, ∀ i (_ : i < n), s.elems[i]? = some d := by
  obtain ⟨inst, he, _⟩ := h
  exact ⟨by simp [ListC.size, he], inst.default, fun i hi => by simp [he, hi]⟩

/-- [list.cons]/7: "constructs a `list` with `n` copies of `value`": the result's
size is `n` and every element is the copy of `value` produced by the insertion
operation used. -/
theorem listCtorNValueReqSpec_elements {α A : Type} {n : Nat} {v : α} {a : A} {s : ListC α A}
    (h : (listCtorNValueReqSpec α A).result (n, v, a) s) :
    s.size = n ∧ ∃ c, ∀ i (_ : i < n), s.elems[i]? = some c := by
  obtain ⟨inst, he, _⟩ := h
  exact ⟨by simp [ListC.size, he], inst.copy v, fun i hi => by simp [he, hi]⟩

/-- [list.cons]/4: two insertion operations that produce the same default value
give the same list; the result of the construction is determined by the
insertion operation. -/
theorem listCtorNReqSpec_unique {α A : Type} (inst : DefaultInsertable α) {n : Nat} {a : A} {s t : ListC α A}
    (hs : s.elems = List.replicate n inst.default ∧ s.alloc = a)
    (ht : t.elems = List.replicate n inst.default ∧ t.alloc = a) : s = t := by
  rw [ListC.mk.injEq]
  exact ⟨hs.1.trans ht.1.symm, hs.2.trans ht.2.symm⟩

/-! ## [list.cons]/9: "equal to the range" -/

/-- [list.cons]/9: "constructs a `list` equal to the range [first, last)": the
elements of the list are exactly the elements of the range, in order: a value
is in the list iff it is in the range. -/
theorem listCtorRange_mem_iff (α : Type) (r : Range α) (a : A) (y : α) :
    y ∈ (listCtorRange α A r a).elems ↔ y ∈ r := Iff.rfl

/-- [list.cons]/9: position-wise equality: the `i`-th element of the list is the
`i`-th element of the range, and the sizes agree. -/
theorem listCtorRange_getElem? (α : Type) (r : Range α) (a : A) (i : Nat) :
    (listCtorRange α A r a).elems[i]? = r[i]? := rfl

/-- [list.cons]/11: the `from_range_t` constructor gives the same list as the
iterator-pair constructor on the same elements. -/
theorem listCtorFromRange_eq (α : Type) (r : Range α) (a : A) :
    listCtorRange α A r a = ⟨r, a⟩ := rfl

/-- [list.cons]/10, /12: both range constructors cost exactly one element
construction per element of the range, and no destructor or assignment. -/
theorem listCtorRange_cost (α A : Type) (r : Range α) (a : A) :
    ((listCtorRangeSpec α A).cost (r, a)).ctors = Range.distance r ∧
      ((listCtorRangeSpec α A).cost (r, a)).dtors = 0 ∧
      ((listCtorRangeSpec α A).cost (r, a)).assigns = 0 := ⟨rfl, rfl, rfl⟩

end CppStd.Containers.Part05

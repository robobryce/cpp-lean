/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: [basic.memobj] Memory and objects — [intro.memory],
  [intro.object], [basic.align], [basic.life], [basic.indet], [basic.stc]
  (general, static, thread, auto, dynamic: general, allocation, deallocation)
  and [class.temporary].

  The subclauses are formalized in the helper modules under
  `CppStd/Basic/Part03/`; this module ties them together and records the
  subclause index and the examples of [intro.object].
-/

import CppStd.Core
import CppStd.Basic.Part03.Memory
import CppStd.Basic.Part03.Object
import CppStd.Basic.Part03.Align
import CppStd.Basic.Part03.Behavior
import CppStd.Basic.Part03.Life
import CppStd.Basic.Part03.AlignRuntime
import CppStd.Basic.Part03.HappensBefore
import CppStd.Basic.Part03.Indet
import CppStd.Basic.Part03.Storage
import CppStd.Basic.Part03.Temporary

namespace CppStd.Basic.Part03

/-! ## Subclause index -/

/-- The subclause labels of unit basic-03 ([basic.memobj] through
[class.temporary]) in draft order. -/
def subclauses : List String :=
  ["basic.memobj", "intro.memory", "intro.object", "basic.align", "basic.life", "basic.indet",
    "basic.stc", "basic.stc.general", "basic.stc.static", "basic.stc.thread", "basic.stc.auto",
    "basic.stc.dynamic", "basic.stc.dynamic.general", "basic.stc.dynamic.allocation",
    "basic.stc.dynamic.deallocation", "class.temporary"]

/-- The helper module formalizing each subclause. -/
def moduleOf : String → String
  | "intro.memory" => "CppStd.Basic.Part03.Memory"
  | "intro.object" => "CppStd.Basic.Part03.Object"
  | "basic.align" => "CppStd.Basic.Part03.Align"
  | "basic.life" => "CppStd.Basic.Part03.Life"
  | "basic.indet" => "CppStd.Basic.Part03.Indet"
  | "basic.stc" => "CppStd.Basic.Part03.Storage"
  | "class.temporary" => "CppStd.Basic.Part03.Temporary"
  | l => if l.startsWith "basic.stc." then "CppStd.Basic.Part03.Storage"
         else if l == "basic.memobj" then "CppStd.Basic.Part03" else "CppStd.Basic.Part03"

#guard subclauses.length == 16
#guard (subclauses.map moduleOf).all (·.startsWith "CppStd.Basic.Part03")

/-! ## Worlds of objects for the examples -/

/-- A world consisting of complete objects only (no subobjects): all
invariants hold when the ids are distinct. -/
def World.ofComplete (l : List Object) (hcomplete : ∀ o ∈ l, o.parent = none ∧ o.kind = .complete)
    (hids : (l.map Object.id).Nodup) : World where
  objects := l
  parentKind := by
    intro o ho
    obtain ⟨hp, hk⟩ := hcomplete o ho
    rw [Object.isComplete, hk]
    simp [hp]
  parentMember := by
    intro o ho p hp
    obtain ⟨hpn, _⟩ := hcomplete o ho
    rw [hpn] at hp
    cases hp
  parentAcyclic := by
    intro o ho
    rw [climb_root]
    rw [parentOf, World.find?_of_mem' (distinctIds_of_nodup l hids) ho]
    obtain ⟨hpn, _⟩ := hcomplete o ho
    simp [hpn]
  distinctIds := distinctIds_of_nodup l hids

/-- A complete object with default properties. -/
def completeObj (id : Nat) (ty : CppType) (start len : Nat) : Object :=
  { (default : Object) with id := id, ty := ty, kind := .complete, parent := none, storage := ⟨start, len⟩, constructionStart := 0, birth := 0 }

/-- A member subobject of the object with id `pid`, at the given storage. -/
def memberObj (id : Nat) (ty : CppType) (pid : Nat) (start len : Nat) : Object :=
  { (default : Object) with id := id, ty := ty, kind := .member, parent := some pid, storage := ⟨start, len⟩, constructionStart := 0, birth := 0 }

/-! ### The example of [intro.object]/3–4 -/

/-- The example of [intro.object]/3: `struct A { unsigned char a[32]; };
struct B { unsigned char b[16]; }; alignas(int) A a; B *b = new (a.a + 8) B;
int *p = new (b->b + 4) int;`. -/
def A_type : CppType := .class_ ⟨10⟩
/-- `struct B { unsigned char b[16]; };` -/
def B_type : CppType := .class_ ⟨11⟩
/-- `unsigned char[32]`. -/
def ucharArray (n : Nat) : CppType := .array (.unqual (.fundamental .unsignedChar)) (some n)

/-- The complete object `a` of type `A`, at address 0. -/
def ex3_a : Object := completeObj 0 A_type 0 32
/-- The member array `a.a` of `a`, providing storage. -/
def ex3_aa : Object := { (memberObj 1 (ucharArray 32) 0 0 32) with isByteArray := true }
/-- The complete object `*b` of type `B`, created by `new (a.a + 8) B`. -/
def ex3_b : Object :=
  { (completeObj 2 B_type 8 16) with cause := .newExpression, constructionStart := 1, birth := 2 }
/-- The member array `b->b` of `*b`. -/
def ex3_bb : Object :=
  { (memberObj 3 (ucharArray 16) 2 8 16) with isByteArray := true, constructionStart := 1, birth := 2 }
/-- The complete object `*p` of type `int`, created by `new (b->b + 4) int`. -/
def ex3_p : Object :=
  { (completeObj 4 (.fundamental .int) 12 4) with cause := .newExpression, constructionStart := 2, birth := 3 }

/-- The objects of the example. -/
def ex3_objects : List Object := [ex3_a, ex3_aa, ex3_b, ex3_bb, ex3_p]

theorem ex3_parentKind : ∀ o ∈ ex3_objects, o.isComplete = o.parent.isNone := by
  intro o ho
  rcases List.mem_cons.mp ho with rfl | ho
  · rfl
  · rcases List.mem_cons.mp ho with rfl | ho
    · rfl
    · rcases List.mem_cons.mp ho with rfl | ho
      · rfl
      · rcases List.mem_cons.mp ho with rfl | ho
        · rfl
        · rcases List.mem_cons.mp ho with rfl | ho
          · rfl
          · cases ho

theorem ex3_parentMember : ∀ o ∈ ex3_objects, ∀ p, o.parent = some p → p ∈ ex3_objects.map Object.id := by
  intro o ho p hp
  rcases List.mem_cons.mp ho with rfl | ho
  · exact absurd (show (none : Option Nat) = some p from hp) (fun h => by cases h)
  · rcases List.mem_cons.mp ho with rfl | ho
    · have h0 : ex3_aa.parent = some 0 := rfl
      rw [hp] at h0
      rw [Option.some.inj h0]
      show (0 : Nat) ∈ List.map Object.id ex3_objects
      decide
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact absurd (show (none : Option Nat) = some p from hp) (fun h => by cases h)
      · rcases List.mem_cons.mp ho with rfl | ho
        · have h0 : ex3_bb.parent = some 2 := rfl
          rw [hp] at h0
          rw [Option.some.inj h0]
          show (2 : Nat) ∈ List.map Object.id ex3_objects
          decide
        · rcases List.mem_cons.mp ho with rfl | ho
          · exact absurd (show (none : Option Nat) = some p from hp) (fun h => by cases h)
          · cases ho

theorem ex3_nodup : (ex3_objects.map Object.id).Nodup := by
  decide

/-- The parents of the example's objects, by id. -/
theorem ex3_parentOf : ∀ x ∈ [0, 1, 2, 3, 4],
    parentOf ex3_objects x = ([none, some 0, none, some 2, none] : List (Option Nat))[x]! := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rfl
  · rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · cases hx

/-- Climbing from any of the example's objects leaves the world. -/
theorem ex3_climb : ∀ x ∈ [0, 1, 2, 3, 4], climb ex3_objects 5 x = none := by
  have hroot : ∀ k : Nat, climb ex3_objects (k + 1) 0 = none :=
    fun k => climb_root ex3_objects (by decide) k
  have hroot2 : ∀ k : Nat, climb ex3_objects (k + 1) 2 = none :=
    fun k => climb_root ex3_objects (by decide) k
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hroot 4
  · rcases List.mem_cons.mp hx with rfl | hx
    · show climb ex3_objects (4 + 1) 1 = none
      rw [climb_add]
      rw [show climb ex3_objects 1 1 = climb ex3_objects 0 0 from rfl]
      show climb ex3_objects 4 0 = none
      exact hroot 3
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hroot2 4
      · rcases List.mem_cons.mp hx with rfl | hx
        · show climb ex3_objects (4 + 1) 3 = none
          rw [climb_add]
          rw [show climb ex3_objects 1 3 = climb ex3_objects 0 2 from rfl]
          show climb ex3_objects 4 2 = none
          exact hroot2 3
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact climb_root ex3_objects (by decide) 4
          · cases hx

/-- The world of the example: it satisfies all world invariants. -/
def ex3_world : World where
  objects := ex3_objects
  parentKind := ex3_parentKind
  parentMember := ex3_parentMember
  parentAcyclic := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact climb_root ex3_objects (by decide) _
    · rcases List.mem_cons.mp ho with rfl | ho
      · rw [climb_succ]
        show (climb ex3_objects ex3_objects.length 0) = none
        exact ex3_climb 0 (by decide)
      · rcases List.mem_cons.mp ho with rfl | ho
        · exact climb_root ex3_objects (by decide) _
        · rcases List.mem_cons.mp ho with rfl | ho
          · rw [climb_succ]
            show (climb ex3_objects ex3_objects.length 2) = none
            exact ex3_climb 2 (by decide)
          · rcases List.mem_cons.mp ho with rfl | ho
            · exact climb_root ex3_objects (by decide) _
            · cases ho
  distinctIds := World.distinctIds_of_nodup ex3_objects ex3_nodup

-- `a.a` provides storage for `*b`: `*b` is a complete object created in
-- storage fitting entirely within `a.a`; `b->b` is not yet alive at that
-- moment, so it is not a candidate.
#guard ex3_b.storage.FitsB ex3_aa.storage == true
#guard ex3_world.providesStorageB 0 ex3_world.objects.length ex3_aa ex3_b = true
-- `b->b` provides storage for `*p`.
#guard ex3_p.storage.FitsB ex3_bb.storage == true
#guard ex3_world.providesStorageB 0 ex3_world.objects.length ex3_bb ex3_p = true
-- `a.a` does not provide storage for `*p`: `b->b` is by then alive, nested
-- within `a.a` (as a subobject of `*b`, which is nested within `a.a`), and
-- also satisfies the constraints for providing storage.
#guard ex3_world.providesStorageB 0 ex3_world.objects.length ex3_aa ex3_p = false
#guard ex3_world.nestedB 0 1 ex3_p ex3_aa = false
#guard ex3_world.nestedB 0 2 ex3_p ex3_bb = true
-- but `*p` is nested within `a.a` and within `a`.
#guard ex3_world.nestedB 0 ex3_world.objects.length ex3_p ex3_aa = true
#guard ex3_world.nestedB 0 ex3_world.objects.length ex3_p ex3_a = true
-- `*p` is nested within `a` but is not a subobject of `a`: it was not created
-- as a member or base.
#guard ex3_world.isSubobjectOf ex3_p.id ex3_a.id = false

/-! ### The example of [intro.object]/10 -/

/-- `static const char test1 = 'x';` -/
def ex10_test1 : Object :=
  completeObj 0 (.fundamental .char) 0 1
/-- `static const char test2 = 'x';` -/
def ex10_test2 : Object :=
  completeObj 1 (.fundamental .char) 1 1
/-- The string literal `"x"` backing `s`: a string literal object. -/
def ex10_s : Object :=
  { (completeObj 2 (.array (.unqual (.fundamental .char)) (some 2)) 2 2) with nonUniqueKind := .stringLiteral, noUniqueAddress := true }
/-- The string literal `"x"` in the initialization of `s`. -/
def ex10_slit : Object :=
  { (completeObj 3 (.array (.unqual (.fundamental .char)) (some 2)) 2 2) with nonUniqueKind := .stringLiteral, noUniqueAddress := true }
/-- The backing array of the `std::initializer_list<int>` `il`. -/
def ex10_il : Object :=
  { (completeObj 4 (.array (.unqual (.fundamental .int)) (some 1)) 2 4) with nonUniqueKind := .initializerListBacking, noUniqueAddress := true }

theorem ex10_complete : ∀ o ∈ [ex10_test1, ex10_test2, ex10_s, ex10_slit, ex10_il],
    o.parent = none ∧ o.kind = .complete := by
  intro o ho
  simp only [ex10_test1, ex10_test2, ex10_s, ex10_slit, ex10_il] at ho
  simp at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem ex10_nodup : ([ex10_test1, ex10_test2, ex10_s, ex10_slit, ex10_il].map Object.id).Nodup := by
  decide

/-- The world of the example. -/
def ex10_world : World :=
  World.ofComplete [ex10_test1, ex10_test2, ex10_s, ex10_slit, ex10_il] ex10_complete ex10_nodup

/-- The size policy of the implementation for the example: only the objects
listed as `zeroSize` have zero size. -/
def ex10_policy : SizePolicy where
  zeroSizeOther := fun o => [ex10_s.id, ex10_slit.id, ex10_il.id].contains o.id

/-- "Similar types" for the example ([conv.qual]): two string literal arrays
are similar. -/
def ex10_similar (o1 o2 : Object) : Bool := o1.ty == o2.ty

-- `test1`, `test2`, `s` and `il` have non-zero size.
#guard ex10_test1.storage.len == 1
#guard ex10_test2.storage.len == 1
#guard ex10_s.storage.len == 2
#guard ex10_il.storage.len == 4
-- The string literal objects and the backing array are potentially non-unique.
#guard ex10_s.potentiallyNonUnique == true
#guard ex10_slit.potentiallyNonUnique == true
#guard ex10_il.potentiallyNonUnique == true
#guard ex10_test1.potentiallyNonUnique == false
-- `test1` and `test2` are complete objects of nonzero size with distinct
-- addresses: they may not share an address.
#guard ex10_world.mayShareAddress ex10_policy ex10_similar 0 ex10_test1 ex10_test2 == false
-- Two string literal arrays may share an address (both potentially non-unique).
#guard ex10_world.mayShareAddress ex10_policy ex10_similar 0 ex10_s ex10_slit == true

end CppStd.Basic.Part03

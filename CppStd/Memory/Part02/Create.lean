import CppStd.Memory.Part02.Runtime

/-!
# [unique.ptr.create] Creation
-/

namespace CppStd.Memory.Part02
namespace Create

/-- [unique.ptr.create]: the six function templates declared in the
subclause, in order. -/
inductive Overload where
  /-- /1, /2: `make_unique<T>(Args&&... args)`. -/
  | makeObject
  /-- /3, /4: `make_unique<T>(size_t n)`. -/
  | makeArray
  /-- /5: `make_unique<T>(Args&&...) = delete`. -/
  | makeDeleted
  /-- /6, /7: `make_unique_for_overwrite<T>()`. -/
  | overwriteObject
  /-- /8, /9: `make_unique_for_overwrite<T>(size_t n)`. -/
  | overwriteArray
  /-- /10: `make_unique_for_overwrite<T>(Args&&...) = delete`. -/
  | overwriteDeleted
  deriving Repr, DecidableEq

/-- [unique.ptr.create]/1, /3, /5, /6, /8, /10: the *Constraints* of each
overload: `T` is not an array type (/1, /6), an array of unknown bound (/3,
/8), or an array of known bound (/5, /10). -/
def constraints (o : Overload) (t : QualType) : Bool :=
  match o, arrayForm t with
  | .makeObject, .notArray | .overwriteObject, .notArray => true
  | .makeArray, .unknownBound | .overwriteArray, .unknownBound => true
  | .makeDeleted, .knownBound _ | .overwriteDeleted, .knownBound _ => true
  | _, _ => false

/-- [unique.ptr.create]/5, /10: the overloads defined as deleted. -/
def isDeleted : Overload → Bool
  | .makeDeleted | .overwriteDeleted => true
  | _ => false

/-- [unique.ptr.create]: the translation-time specification of each
overload for the template argument `T`. None is `noexcept` (the
*new-expression* can throw). -/
def spec (o : Overload) (t : QualType) : FnSpec where
  constraints := constraints o t
  mandates := true
  expects := True
  isNoexcept := false
  isExplicit := false
  deleted := isDeleted o

/-- The three overloads named `make_unique`. -/
def makeUniqueOverloads : List Overload := [.makeObject, .makeArray, .makeDeleted]

/-- The three overloads named `make_unique_for_overwrite`. -/
def overwriteOverloads : List Overload := [.overwriteObject, .overwriteArray, .overwriteDeleted]

/-- [unique.ptr.create]/1, /3, /5 (and /6, /8, /10): for every `T` exactly
one overload of each name satisfies its *Constraints*. -/
theorem exactly_one_viable (t : QualType) :
    (makeUniqueOverloads.filter fun o => (spec o t).viable).length = 1 ∧
    (overwriteOverloads.filter fun o => (spec o t).viable).length = 1 := by
  simp only [makeUniqueOverloads, overwriteOverloads, FnSpec.viable, spec, constraints]
  cases arrayForm t <;> simp

/-- [unique.ptr.create]/5, /10: a call of `make_unique<T[N]>` or
`make_unique_for_overwrite<T[N]>` selects a deleted function, so the
program is ill-formed ([dcl.fct.def.delete]/2). -/
theorem knownBound_illFormed (t : QualType) (n : Nat) (h : arrayForm t = .knownBound n) :
    (spec .makeDeleted t).viable = true ∧ (spec .makeDeleted t).conformance = .illFormed ∧
    (spec .overwriteDeleted t).viable = true ∧
    (spec .overwriteDeleted t).conformance = .illFormed := by
  simp [spec, FnSpec.viable, FnSpec.conformance, constraints, h, isDeleted]

/-- [unique.ptr.create]/2, /4, /7, /9: the return type `unique_ptr<T>`,
i.e. `unique_ptr<T, default_delete<T>>`. -/
def returnType (env : TypeEnv) (t : QualType) : Inst := Inst.withDefaultDeleter env t

/-- [unique.ptr.create]/2, /4, /7, /9: the *new-expression* in the
*Returns* element of each non-deleted overload:
* /2 `new T(std::forward<Args>(args)...)` — direct-initialization,
* /4 `new remove_extent_t<T>[n]()` — value-initialized array,
* /7 `new T` — default-initialization,
* /9 `new remove_extent_t<T>[n]` — default-initialized array. -/
inductive Call (A : Type) where
  | makeObject (args : A)
  | makeArray (n : Nat)
  | overwriteObject
  | overwriteArray (n : Nat)
  deriving Repr, DecidableEq

/-- The overload a call selects. -/
def Call.overload {A : Type} : Call A → Overload
  | .makeObject _ => .makeObject
  | .makeArray _ => .makeArray
  | .overwriteObject => .overwriteObject
  | .overwriteArray _ => .overwriteArray

/-- [unique.ptr.create]/2, /4, /7, /9: the object the *new-expression*
creates. -/
def Call.cell {A : Type} : Call A → Cell A
  | .makeObject args => ⟨.single, .direct args⟩
  | .makeArray n => ⟨.array n, .value⟩
  | .overwriteObject => ⟨.single, .default⟩
  | .overwriteArray n => ⟨.array n, .default⟩

/-- The deleter of the returned `unique_ptr<T>`: `default_delete<T>` calls
`delete` and `default_delete<T[]>` calls `delete[]`
([unique.ptr.dltr.dflt]/4, [unique.ptr.dltr.dflt1]/5). -/
def Call.deleter {A : Type} : Call A → DeleteForm
  | .makeObject _ | .overwriteObject => .single
  | .makeArray _ | .overwriteArray _ => .array

/-- [unique.ptr.create]/2, /4, /7, /9: *Returns:* `unique_ptr<T>(new …)`:
evaluate the *new-expression* (storage chosen by the implementation, `al`)
and construct a `unique_ptr<T>` owning the result, with a
value-initialized default deleter ([unique.ptr.single.ctor]/7). Returns the
unique pointer and the free store afterwards. Failure of the allocation or
of the initialization ([expr.new]) is outside this subclause. -/
def run {A : Type} (al : Allocator A) (c : Call A) (h : Heap A) :
    UniquePtr HPtr DeleteForm × Heap A :=
  let r := h.new (al.fresh h) c.cell
  (⟨r.1, c.deleter⟩, r.2)

/-- [unique.ptr.create]/2, /4, /7, /9 with [unique.ptr.single.ctor]/7, /8:
the result is what the `unique_ptr(pointer)` constructor of
`unique_ptr<T>` produces from the new pointer. -/
theorem run_eq_ctor {A : Type} (al : Allocator A) (c : Call A) (h : Heap A) :
    Single.mkFromPtr (defaultDeleteSem A c.deleter) (h.new (al.fresh h) c.cell).1 =
      some (run al c h).1 := rfl

/-- [unique.ptr.create]/2, /4, /7, /9: the returned unique pointer owns the
newly created object, which has the form and initialization the
*new-expression* prescribes. -/
theorem run_owns {A : Type} (al : Allocator A) (c : Call A) (h : Heap A) :
    ∃ a, (run al c h).1.p = some a ∧ (run al c h).2.lookup a = some c.cell := by
  refine ⟨al.fresh h, rfl, ?_⟩
  simp [run, Heap.new, Heap.lookup]

/-- [unique.ptr.create]/4, /9: for the array overloads the owned array has
`n` elements, so `operator[]` ([unique.ptr.runtime.observers]/1) is valid
exactly for indices below `n`. -/
theorem run_array_length {A : Type} (al : Allocator A) (n : Nat) (h : Heap A) :
    (run al (.makeArray n) h).2.arrayLength (run al (.makeArray n) h).1.p = some n ∧
    (run al (.overwriteArray n : Call A) h).2.arrayLength
      (run al (.overwriteArray n : Call A) h).1.p = some n := by
  simp [run, Heap.new, Heap.arrayLength, Heap.lookup, Call.cell]

/-- [unique.ptr.create] with [unique.ptr.runtime.general]/1 and
[unique.ptr.dltr.dflt]/4, [unique.ptr.dltr.dflt1]/5: the default deleter of
the returned object matches the form of the *new-expression*, so disposing
of the owned object ([unique.ptr.single.dtor]/1) is well-defined and
restores the free store. -/
theorem run_dispose {A P Dl : Type} (al : Allocator A) (c : Call A)
    (s : State (Heap A) P Dl) :
    DefaultDelete.invoke (run al c s.world).1.d (run al c s.world).1.p
        { s with world := (run al c s.world).2 } = .ok () s := by
  have hm : c.deleter.matches c.cell.form = true := by cases c <;> rfl
  have := Heap.delete_new al s.world c.cell c.deleter hm
  simp only [run, DefaultDelete.invoke, this]

/-- [unique.ptr.create]/2 example: `make_unique<T>(args)` on an empty free
store, with an implementation that allocates at the least unused address. -/
example :
    let al : Allocator Nat :=
      ⟨fun h => (h.live.map (·.1)).foldl (fun a b => max a (b + 1)) 0, by
        intro h x hx
        have key : ∀ (l : List Nat) (a : Nat), ∀ y ∈ l,
            y < l.foldl (fun a b => max a (b + 1)) a := by
          intro l
          induction l with
          | nil => intro a y hy; cases hy
          | cons z zs ih =>
            intro a y hy
            have mono : ∀ (l : List Nat) (a : Nat),
                a ≤ l.foldl (fun a b => max a (b + 1)) a := by
              intro l
              induction l with
              | nil => intro a; exact Nat.le_refl a
              | cons w ws ih' => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ih' _)
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self y)
                (Nat.le_max_right a (y + 1))) (mono zs _)
            · exact ih _ y hy'
        exact Nat.ne_of_lt (key _ 0 x.1 (List.mem_map_of_mem hx))⟩
    run al (.makeObject 42) ⟨[]⟩ = (⟨some 0, .single⟩, ⟨[(0, ⟨.single, .direct 42⟩)]⟩) := by
  rfl

end Create
end CppStd.Memory.Part02

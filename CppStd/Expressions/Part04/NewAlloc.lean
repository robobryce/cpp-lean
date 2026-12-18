import CppStd.Expressions.Part04.NewDelete

/-!
# Allocation calls for [expr.new]/20 and /22

The example of [expr.new]/20: the calls an allocation can result in for
`new T`, `new(2,f) T`, `new T[5]` and `new(2,f) T[5]`, and the array
allocation overhead `x`. The note of [expr.new]/22: the block of storage a
non-null allocation result points to and where the created object lives in it.
-/

namespace CppStd.Expressions.Part04

variable (P : ExprParams)

/-! ### [expr.new]/20 (example): the possible calls -/

/-- [expr.new]/19–20: an argument of a call to an allocation function. -/
inductive AllocArg where
  /-- The first argument: the amount of space requested, of type
  `std::size_t`. -/
  | size (bytes : Nat)
  /-- `std::align_val_t(alignof(T))`, the alignment of the allocated type. -/
  | align (T : QualType)
  /-- An argument supplied by the `new-placement` syntax. -/
  | placement (e : TypedExpr)

/-- A call to an allocation function. -/
structure AllocCall where
  /-- `operator new` or `operator new[]`. -/
  name : AllocFunctionName
  /-- The arguments, in order. -/
  args : List AllocArg

/-- [expr.new]/20 (example): the amount of space requested for an allocated
type: `sizeof(T)` for a non-array type, `sizeof(T) * n + x` for "array of `n`
`T`", where `x` is the array allocation overhead. -/
def requestedBytes (sizeOf : QualType → Nat) (overhead : Nat) (allocated : QualType) : Nat :=
  match allocated.ty with
  | .array t (some n) => sizeOf t * n + overhead
  | _ => sizeOf allocated

theorem requestedBytes_nonArray (sizeOf : QualType → Nat) (overhead : Nat) (T : QualType)
    (h : ¬ T.ty.isArray) : requestedBytes sizeOf overhead T = sizeOf T := by
  simp only [requestedBytes]
  split
  · rename_i t n hty; exact absurd hty (fun h' => h (by rw [h']; rfl))
  · rfl

/-- [expr.new]/20 (example): the calls a `new-expression` can result in. The
first is the argument list of the first attempt at overload resolution
([expr.new]/19): the amount requested, then the alignment if the type has
new-extended alignment, then the placement arguments. The second is the
retried argument list, in which the alignment argument is removed or added. -/
def NewExpr.possibleCalls (P : ExprParams) (sizeOf : QualType → Nat) (overhead : Nat)
    (e : NewExpr) : List AllocCall :=
  let amount := requestedBytes sizeOf overhead e.allocated
  let aligned := P.hasExtendedAlignment e.allocated
  let placement := e.placement.map AllocArg.placement
  let name := AllocFunctionName.ofAllocatedType e.allocated
  [{ name, args := AllocArg.size amount :: (if aligned then [AllocArg.align e.allocated] else []) ++ placement },
   { name, args := AllocArg.size amount :: (if aligned then [] else [AllocArg.align e.allocated]) ++ placement }]

theorem possibleCalls_length (sizeOf : QualType → Nat) (overhead : Nat) (e : NewExpr) :
    (e.possibleCalls P sizeOf overhead).length = 2 := by
  simp [NewExpr.possibleCalls]

/-- [expr.new]/19–20: the two possible calls share the amount requested, the
allocation function's name and the placement arguments; they differ only in
the alignment argument, which the first carries exactly when the allocated
type has new-extended alignment and the second exactly otherwise. -/
theorem possibleCalls_eq (sizeOf : QualType → Nat) (overhead : Nat) (e : NewExpr) :
    e.possibleCalls P sizeOf overhead =
      let amount := requestedBytes sizeOf overhead e.allocated
      let aligned := P.hasExtendedAlignment e.allocated
      let placement := e.placement.map AllocArg.placement
      let name := AllocFunctionName.ofAllocatedType e.allocated
      [{ name, args := AllocArg.size amount :: (if aligned then [AllocArg.align e.allocated] else []) ++ placement },
       { name, args := AllocArg.size amount :: (if aligned then [] else [AllocArg.align e.allocated]) ++ placement }] := by
  simp [NewExpr.possibleCalls]

/-- [expr.new]/19: the alignment argument is present in exactly one of the two
possible calls. -/
theorem possibleCalls_oneAligned (sizeOf : QualType → Nat) (overhead : Nat) (e : NewExpr) :
    ((e.possibleCalls P sizeOf overhead).map (fun c => c.args.any (fun a => a matches AllocArg.align _)))
      = [P.hasExtendedAlignment e.allocated, !P.hasExtendedAlignment e.allocated] := by
  rw [possibleCalls_eq]
  cases h : P.hasExtendedAlignment e.allocated <;> simp

/-! ### Checks for the example -/

/-- The type `T` and the argument values `2`, `f` of the example. -/
def exampleAllocT : QualType := .unqual (.fundamental .int)
/-- `2`, of type `int`. -/
def exampleArg2 : TypedExpr := ⟨.unqual (.fundamental .int), .prvalue⟩
/-- `f`, of type `double`. -/
def exampleArgF : TypedExpr := ⟨.unqual (.fundamental .double), .prvalue⟩
/-- `sizeof(int)` is 4 in this model. -/
def exampleSizeOf : QualType → Nat
  | .mk _ (.fundamental .int) => 4
  | _ => 1

/-- `new T`. -/
def exampleNewT : NewExpr := ⟨false, [], exampleAllocT, false⟩
/-- `new(2, f) T`. -/
def exampleNewPlacementT : NewExpr := ⟨false, [exampleArg2, exampleArgF], exampleAllocT, false⟩
/-- `new T[5]`. -/
def exampleNewT5 : NewExpr := ⟨false, [], .unqual (.array exampleAllocT (some 5)), false⟩
/-- `new(2, f) T[5]`. -/
def exampleNewPlacementT5 : NewExpr :=
  ⟨false, [exampleArg2, exampleArgF], .unqual (.array exampleAllocT (some 5)), false⟩

/-- [expr.new]/20 (example): `new T` results in one of the calls
`operator new(sizeof(T))` and `operator new(sizeof(T), std::align_val_t(alignof(T)))`. -/
theorem example_newT (x : Nat) (h : P.hasExtendedAlignment (.mk {} (.fundamental .int)) = false) :
    exampleNewT.possibleCalls P exampleSizeOf x =
      [{ name := .single, args := [.size 4] },
       { name := .single, args := [.size 4, .align exampleAllocT] }] := by
  rw [possibleCalls_eq]
  simp only [exampleNewT, requestedBytes,
    exampleSizeOf, exampleAllocT, AllocFunctionName.ofAllocatedType, QualType.unqual, QualType.ty]
  simp only [h]
  rfl

/-- [expr.new]/20 (example): `new(2,f) T` results in one of the calls
`operator new(sizeof(T), 2, f)` and
`operator new(sizeof(T), std::align_val_t(alignof(T)), 2, f)`. -/
theorem example_newPlacementT (x : Nat) (h : P.hasExtendedAlignment (.mk {} (.fundamental .int)) = false) :
    exampleNewPlacementT.possibleCalls P exampleSizeOf x =
      [{ name := .single, args := [.size 4, .placement exampleArg2, .placement exampleArgF] },
       { name := .single, args := [.size 4, .align exampleAllocT, .placement exampleArg2, .placement exampleArgF] }]
      := by
  rw [possibleCalls_eq]
  simp only [exampleNewPlacementT, requestedBytes,
    exampleSizeOf, exampleAllocT, AllocFunctionName.ofAllocatedType, QualType.unqual, QualType.ty]
  simp only [h]
  rfl

/-- [expr.new]/20 (example): `new T[5]` results in one of the calls
`operator new[](sizeof(T) * 5 + x)` and
`operator new[](sizeof(T) * 5 + x, std::align_val_t(alignof(T)))`. -/
theorem example_newT5 (x : Nat) (h : P.hasExtendedAlignment (.mk {} (.array (.mk {} (.fundamental .int)) (some 5))) = false) :
    exampleNewT5.possibleCalls P exampleSizeOf x =
      [{ name := .array, args := [.size (4 * 5 + x)] },
       { name := .array, args := [.size (4 * 5 + x), .align (.unqual (.array exampleAllocT (some 5)))] }] := by
  rw [possibleCalls_eq]
  simp only [exampleNewT5, requestedBytes,
    exampleSizeOf, exampleAllocT, AllocFunctionName.ofAllocatedType, QualType.unqual, QualType.ty]
  simp only [h]
  rfl

/-- [expr.new]/20 (example): `new(2,f) T[5]` results in one of the calls
`operator new[](sizeof(T) * 5 + x, 2, f)` and
`operator new[](sizeof(T) * 5 + x, std::align_val_t(alignof(T)), 2, f)`. -/
theorem example_newPlacementT5 (x : Nat) (h : P.hasExtendedAlignment (.mk {} (.array (.mk {} (.fundamental .int)) (some 5))) = false) :
    exampleNewPlacementT5.possibleCalls P exampleSizeOf x =
      [{ name := .array, args := [.size (4 * 5 + x), .placement exampleArg2, .placement exampleArgF] },
       { name := .array, args := [.size (4 * 5 + x), .align (.unqual (.array exampleAllocT (some 5))),
         .placement exampleArg2, .placement exampleArgF] }] := by
  rw [possibleCalls_eq]
  simp only [exampleNewPlacementT5, requestedBytes,
    exampleSizeOf, exampleAllocT, AllocFunctionName.ofAllocatedType, QualType.unqual, QualType.ty]
  simp only [h]
  rfl

/-! ### The array allocation overhead -/

/-- [expr.new]/20 (example): the overhead `x` is a non-negative unspecified
value, possibly different for each evaluation of a `new-expression`. -/
structure ArrayOverhead where
  /-- The overhead applied at each evaluation of a `new-expression`. -/
  amount : Nat → Nat

/-- [expr.new]/20 (example): the overhead applied to an array new-expression
that selected the allocation function `f`: none when `f` is the library
placement function `operator new[](std::size_t, void*)`; otherwise the
unspecified amount for that evaluation. -/
def ArrayOverhead.applied (o : ArrayOverhead) (isLibraryPlacementArrayNew : Bool) (evaluation : Nat) :
    Nat :=
  if isLibraryPlacementArrayNew then 0 else o.amount evaluation

/-- [expr.new]/20 (example): the overhead is never applied when the library
placement allocation function is referenced. -/
theorem ArrayOverhead.applied_libraryPlacement (o : ArrayOverhead) (evaluation : Nat) :
    o.applied true evaluation = 0 := by simp [ArrayOverhead.applied]

/-- [expr.new]/20 (example): the result of an array new-expression is
offset by the overhead from the value returned by the allocation function; for
a non-array type the result is the returned pointer. -/
def NewExpr.resultAddress (e : NewExpr) (returned : Nat) (overhead : Nat) : Nat :=
  returned + if e.allocated.ty.isArray then overhead else 0

theorem resultAddress_nonArray (e : NewExpr) (returned : Nat) (overhead : Nat)
    (h : ¬ e.allocated.ty.isArray) : e.resultAddress returned overhead = returned := by
  simp only [NewExpr.resultAddress]
  rw [ite_eq_right (fun hc => h hc), Nat.add_zero]

theorem resultAddress_array (t : QualType) (n : Option Nat) (returned overhead : Nat) :
    NewExpr.resultAddress ⟨false, [], .mk {} (.array t n), false⟩ returned overhead
      = returned + overhead := by
  simp [NewExpr.resultAddress, QualType.ty, CppType.isArray]

/-- [expr.new]/20 (example): the amount passed to `operator new[]` exceeds
`sizeof(T) * n` by exactly the amount by which the result is offset. -/
theorem requestedBytes_array_offset (sizeOf : QualType → Nat) (t : QualType) (n : Nat) (overhead : Nat)
    (returned : Nat) :
    requestedBytes sizeOf overhead (.mk {} (.array t (some n)))
      = sizeOf t * n + (NewExpr.resultAddress ⟨false, [], .mk {} (.array t (some n)), false⟩ returned
          overhead - returned) := by
  rw [resultAddress_array]
  simp only [requestedBytes, QualType.ty]
  omega

/-! ### [expr.new]/22 (note): the block of storage -/

/-- [expr.new]/22 (note): the block of storage a non-null allocation result
points to. -/
structure StorageBlock where
  /-- Its address (the value returned by the allocation function). -/
  address : Nat
  /-- Its size in bytes. -/
  size : Nat
  deriving Repr

/-- [expr.new]/22 (note): the assumptions on a block of storage returned for
a request of `requested` bytes: it is of the requested size, so space for the
object has been reserved, and it is appropriately aligned for every type of
fundamental alignment ([basic.align]). -/
structure StorageBlock.suitable (P : ExprParams) (b : StorageBlock) (requested : Nat) : Prop where
  /-- The block is of the requested size. -/
  ofRequestedSize : b.size = requested
  /-- The block is appropriately aligned for objects of any type with
  fundamental alignment. -/
  aligned : ∀ T, ¬ P.hasExtendedAlignment T → P.alignOf T ∣ b.address

/-- [expr.new]/22 (note): the address of the created object is the address of
the block, except that for an array it is offset by the array allocation
overhead. -/
def createdObjectAddress (b : StorageBlock) (allocated : QualType) (overhead : Nat) : Nat :=
  b.address + if allocated.ty.isArray then overhead else 0

/-- [expr.new]/22 (note): for a non-array allocated type the created object
is at the address of the block. -/
theorem createdObjectAddress_nonArray (b : StorageBlock) (T : QualType) (overhead : Nat)
    (h : ¬ T.ty.isArray) : createdObjectAddress b T overhead = b.address := by
  simp only [createdObjectAddress]
  rw [ite_eq_right (fun hc => h hc), Nat.add_zero]

/-- [expr.new]/22 (note): for an array the created object need not be at the
address of the block. -/
theorem createdObjectAddress_array_ne (b : StorageBlock) (t : QualType) (n : Option Nat)
    (overhead : Nat) (h : 0 < overhead) :
    createdObjectAddress b (.mk {} (.array t n)) overhead ≠ b.address := by
  show b.address + overhead ≠ b.address
  omega

/-- [expr.new]/21–22: the block of storage denoted by a non-null allocation
result; a null result denotes no block. -/
def AllocationResult.block (requested : Nat) : AllocationResult → Option StorageBlock
  | .storage address => some ⟨address, requested⟩
  | .null => none

/-- [expr.new]/22 (note): when the allocation function returns a non-null
value `returned`, the result of the new-expression is the address of the
created object in the block of storage at `returned`. -/
theorem resultAddress_inBlock (e : NewExpr) (returned overhead : Nat) :
    e.resultAddress returned overhead
      = createdObjectAddress ⟨returned, 0⟩ e.allocated overhead := rfl

/-- [expr.new]/22 (note): a non-null allocation result denotes a block of the
requested size; a null result denotes no block. -/
theorem AllocationResult.block_size (requested : Nat) (r : AllocationResult) :
    ∀ b ∈ r.block requested, b.size = requested := by
  cases r <;> simp [AllocationResult.block]

/-- [expr.new]/22 (note): since the block is of the requested size and the
amount requested is `sizeof(T)`, resp. `sizeof(T) * n + x`, the space passed to
the allocation function is at least the size of the created object's type
([expr.new]/16), given that the size of an array is the size of an element
times the number of elements ([expr.sizeof]/2). -/
theorem sizeOfAllocated_le_requested (sizeOf : QualType → Nat) (overhead : Nat)
    (arraySize : ∀ cv t n, sizeOf (.mk cv (.array t (some n))) = sizeOf t * n)
    (allocated : QualType) : sizeOf allocated ≤ requestedBytes sizeOf overhead allocated := by
  cases allocated with
  | mk cv ty =>
    cases ty with
    | array t bound =>
      cases bound with
      | none => simp only [requestedBytes, QualType.ty, Nat.le_refl]
      | some n =>
        simp only [requestedBytes, QualType.ty, arraySize]
        omega
    | _ => simp only [requestedBytes, QualType.ty, Nat.le_refl]

/-- [expr.new]/22 (note): a non-null allocation result for a request of
`requested` bytes points to a block whose size is that request; the block is
assumed suitable. -/
theorem AllocationResult.block_suitable (P : ExprParams) (b : StorageBlock)
    (requested : Nat) (hs : b.suitable P requested) : b.size = requested := hs.ofRequestedSize

/-! ### [expr.new]/30 (example): selecting the matching deallocation function -/

/-- `std::size_t`, the second parameter type of the allocation function of the
first example. -/
def sizeTParam (P : ExprParams) : QualType := .unqual (.fundamental P.sizeT)
/-- `A&`, the second parameter type of the placement allocation function of the
second example. -/
def lvalueRefA : QualType := .mk {} (.reference .lvalue (.unqual (.class_ ⟨0x41⟩)))
/-- `A<0>&`, the second parameter type of the third and fourth examples. -/
def lvalueRefA0 : QualType := .mk {} (.reference .lvalue (.unqual (.class_ ⟨0x4130⟩)))
/-- `A<I>&`, the second parameter type of the template `operator delete` of the
third and fourth examples after deduction for `I` ≠ 0. -/
def lvalueRefAI : QualType := .mk {} (.reference .lvalue (.unqual (.class_ ⟨0x4149⟩)))

/-- A deallocation function candidate with parameter-type-list `ps` (ignoring
the first parameter), not deleted, accessible, usual iff `usual`. -/
def deallocCandidate (ps : List QualType) (usual : Bool) : DeallocationFunction :=
  { params := ps, constraintsSatisfied := true, deleted := false, accessible := true, usual }

/-- [expr.new]/30 (example 1): `S` declares a placement allocation function
`operator new(std::size_t, std::size_t)` and a usual deallocation function
`operator delete(void*, std::size_t)`; the latter matches the allocation
function, so `new (0) S` is ill-formed. -/
theorem example_matchingUsualDelete (P : ExprParams)
    (sameParams : List QualType → List QualType → Bool)
    (h : sameParams [sizeTParam P] [sizeTParam P] = true) :
    PlacementDeallocation.select sameParams [deallocCandidate [sizeTParam P] true] [sizeTParam P]
      = some (deallocCandidate [sizeTParam P] true)
      ∧ ¬ PlacementDeallocation.selectionWellFormed sameParams
          [deallocCandidate [sizeTParam P] true] [sizeTParam P] := by
  refine ⟨?_, ?_⟩
  · simp [PlacementDeallocation.select, deallocCandidate, h]
  · intro hw
    have := hw (deallocCandidate [sizeTParam P] true) (by simp [PlacementDeallocation.select, deallocCandidate, h])
    simp [deallocCandidate] at this

/-- [expr.new]/30 (example 2): `operator delete(void*, A&)` generated from the
function template `#2` by deduction is selected for the placement allocation
function `operator new(std::size_t, A&)`. -/
theorem example_templateSpecializationSelected
    (sameParams : List QualType → List QualType → Bool)
    (h : sameParams [lvalueRefA] [lvalueRefA] = true) :
    PlacementDeallocation.select sameParams [deallocCandidate [lvalueRefA] false] [lvalueRefA]
      = some (deallocCandidate [lvalueRefA] false) := by
  simp [PlacementDeallocation.select, deallocCandidate, h]

/-- [expr.new]/30 (example 3): with `operator delete(void*, A<I>&)` and
`operator delete(void*, A<0>&)` both matching `operator new(std::size_t,
A<0>&)`, two candidates remain and no deallocation function is selected. -/
theorem example_twoCandidatesRemain
    (sameParams : List QualType → List QualType → Bool)
    (h0 : sameParams [lvalueRefA0] [lvalueRefA0] = true)
    (hI : sameParams [lvalueRefAI] [lvalueRefA0] = true) :
    PlacementDeallocation.select sameParams
      [deallocCandidate [lvalueRefAI] false, deallocCandidate [lvalueRefA0] false] [lvalueRefA0]
      = none := by
  simp [PlacementDeallocation.select, deallocCandidate, h0, hI]

/-- [expr.new]/30 (example 4): the template `operator delete(void*, A<I>&)`
with the constraint `I > 0` has no specialization satisfying the constraints
for `I` = 0, so only `#2` remains and is selected. -/
theorem example_constrainedTemplateRemoved
    (sameParams : List QualType → List QualType → Bool)
    (h : sameParams [lvalueRefA0] [lvalueRefA0] = true) :
    PlacementDeallocation.select sameParams
      [⟨[lvalueRefAI], false, false, true, false⟩, deallocCandidate [lvalueRefA0] false] [lvalueRefA0]
      = some (deallocCandidate [lvalueRefA0] false) := by
  simp [PlacementDeallocation.select, deallocCandidate, h]

end CppStd.Expressions.Part04

import CppStd.Numerics.Part04.RefArrays

/-!
# Conversions from the reference templates, complexity requirements, object
level compound assignment, and worked examples with `int` elements
-/

namespace CppStd.Numerics.Part04

namespace Store
variable {T : Type}

/-- [valarray.cons]/10 `valarray(const slice_array<T>&)`,
`valarray(const gslice_array<T>&)`, `valarray(const mask_array<T>&)`,
`valarray(const indirect_array<T>&)`: these conversion constructors convert
one of the four reference templates to a `valarray` — the new array holds
the elements the reference object refers to. -/
def ofRef (s : Store T) (r : SubsetRef) : Outcome (Valarray T) :=
  match s.objs r.array with
  | none => .undefined
  | some o =>
    if o.generation = r.generation then o.value.subscriptConst r.selector else .undefined

/-- [valarray.assign]/10–11 `valarray& operator=(const slice_array<T>&)`
and the `gslice_array`, `mask_array`, `indirect_array` overloads: assign
the result of a generalized subscripting operation directly to the array
`a`. /10 *Preconditions*: the length of the array to which the argument
refers equals `size()`; the value of an element in the left-hand side
does not depend on the value of another element in that left-hand side. -/
def assignRef (s : Store T) (a : ArrayId) (r : SubsetRef) : Outcome (Store T) :=
  match s.objs a with
  | none => .undefined
  | some o =>
    (s.ofRef r).bind (fun v =>
      Outcome.expects (v.size == o.value.size) (.ok (s.write a v)))

/-- [valarray.cons]/10: converting the reference object returned by the
non-const subscript gives the same array as the const subscript. -/
theorem ofRef_subscriptRef (s : Store T) (a : ArrayId) (sel : Selector) (r : SubsetRef)
    (o : ArrayObject T) (ho : s.objs a = some o) (h : s.subscriptRef a sel = .ok r) :
    s.ofRef r = o.value.subscriptConst sel := by
  unfold subscriptRef at h
  simp only [ho] at h
  generalize (decide (o.value.HasAll sel.indices) && _) = c at h
  cases c <;> simp [Outcome.expects] at h
  subst h; simp [ofRef, ho]

/-- [valarray.assign]/10: assigning a subset whose length differs from
`size()` is undefined behavior. -/
theorem assignRef_size_mismatch (s : Store T) (a : ArrayId) (r : SubsetRef) (o : ArrayObject T)
    (v : Valarray T) (ho : s.objs a = some o) (hv : s.ofRef r = .ok v)
    (hne : v.size ≠ o.value.size) : s.assignRef a r = .undefined := by
  simp [assignRef, ho, hv, Outcome.bind, Outcome.expects, hne]

/-- [valarray.cassign]/2–4, /7–8 compound assignment on an array object:
the value is replaced in place. -/
def compoundAssign (E : ElementType T) (op : BinaryOp) (s : Store T) (a : ArrayId)
    (v : Valarray T) : Option (Outcome (Store T)) :=
  match s.objs a with
  | none => some .undefined
  | some o => (o.value.compoundAssign E op v).map (fun out => out.map (fun r => s.write a r))

/-- [valarray.cassign]/5, /9 *Remarks*: the appearance of an array on the
left-hand side of a compound assignment does not invalidate references or
pointers to the elements of the array. -/
theorem compoundAssign_valid (E : ElementType T) (op : BinaryOp) (s s' : Store T) (a : ArrayId)
    (v : Valarray T) (h : s.compoundAssign E op a v = some (.ok s')) (r : Position)
    (hr : s.Valid r) : s'.Valid r := by
  unfold compoundAssign at h
  split at h
  · cases h
  · rename_i o ho
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨out, _, hout⟩ := h
    cases out with
    | ok w => simp only [Outcome.map] at hout; cases hout; exact valid_write s a w r hr
    | undefined => cases hout
    | contractViolation => cases hout

end Store

/-! ## Complexity requirements -/

/-- The complexity requirements of [valarray.cons]/8, [valarray.assign]/6
and [valarray.members]/2, /4, as bounds on the number of basic operations
an implementation performs as a function of the array length. -/
structure ValarrayCosts where
  /-- Cost of `valarray(valarray&&)`. -/
  moveConstruct : Nat → Nat
  /-- Cost of `operator=(valarray&&)`. -/
  moveAssign : Nat → Nat
  /-- Cost of `swap(valarray&)`. -/
  swap : Nat → Nat
  /-- Cost of `size()`. -/
  size : Nat → Nat
  /-- [valarray.cons]/8: constant. -/
  moveConstruct_constant : Complexity.constant.Bounds moveConstruct
  /-- [valarray.assign]/6: linear. -/
  moveAssign_linear : Complexity.linear.Bounds moveAssign
  /-- [valarray.members]/2: constant. -/
  swap_constant : Complexity.constant.Bounds swap
  /-- [valarray.members]/4: constant time. -/
  size_constant : Complexity.constant.Bounds size

/-- The requirements are satisfiable: an implementation that swaps three
pointers and destroys the old elements on move assignment. -/
def ValarrayCosts.pointerSwap : ValarrayCosts where
  moveConstruct := fun _ => 3
  moveAssign := fun n => n + 3
  swap := fun _ => 3
  size := fun _ => 1
  moveConstruct_constant := ⟨3, fun _ => Nat.le_refl _⟩
  moveAssign_linear := ⟨3, fun n => by show n + 3 ≤ 3 * (n + 1); omega⟩
  swap_constant := ⟨3, fun _ => Nat.le_refl _⟩
  size_constant := ⟨1, fun _ => Nat.le_refl _⟩

/-! ## Worked examples with `int`-like elements -/

/-- An arithmetic element type for the examples: integers with
`* / % + -` (and the corresponding compound assignments), the comparisons,
unary `+ - ~`, `!`, `abs` and `pow`. Like `double`, it has no bitwise or
shift operators and (being integral) no other transcendental function, so
the *Mandates* of those members fail for it. -/
def intElement : ElementType Int where
  valueInit := 0
  binary := fun o => match o with
    | .mul => some (· * ·) | .div => some Int.tdiv | .mod => some Int.tmod
    | .add => some (· + ·) | .sub => some (· - ·)
    | _ => none
  compound := fun o => match o with
    | .mul => some (· * ·) | .div => some Int.tdiv | .mod => some Int.tmod
    | .add => some (· + ·) | .sub => some (· - ·)
    | _ => none
  logical := fun o => some (match o with
    | .eq => fun a b => a == b | .ne => fun a b => a != b
    | .lt => fun a b => decide (a < b) | .gt => fun a b => decide (a > b)
    | .le => fun a b => decide (a ≤ b) | .ge => fun a b => decide (a ≥ b)
    | .land => fun a b => a != 0 && b != 0 | .lor => fun a b => a != 0 || b != 0)
  unary := fun o => some (match o with
    | .plus => id | .minus => Int.neg | .compl => fun a => -a - 1)
  lnot := some (fun a => a == 0)
  unaryFn := fun f => match f with
    | .abs => some (fun a => (a.natAbs : Int))
    | _ => none
  binaryFn := fun f => match f with
    | .pow => some (fun a b => a ^ b.toNat)
    | .atan2 => none

namespace Valarray

/-- The array `{1, 2, 3, 4, 5}` used in the examples below. -/
def iota5 : Valarray Int := ⟨[1, 2, 3, 4, 5]⟩

/-- [valarray.cons]/2: `valarray<int>(3)` has three value-initialized
elements. -/
example : ofSize intElement 3 = ⟨[0, 0, 0]⟩ := by decide

/-- [valarray.cons]/4–5: `valarray(p, n)` copies the first `n` values; it
is undefined behavior if `[p, p + n)` is not a valid range. -/
example : (ofPointer [1, 2, 3] 2).result? = some (⟨[1, 2]⟩ : Valarray Int) ∧
    (ofPointer [1, 2, 3] 4 : Outcome (Valarray Int)).behavior = .undefined := by decide

/-- [valarray.members]/13 example: with argument `-2` the first two elements
of the result are value-initialized and the third is the first element of
`*this`, etc. -/
example : shift intElement iota5 (-2) = ⟨[0, 0, 1, 2, 3]⟩ := by decide

/-- [valarray.members]/12: a positive argument shifts left. -/
example : shift intElement iota5 2 = ⟨[3, 4, 5, 0, 0]⟩ := by decide

/-- [valarray.members]/14: a non-negative `n` shifts circularly left `n`
places; a negative `n` shifts circularly right `-n` places. -/
example : cshift iota5 2 = ⟨[3, 4, 5, 1, 2]⟩ ∧ cshift iota5 (-2) = ⟨[4, 5, 1, 2, 3]⟩ ∧
    cshift iota5 7 = cshift iota5 2 := by decide

/-- [valarray.members]/5–11: `sum`, `min`, `max`; undefined on an empty
array. -/
example : (sum intElement iota5).map Outcome.result? = some (some 15) ∧
    (min intElement iota5).map Outcome.result? = some (some 1) ∧
    (max intElement iota5).map Outcome.result? = some (some 5) ∧
    (min intElement empty).map Outcome.behavior = some .undefined ∧
    (sum intElement empty).map Outcome.behavior = some .undefined := by decide

/-- [valarray.binary]/2–3, /5: element-wise binary operators; arrays of
different lengths give undefined behavior. -/
example : ((binary intElement .add iota5 iota5).map Outcome.result?)
      = some (some ⟨[2, 4, 6, 8, 10]⟩) ∧
    (binary intElement .add iota5 ⟨[1]⟩).map Outcome.behavior = some .undefined ∧
    binaryArrayValue intElement .mul iota5 3 = some ⟨[3, 6, 9, 12, 15]⟩ ∧
    binaryValueArray intElement .sub 10 iota5 = some ⟨[9, 8, 7, 6, 5]⟩ := by decide

/-- [valarray.comparison]/2–3, /5: element-wise comparison yields
`valarray<bool>`. -/
example : (logical intElement .lt iota5 (cshift iota5 1)).map Outcome.result?
      = some (some ⟨[true, true, true, true, false]⟩) ∧
    logicalArrayValue intElement .ge iota5 3 = some ⟨[false, false, true, true, true]⟩ := by
  decide

/-- [valarray.unary]/1–2: unary operators apply to each element. -/
example : unary intElement .minus iota5 = some ⟨[-1, -2, -3, -4, -5]⟩ ∧
    lnot intElement ⟨[0, 1]⟩ = some ⟨[true, false]⟩ := by decide

/-- [valarray.cassign]/2–4, /7–8: compound assignment. -/
example : (compoundAssign intElement .mul iota5 iota5).map Outcome.result?
      = some (some ⟨[1, 4, 9, 16, 25]⟩) ∧
    compoundAssignValue intElement .add iota5 10 = some ⟨[11, 12, 13, 14, 15]⟩ := by decide

/-- [valarray.transcend]/1: `abs` and `pow` apply element-wise; for a
function with no unique unqualified candidate (here `sin` on integers) the
call is ill-formed. -/
example : applyUnaryFn intElement .abs ⟨[-1, 2, -3]⟩ = some ⟨[1, 2, 3]⟩ ∧
    applyBinaryFnArrayValue intElement .pow iota5 2 = some ⟨[1, 4, 9, 16, 25]⟩ ∧
    unaryFnMandates intElement .sin = .illFormed ∧
    binaryMandates intElement .xor = .illFormed ∧
    compoundMandates intElement .shl = .illFormed ∧
    binaryMandates intElement .add = .wellFormed := by decide

/-- [valarray.members]/15–16: `apply` and `resize`. -/
example : apply iota5 (· * 2) = ⟨[2, 4, 6, 8, 10]⟩ ∧ resize iota5 2 7 = ⟨[7, 7]⟩ ∧
    resizeDefault intElement iota5 3 = ⟨[0, 0, 0]⟩ := by decide

/-- [slice.arr.comp.assign]/1: `a[slice(0, 3, 2)] += b`. -/
example : (subsetCompoundAssign intElement .add iota5 (.slice (.ofArgs 0 3 2))
      ⟨[10, 20, 30]⟩).map Outcome.result? = some (some ⟨[11, 2, 23, 4, 35]⟩) := by decide

/-- [gslice.array.comp.assign]/1: `a[gslice(0, {2, 2}, {3, 1})] *= b`. -/
example : (subsetCompoundAssign intElement .mul iota5 (.gslice (.ofArgs 0 ⟨[2, 2]⟩ ⟨[3, 1]⟩))
      ⟨[2, 2, 2, 2]⟩).map Outcome.result? = some (some ⟨[2, 4, 3, 8, 10]⟩) := by decide

/-- [mask.array.comp.assign]/1 and [mask.array.fill]/1. -/
example : (subsetCompoundAssign intElement .sub iota5 (.mask ⟨[true, false, true]⟩)
      ⟨[1, 1]⟩).map Outcome.result? = some (some ⟨[0, 2, 2, 4, 5]⟩) ∧
    (iota5.subsetFill (.mask ⟨[false, true, false, true]⟩) 0).result?
      = some ⟨[1, 0, 3, 0, 5]⟩ := by decide

/-- [indirect.array.comp.assign]/1–2 and [indirect.array.fill]/1: compound
assignment through distinct indices; a repeated index is undefined
behavior. -/
example : (subsetCompoundAssign intElement .add iota5 (.indirect ⟨[4, 0]⟩)
      ⟨[100, 200]⟩).map Outcome.result? = some (some ⟨[201, 2, 3, 4, 105]⟩) ∧
    (subsetCompoundAssign intElement .add iota5 (.indirect ⟨[4, 4]⟩)
      ⟨[100, 200]⟩).map Outcome.behavior = some .undefined ∧
    (iota5.subsetFill (.indirect ⟨[1, 3]⟩) 9).result? = some ⟨[1, 9, 3, 9, 5]⟩ := by decide

/-- [gslice.array.fill]/1 and [gslice.array.assign]/1 on a 2×2 block. -/
example : (iota5.subsetFill (.gslice (.ofArgs 1 ⟨[2, 2]⟩ ⟨[2, 1]⟩)) 0).result?
      = some ⟨[1, 0, 0, 0, 0]⟩ ∧
    (iota5.subsetAssign (.gslice (.ofArgs 1 ⟨[2, 2]⟩ ⟨[2, 1]⟩)) ⟨[6, 7, 8, 9]⟩).result?
      = some ⟨[1, 6, 7, 8, 9]⟩ := by decide

/-- [slice.arr.assign]/1 copy assignment between reference objects:
`a[slice(0, 2, 1)] = b[slice(3, 2, 1)]`. -/
example : (iota5.subsetAssignFrom (.slice (.ofArgs 0 2 1)) iota5 (.slice (.ofArgs 3 2 1))).result?
    = some ⟨[4, 5, 3, 4, 5]⟩ := by decide

end Valarray

end CppStd.Numerics.Part04

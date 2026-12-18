import CppStd.Algorithms.Part07.Uninit

/-!
# [uninitialized.copy], [uninitialized.move]

Source and destination live in the same storage `Mem α`, so that the
non-overlap preconditions are statable. The source range must hold objects
with values; the destination range is constructed by placement new.
-/

namespace CppStd.Algorithms.Part07

/-- How the element at the source iterator is used to initialize the new
object: the new value, and the new state of the source object if the
initialization modifies it (`none`: source untouched). -/
abbrev Transfer (ε α : Type) := α → Except ε (α × Option α)

/-- `value_type(*first)`: copy-initialization from the lvalue `*first`
([uninitialized.copy]/2, /5); the source is not modified. -/
def ElemType.copyTransfer (E : ElemType ε α) : Transfer ε α :=
  fun v => (E.copy v).map (fun nv => (nv, none))

/-- `value_type(`*`deref-move`*`(first))` ([uninitialized.move]/2, /7) and
`T(ranges::iter_move(ifirst))` ([uninitialized.move]/4), given
`decltype(*it)` (`iter_reference_t`):

* if it is an lvalue reference, the argument is the xvalue
  `std::move(*it)` ([specialized.algorithms.general]/4): the element is
  moved from and left in the state the move constructor leaves it;
* otherwise `*it` is passed on as is; when it is a prvalue the new object
  is initialized from that temporary and the source element is untouched;
  when it is already an rvalue reference the element is moved from. -/
def ElemType.moveTransfer (E : ElemType ε α) (reference : CppType) : Transfer ε α :=
  match callCategory (derefMoveType reference) with
  | .prvalue => fun v => .ok (v, none)
  | _ => fun v => (E.move v).map (fun (nv, s) => (nv, some s))

/-- One iteration `::new (voidify(*dst)) T(arg(*src))`. Reading through
`src` requires an object with a value there (reading raw storage or an
indeterminate value is undefined behavior, [basic.indet], [basic.life]). -/
def transferStep (xfer : Transfer ε α) (src dst : Nat) (m : Mem α) : Outcome ε Nat × Mem α :=
  match m.cells[src]? with
  | some (.value v) =>
    match xfer v with
    | .error e => (.threw e, m)
    | .ok (nv, s') =>
      let m1 : Mem α :=
        match s' with
        | none => m
        | some s => { m with cells := m.cells.set src (.value s) }
      placementNew dst (.ok (some nv)) m1
  | _ => (.undefined, m)

/-- The common loop of [uninitialized.copy] and [uninitialized.move]:
`n` iterations of `transferStep`, advancing both iterators, with the
exception rule of [specialized.algorithms.general]/2. Returns the advanced
iterators `(ifirst + n, ofirst + n)`. -/
def transferN (C : CleanupOrder) (xfer : Transfer ε α) (ifirst ofirst n : Nat) (m : Mem α) :
    Outcome ε (Nat × Nat) × Mem α :=
  let r := guardedLoop C (fun k m => transferStep xfer (ifirst + k) (ofirst + k) m) n 0 [] m
  (r.1.map (fun _ => (ifirst + n, ofirst + n)), r.2)

/-- `in_out_result<I, O>` ([algorithm.syn], owning subclause):
`uninitialized_copy_result`, `uninitialized_copy_n_result`,
`uninitialized_move_result` and `uninitialized_move_n_result` are aliases
of it. -/
structure InOutResult where
  in_ : Nat
  out : Nat
  deriving Repr, DecidableEq

/-- `in_out_result<borrowed_iterator_t<IR>, borrowed_iterator_t<OR>>`. -/
structure BorrowedInOutResult where
  in_ : BorrowedIter
  out : BorrowedIter
  deriving Repr, DecidableEq

section
variable {ε α : Type} (C : CleanupOrder)

/-- Shared specification of `uninitialized_copy(first, last, result)`
([uninitialized.copy]/1–3) and `uninitialized_move(first, last, result)`
([uninitialized.move]/1–2).

*Preconditions*: `result`+\[0, `last - first`) does not overlap with
`[first, last)` (violation: undefined behavior). `[first, last)` must be a
valid range. *Returns*: the advanced `result`. -/
def stdTransfer (xfer : Transfer ε α) (first last result : Nat) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  if first ≤ last ∧ rangesOverlap result (last - first) first (last - first) = false then
    let r := transferN C xfer first result (last - first) m
    (r.1.map (·.2), r.2)
  else (.undefined, m)

/-- Shared specification of the `ranges` iterator-sentinel overloads
`ranges::uninitialized_copy(ifirst, ilast, ofirst, olast)`
([uninitialized.copy]/4–5) and `ranges::uninitialized_move`
([uninitialized.move]/3–4).

*Preconditions*: `[ofirst, olast)` does not overlap with `[ifirst, ilast)`.
The loop `for (; ifirst != ilast && ofirst != olast; ++ofirst, (void)++ifirst)`
stops at the end of the shorter range. *Returns*:
`{std::move(ifirst), ofirst}`. -/
def rangesTransfer (xfer : Transfer ε α) (ifirst ilast ofirst olast : Nat) (m : Mem α) :
    Outcome ε InOutResult × Mem α :=
  if ifirst ≤ ilast ∧ ofirst ≤ olast ∧
      rangesOverlap ofirst (olast - ofirst) ifirst (ilast - ifirst) = false then
    let r := transferN C xfer ifirst ofirst (min (ilast - ifirst) (olast - ofirst)) m
    (r.1.map (fun p => ⟨p.1, p.2⟩), r.2)
  else (.undefined, m)

/-- Shared specification of the range overloads
`ranges::uninitialized_copy(IR&& in_range, OR&& out_range)`
([uninitialized.copy]/4–5) and `ranges::uninitialized_move`
([uninitialized.move]/3–4): as the iterator-sentinel overload on
`ranges::begin`/`ranges::end`, with results converted to
`borrowed_iterator_t`. -/
def rangesTransferR (xfer : Transfer ε α) (inR outR : Range) (m : Mem α) :
    Outcome ε BorrowedInOutResult × Mem α :=
  let r := rangesTransfer C xfer inR.first inR.last outR.first outR.last m
  (r.1.map (fun p => ⟨borrowedIter inR.borrowed p.in_, borrowedIter outR.borrowed p.out⟩), r.2)

/-- Shared specification of `uninitialized_copy_n(first, n, result)`
([uninitialized.copy]/6–8) and `uninitialized_move_n(first, n, result)`
([uninitialized.move]/6–7).

*Preconditions*: `result`+\[0, `n`) does not overlap with `first`+\[0, `n`).
The loop runs while `n > 0`. Returns both advanced iterators; the copy
form returns `result` only, the move form the pair `{first, result}`. -/
def stdTransferN (xfer : Transfer ε α) (first : Nat) (n : Int) (result : Nat) (m : Mem α) :
    Outcome ε (Nat × Nat) × Mem α :=
  if rangesOverlap result n.toNat first n.toNat = false then
    transferN C xfer first result n.toNat m
  else (.undefined, m)

/-- Shared specification of `ranges::uninitialized_copy_n(ifirst, n, ofirst, olast)`
([uninitialized.copy]/9–10) and `ranges::uninitialized_move_n`
([uninitialized.move]/8–9).

*Preconditions*: `[ofirst, olast)` does not overlap with `ifirst`+\[0, `n`).
*Effects*: equivalent to
```
auto t = uninitialized_X(counted_iterator(std::move(ifirst), n),
                         default_sentinel, ofirst, olast);
return {std::move(t.in).base(), t.out};
```
(`counted_iterator(i, n)` requires `n >= 0`, [counted.iter.const].) -/
def rangesTransferN (xfer : Transfer ε α) (ifirst : Nat) (n : Int) (ofirst olast : Nat)
    (m : Mem α) : Outcome ε InOutResult × Mem α :=
  if 0 ≤ n then
    let c : CountedIter := ⟨ifirst, n.toNat⟩
    let t := rangesTransfer C xfer c.toRange.1 c.toRange.2 ofirst olast m
    (t.1.map (fun t => ⟨(c.advance (t.in_ - c.base)).base, t.out⟩), t.2)
  else (.undefined, m)

variable (E : ElemType ε α)

/-! ## [uninitialized.copy] -/

/-- [uninitialized.copy]/1–3: `uninitialized_copy(first, last, result)`.
*Returns*: `result` (as advanced by the loop). -/
def uninitializedCopy (first last result : Nat) (m : Mem α) : Outcome ε Nat × Mem α :=
  stdTransfer C E.copyTransfer first last result m

/-- [uninitialized.copy]/4–5:
`ranges::uninitialized_copy(ifirst, ilast, ofirst, olast)`. -/
def Ranges.uninitializedCopy (ifirst ilast ofirst olast : Nat) (m : Mem α) :
    Outcome ε InOutResult × Mem α :=
  rangesTransfer C E.copyTransfer ifirst ilast ofirst olast m

/-- [uninitialized.copy]/4–5: `ranges::uninitialized_copy(in_range, out_range)`. -/
def Ranges.uninitializedCopyR (inR outR : Range) (m : Mem α) :
    Outcome ε BorrowedInOutResult × Mem α :=
  rangesTransferR C E.copyTransfer inR outR m

/-- [uninitialized.copy]/6–8: `uninitialized_copy_n(first, n, result)`.
*Returns*: `result`. -/
def uninitializedCopyN (first : Nat) (n : Int) (result : Nat) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  let r := stdTransferN C E.copyTransfer first n result m
  (r.1.map (·.2), r.2)

/-- [uninitialized.copy]/9–10:
`ranges::uninitialized_copy_n(ifirst, n, ofirst, olast)`. -/
def Ranges.uninitializedCopyN (ifirst : Nat) (n : Int) (ofirst olast : Nat) (m : Mem α) :
    Outcome ε InOutResult × Mem α :=
  rangesTransferN C E.copyTransfer ifirst n ofirst olast m

/-! ## [uninitialized.move] -/

/-- [uninitialized.move]/1–2: `uninitialized_move(first, last, result)`;
`reference` is `decltype(*first)`. Returns `result`. -/
def uninitializedMove (reference : CppType) (first last result : Nat) (m : Mem α) :
    Outcome ε Nat × Mem α :=
  stdTransfer C (E.moveTransfer reference) first last result m

/-- [uninitialized.move]/3–4:
`ranges::uninitialized_move(ifirst, ilast, ofirst, olast)`. If an exception
is thrown, the elements already moved from stay in their moved-from state
(note in /5). -/
def Ranges.uninitializedMove (reference : CppType) (ifirst ilast ofirst olast : Nat)
    (m : Mem α) : Outcome ε InOutResult × Mem α :=
  rangesTransfer C (E.moveTransfer reference) ifirst ilast ofirst olast m

/-- [uninitialized.move]/3–4: `ranges::uninitialized_move(in_range, out_range)`. -/
def Ranges.uninitializedMoveR (reference : CppType) (inR outR : Range) (m : Mem α) :
    Outcome ε BorrowedInOutResult × Mem α :=
  rangesTransferR C (E.moveTransfer reference) inR outR m

/-- [uninitialized.move]/6–7: `uninitialized_move_n(first, n, result)`.
Returns `pair{first, result}`. -/
def uninitializedMoveN (reference : CppType) (first : Nat) (n : Int) (result : Nat)
    (m : Mem α) : Outcome ε (Nat × Nat) × Mem α :=
  stdTransferN C (E.moveTransfer reference) first n result m

/-- [uninitialized.move]/8–9:
`ranges::uninitialized_move_n(ifirst, n, ofirst, olast)`. -/
def Ranges.uninitializedMoveN (reference : CppType) (ifirst : Nat) (n : Int)
    (ofirst olast : Nat) (m : Mem α) : Outcome ε InOutResult × Mem α :=
  rangesTransferN C (E.moveTransfer reference) ifirst n ofirst olast m

end

/-! ## Properties -/

/-- [uninitialized.copy]/1, /4, /6, /9 and [uninitialized.move]/1, /3, /6,
/8: violating the non-overlap precondition is undefined behavior. -/
theorem stdTransfer_overlap_undefined (C : CleanupOrder) (xfer : Transfer ε α)
    (first last result : Nat) (m : Mem α)
    (h : rangesOverlap result (last - first) first (last - first) = true) :
    (stdTransfer C xfer first last result m).1.behavior = .undefined := by
  simp [stdTransfer, h, Outcome.behavior]

/-- See `stdTransfer_overlap_undefined`. -/
theorem rangesTransfer_overlap_undefined (C : CleanupOrder) (xfer : Transfer ε α)
    (ifirst ilast ofirst olast : Nat) (m : Mem α)
    (h : rangesOverlap ofirst (olast - ofirst) ifirst (ilast - ifirst) = true) :
    (rangesTransfer C xfer ifirst ilast ofirst olast m).1.behavior = .undefined := by
  simp [rangesTransfer, h, Outcome.behavior]

/-- [uninitialized.copy]/3 (*Returns*): when `uninitialized_copy` returns,
it returns `result + (last - first)`. -/
theorem stdTransfer_returns (C : CleanupOrder) (xfer : Transfer ε α)
    (first last result : Nat) (m : Mem α) (r : Nat)
    (h : (stdTransfer C xfer first last result m).1 = .returned r) :
    r = result + (last - first) := by
  unfold stdTransfer at h
  split at h
  · simp only [transferN] at h
    cases hg : (guardedLoop C (fun k m => transferStep xfer (first + k) (result + k) m)
        (last - first) 0 [] m).1 <;> rw [hg] at h <;> simp [Outcome.map] at h
    exact h.symm
  · cases h

/-- [uninitialized.copy]/5, [uninitialized.move]/4 (`return {ifirst, ofirst}`):
when the `ranges` form returns, both iterators have advanced by the length
of the shorter range, so at least one range is exhausted. -/
theorem rangesTransfer_returns (C : CleanupOrder) (xfer : Transfer ε α)
    (ifirst ilast ofirst olast : Nat) (m : Mem α) (r : InOutResult)
    (h : (rangesTransfer C xfer ifirst ilast ofirst olast m).1 = .returned r) :
    r.in_ - ifirst = r.out - ofirst ∧ (r.in_ = ilast ∨ r.out = olast) ∧
      r.in_ ≤ ilast ∧ r.out ≤ olast := by
  unfold rangesTransfer at h
  split at h
  · rename_i hc
    simp only [transferN] at h
    cases hg : (guardedLoop C (fun k m => transferStep xfer (ifirst + k) (ofirst + k) m)
        (min (ilast - ifirst) (olast - ofirst)) 0 [] m).1 <;> rw [hg] at h <;>
      simp [Outcome.map] at h
    subst h
    simp only
    omega
  · cases h

/-- [uninitialized.move]/2 with [specialized.algorithms.general]/4: when
`*it` is a prvalue, moving does not modify the source elements. -/
theorem moveTransfer_prvalue (E : ElemType ε α) (t : CppType) (h : callCategory t = .prvalue)
    (v : α) : E.moveTransfer t v = .ok (v, none) := by
  have : derefMoveType t = t := derefMoveType_of_not_lvalue t (by rw [h]; decide)
  simp [ElemType.moveTransfer, this, h]

/-- [uninitialized.move]/2 with [specialized.algorithms.general]/4: when
`*it` is an lvalue reference, the element is move-constructed from. -/
theorem moveTransfer_lvalue (E : ElemType ε α) (q : QualType) (v : α) :
    E.moveTransfer (.reference .lvalue q) v = (E.move v).map (fun (nv, s) => (nv, some s)) := by
  simp [ElemType.moveTransfer, derefMoveType, callCategory]

/-! ## Examples -/

/-- A string-like element type: moving leaves the source empty (`0`);
copying a negative value throws. -/
def strElem : ElemType String Int :=
  { defaultInit := fun _ => .ok (some 0), valueInit := fun _ => .ok 0,
    copy := fun v => if v < 0 then .error "copy failed" else .ok v,
    move := fun v => .ok (v, 0) }

/-- Three objects followed by three cells of raw storage. -/
def mem6 : Mem Int := { cells := [.value 1, .value 2, .value 3, .raw, .raw, .raw] }

/-- `int&`. -/
def intRef : CppType := .reference .lvalue (.unqual (.fundamental .int))

-- [uninitialized.copy]/2–3.
#guard uninitializedCopy .forward strElem 0 3 3 mem6 =
  (.returned 6, { cells := [.value 1, .value 2, .value 3, .value 1, .value 2, .value 3],
                  trace := [.construct 3, .construct 4, .construct 5] })
-- [uninitialized.copy]/1: overlap is undefined behavior.
#guard (uninitializedCopy .forward strElem 0 3 2 mem6).1 = .undefined
-- [uninitialized.copy]/5: stops at the shorter range.
#guard (Ranges.uninitializedCopy .forward strElem 0 3 3 5 mem6) =
  (.returned ⟨2, 5⟩, { cells := [.value 1, .value 2, .value 3, .value 1, .value 2, .raw],
                       trace := [.construct 3, .construct 4] })
#guard (Ranges.uninitializedCopyR .forward strElem ⟨0, 1, false⟩ ⟨3, 6, true⟩ mem6).1 =
  .returned ⟨.dangling, .iter 4⟩
-- [uninitialized.copy]/7: `n > 0` loop.
#guard uninitializedCopyN .forward strElem 0 (-1) 3 mem6 = (.returned 3, mem6)
#guard (uninitializedCopyN .forward strElem 0 2 3 mem6).1 = .returned 5
-- [uninitialized.copy]/10.
#guard (Ranges.uninitializedCopyN .forward strElem 0 2 3 6 mem6).1 = .returned ⟨2, 5⟩
#guard (Ranges.uninitializedCopyN .forward strElem 0 3 3 4 mem6).1 = .returned ⟨1, 4⟩
#guard (Ranges.uninitializedCopyN .forward strElem 0 (-1) 3 6 mem6).1 = .undefined
-- Reading raw storage is undefined behavior.
#guard (uninitializedCopy .forward strElem 3 5 0 mem6).1 = .undefined
-- [specialized.algorithms.general]/2: the third copy throws; the two
-- objects already constructed are destroyed before the exception leaves.
#guard uninitializedCopy .reverse strElem 0 3 3
    { cells := [.value 1, .value 2, .value (-3), .raw, .raw, .raw] } =
  (.threw "copy failed",
    { cells := [.value 1, .value 2, .value (-3), .raw, .raw, .raw],
      trace := [.construct 3, .construct 4, .destroy 4, .destroy 3] })
-- [uninitialized.move]/2: sources are left moved-from.
#guard uninitializedMove .forward strElem intRef 0 3 3 mem6 =
  (.returned 6, { cells := [.value 0, .value 0, .value 0, .value 1, .value 2, .value 3],
                  trace := [.construct 3, .construct 4, .construct 5] })
-- With a prvalue `*it`, *deref-move* does not touch the source.
#guard (uninitializedMove .forward strElem (.fundamental .int) 0 3 3 mem6).2.cells =
  [.value 1, .value 2, .value 3, .value 1, .value 2, .value 3]
-- [uninitialized.move]/7: returns `{first, result}`.
#guard (uninitializedMoveN .forward strElem intRef 0 2 3 mem6).1 = .returned (2, 5)
-- [uninitialized.move]/9.
#guard Ranges.uninitializedMoveN .forward strElem intRef 0 3 4 6 mem6 =
  (.returned ⟨2, 6⟩, { cells := [.value 0, .value 0, .value 3, .raw, .value 1, .value 2],
                       trace := [.construct 4, .construct 5] })
#guard (Ranges.uninitializedMoveR .forward strElem intRef ⟨0, 3, true⟩ ⟨3, 6, true⟩ mem6).1 =
  .returned ⟨.iter 3, .iter 6⟩

/-- An element type whose move constructor throws for the value 2. -/
def throwingMove : ElemType String Int :=
  { strElem with move := fun v => if v = 2 then .error "move failed" else .ok (v, 0) }

-- [uninitialized.move]/5 (note): after an exception, the element already
-- moved from (position 0) stays in its valid but unspecified state, while
-- the object constructed from it has been destroyed.
#guard Ranges.uninitializedMove .forward throwingMove intRef 0 3 3 6 mem6 =
  (.threw "move failed",
    { cells := [.value 0, .value 2, .value 3, .raw, .raw, .raw],
      trace := [.construct 3, .destroy 3] })

end CppStd.Algorithms.Part07

import CppStd.Iostreams.Part08.SyncBuf

/-!
# Destructor, assignment, swap, `sync()` and the specialized algorithm of
`basic_syncbuf`

[syncstream.syncbuf.cons]/7–8, [syncstream.syncbuf.assign],
[syncstream.syncbuf.virtuals], [syncstream.syncbuf.special].
-/

namespace CppStd.Iostreams.Part08

/-! ## [syncstream.syncbuf.cons]/7–8: destructor -/

/-- `~basic_syncbuf()` ([syncstream.syncbuf.cons]/7–8): calls `emit()`. The
destructor throws nothing: if `emit()` throws, the exception is caught and
ignored, in which case how much was transferred is left unspecified and the
model returns the state before the call. -/
def destroy (w : World charT) (s : SyncBufState charT A) : SyncBufState charT A × World charT :=
  match emit w s with
  | .ok (_, s', w') => (s', w')
  | .error _ => (s, w)

/-- The destructor is total: it never throws ([syncstream.syncbuf.cons]/8). -/
theorem destroy_total (w : World charT) (s : SyncBufState charT A) :
    ∃ s' w', destroy w s = (s', w') := ⟨_, _, rfl⟩

/-- When the final `emit()` succeeds, the associated output has been
transferred and nothing is left ([syncstream.syncbuf.cons]/7,
[syncstream.syncbuf.members]/3). -/
theorem destroy_success (w : World charT) (s : SyncBufState charT A)
    (h : emit w s = .ok (true, s', w')) : destroy w s = (s', w') := by
  unfold destroy
  rw [h]

/-- If the final `emit()` throws, the destructor swallows the exception and
leaves the observable world unchanged. -/
theorem destroy_catches (w : World charT) (s : SyncBufState charT A)
    (h : emit w s = .error e) : destroy w s = (s, w) := by
  unfold destroy
  rw [h]

/-- The destructor of a moved-from object produces no output
([syncstream.syncbuf.cons]/6). -/
theorem destroy_moved_from_no_output (w : World charT) (s : SyncBufState charT A) :
    destroy w (moveConstruct s).2 = ((moveConstruct s).2, w) := by
  unfold destroy
  rw [moveConstruct_other_no_output]

/-! ## [syncstream.syncbuf.assign]: assignment and swap -/

/-- `operator=(basic_syncbuf&& rhs)` ([syncstream.syncbuf.assign]/1–4):
calls `emit()` on `*this`, then move assigns from `rhs`. Afterwards `*this`
has the state it would have had if move constructed from `rhs`, except that
the allocator is `rhs`'s only if `propagate_on_container_move_assignment`
is `true` ([syncstream.syncbuf.assign]/2). Returns `*this`. -/
def moveAssign (tr : AllocatorTraits A) (w : World charT) (s rhs : SyncBufState charT A) :
    Except SyncBufExc (SyncBufState charT A × SyncBufState charT A × World charT) :=
  match emit w s with
  | .error e => .error e
  | .ok (r, s₁, w₁) =>
    let (t, rhs') := moveConstruct rhs
    let t' := if tr.propagateOnContainerMoveAssignment then t else { t with alloc := s.alloc }
    .ok (t', rhs', w₁)

/-- `operator=` when the leading `emit()` does not throw: `*this` becomes
the move construction of `rhs` (with the allocator rule of
[syncstream.syncbuf.assign]/2), `rhs` becomes the moved-from object and the
world is the world after the `emit()`. -/
theorem moveAssign_of_emit_ok (tr : AllocatorTraits A) (w : World charT)
    (s rhs : SyncBufState charT A) (r : Bool) (s₁ : SyncBufState charT A) (w₁ : World charT)
    (h : emit w s = .ok (r, s₁, w₁)) :
    moveAssign tr w s rhs =
      .ok (if tr.propagateOnContainerMoveAssignment then (moveConstruct rhs).1
          else { (moveConstruct rhs).1 with alloc := s.alloc },
        (moveConstruct rhs).2, w₁) := by
  unfold moveAssign
  rw [h]

/-- `operator=` first emits the output of `*this`: the world after the
assignment is the world after `emit()` on the old state. -/
theorem moveAssign_emits (tr : AllocatorTraits A) (w : World charT) (s rhs : SyncBufState charT A)
    (h : emit w s = .ok (r, s₁, w₁)) (he : moveAssign tr w s rhs = .ok (t, rhs', w')) :
    w' = w₁ := by
  rw [moveAssign_of_emit_ok tr w s rhs r s₁ w₁ h] at he
  simp only [Except.ok.injEq, Prod.mk.injEq] at he
  exact he.2.2.symm

/-- [syncstream.syncbuf.assign]/2 (ensures): `rhs.get_wrapped() == nullptr`
after the assignment. -/
theorem moveAssign_rhs_unwrapped (tr : AllocatorTraits A) (w : World charT)
    (s rhs : SyncBufState charT A) (r : Bool) (s₁ : SyncBufState charT A) (w₁ : World charT)
    (h : emit w s = .ok (r, s₁, w₁)) (he : moveAssign tr w s rhs = .ok (t, rhs', w')) :
    rhs'.get_wrapped = none := by
  rw [moveAssign_of_emit_ok tr w s rhs r s₁ w₁ h] at he
  simp only [Except.ok.injEq, Prod.mk.injEq] at he
  exact (moveConstruct_wrapped rhs).2 ▸ he.2.1 ▸ rfl

/-- [syncstream.syncbuf.assign]/1 (effects) and /4 (remarks): after the
assignment `*this` holds exactly the wrapped buffer and the output that
`rhs` had. -/
theorem moveAssign_this_state (tr : AllocatorTraits A) (w : World charT)
    (s rhs : SyncBufState charT A) (r : Bool) (s₁ : SyncBufState charT A) (w₁ : World charT)
    (h : emit w s = .ok (r, s₁, w₁)) (he : moveAssign tr w s rhs = .ok (t, rhs', w')) :
    t.wrapped = rhs.wrapped ∧ t.associatedOutput = rhs.associatedOutput := by
  rw [moveAssign_of_emit_ok tr w s rhs r s₁ w₁ h] at he
  simp only [Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨ht, _, _⟩ := he
  rw [← ht]
  cases tr.propagateOnContainerMoveAssignment with
  | true => exact ⟨(moveConstruct_wrapped rhs).1, moveConstruct_output rhs⟩
  | false => exact ⟨rfl, rfl⟩

/-- [syncstream.syncbuf.assign]/2 (ensures): `this->get_allocator() ==
rhs.get_allocator()` when `propagate_on_container_move_assignment` is
`true`; otherwise the allocator of `*this` is unchanged. -/
theorem moveAssign_allocator (tr : AllocatorTraits A) (w : World charT)
    (s rhs : SyncBufState charT A) (r : Bool) (s₁ : SyncBufState charT A) (w₁ : World charT)
    (h : emit w s = .ok (r, s₁, w₁)) (he : moveAssign tr w s rhs = .ok (t, rhs', w')) :
    t.get_allocator = if tr.propagateOnContainerMoveAssignment then rhs.get_allocator else s.get_allocator := by
  rw [moveAssign_of_emit_ok tr w s rhs r s₁ w₁ h] at he
  simp only [Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨ht, _, _⟩ := he
  rw [← ht]
  cases tr.propagateOnContainerMoveAssignment <;> first
  | rfl
  | (simp; rfl)

/-- An exception thrown by the `emit()` call propagates out of `operator=`. -/
theorem moveAssign_emit_throws (tr : AllocatorTraits A) (w : World charT)
    (s rhs : SyncBufState charT A) (h : emit w s = .error e) :
    moveAssign tr w s rhs = .error e := by
  unfold moveAssign
  rw [h]

/-- Precondition of `swap` ([syncstream.syncbuf.assign]/5): either
`propagate_on_container_swap` is `true` or `this->get_allocator() ==
other.get_allocator()`. -/
def swapAllowed (tr : AllocatorTraits A) (eq : A → A → Bool) (s other : SyncBufState charT A) :
    Bool := tr.propagateOnContainerSwap || eq s.alloc other.alloc

/-- `swap(basic_syncbuf& other)` ([syncstream.syncbuf.assign]/6): exchanges
the state of `*this` and `other`. -/
def swap (s other : SyncBufState charT A) : SyncBufState charT A × SyncBufState charT A :=
  (other, s)

/-- Exchanging states is an involution. -/
theorem swap_swap (s other : SyncBufState charT A) : swap (swap s other).1 (swap s other).2 = (s, other) :=
  rfl

/-- [syncstream.syncbuf.assign]/6: after the swap `this->get_wrapped()` is
what `other.get_wrapped()` was, and conversely. -/
theorem swap_wrapped (s other : SyncBufState charT A) :
    (swap s other).1.get_wrapped = other.get_wrapped ∧ (swap s other).2.get_wrapped = s.get_wrapped :=
  ⟨rfl, rfl⟩

/-- [syncstream.syncbuf.special]/1: `swap(a, b)` is equivalent to
`a.swap(b)`. -/
def swapNonMember (a b : SyncBufState charT A) : SyncBufState charT A × SyncBufState charT A :=
  swap a b

theorem swapNonMember_eq (a b : SyncBufState charT A) : swapNonMember a b = swap a b := rfl

/-! ## [syncstream.syncbuf.virtuals]: `sync()` -/

/-- `sync() override` ([syncstream.syncbuf.virtuals]/1–2): records that the
wrapped stream buffer is to be flushed; then, if `emit-on-sync` is `true`,
calls `emit()`. Returns `-1` if `emit()` was called and returned `false`,
otherwise `0`. -/
def sync (w : World charT) (s : SyncBufState charT A) :
    Except SyncBufExc (Int × SyncBufState charT A × World charT) :=
  let s₁ := { s with flushPending := true }
  if s.emitOnSync then
    match emit w s₁ with
    | .ok (r, s₂, w₂) => .ok (if r then 0 else -1, s₂, w₂)
    | .error e => .error e
  else .ok (0, s₁, w)

/-- If `emit-on-sync` is `false`, `sync()` records the pending flush without
transferring anything: the flush is delayed until `emit()`
([syncstream.syncbuf.virtuals]/1 note). -/
theorem sync_defers (w : World charT) (s : SyncBufState charT A) (h : s.emitOnSync = false) :
    sync w s = .ok (0, { s with flushPending := true }, w) := by
  unfold sync
  simp [h]

/-- `sync()` when `emit-on-sync` is `true`: it is the `emit()` call, with
the return value `-1` iff `emit()` returned `false` ([syncstream.syncbuf.virtuals]/2). -/
theorem sync_of_emit (w : World charT) (s : SyncBufState charT A) (r : Bool) (s₂ : SyncBufState charT A)
    (w₂ : World charT) (h : emit w { s with flushPending := true } = .ok (r, s₂, w₂))
    (he : s.emitOnSync = true) :
    sync w s = .ok (if r then 0 else -1, s₂, w₂) := by
  unfold sync
  simp only [if_pos he]
  rw [h]

/-- [syncstream.syncbuf.virtuals]/2 (returns): the result is `0` or `-1`, and
it is `-1` exactly when `emit()` was called and returned `false`. -/
theorem sync_returns (w : World charT) (s : SyncBufState charT A)
    (h : sync w s = .ok (n, s', w')) :
    (s.emitOnSync = false ∧ n = 0 ∧ s' = { s with flushPending := true } ∧ w' = w) ∨
    (s.emitOnSync = true ∧ emit w { s with flushPending := true } = .ok (n == 0, s', w') ∧
      (n = 0 ∨ n = -1)) := by
  by_cases he : s.emitOnSync = true
  · unfold sync at h
    simp only [if_pos he] at h
    split at h
    · rename_i r s₂ w₂ he2
      simp at h
      obtain ⟨h1, h2, h3⟩ := h
      refine Or.inr ⟨he, ?_, ?_⟩
      · rw [← h2, ← h3, he2]
        cases r <;> rw [← h1] <;> simp
      · cases r <;> rw [← h1] <;> simp
    · simp at h
  · rw [sync_defers w s (by simpa using he)] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Or.inl ⟨by simpa using he, h1.symm, h2.symm, h3.symm⟩

/-- After a `sync()` a flush is pending in every case where no `emit()`
happened. -/
theorem sync_records_flush (w : World charT) (s : SyncBufState charT A)
    (h : sync w s = .ok (n, s', w')) (he : s.emitOnSync = false) : s'.flushPending = true := by
  rw [sync_defers w s he] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2.1]

/-- When `emit-on-sync` is `true` and nothing is wrapped, `sync()` calls
`emit()`, which fails: `sync()` returns `-1`. -/
example (w : World Char) :
    sync w { wrapped := none, emitOnSync := true, alloc := () } =
      .ok (-1, { wrapped := none, emitOnSync := true, flushPending := true, alloc := () }, w) := by
  unfold sync
  simp [emit]

/-! ## Overview of [syncstream.syncbuf.members] as a whole -/

/-- `emit()` is the only way, other than destruction, to transfer the
associated output; with `wrapped == nullptr` no transfer happens and the
associated output is retained. -/
theorem emit_nullptr_retains (w : World charT) (s : SyncBufState charT A) (h : s.wrapped = none) :
    emit w s = .ok (false, s, w) := emit_nullptr w s h

end CppStd.Iostreams.Part08

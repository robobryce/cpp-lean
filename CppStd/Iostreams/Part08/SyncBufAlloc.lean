import CppStd.Iostreams.Part08.SyncBuf

/-!
# [syncstream.syncbuf.cons]/4: the internal buffers and the allocator

"A copy of `allocator` is used to allocate memory for internal buffers holding
the associated output."

The abstract state `SyncBufState` records the characters held in the internal
buffers as the list `internal`; this module models those buffers as blocks of
storage obtained from a copy of the allocator. New characters go into the
spare capacity of the last buffer; when it is full a block for exactly the
remaining characters is requested from `allocator.allocate`. The theorems
state that every block was handed out by the copy of the allocator, what
happens when allocation fails, and how the buffers are drained by `emit()`
and moved by the move constructor.
-/

namespace CppStd.Iostreams.Part08

/-! ## Internal buffers -/

/-- One internal buffer of a `basic_syncbuf`: a block of storage that a copy
of `allocator` handed out ([syncstream.syncbuf.cons]/4). -/
structure InternalBuffer (charT : Type) where
  /-- The block handed out by `allocate(n)`. -/
  block : Block
  /-- `n`: the number of elements the block can hold. -/
  capacity : Nat
  /-- The elements currently held, in order. -/
  content : List charT
  deriving Repr, DecidableEq

/-- Spare capacity of one buffer. -/
def InternalBuffer.free (b : InternalBuffer charT) : Nat := b.capacity - b.content.length

/-- A buffer holds no more elements than it has capacity for. -/
def InternalBuffer.WF (b : InternalBuffer charT) : Prop := b.content.length ≤ b.capacity

/-- The internal buffers of one `basic_syncbuf` object. -/
structure InternalBuffers (charT A : Type) where
  /-- The copy of `allocator` that is used for every allocation
  ([syncstream.syncbuf.cons]/4). -/
  allocator : A
  /-- The buffers, in allocation order. -/
  buffers : List (InternalBuffer charT)
  deriving Repr, DecidableEq

namespace InternalBuffers

/-- The elements held by a list of buffers, in order. -/
def flatten : List (InternalBuffer charT) → List charT
  | [] => []
  | b :: l => b.content ++ flatten l

@[simp] theorem flatten_nil : flatten ([] : List (InternalBuffer charT)) = [] := rfl

@[simp] theorem flatten_cons (b : InternalBuffer charT) (l : List (InternalBuffer charT)) :
    flatten (b :: l) = b.content ++ flatten l := rfl

theorem flatten_append (l₁ l₂ : List (InternalBuffer charT)) :
    flatten (l₁ ++ l₂) = flatten l₁ ++ flatten l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, flatten, ih, List.append_assoc]

/-- Total spare capacity over all buffers. -/
def freeOf (l : List (InternalBuffer charT)) : Nat := (l.map InternalBuffer.free).sum

@[simp] theorem freeOf_nil : freeOf ([] : List (InternalBuffer charT)) = 0 := rfl

@[simp] theorem freeOf_cons (b : InternalBuffer charT) (l : List (InternalBuffer charT)) :
    freeOf (b :: l) = b.free + freeOf l := rfl

/-- The spare capacity of the last buffer, the only place where new
characters can be stored without breaking the order of the output. -/
def spareLast : List (InternalBuffer charT) → Nat
  | [] => 0
  | [b] => b.free
  | _ :: c :: l => spareLast (c :: l)

/-- Spare capacity for writing of a list of buffers. -/
def spare (l : List (InternalBuffer charT)) : Nat := spareLast l

@[simp] theorem spare_nil : spare ([] : List (InternalBuffer charT)) = 0 := rfl

@[simp] theorem spare_singleton (b : InternalBuffer charT) : spare [b] = b.free := rfl

@[simp] theorem spareLast_cons_cons (b c : InternalBuffer charT) (l : List (InternalBuffer charT)) :
    spareLast (b :: c :: l) = spareLast (c :: l) := rfl

@[simp] theorem spare_cons_cons (b c : InternalBuffer charT) (l : List (InternalBuffer charT)) :
    spare (b :: c :: l) = spare (c :: l) := rfl

/-- Every buffer of the list is well-formed. -/
def AllWF (l : List (InternalBuffer charT)) : Prop := ∀ b ∈ l, b.WF

/-- The buffers are packed: every buffer but the last is full, so the spare
capacity is that of the last buffer alone. -/
def Packed (l : List (InternalBuffer charT)) : Prop := spare l = freeOf l

/-- The characters held by the buffers of a `basic_syncbuf`. -/
def hold (p : InternalBuffers charT A) : List charT := flatten p.buffers

@[simp] theorem hold_eq (p : InternalBuffers charT A) : hold p = flatten p.buffers := rfl

/-- A block was handed out by allocator `a`. -/
def AllocatedBy (R : AllocatorRequirements A charT) (a : A) (blk : Block) : Prop :=
  ∃ n, R.allocate a n = .ok blk

/-- Every block of the list was handed out by allocator `a`. -/
def AllAllocatedBy (R : AllocatorRequirements A charT) (a : A) (l : List (InternalBuffer charT)) :
    Prop := ∀ b ∈ l, AllocatedBy R a b.block

theorem AllAllocatedBy.nil (R : AllocatorRequirements A charT) (a : A) :
    AllAllocatedBy R a [] := fun _ h => by simp only [List.not_mem_nil] at h

theorem AllAllocatedBy.cons (R : AllocatorRequirements A charT) (a : A) (b : InternalBuffer charT)
    (l : List (InternalBuffer charT)) (h : AllocatedBy R a b.block) (hl : AllAllocatedBy R a l) :
    AllAllocatedBy R a (b :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with hx | hx
  · subst hx; exact h
  · exact hl x hx

theorem AllWF.append (l₁ l₂ : List (InternalBuffer charT)) (h₁ : AllWF l₁) (h₂ : AllWF l₂) :
    AllWF (l₁ ++ l₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

theorem AllAllocatedBy.append (R : AllocatorRequirements A charT) (a : A)
    (l₁ l₂ : List (InternalBuffer charT)) (h₁ : AllAllocatedBy R a l₁)
    (h₂ : AllAllocatedBy R a l₂) : AllAllocatedBy R a (l₁ ++ l₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

/-! ## Writing into the spare capacity of the last buffer -/

/-- Write `cs` into the spare capacity of the last buffer of a non-empty
list of buffers. Returns the updated buffers and the characters that did
not fit. -/
def fillLast : List (InternalBuffer charT) → List charT →
    List (InternalBuffer charT) × List charT
  | [], cs => ([], cs)
  | b :: l, cs =>
    match l with
    | [] =>
      ([ { b with content := b.content ++ cs.take (min b.free cs.length) } ],
        cs.drop (min b.free cs.length))
    | _ :: _ => (b :: (fillLast l cs).1, (fillLast l cs).2)

/-- Write `cs` into the spare capacity of the buffers (the last one);
returns the updated buffers and the characters that did not fit. -/
def fill : List (InternalBuffer charT) → List charT →
    List (InternalBuffer charT) × List charT
  | [], cs => ([], cs)
  | b :: l', cs => fillLast (b :: l') cs

theorem fill_cons (b : InternalBuffer charT) (l : List (InternalBuffer charT)) (cs : List charT) :
    fill (b :: l) cs = fillLast (b :: l) cs := rfl

@[simp] theorem fillLast_nil (cs : List charT) : fillLast [] cs = ([], cs) := rfl

@[simp] theorem fillLast_cons_nil (b : InternalBuffer charT) (cs : List charT) :
    fillLast [b] cs =
      ([ { b with content := b.content ++ cs.take (min b.free cs.length) } ],
        cs.drop (min b.free cs.length)) := rfl

@[simp] theorem fillLast_cons_cons (b c : InternalBuffer charT) (l : List (InternalBuffer charT))
    (cs : List charT) :
    fillLast (b :: c :: l) cs = (b :: (fillLast (c :: l) cs).1, (fillLast (c :: l) cs).2) := rfl

/-- The characters stored into the last buffer are the first `b.free` of `cs`. -/
theorem take_min (b : InternalBuffer charT) (cs : List charT) :
    cs.take (min b.free cs.length) = cs.take b.free := by
  rw [← List.take_take, List.take_of_length_le (Nat.le_refl _)]

theorem drop_min (b : InternalBuffer charT) (cs : List charT) :
    cs.drop (min b.free cs.length) = cs.drop b.free := by
  by_cases hle : cs.length ≤ b.free
  · rw [Nat.min_eq_right hle, List.drop_of_length_le (Nat.le_refl _),
      List.drop_of_length_le hle]
  · rw [Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hle))]

theorem fillLast_spec : ∀ (l : List (InternalBuffer charT)) (b : InternalBuffer charT)
    (cs : List charT),
    flatten (fillLast (b :: l) cs).1 = flatten (b :: l) ++ cs.take (spareLast (b :: l)) ∧
    (fillLast (b :: l) cs).2 = cs.drop (spareLast (b :: l)) := by
  intro l
  induction l with
  | nil =>
    intro b cs
    simp only [fillLast_cons_nil, flatten, spareLast, List.singleton_append, take_min, drop_min,
      List.append_nil, List.nil_append, List.take_append_drop, and_true]
  | cons c l ih =>
    intro b cs
    simp only [fillLast_cons_cons, flatten, spareLast, spareLast_cons_cons]
    rw [(ih c cs).1, (ih c cs).2]
    exact ⟨by simp only [flatten, List.append_assoc], rfl⟩

theorem fill_spec : ∀ (l : List (InternalBuffer charT)) (cs : List charT),
    flatten (fill l cs).1 = flatten l ++ cs.take (spare l) ∧
    (fill l cs).2 = cs.drop (spare l) := by
  intro l
  cases l with
  | nil =>
    intro cs
    simp only [fill, flatten, spare, spareLast, List.take_zero, List.drop_zero, List.nil_append,
      and_true]
  | cons b l =>
    intro cs
    rw [fill_cons]
    exact fillLast_spec l b cs

/-- `fill` fills exactly the spare capacity: what did not fit is dropped from
the input. -/
theorem fill_rest (l : List (InternalBuffer charT)) (cs : List charT) :
    (fill l cs).2 = cs.drop (spare l) := (fill_spec l cs).2

theorem fill_flatten (l : List (InternalBuffer charT)) (cs : List charT) :
    flatten (fill l cs).1 = flatten l ++ cs.take (spare l) := (fill_spec l cs).1

/-- If the input fits, nothing is left over and everything is stored. -/
theorem fill_all (l : List (InternalBuffer charT)) (cs : List charT) (h : cs.length ≤ spare l) :
    flatten (fill l cs).1 = flatten l ++ cs ∧ (fill l cs).2 = [] := by
  rw [fill_flatten, fill_rest, List.take_of_length_le h, List.drop_of_length_le h]
  exact ⟨rfl, rfl⟩

/-- `fill` keeps every buffer well-formed. -/
theorem fillLast_wf : ∀ (l : List (InternalBuffer charT)) (b : InternalBuffer charT)
    (cs : List charT), AllWF (b :: l) → AllWF (fillLast (b :: l) cs).1 := by
  intro l
  induction l with
  | nil =>
    intro b cs hw
    simp only [fillLast_cons_nil, AllWF, List.mem_singleton, forall_eq]
    show (b.content ++ cs.take (min b.free cs.length)).length ≤ b.capacity
    have hwf : b.content.length ≤ b.capacity := hw b List.mem_cons_self
    have hlen : (cs.take (min b.free cs.length)).length = min b.free cs.length :=
      List.length_take_of_le (Nat.min_le_right _ _)
    have hle : min b.free cs.length ≤ b.free := Nat.min_le_left _ _
    have hfree : b.free = b.capacity - b.content.length := rfl
    rw [List.length_append, hlen]
    omega
  | cons c l ih =>
    intro b cs hw
    have hw' : AllWF (c :: l) := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [fillLast_cons_cons, AllWF, List.mem_cons, forall_eq_or_imp]
    exact ⟨hw b List.mem_cons_self, ih c cs hw'⟩

theorem fill_wf (l : List (InternalBuffer charT)) (cs : List charT) (hw : AllWF l) :
    AllWF (fill l cs).1 := by
  cases l with
  | nil => intro _ h; simp only [fill, List.not_mem_nil] at h
  | cons b l => rw [fill_cons]; exact fillLast_wf l b cs hw

/-- `fill` consumes exactly `min (spare l) cs.length` of the spare capacity. -/
theorem fillLast_freeOf : ∀ (l : List (InternalBuffer charT)) (b : InternalBuffer charT)
    (cs : List charT),
    freeOf (fillLast (b :: l) cs).1 + min (spareLast (b :: l)) cs.length = freeOf (b :: l) := by
  intro l
  induction l with
  | nil =>
    intro b cs
    simp only [fillLast_cons_nil, freeOf, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      spareLast]
    show b.capacity - (b.content ++ cs.take (min b.free cs.length)).length +
        min b.free cs.length = b.free
    have hlen : (cs.take (min b.free cs.length)).length = min b.free cs.length :=
      List.length_take_of_le (Nat.min_le_right _ _)
    have hle : min b.free cs.length ≤ b.free := Nat.min_le_left _ _
    have hfree : b.free = b.capacity - b.content.length := rfl
    rw [List.length_append, hlen]
    omega
  | cons c l ih =>
    intro b cs
    have h := ih c cs
    simp only [freeOf_cons] at h
    simp only [fillLast_cons_cons, freeOf_cons, spareLast_cons_cons]
    omega

theorem fill_freeOf (l : List (InternalBuffer charT)) (cs : List charT) :
    freeOf (fill l cs).1 + min (spare l) cs.length = freeOf l := by
  cases l with
  | nil => simp [fill, freeOf, spare, spareLast]
  | cons b l => rw [fill_cons]; exact fillLast_freeOf l b cs

/-- `fill` changes contents only: every block of the result is a block of the input. -/
theorem fillLast_blocks : ∀ (l : List (InternalBuffer charT)) (b : InternalBuffer charT)
    (cs : List charT) (x : InternalBuffer charT),
    x ∈ (fillLast (b :: l) cs).1 → ∃ c ∈ b :: l, c.block = x.block := by
  intro l
  induction l with
  | nil =>
    intro b cs x hx
    simp only [fillLast_cons_nil, List.mem_singleton] at hx
    exact ⟨b, List.mem_cons_self, (congrArg InternalBuffer.block hx).symm⟩
  | cons c l ih =>
    intro b cs x hx
    simp only [fillLast_cons_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact ⟨b, List.mem_cons_self, (congrArg InternalBuffer.block hx).symm⟩
    · obtain ⟨d, hd, hb⟩ := ih c cs x hx
      exact ⟨d, List.mem_cons_of_mem _ hd, hb⟩

theorem fill_blocks (l : List (InternalBuffer charT)) (cs : List charT) (x : InternalBuffer charT)
    (hx : x ∈ (fill l cs).1) : ∃ c ∈ l, c.block = x.block := by
  cases l with
  | nil => simp only [fill, List.not_mem_nil] at hx
  | cons b l => rw [fill_cons] at hx; exact fillLast_blocks l b cs x hx

/-- `fill` keeps the blocks, in order. -/
theorem fillLast_blocks_map : ∀ (l : List (InternalBuffer charT)) (b : InternalBuffer charT)
    (cs : List charT), (fillLast (b :: l) cs).1.map (·.block) = (b :: l).map (·.block) := by
  intro l
  induction l with
  | nil => intro b cs; simp only [fillLast_cons_nil, List.map_cons, List.map_nil]
  | cons c l ih =>
    intro b cs
    simp only [fillLast_cons_cons, List.map_cons]
    exact congrArg (List.cons b.block) (ih c cs)

theorem fill_blocks_map (l : List (InternalBuffer charT)) (cs : List charT) :
    (fill l cs).1.map (·.block) = l.map (·.block) := by
  cases l with
  | nil => rfl
  | cons b l => rw [fill_cons]; exact fillLast_blocks_map l b cs

/-! ## Requesting a new buffer from the allocator -/

/-- Append `cs` to the internal buffers: first the spare capacity of the
last buffer is used; if characters are left over, a block for exactly those
characters is requested from the copy of the allocator
([syncstream.syncbuf.cons]/4). Fails iff that allocation fails. -/
def append (R : AllocatorRequirements A charT) (p : InternalBuffers charT A) (cs : List charT) :
    Except AllocError (InternalBuffers charT A) :=
  if (fill p.buffers cs).2 = [] then
    .ok { p with buffers := (fill p.buffers cs).1 }
  else
    match R.allocate p.allocator (fill p.buffers cs).2.length with
    | .error e => .error e
    | .ok blk =>
      .ok { p with buffers := (fill p.buffers cs).1 ++
        [⟨blk, (fill p.buffers cs).2.length, (fill p.buffers cs).2⟩] }

/-- The characters left over by `fill` are the suffix of the input beyond the
spare capacity. -/
theorem leftover (p : InternalBuffers charT A) (cs : List charT) :
    (fill p.buffers cs).2 = cs.drop (spare p.buffers) := fill_rest _ _

/-- If the input fits into the spare capacity, no allocation takes place. -/
theorem append_of_fits (R : AllocatorRequirements A charT) (p : InternalBuffers charT A)
    (cs : List charT) (h : cs.length ≤ spare p.buffers) :
    append R p cs = .ok { p with buffers := (fill p.buffers cs).1 } := by
  unfold append
  rw [(fill_all p.buffers cs h).2]
  rfl

/-- If the input does not fit, exactly `cs.length - spare p.buffers` elements
are requested from the allocator; the request is made on the copy of the
allocator held by the buffers. -/
theorem append_request (R : AllocatorRequirements A charT) (p : InternalBuffers charT A)
    (cs : List charT) (h : spare p.buffers < cs.length) :
    append R p cs =
      match R.allocate p.allocator (cs.length - spare p.buffers) with
      | .error e => .error e
      | .ok blk =>
        .ok { p with buffers := (fill p.buffers cs).1 ++
          [⟨blk, cs.length - spare p.buffers, cs.drop (spare p.buffers)⟩] } := by
  unfold append
  rw [leftover]
  have hne : cs.drop (spare p.buffers) ≠ [] := by
    intro h
    rw [List.drop_eq_nil_iff] at h
    omega
  rw [if_neg hne]
  rw [List.length_drop]

/-- [syncstream.syncbuf.cons]/4: whatever the outcome, the allocator of the
buffers is unchanged — it is the copy of `allocator` that is used. -/
theorem append_allocator (R : AllocatorRequirements A charT) (p : InternalBuffers charT A)
    (cs : List charT) (h : append R p cs = .ok p') : p'.allocator = p.allocator := by
  unfold append at h
  split at h
  · rw [← Except.ok.inj h]
  · rename_i hne
    rw [leftover] at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; exact h.symm ▸ rfl

/-- On success, the buffers hold their previous content followed by `cs`:
the associated output is held in internal buffers. -/
theorem append_flatten (R : AllocatorRequirements A charT) (p : InternalBuffers charT A)
    (cs : List charT) (h : append R p cs = .ok p') : hold p' = hold p ++ cs := by
  unfold append at h
  split at h
  · rename_i hnil
    simp only [Except.ok.injEq] at h
    rw [leftover, List.drop_eq_nil_iff] at hnil
    rw [← h]
    simp only [hold_eq, fill_flatten, List.take_of_length_le hnil]
  · rename_i hne
    rw [leftover] at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h
      rw [← h]
      simp only [hold_eq, flatten_append, flatten, List.append_nil, List.singleton_append,
        fill_flatten, leftover, List.take_append_drop, List.append_assoc]

/-- `append` fails only because the allocator did not provide the block. -/
theorem append_error_iff (R : AllocatorRequirements A charT) (p : InternalBuffers charT A)
    (cs : List charT) (e : AllocError) :
    append R p cs = .error e ↔
      spare p.buffers < cs.length ∧
        R.allocate p.allocator (cs.length - spare p.buffers) = .error e := by
  constructor
  · intro h
    have hfit : ¬ cs.length ≤ spare p.buffers := fun hle => by
      rw [append_of_fits R p cs hle] at h; simp at h
    rw [append_request R p cs (Nat.lt_of_not_ge hfit)] at h
    cases hall : R.allocate p.allocator (cs.length - spare p.buffers) with
    | error e' =>
      rw [hall] at h
      simp only [Except.error.injEq] at h
      exact ⟨Nat.lt_of_not_ge hfit, rfl⟩
    | ok blk => rw [hall] at h; simp at h
  · rintro ⟨hlt, hall⟩
    rw [append_request R p cs hlt, hall]

/-- On success every buffer is well-formed. -/
theorem append_wf (R : AllocatorRequirements A charT) (p : InternalBuffers charT A)
    (cs : List charT) (hw : AllWF p.buffers) (h : append R p cs = .ok p') : AllWF p'.buffers := by
  unfold append at h
  have hfw := fill_wf p.buffers cs hw
  split at h
  · simp only [Except.ok.injEq] at h
    exact h.symm ▸ hfw
  · rename_i hne
    rw [leftover] at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h
      rw [← h]
      refine AllWF.append _ _ hfw ?_
      intro x hx
      rcases List.mem_singleton.mp hx with hx
      subst hx
      exact (show (List.drop (spare p.buffers) cs).length ≤
        (List.drop (spare p.buffers) cs).length from Nat.le_refl _)

/-- [syncstream.syncbuf.cons]/4: on success every block of the buffers was
handed out by the copy of `allocator` — the pre-existing blocks and the new
one, which the allocator just provided. -/
theorem append_allAllocatedBy (R : AllocatorRequirements A charT) (p : InternalBuffers charT A)
    (cs : List charT) (ha : AllAllocatedBy R p.allocator p.buffers)
    (h : append R p cs = .ok p') : AllAllocatedBy R p'.allocator p'.buffers := by
  rw [append_allocator R p cs h]
  unfold append at h
  split at h
  · simp only [Except.ok.injEq] at h
    rw [← h]
    intro x hx
    obtain ⟨c, hc, hb⟩ := fill_blocks p.buffers cs x hx
    exact hb ▸ ha c hc
  · rename_i hne
    rw [leftover] at h
    split at h
    · simp at h
    · rename_i blk halloc
      simp only [Except.ok.injEq] at h
      rw [← h]
      apply AllAllocatedBy.append _ _ _ _ (fun x hx => by
        obtain ⟨c, hc, hb⟩ := fill_blocks p.buffers cs x hx
        exact hb ▸ ha c hc)
      intro x hx
      rcases List.mem_singleton.mp hx with hx
      subst hx
      exact ⟨_, halloc⟩

/-! ## Draining the buffers -/

/-- Remove the first `n` characters from a list of buffers, emptying buffers
from the front; the blocks themselves are kept. -/
def drain : List (InternalBuffer charT) → Nat → List (InternalBuffer charT)
  | [], _ => []
  | b :: l, n =>
    { b with content := b.content.drop (min n b.content.length) } ::
      drain l (n - min n b.content.length)

theorem drain_flatten : ∀ (l : List (InternalBuffer charT)) (n : Nat),
    flatten (drain l n) = (flatten l).drop n := by
  intro l
  induction l with
  | nil => intro n; simp [drain, flatten]
  | cons b l ih =>
    intro n
    simp only [drain, flatten, ih]
    by_cases hle : n ≤ b.content.length
    · have hm : min n b.content.length = n := Nat.min_eq_left hle
      rw [hm, List.drop_append, Nat.sub_self, List.drop_zero, Nat.sub_eq_zero_of_le hle,
        List.drop_zero]
    · have hlt : b.content.length < n := Nat.lt_of_not_ge hle
      have hm : min n b.content.length = b.content.length := Nat.min_eq_right (Nat.le_of_lt hlt)
      rw [hm, List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_lt hlt),
        List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append]

/-- Draining keeps blocks and capacities, so every buffer stays well-formed. -/
theorem drain_wf : ∀ (l : List (InternalBuffer charT)) (n : Nat), AllWF l → AllWF (drain l n) := by
  intro l
  induction l with
  | nil => intro n _; exact fun _ h => by simp only [drain, List.not_mem_nil] at h
  | cons b l ih =>
    intro n hw
    simp only [drain, AllWF, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, ih _ (fun x hx => hw x (List.mem_cons_of_mem _ hx))⟩
    have hwf : b.content.length ≤ b.capacity := hw b List.mem_cons_self
    show (b.content.drop (min n b.content.length)).length ≤ b.capacity
    rw [List.length_drop]
    omega

/-- Draining never changes a block. -/
theorem drain_blocks : ∀ (l : List (InternalBuffer charT)) (n : Nat) (b : InternalBuffer charT),
    b ∈ drain l n → ∃ c ∈ l, c.block = b.block := by
  intro l
  induction l with
  | nil => intro n b h; simp [drain] at h
  | cons c l ih =>
    intro n b h
    simp only [drain, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨c, List.mem_cons_self, (congrArg InternalBuffer.block h).symm⟩
    · obtain ⟨d, hd, hb⟩ := ih _ b h
      exact ⟨d, List.mem_cons_of_mem _ hd, hb⟩

/-! ## Relation to the abstract state of `basic_syncbuf` -/

/-- The buffers `p` are the internal buffers of the `basic_syncbuf` in state
`s`: they were allocated with the allocator of the object, and the characters
they hold are exactly the characters of `internal`, the first part of the
associated output ([syncstream.syncbuf.cons]/4, [syncstream.syncbuf.overview]/2). -/
def BuffersOf (s : SyncBufState charT A) (p : InternalBuffers charT A) : Prop :=
  p.allocator = s.alloc ∧ hold p = s.internal

/-- With buffers `p`, the associated output is what the buffers hold followed
by the put area. -/
theorem associatedOutput_of_buffers {s : SyncBufState charT A} {p : InternalBuffers charT A}
    (h : BuffersOf s p) : s.associatedOutput = hold p ++ s.put := by
  simp only [SyncBufState.associatedOutput, ← h.2]

/-- Freshly constructed buffers: no block yet, the copy of `allocator`. -/
def new (a : A) : InternalBuffers charT A := ⟨a, []⟩

theorem new_wf (a : A) : AllWF (new (charT := charT) a).buffers :=
  fun _ h => by simp only [new, List.not_mem_nil] at h

theorem new_packed (a : A) : Packed (new (charT := charT) a).buffers := rfl

/-- The buffers of a newly constructed `basic_syncbuf` hold nothing and use
the copy of `allocator` ([syncstream.syncbuf.cons]/1–4). -/
theorem construct_buffers {env : EmitEnv} {obuf : Option StreamBufId} {a : A}
    {s : SyncBufState charT A} (h : construct env obuf a = .ok s) :
    BuffersOf s (new a) := by
  obtain ⟨hw, ha, hout, -⟩ := construct_eq charT env obuf a s h
  refine ⟨ha.symm, ?_⟩
  simp only [new, flatten, flatten_nil]
  have := (List.append_eq_nil_iff.mp hout).1
  exact this.symm

theorem new_allAllocatedBy (R : AllocatorRequirements A charT) (a : A) :
    AllAllocatedBy R a (new (charT := charT) a).buffers := AllAllocatedBy.nil R a

/-! ## Storing output: allocation of internal buffers with the copy of `allocator` -/

/-- Store `cs` as associated output of the `basic_syncbuf` in state `s`,
whose internal buffers are `p`: this is a write that overflows the put area
([streambuf.virt.buf] `overflow`) — the characters of the put area and `cs`
go into the spare capacity of the last buffer, and a further block is
requested from the copy of `allocator` when needed; the put area is empty
afterwards. Fails with `bad_alloc` ([res.on.exception.handling]) iff the
allocator does not provide that block. -/
def store (R : AllocatorRequirements A charT) (s : SyncBufState charT A)
    (p : InternalBuffers charT A) (cs : List charT) :
    Except SyncBufExc (SyncBufState charT A × InternalBuffers charT A) :=
  match append R p (s.put ++ cs) with
  | .error _ => .error SyncBufExc.alloc
  | .ok p' => .ok ({ s with internal := hold p', put := [] }, p')

theorem store_of_append (R : AllocatorRequirements A charT) (s : SyncBufState charT A)
    (p p' : InternalBuffers charT A) (cs : List charT) (h : append R p (s.put ++ cs) = .ok p') :
    store R s p cs = .ok ({ s with internal := hold p', put := [] }, p') := by
  unfold store
  rw [h]

/-- [syncstream.syncbuf.cons]/4: after a successful store, the buffers still
belong to the object — allocated with its allocator copy — and the
associated output has grown by the stored characters. -/
theorem store_buffers (R : AllocatorRequirements A charT) (s s' : SyncBufState charT A)
    (p p' : InternalBuffers charT A) (cs : List charT)
    (h : BuffersOf s p) (hs : store R s p cs = .ok (s', p')) :
    BuffersOf s' p' ∧ s'.associatedOutput = s.associatedOutput ++ cs ∧ s'.put = [] := by
  unfold store at hs
  cases ha : append R p (s.put ++ cs) with
  | error => rw [ha] at hs; simp at hs
  | ok p'' =>
    rw [ha] at hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    subst hs2
    have halloc := append_allocator R p (s.put ++ cs) ha
    subst hs1
    refine ⟨⟨halloc.trans h.1, rfl⟩, ?_, rfl⟩
    show (hold p'' : List charT) ++ [] = s.associatedOutput ++ cs
    rw [associatedOutput_of_buffers h, append_flatten R p (s.put ++ cs) ha]
    simp only [List.append_nil, List.append_assoc]

/-- `store` throws only `bad_alloc`, and does so exactly when the allocator
does not provide the block needed for the characters that do not fit. -/
theorem store_error_iff (R : AllocatorRequirements A charT) (s : SyncBufState charT A)
    (p : InternalBuffers charT A) (cs : List charT) :
    store R s p cs = .error e ↔ e = SyncBufExc.alloc ∧ spare p.buffers < s.put.length + cs.length ∧
      ∃ e' : AllocError, R.allocate p.allocator (s.put.length + cs.length - spare p.buffers) = .error e' := by
  constructor
  · intro h
    unfold store at h
    cases ha : append R p (s.put ++ cs) with
    | error e' =>
      rw [ha] at h
      simp only [Except.error.injEq] at h
      obtain ⟨h1, h2⟩ := (append_error_iff R p (s.put ++ cs) e').mp ha
      rw [List.length_append] at h1 h2
      exact ⟨h.symm, by omega, e', h2⟩
    | ok p'' => rw [ha] at h; simp at h
  · rintro ⟨rfl, h1, e', h2⟩
    unfold store
    rw [(append_error_iff R p (s.put ++ cs) e').mpr ⟨by simpa using h1, by simpa using h2⟩]

/-- After a successful `store`, every block was handed out by the allocator
of the object, i.e. by a copy of the `allocator` given to the constructor. -/
theorem store_allAllocatedBy (R : AllocatorRequirements A charT) (s s' : SyncBufState charT A)
    (p p' : InternalBuffers charT A) (cs : List charT)
    (hb : BuffersOf s p) (ha : AllAllocatedBy R p.allocator p.buffers)
    (hs : store R s p cs = .ok (s', p')) : AllAllocatedBy R s'.alloc p'.buffers := by
  unfold store at hs
  cases ha' : append R p (s.put ++ cs) with
  | error => rw [ha'] at hs; simp at hs
  | ok p'' =>
    rw [ha'] at hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    subst hs2
    subst hs1
    rw [← hb.1, ← append_allocator R p (s.put ++ cs) ha']
    exact append_allAllocatedBy R p (s.put ++ cs) ha ha'

/-- After a successful `store` every buffer is well-formed. -/
theorem store_wf (R : AllocatorRequirements A charT) (s s' : SyncBufState charT A)
    (p p' : InternalBuffers charT A) (cs : List charT)
    (hw : AllWF p.buffers) (hs : store R s p cs = .ok (s', p')) : AllWF p'.buffers := by
  unfold store at hs
  cases ha' : append R p (s.put ++ cs) with
  | error => rw [ha'] at hs; simp at hs
  | ok p'' =>
    rw [ha'] at hs
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    subst hs2
    subst hs1
    exact append_wf R p (s.put ++ cs) hw ha'

/-- If the characters fit into the spare capacity, `store` never allocates and
never throws. -/
theorem store_of_fits (R : AllocatorRequirements A charT) (s : SyncBufState charT A)
    (p : InternalBuffers charT A) (cs : List charT) (h : s.put.length + cs.length ≤ spare p.buffers) :
    store R s p cs = .ok ({ s with internal := flatten (fill p.buffers (s.put ++ cs)).1, put := [] },
      { p with buffers := (fill p.buffers (s.put ++ cs)).1 }) := by
  unfold store
  rw [append_of_fits R p (s.put ++ cs) (by simpa using h)]
  rfl

/-! ## `emit()` and the internal buffers -/

/-- After `emit()` transferred the first `n` characters of the associated
output of an object whose put area is empty, the remaining characters are
still held in the (drained) internal buffers. -/
theorem emit_buffers (w : World charT) (s : SyncBufState charT A) (i : StreamBufId)
    (h : s.wrapped = some i) (hnot : w.env.wrappedThrows = false) (p : InternalBuffers charT A)
    (hb : BuffersOf s p) (hput : s.put = []) :
    BuffersOf (s.afterEmit (min w.env.accepted s.associatedOutput.length))
      { p with buffers := drain p.buffers (min w.env.accepted s.associatedOutput.length) } := by
  obtain ⟨ha, hf⟩ := hb
  refine ⟨ha, ?_⟩
  simp only [SyncBufState.afterEmit]
  rw [hold_eq, drain_flatten, ← hold_eq, associatedOutput_of_buffers ⟨ha, hf⟩, hput,
    List.append_nil, hf]

/-- On success of `emit()` the associated output is empty, so every
internal buffer is empty; the blocks can then be released. -/
theorem emit_success_buffers_empty (w : World charT) (s : SyncBufState charT A)
    (s' : SyncBufState charT A) (w' : World charT) (p p' : InternalBuffers charT A)
    (h : emit w s = .ok (true, s', w')) (hb : BuffersOf s p)
    (he : BuffersOf s' p') : hold p' = [] := by
  have hempty := emit_success_output_empty w s h
  rw [associatedOutput_of_buffers he] at hempty
  exact (List.append_eq_nil_iff.mp hempty).1

/-- Drained buffers remain well-formed and keep their blocks. -/
theorem emit_drain_wf (w : World charT) (s : SyncBufState charT A) (i : StreamBufId)
    (h : s.wrapped = some i) (p : InternalBuffers charT A) (hw : AllWF p.buffers) :
    AllWF (drain p.buffers (min w.env.accepted s.associatedOutput.length)) :=
  drain_wf p.buffers _ hw

/-! ## Move construction and the internal buffers -/

/-- The internal buffers of `other` move with its output to `*this`
([syncstream.syncbuf.cons]/5); `other` keeps a copy of the allocator but no
buffer. -/
def movePool (p : InternalBuffers charT A) : InternalBuffers charT A × InternalBuffers charT A :=
  (p, { p with buffers := [] })

/-- [syncstream.syncbuf.cons]/5: "output stored in `other` prior to calling
this constructor will be stored in `*this` afterwards" — in the same
buffers, allocated with the same copy of the allocator — and `other` holds
nothing afterwards. -/
theorem moveConstruct_buffers (s : SyncBufState charT A) (p : InternalBuffers charT A)
    (hb : BuffersOf s p) :
    BuffersOf (moveConstruct s).1 (movePool p).1 ∧ BuffersOf (moveConstruct s).2 (movePool p).2 := by
  obtain ⟨ha, hf⟩ := hb
  simp only [moveConstruct, movePool]
  refine ⟨⟨ha, hf⟩, ⟨ha, ?_⟩⟩
  simp [flatten, moveConstruct]

/-! ## Checks with concrete allocators -/

/-- An allocator whose `allocate(n)` never fails and hands out the block
numbered `n`. -/
def countingAlloc : AllocatorRequirements Unit Char where
  allocate _ n := .ok n
  deallocate _ _ _ := ()
  unit := ()
  eq _ _ := true
  eq_refl _ := rfl
  eq_symm _ := rfl
  eq_trans _ _ := rfl
  eq_allocate _ _ := rfl

/-- An allocator whose `allocate` always fails (`bad_alloc`). -/
def failingAlloc : AllocatorRequirements Unit Char where
  allocate _ _ := .error AllocError.outOfMemory
  deallocate _ _ _ := ()
  unit := ()
  eq _ _ := true
  eq_refl _ := rfl
  eq_symm _ := rfl
  eq_trans _ _ := rfl
  eq_allocate _ _ := rfl

/-- Fresh buffers have no spare capacity: storing `['a', 'b', 'c']` requests
a block of exactly three elements from the copy of the allocator. -/
example : (append countingAlloc (new ()) ['a', 'b', 'c']).toOption =
    some ⟨(), [⟨3, 3, ['a', 'b', 'c']⟩]⟩ := by decide

/-- A full last buffer: storing one more character requests a block of one
element and appends it. -/
example : (append countingAlloc ⟨(), [⟨3, 3, ['a', 'b', 'c']⟩]⟩ ['d']).toOption =
    some ⟨(), [⟨3, 3, ['a', 'b', 'c']⟩, ⟨1, 1, ['d']⟩]⟩ := by decide

/-- Spare capacity is used first and no allocation takes place. -/
example :
    (append countingAlloc ⟨(), [⟨3, 3, ['a', 'b', 'c']⟩, ⟨5, 5, ['d', 'e']⟩]⟩ ['x', 'y']).toOption =
    some ⟨(), [⟨3, 3, ['a', 'b', 'c']⟩, ⟨5, 5, ['d', 'e', 'x', 'y']⟩]⟩ := by decide

/-- The spare capacity is filled and only the characters that do not fit
(here one) are requested as a new block. -/
example :
    (append countingAlloc ⟨(), [⟨3, 3, ['a', 'b', 'c']⟩, ⟨5, 5, ['d', 'e']⟩]⟩ ['x', 'y', 'z', 'w']).toOption =
    some ⟨(), [⟨3, 3, ['a', 'b', 'c']⟩, ⟨5, 5, ['d', 'e', 'x', 'y', 'z']⟩, ⟨1, 1, ['w']⟩]⟩ :=
  by decide

/-- When the allocator fails, storing fails instead of returning buffers. -/
example : (append failingAlloc (new ()) ['a']).toOption = none := by decide

/-- `store` with a failing allocator throws `bad_alloc` (`SyncBufExc.alloc`). -/
example : (match store failingAlloc ⟨none, false, [], [], false, ()⟩ (new ()) ['a', 'b'] with
  | .error _ => true
  | .ok _ => false) = true := by decide

/-- `store` carries the put area into the internal buffers and empties it. -/
example : (match store countingAlloc ⟨none, false, [], ['a'], false, ()⟩ (new ()) ['b'] with
  | .ok (s', p') => s'.internal == ['a', 'b'] && s'.put == [] && p' == ⟨(), [⟨2, 2, ['a', 'b']⟩]⟩
  | .error _ => false) = true := by decide

/-- Draining removes characters from the front, keeping the blocks. -/
example : drain [⟨3, 3, ['a', 'b', 'c']⟩, ⟨5, 5, ['d', 'e', 'x', 'y']⟩] 4 =
    [⟨3, 3, []⟩, ⟨5, 5, ['e', 'x', 'y']⟩] := by decide

/-- Draining everything leaves empty buffers. -/
example : drain [⟨3, 3, ['a', 'b', 'c']⟩, ⟨5, 5, ['d', 'e', 'x', 'y']⟩] 7 =
    [⟨3, 3, []⟩, ⟨5, 5, []⟩] := by decide

end InternalBuffers

end CppStd.Iostreams.Part08

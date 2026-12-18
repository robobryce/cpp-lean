/-
Copyright (c) 2026 The C++ Standards Committee.
See CONTRIBUTING.md for licensing and attribution notices.

Formalization of [fs.class.rec.dir.itr] (class `recursive_directory_iterator`),
[fs.class.rec.dir.itr.general], [fs.rec.dir.itr.members] and
[fs.rec.dir.itr.nonmembers], of the C++ working draft.

Model: the iterator keeps a stack of frames (innermost first), each frame
being a directory and the names not yet visited in it; the current entry, the
options and the `recursion_pending` flag ([fs.class.rec.dir.itr.general]/1).
Except where specified below, the behaviour is that of `directory_iterator`
([fs.class.rec.dir.itr.general]/3).
-/

import CppStd.Iostreams.Part10.DirectoryIterator

namespace CppStd.Iostreams.Part10

/-- One level of the directory tree being traversed. -/
structure Frame where
  /-- The directory being iterated: the argument the iterator was
  constructed with, or the parent directory with an entry's file name
  appended. -/
  dir : Path
  /-- The names of the files not yet visited in that directory. -/
  remaining : List String
  deriving Repr, DecidableEq

/-- The iterator state. `entry = none` (and `stack = []`) is the end iterator. -/
structure RecursiveDirectoryIterator where
  /-- The implementation and file system the iterator was created with. -/
  ctx : Ctx
  /-- The frames, innermost first; empty for the end iterator. -/
  stack : List Frame := []
  /-- The current element (`*this`); `none` for the end iterator. -/
  entry : Option DirectoryEntry := none
  /-- The `directory_options` the iterator was constructed with. -/
  options : DirectoryOptions := DirectoryOptions.none
  /-- `recursion_pending()`: whether `disable_recursion_pending()` has been
  called since the last construction or increment. -/
  recursionPending : Bool := true

namespace RecursiveDirectoryIterator

/-- `recursive_directory_iterator()`: the end iterator ([fs.rec.dir.itr.members]/1). -/
def endOf (k : Ctx) : RecursiveDirectoryIterator := ⟨k, [], none, DirectoryOptions.none, true⟩

/-- Whether the iterator is the end iterator (not dereferenceable). -/
def atEnd (d : RecursiveDirectoryIterator) : Bool := d.entry.isNone

/-- `operator*` / `operator->`: the current entry when dereferenceable. -/
def deref (d : RecursiveDirectoryIterator) : Option DirectoryEntry := d.entry

/-- `options()`: the value passed to the constructor, or `directory_options::none`. -/
def optionsOf (d : RecursiveDirectoryIterator) : DirectoryOptions := d.options

/-- `depth()`: the current depth of the directory tree being traversed; the
initial directory is depth 0 ([fs.rec.dir.itr.members]/17). -/
def depth (d : RecursiveDirectoryIterator) : Nat := d.stack.length - 1

/-- `recursion_pending()`. -/
def recursionPendingOf (d : RecursiveDirectoryIterator) : Bool := d.recursionPending

/-- Resume iteration with the innermost frame `f` and the parent frames
`rest`: the next pending name of the innermost frame that has one becomes the
current entry; frames without pending names are popped (iteration over the
parent directory resumes); if every frame is exhausted the result is the end
iterator. `recursion_pending()` is reset ([fs.rec.dir.itr.members]/21). -/
def step (k : Ctx) (opts : DirectoryOptions) : List Frame → RecursiveDirectoryIterator
  | [] => endOf k
  | ⟨p, n :: rest⟩ :: parents =>
    ⟨k, ⟨p, rest⟩ :: parents, some (DirectoryEntry.cached k (childPath p n)), opts, true⟩
  | ⟨_p, []⟩ :: parents => step k opts parents

/-- A Boolean query result read as a Boolean: a failed query counts as `false`. -/
def EcResult.orFalse (r : EcResult Bool) : Bool :=
  match r with
  | Except.ok b => b
  | Except.error _ => false

/-- The condition under which `operator++` recurses into the current entry
([fs.rec.dir.itr.members]/21): `recursion_pending() && is_directory(status())
&& (!is_symlink(symlink_status()) || follow_directory_symlink)`. A status
query that fails makes the corresponding test false. -/
def recursionCondition (k : Ctx) (opts : DirectoryOptions) (rp : Bool) (e : DirectoryEntry) : Bool :=
  rp && EcResult.orFalse ((k.status e.pathObject).map FileStatus.isDirectory) &&
    (!EcResult.orFalse ((k.symlinkStatus e.pathObject).map FileStatus.isSymlink) ||
      opts.followDirectorySymlink)

/-- `operator++()` / `increment(ec)`: the prefix increment of input iterators
([input.iterators]) with the exceptions of [fs.rec.dir.itr.members]/21. -/
def incrementEc (d : RecursiveDirectoryIterator) : RecursiveDirectoryIterator × ErrorCode :=
  match d.entry, d.stack with
  | some e, f :: parents =>
    if recursionCondition d.ctx d.options d.recursionPending e then
      match d.ctx.readdir e.pathObject with
      | Except.ok names =>
        (step d.ctx d.options (⟨e.pathObject, DirectoryIterator.yieldedNames names⟩ :: f :: parents),
          ErrorCode.clear)
      | Except.error ec =>
        if d.options.skipPermissionDenied && ec == d.ctx.impl.accessDenied then
          (step d.ctx d.options (f :: parents), ErrorCode.clear)
        else (endOf d.ctx, ec)
    else (step d.ctx d.options (f :: parents), ErrorCode.clear)
  | _, _ => (d, ErrorCode.clear)

/-- `operator++()`: the throwing overload. -/
def increment (d : RecursiveDirectoryIterator) : RecursiveDirectoryIterator := (incrementEc d).1

/-- `pop()` / `pop(ec)`: if `depth() == 0`, `*this = recursive_directory_iterator()`;
otherwise iteration of the current directory ceases and iteration over the
parent directory resumes ([fs.rec.dir.itr.members]/24). -/
def popEc (d : RecursiveDirectoryIterator) : RecursiveDirectoryIterator × ErrorCode :=
  match d.stack with
  | [] => (d, ErrorCode.clear)
  | [_] => (endOf d.ctx, ErrorCode.clear)
  | _ :: parents => (step d.ctx d.options parents, ErrorCode.clear)

/-- `pop()`: the throwing overload. -/
def pop (d : RecursiveDirectoryIterator) : RecursiveDirectoryIterator := (popEc d).1

/-- `disable_recursion_pending()`: Ensures `recursion_pending() == false`
([fs.rec.dir.itr.members]/27). -/
def disableRecursionPending (d : RecursiveDirectoryIterator) : RecursiveDirectoryIterator :=
  { d with recursionPending := false }

/-- The constructors: an iterator for the first entry in the directory `p`
resolves to, if any; otherwise the end iterator; with `skip_permission_denied`
a permission error yields the end iterator and no error
([fs.rec.dir.itr.members]/2). -/
def constructEc (k : Ctx) (p : Path) (opts : DirectoryOptions) :
    RecursiveDirectoryIterator × ErrorCode :=
  match k.readdir p with
  | Except.error ec =>
    if opts.skipPermissionDenied && ec == k.impl.accessDenied then
      (endOf k, ErrorCode.clear)
    else (endOf k, ec)
  | Except.ok names => (step k opts [⟨p, DirectoryIterator.yieldedNames names⟩], ErrorCode.clear)

/-- The `error_code` constructors seen as a result. -/
def constructResult (k : Ctx) (p : Path) (opts : DirectoryOptions) :
    EcResult RecursiveDirectoryIterator :=
  match constructEc k p opts with
  | (d, ec) => if ec.isSuccess then Except.ok d else Except.error ec

/-- The throwing constructors ([fs.err.report]/2). -/
def construct (k : Ctx) (p : Path) (opts : DirectoryOptions) :
    ThrowingResult RecursiveDirectoryIterator :=
  reportAsException (some p) none (constructResult k p opts)

/-- The copy and move constructors: `options()`, `depth()` and
`recursion_pending()` have the values `rhs` had (a copy shares the state; the
members are listed in the synopsis [fs.class.rec.dir.itr.general]/1). -/
def copy (d : RecursiveDirectoryIterator) : RecursiveDirectoryIterator := d

/-- `operator=`: `*this` has the original value of `rhs` ([fs.rec.dir.itr.members]/9, [fs.rec.dir.itr.members]/12). -/
def assign (_d rhs : RecursiveDirectoryIterator) : RecursiveDirectoryIterator := rhs

/-! ### Properties of `step` -/

/-- No frames: the end iterator. -/
theorem step_nil (k : Ctx) (opts : DirectoryOptions) : step k opts [] = endOf k := rfl

/-- `step` yields an entry of some frame: the directory of the frame with the
first pending name appended; `recursion_pending()` is reset. -/
theorem step_deref (k : Ctx) (opts : DirectoryOptions) (frames : List Frame) :
    ∀ e, (step k opts frames).deref = some e →
      ∃ f ∈ frames, ∃ n rest, f.remaining = n :: rest ∧
        e.pathObject = childPath f.dir n := by
  induction frames with
  | nil => intro e h; exact nomatch h
  | cons f parents ih =>
    obtain ⟨p, names⟩ := f
    cases hn : names with
    | nil =>
      have hstep : step k opts (⟨p, []⟩ :: parents) = step k opts parents := rfl
      intro e h
      rw [hstep] at h
      obtain ⟨f, hf, n, rest, hrem, heq⟩ := ih e h
      exact ⟨f, List.mem_cons_of_mem _ hf, n, rest, hrem, heq⟩
    | cons n rest =>
      intro e h
      simp only [step] at h
      simp only [deref, Option.some.injEq] at h
      obtain ⟨rfl⟩ := h
      exact ⟨⟨p, n :: rest⟩, List.mem_cons_self, n, rest, rfl, rfl⟩

/-- After `step` the recursion flag is set for the next entry. -/
theorem step_recursionPending (k : Ctx) (opts : DirectoryOptions) (frames : List Frame) :
    (step k opts frames).atEnd = false → (step k opts frames).recursionPending = true := by
  induction frames with
  | nil => intro h; exact absurd (show (step k opts []).atEnd = true from rfl) (fun h' => absurd (h.symm.trans h') (by decide))
  | cons f parents ih =>
    obtain ⟨p, names⟩ := f
    cases hn : names with
    | nil =>
      have hstep : step k opts (⟨p, []⟩ :: parents) = step k opts parents := rfl
      rw [hstep]; exact ih
    | cons n rest => intro _; rfl

/-- `step` never grows the stack. -/
theorem step_stack_length_le (k : Ctx) (opts : DirectoryOptions) (frames : List Frame) :
    (step k opts frames).stack.length ≤ frames.length := by
  induction frames with
  | nil => simp [step_nil, endOf]
  | cons f parents ih =>
    obtain ⟨p, names⟩ := f
    cases hn : names with
    | nil =>
      have hstep : step k opts (⟨p, []⟩ :: parents) = step k opts parents := rfl
      rw [hstep]; exact Nat.le_succ_of_le ih
    | cons n rest => simp only [step]; exact Nat.le_refl _

/-- Every name `step` yields is a name of one of the frames, so no `.` or `..`
is yielded when the frames only hold such names ([fs.class.directory.iterator.general]/7). -/
theorem step_yields_mem (k : Ctx) (opts : DirectoryOptions) (frames : List Frame) (e : DirectoryEntry)
    (h : (step k opts frames).deref = some e) : ∃ f ∈ frames, e.pathObject.filename ∈ f.remaining := by
  obtain ⟨f, hf, n, rest, hrem, heq⟩ := step_deref k opts frames e h
  exact ⟨f, hf, by rw [heq, childPath_filename, hrem]; exact List.mem_cons_self⟩

/-! ### [fs.rec.dir.itr.members] Observers -/

/-- `disable_recursion_pending()` sets the flag to `false`
([fs.rec.dir.itr.members]/27). -/
theorem disableRecursionPending_spec (d : RecursiveDirectoryIterator) :
    (d.disableRecursionPending).recursionPending = false := rfl

/-- `disable_recursion_pending()` changes nothing but the flag
([fs.rec.dir.itr.members]/27). -/
theorem disableRecursionPending_preserves (d : RecursiveDirectoryIterator) :
    (d.disableRecursionPending).entry = d.entry ∧ (d.disableRecursionPending).stack = d.stack ∧
    (d.disableRecursionPending).options = d.options := ⟨rfl, rfl, rfl⟩

/-- `options()` returns the argument passed to the constructor
([fs.rec.dir.itr.members]/27). -/
theorem constructEc_options (k : Ctx) (p : Path) (opts : DirectoryOptions) (h : ((constructEc k p opts).1).atEnd = false) :
    (constructEc k p opts).1.options = opts := by
  have hend : ¬ (endOf k).atEnd = false :=
    fun h' => absurd (show (endOf k).atEnd = true from rfl) (by rw [h']; simp)
  cases hr : k.readdir p with
  | error ec =>
    simp only [constructEc, hr] at h ⊢
    split at h
    · exact absurd h hend
    · exact absurd h hend
  | ok names =>
    simp only [constructEc, hr] at h ⊢
    cases hn : DirectoryIterator.yieldedNames names with
    | nil =>
      rw [hn] at h
      have h' : step k opts [{ dir := p, remaining := [] }] = endOf k := rfl
      rw [h'] at h; exact absurd h hend
    | cons n rest =>
      have hr' : step k opts [⟨p, n :: rest⟩] =
          ⟨k, [⟨p, rest⟩], some (DirectoryEntry.cached k (childPath p n)), opts, true⟩ := rfl
      rw [hr']

/-- A successfully constructed iterator is at depth 0 ([fs.rec.dir.itr.members]/17). -/
theorem constructEc_depth (k : Ctx) (p : Path) (opts : DirectoryOptions) :
    (constructEc k p opts).1.depth = 0 := by
  cases hr : k.readdir p with
  | error ec => simp only [constructEc, hr]; split <;> rfl
  | ok names =>
    simp only [constructEc, hr]
    cases hn : DirectoryIterator.yieldedNames names with
    | nil => show (endOf k).depth = 0; rfl
    | cons n rest =>
      have hr' : step k opts [⟨p, n :: rest⟩] =
          ⟨k, [⟨p, rest⟩], some (DirectoryEntry.cached k (childPath p n)), opts, true⟩ := rfl
      rw [hr']; rfl

/-- After construction or an increment, `recursion_pending()` is `true`
([fs.rec.dir.itr.members]/21). -/
theorem constructEc_recursionPending (k : Ctx) (p : Path) (opts : DirectoryOptions) :
    (constructEc k p opts).1.atEnd = false → (constructEc k p opts).1.recursionPending = true := by
  have hend : ¬ (endOf k).atEnd = false :=
    fun h' => absurd (show (endOf k).atEnd = true from rfl) (by rw [h']; simp)
  cases hr : k.readdir p with
  | error ec =>
    simp only [constructEc, hr]
    split
    · exact fun h => absurd h hend
    · exact fun h => absurd h hend
  | ok names => simp only [constructEc, hr]; exact step_recursionPending k opts _

/-- After a successful increment the recursion flag is set for the new entry
([fs.rec.dir.itr.members]/21). -/
theorem incrementEc_recursionPending (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (he : d.entry = some e) (hs : d.stack = f :: parents) :
    (incrementEc d).1.atEnd = false → (incrementEc d).1.recursionPending = true := by
  simp only [incrementEc, he, hs]
  cases hc : recursionCondition d.ctx d.options d.recursionPending e with
  | false => rw [ite_eq_right (by simp)]; exact step_recursionPending _ _ _
  | true =>
    rw [ite_eq_left (by simp)]
    cases hr : d.ctx.readdir e.pathObject with
    | ok names =>
      split
      · exact step_recursionPending _ _ _
      · rename_i ec' heq; exact absurd heq (by simp)
    | error ec =>
      split
      · rename_i names' heq; exact absurd heq (by simp)
      · rename_i ec' heq
        cases hsk : (d.options.skipPermissionDenied && ec' == d.ctx.impl.accessDenied) with
      | true => rw [ite_eq_left (by simp)]; exact step_recursionPending _ _ _
      | false =>
        rw [ite_eq_right (by simp)]
        intro h
        exact absurd (show (endOf d.ctx).atEnd = true from rfl)
          (fun h' => absurd (h.symm.trans h') (by decide))

/-! ### [fs.rec.dir.itr.members] `operator++` -/

/-- If the recursion condition does not hold, iteration continues at the
current depth: with the next pending entry of the current frame or, if there
are no more entries at the current depth, over the parent directory
(`depth() != 0`), or `*this = recursive_directory_iterator()`. -/
theorem incrementEc_no_recursion (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (he : d.entry = some e) (hs : d.stack = f :: parents)
    (h : recursionCondition d.ctx d.options d.recursionPending e = false) :
    incrementEc d = (step d.ctx d.options (f :: parents), ErrorCode.clear) := by
  simp only [incrementEc, he, hs]
  rw [h]
  rfl

/-- `operator++` recurses into `(*this)->path()` when the condition holds and
the directory can be read: the new innermost frame is that directory. -/
theorem incrementEc_recursion (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (he : d.entry = some e) (hs : d.stack = f :: parents)
    (h : recursionCondition d.ctx d.options d.recursionPending e = true)
    (hr : d.ctx.readdir e.pathObject = Except.ok names) :
    incrementEc d = (step d.ctx d.options (⟨e.pathObject, DirectoryIterator.yieldedNames names⟩ :: f :: parents),
      ErrorCode.clear) := by
  simp only [incrementEc, he, hs]
  rw [h, hr]
  rfl

/-- With `skip_permission_denied`, a directory that cannot be read for
permission reasons is treated as an empty directory: no error is reported and
iteration continues at the current depth ([fs.rec.dir.itr.members]/21). -/
theorem incrementEc_skip_denied (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (he : d.entry = some e) (hs : d.stack = f :: parents)
    (h : recursionCondition d.ctx d.options d.recursionPending e = true)
    (hskip : d.options.skipPermissionDenied = true)
    (hr : d.ctx.readdir e.pathObject = Except.error d.ctx.impl.accessDenied) :
    incrementEc d = (step d.ctx d.options (f :: parents), ErrorCode.clear) := by
  simp only [incrementEc, he, hs]
  rw [h, hr]
  simp [hskip]

/-- Any other error reported while recursing makes the iterator the end
iterator and is reported through `ec` ([fs.class.directory.iterator.general]/3). -/
theorem incrementEc_error_end (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (ec : ErrorCode) (he : d.entry = some e)
    (hs : d.stack = f :: parents)
    (h : recursionCondition d.ctx d.options d.recursionPending e = true)
    (hr : d.ctx.readdir e.pathObject = Except.error ec)
    (hns : ¬ (d.options.skipPermissionDenied = true ∧ ec = d.ctx.impl.accessDenied)) :
    incrementEc d = (endOf d.ctx, ec) := by
  simp only [incrementEc, he, hs]
  have h' : (d.options.skipPermissionDenied && ec == d.ctx.impl.accessDenied) = false := by
    cases hskip : d.options.skipPermissionDenied with
    | false => rfl
    | true =>
      have hne : ec ≠ d.ctx.impl.accessDenied := fun heq => hns ⟨hskip, heq⟩
      simp [hne]
  rw [h, hr]
  simp [h']

/-- Recursing into a non-empty directory increases the depth by one. -/
theorem incrementEc_depth_recursion (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (n : String) (rest : List String) (he : d.entry = some e)
    (hs : d.stack = f :: parents)
    (h : recursionCondition d.ctx d.options d.recursionPending e = true)
    (hr : d.ctx.readdir e.pathObject = Except.ok names)
    (hn : DirectoryIterator.yieldedNames names = n :: rest) :
    (incrementEc d).1.depth = d.depth + 1 := by
  rw [incrementEc_recursion d e f parents he hs h hr, hn]
  simp only [step, depth, List.length_cons, hs]
  omega

/-- The first entry of a recursed-into directory is that directory with the
first name appended. -/
theorem incrementEc_entry_recursion (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (n : String) (rest : List String) (he : d.entry = some e)
    (hs : d.stack = f :: parents)
    (h : recursionCondition d.ctx d.options d.recursionPending e = true)
    (hr : d.ctx.readdir e.pathObject = Except.ok names)
    (hn : DirectoryIterator.yieldedNames names = n :: rest) :
    (incrementEc d).1.deref = some (DirectoryEntry.cached d.ctx (childPath e.pathObject n)) := by
  rw [incrementEc_recursion d e f parents he hs h hr, hn]
  rfl

/-- Without recursion, the iterator advances within the current frame (or
resumes the parent frames when the current one is exhausted), so the depth
does not increase. -/
theorem incrementEc_depth_no_recursion (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (f : Frame) (parents : List Frame) (he : d.entry = some e) (hs : d.stack = f :: parents)
    (h : recursionCondition d.ctx d.options d.recursionPending e = false) :
    (incrementEc d).1.depth ≤ d.depth := by
  rw [incrementEc_no_recursion d e f parents he hs h]
  simp only [depth, hs]
  exact Nat.sub_le_sub_right (step_stack_length_le d.ctx d.options (f :: parents)) 1

/-- [fs.rec.dir.itr.members]/21, first bullet: when the current frame has no
more entries and there is no parent directory, `*this = recursive_directory_iterator()`. -/
theorem incrementEc_end_of_tree (d : RecursiveDirectoryIterator) (e : DirectoryEntry)
    (he : d.entry = some e) (h : recursionCondition d.ctx d.options d.recursionPending e = false)
    (hs : d.stack = [⟨e.pathObject.parentPath, []⟩]) :
    incrementEc d = (endOf d.ctx, ErrorCode.clear) := by
  rw [incrementEc_no_recursion d e ⟨e.pathObject.parentPath, []⟩ [] he hs h]
  have h' : step d.ctx d.options [{ dir := e.pathObject.parentPath, remaining := [] }] = endOf d.ctx := rfl
  rw [h']

/-! ### `pop()` -/

/-- `pop()` at depth 0: `*this = recursive_directory_iterator()`. -/
theorem popEc_depth0 (d : RecursiveDirectoryIterator) (f : Frame) (h : d.stack = [f]) :
    popEc d = (endOf d.ctx, ErrorCode.clear) := by
  simp only [popEc, h]

/-- `pop()` at a deeper level ceases iteration of the current directory and
continues over the parent directory. -/
theorem popEc_resumes_parent (d : RecursiveDirectoryIterator) (f : Frame) (g : Frame)
    (parents : List Frame) (h : d.stack = f :: g :: parents) :
    popEc d = (step d.ctx d.options (g :: parents), ErrorCode.clear) := by
  simp only [popEc, h]

/-- `pop()` never increases the depth ([fs.rec.dir.itr.members]/24). -/
theorem popEc_depth_le (d : RecursiveDirectoryIterator) (f : Frame) (g : Frame)
    (parents : List Frame) (h : d.stack = f :: g :: parents) :
    (popEc d).1.depth ≤ d.depth := by
  rw [popEc_resumes_parent d f g parents h]
  simp only [depth, h, List.length_cons]
  exact Nat.sub_le_sub_right (Nat.le_succ_of_le (step_stack_length_le d.ctx d.options (g :: parents))) 1

/-! ### Input iterator requirements ([input.iterators]) -/

/-- `a == b`: two end iterators are equal; two non-end iterators are equal when
their state agrees; an end iterator never equals a non-end iterator. -/
def beq (a b : RecursiveDirectoryIterator) : Bool :=
  (atEnd a && atEnd b) ||
    (!atEnd a && !atEnd b &&
      (decide (a.entry = b.entry) && decide (a.stack = b.stack) &&
        decide (a.options = b.options) && decide (a.recursionPending = b.recursionPending)))

/-- `operator==` compares the current entry as for `directory_iterator`
([fs.class.rec.dir.itr.general]/3). -/
instance : BEq RecursiveDirectoryIterator := ⟨beq⟩

/-- Unfold `==` to `beq`. -/
theorem beq_eq (a b : RecursiveDirectoryIterator) : (a == b) = beq a b := rfl

/-- Reflexivity of `==` ([input.iterators]). -/
theorem beq_refl (a : RecursiveDirectoryIterator) : (a == a) = true := by
  simp only [beq_eq, beq]
  cases h : a.atEnd <;> simp

/-- Only a non-end iterator is dereferenceable ([fs.class.directory.iterator.general]/4). -/
theorem not_derefable_atEnd (d : RecursiveDirectoryIterator) (h : d.atEnd = true) :
    d.deref = none := by
  simp only [atEnd, deref] at h ⊢
  cases h' : d.entry with
  | none => rfl
  | some e => rw [h'] at h; simp at h

/-- Equal iterators have equal current entries. -/
theorem eq_deref (a b : RecursiveDirectoryIterator) (h : (a == b) = true) (hd : a.deref ≠ none) :
    a.deref = b.deref := by
  simp only [beq_eq, beq] at h
  cases ha : a.atEnd with
  | true => exact absurd (not_derefable_atEnd a ha) hd
  | false =>
    simp only [ha, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and] at h
    cases hb : b.atEnd with
    | true => rw [hb] at h; simp at h
    | false =>
      rw [hb, Bool.not_false, Bool.true_and] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [deref]
      exact h.1.1.1

/-- `step` yields a dereferenceable iterator or the end iterator. -/
theorem step_deref_or_atEnd (k : Ctx) (opts : DirectoryOptions) (frames : List Frame) :
    (step k opts frames).deref ≠ none ∨ (step k opts frames).atEnd = true := by
  cases frames with
  | nil => exact Or.inr rfl
  | cons f parents =>
    obtain ⟨p, names⟩ := f
    cases hn : names with
    | nil =>
      have hstep : step k opts (⟨p, []⟩ :: parents) = step k opts parents := rfl
      rw [hstep]; exact step_deref_or_atEnd k opts parents
    | cons n rest => simp only [step]; exact Or.inl (fun h => nomatch h)

/-- After an increment the iterator is dereferenceable or the end iterator
([fs.class.directory.iterator.general]/3). -/
theorem incr_post (d : RecursiveDirectoryIterator) (hd : d.deref ≠ none) :
    (increment d).deref ≠ none ∨ (increment d).atEnd = true := by
  simp only [increment, incrementEc]
  split
  · split
    · split
      · exact step_deref_or_atEnd _ _ _
      · split
        · exact step_deref_or_atEnd _ _ _
        · exact Or.inr rfl
    · exact step_deref_or_atEnd _ _ _
  all_goals exact Or.inl hd

/-- `a == b` with `b` the end iterator holds exactly when `a` is the end
iterator; `operator==(default_sentinel_t)` is `*this == recursive_directory_iterator()`. -/
theorem eq_atEnd (a b : RecursiveDirectoryIterator) (h : b.atEnd = true) :
    (a == b) = true ↔ a.atEnd = true := by
  simp only [beq_eq, beq, h]
  cases ha : a.atEnd <;> simp

/-- The dereferenceable sentinel for `recursive_directory_iterator` is the end
iterator ([fs.class.rec.dir.itr.general]/3). -/
instance : InputIteratorOps RecursiveDirectoryIterator DirectoryEntry where
  deref := RecursiveDirectoryIterator.deref
  incr := RecursiveDirectoryIterator.increment
  eq := fun a b => (a == b)
  atEnd := RecursiveDirectoryIterator.atEnd

/-- `recursive_directory_iterator` satisfies the input iterator requirements
([fs.class.rec.dir.itr.general]/3). -/
instance : IsInputIterator RecursiveDirectoryIterator DirectoryEntry where
  eq_deref := eq_deref
  incr_post := incr_post
  not_derefable_atEnd := not_derefable_atEnd
  eq_atEnd := eq_atEnd

/-! ### Copy and assignment -/

/-- The copy constructor copies the state ([fs.class.rec.dir.itr.general]/1). -/
theorem copy_eq (d : RecursiveDirectoryIterator) : copy d = d := rfl

/-- A copy has the same options, depth and recursion flag as the original. -/
theorem copy_spec (d : RecursiveDirectoryIterator) :
    (copy d).optionsOf = d.optionsOf ∧ (copy d).depth = d.depth ∧
    (copy d).recursionPendingOf = d.recursionPendingOf := ⟨rfl, rfl, rfl⟩

/-- `operator=` yields `rhs`'s state ([fs.rec.dir.itr.members]/9, /12). -/
theorem assign_eq (d rhs : RecursiveDirectoryIterator) : assign d rhs = rhs := rfl

/-- After `operator=`, `*this` has the options, depth and recursion flag of `rhs`
([fs.rec.dir.itr.members]/10, /13). -/
theorem assign_spec (d rhs : RecursiveDirectoryIterator) :
    (assign d rhs).optionsOf = rhs.optionsOf ∧ (assign d rhs).depth = rhs.depth ∧
    (assign d rhs).recursionPendingOf = rhs.recursionPendingOf := ⟨rfl, rfl, rfl⟩

/-! ### [fs.rec.dir.itr.nonmembers] Non-member functions -/

/-- `begin(recursive_directory_iterator iter) noexcept`: returns `iter`. -/
def begin (iter : RecursiveDirectoryIterator) : RecursiveDirectoryIterator := iter

/-- `end(recursive_directory_iterator) noexcept`: returns `recursive_directory_iterator()`. -/
def rangeEnd (_ : RecursiveDirectoryIterator) (k : Ctx) : RecursiveDirectoryIterator := endOf k

/-- `begin` returns the iterator unchanged ([fs.rec.dir.itr.nonmembers]/2). -/
theorem begin_eq (iter : RecursiveDirectoryIterator) : begin iter = iter := rfl

/-- `end` returns the end iterator ([fs.rec.dir.itr.nonmembers]/3). -/
theorem rangeEnd_eq (iter : RecursiveDirectoryIterator) (k : Ctx) : rangeEnd iter k = endOf k := rfl

/-- [fs.err.report]: the throwing constructor agrees with the `error_code`
constructor. -/
theorem construct_ok_iff (k : Ctx) (p : Path) (opts : DirectoryOptions) (d : RecursiveDirectoryIterator) :
    construct k p opts = Except.ok d ↔ constructResult k p opts = Except.ok d :=
  throwing_agrees_with_ec _ _ _ _

end RecursiveDirectoryIterator

/-! ## Checks -/

#guard ((RecursiveDirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.depth = 0)
#guard ((RecursiveDirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.deref
  == some (DirectoryEntry.cached exampleCtx "/a/b"))
-- /a yields /a/b, then /a/c (a directory whose status cannot be read: no recursion),
-- then the end iterator
#guard (((RecursiveDirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.increment).deref
  == some (DirectoryEntry.cached exampleCtx "/a/c"))
#guard (((RecursiveDirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.increment.increment).atEnd)
#guard ((RecursiveDirectoryIterator.constructEc exampleCtx "/a/c" DirectoryOptions.skipPermissionDeniedMask).1
  == RecursiveDirectoryIterator.endOf exampleCtx)
#guard ((RecursiveDirectoryIterator.constructEc exampleCtx "/a/c" DirectoryOptions.none).2 == ⟨13, 1⟩)
#guard ((RecursiveDirectoryIterator.constructEc exampleCtx "/a/b" DirectoryOptions.none).2 == ⟨20, 1⟩)
#guard (RecursiveDirectoryIterator.endOf exampleCtx).atEnd
#guard ((RecursiveDirectoryIterator.endOf exampleCtx) == RecursiveDirectoryIterator.endOf exampleCtx)
#guard (((RecursiveDirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.disableRecursionPending).recursionPending
  = false)
-- pop() at depth 0 is the end iterator
#guard ((RecursiveDirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.pop
  == RecursiveDirectoryIterator.endOf exampleCtx)

end CppStd.Iostreams.Part10

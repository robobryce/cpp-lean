/-
Copyright (c) 2026 The C++ Standards Committee.
See CONTRIBUTING.md for licensing and attribution notices.

Formalization of [fs.class.directory.iterator] (class `directory_iterator`),
[fs.class.directory.iterator.general], [fs.dir.itr.members] and
[fs.dir.itr.nonmembers], of the C++ working draft.

Model: an iterator is a snapshot of the implementation and file system it was
created with ([fs.err.report]), the directory argument, the current
`directory_entry` (with the cached attributes stored when the entry was
produced), the names not yet visited and the options. The end iterator has no
current entry. Directory iteration reads the directory once (POSIX `readdir`)
and yields the names in that order; the standard leaves the order unspecified
([fs.class.directory.iterator.general]/8).
-/

import CppStd.Iostreams.Part10.DirectoryEntry

namespace CppStd.Iostreams.Part10

/-! ## [fs.class.directory.iterator.general] General -/

/-- The `directory_entry` an iterator holds for the file `p`: the path object
and the values of the cached attributes ([fs.class.directory.iterator.general]/9),
stored without calling `refresh()`; attributes whose query fails are left
unspecified. -/
def DirectoryEntry.cached (k : Ctx) (p : Path) : DirectoryEntry :=
  ⟨p, (refreshGo k p (refreshedKinds k) ({}, ErrorCode.clear)).1⟩

/-- A cached entry has the path it was created with. -/
theorem DirectoryEntry.cached_path (k : Ctx) (p : Path) :
    (DirectoryEntry.cached k p).pathObject = p := rfl

/-- A cached entry stores exactly the cached attribute values
([fs.class.directory.iterator.general]/9). -/
theorem DirectoryEntry.cached_cache (k : Ctx) (p : Path) :
    (DirectoryEntry.cached k p).cache = (refreshEc k ⟨p, {}⟩).1.cache := rfl

/-- The path of the entry for the file named `n` in directory `p`: `p / n`. -/
def childPath (p : Path) (n : String) : Path := p.slash (Path.ofComponents false [n])

/-- The composed path has the directory as parent ([fs.class.directory.iterator.general]/6). -/
theorem childPath_parent (p : Path) (n : String) : (childPath p n).parentPath = p := by
  simp [childPath, Path.slash, Path.append, Path.parentPath, Path.ofComponents]

/-- The composed path has the entry name as filename ([fs.class.directory.iterator.general]/6). -/
theorem childPath_filename (p : Path) (n : String) : (childPath p n).filename = n := by
  simp [childPath, Path.slash, Path.append, Path.filename, Path.ofComponents]

/-- The iterator state. `entry = none` is the end iterator value, which is
also the only value that is past-the-end ([fs.class.directory.iterator.general]/3). -/
structure DirectoryIterator where
  /-- The implementation and file system the iterator was created with. -/
  ctx : Ctx
  /-- The directory argument the iterator was constructed with. -/
  dir : Option Path := none
  /-- The current element (`*this`); `none` for the end iterator. -/
  entry : Option DirectoryEntry := none
  /-- The names of the files not yet visited. -/
  remaining : List String := []
  /-- The `directory_options` the iterator was constructed with. -/
  options : DirectoryOptions := DirectoryOptions.none

namespace DirectoryIterator

/-- `directory_iterator()`: the end iterator ([fs.dir.itr.members]/1). -/
def endOf (k : Ctx) : DirectoryIterator := ⟨k, none, none, [], DirectoryOptions.none⟩

/-- Whether the iterator is the end iterator (not dereferenceable). -/
def atEnd (d : DirectoryIterator) : Bool := d.entry.isNone

/-- `operator*` / `operator->`: the current entry when dereferenceable. -/
def deref (d : DirectoryIterator) : Option DirectoryEntry := d.entry

/-- The entries for the files named `names` in directory `p`, in that order:
the first name becomes the current entry, the rest are pending. -/
def ofNames (k : Ctx) (p : Path) (opts : DirectoryOptions) : List String → DirectoryIterator
  | [] => endOf k
  | n :: rest =>
    ⟨k, some p, some (DirectoryEntry.cached k (childPath p n)), rest, opts⟩

/-- No names: the end iterator. -/
theorem ofNames_nil (k : Ctx) (p : Path) (opts : DirectoryOptions) :
    ofNames k p opts [] = endOf k := rfl

/-- The names `readdir` reports minus the current and parent directory
([fs.class.directory.iterator.general]/7). -/
def yieldedNames (names : List String) : List String :=
  names.filter fun n => n != "." && n != ".."

/-- `.` and `..` are never yielded ([fs.class.directory.iterator.general]/7). -/
theorem yieldedNames_not_dot {n : String} (names : List String) (h : n ∈ yieldedNames names) :
    n ≠ "." ∧ n ≠ ".." := by
  simp only [yieldedNames, List.mem_filter] at h
  refine ⟨fun heq => ?_, fun heq => ?_⟩ <;> rw [heq] at h <;> simp at h

/-- The yielded names have no duplicates when the directory listing has none. -/
theorem yieldedNames_nodup (names : List String) (h : names.Nodup) :
    (yieldedNames names).Nodup := List.nodup_filter _ _ h

/-- Every yielded name is a name of the directory. -/
theorem yieldedNames_mem {n : String} (names : List String) (h : n ∈ yieldedNames names) :
    n ∈ names := by
  simp only [yieldedNames, List.mem_filter] at h
  exact h.1

/-- The four constructors `directory_iterator(p)`, `(p, options)`, `(p, ec)`
and `(p, options, ec)`: for the directory `p` resolves to, an iterator for the
first entry, if any; otherwise the end iterator. An error is reported through
`ec` ([fs.err.report]/3), except that with `skip_permission_denied` a denied
`p` yields the end iterator and no error ([fs.dir.itr.members]/2). -/
def constructEc (k : Ctx) (p : Path) (opts : DirectoryOptions) : DirectoryIterator × ErrorCode :=
  match k.readdir p with
  | Except.error ec =>
    if opts.skipPermissionDenied && ec == k.impl.accessDenied then
      (endOf k, ErrorCode.clear)
    else (endOf k, ec)
  | Except.ok names => (ofNames k p opts (yieldedNames names), ErrorCode.clear)

/-- The `error_code` constructors seen as a result: the iterator, or the
reported error. -/
def constructResult (k : Ctx) (p : Path) (opts : DirectoryOptions) : EcResult DirectoryIterator :=
  match constructEc k p opts with
  | (d, ec) => if ec.isSuccess then Except.ok d else Except.error ec

/-- The throwing constructors: an error is thrown as `filesystem_error`
carrying `p` ([fs.err.report]/2). -/
def construct (k : Ctx) (p : Path) (opts : DirectoryOptions) : ThrowingResult DirectoryIterator :=
  reportAsException (some p) none (constructResult k p opts)

/-- `operator++()` / `increment(ec)`: the prefix increment of input
iterators ([input.iterators]): the next pending entry becomes the current one;
after the last element the iterator becomes the end iterator
([fs.class.directory.iterator.general]/3). -/
def incrementEc (d : DirectoryIterator) : DirectoryIterator × ErrorCode :=
  match d.remaining with
  | [] => (endOf d.ctx, ErrorCode.clear)
  | n :: rest =>
    match d.dir with
    | none => (endOf d.ctx, ErrorCode.clear)
    | some p =>
      (⟨d.ctx, d.dir, some (DirectoryEntry.cached d.ctx (childPath p n)), rest, d.options⟩,
        ErrorCode.clear)

/-- `operator++()`: the throwing overload; it reports no error in this model
(an error makes the iterator the end iterator). -/
def increment (d : DirectoryIterator) : DirectoryIterator := (incrementEc d).1

/-- `directory_iterator(const directory_iterator& rhs)` and the move
constructor: `*this` has the original value of `rhs` ([fs.dir.itr.members]/5). -/
def copy (d : DirectoryIterator) : DirectoryIterator := d

/-- `operator=(const directory_iterator& rhs)` and the move assignment:
if `*this` and `rhs` are the same object the member has no effect; otherwise
`*this` has the original value of `rhs`; returns `*this` ([fs.dir.itr.members]/6, [fs.dir.itr.members]/7, [fs.dir.itr.members]/8). -/
def assign (_d rhs : DirectoryIterator) : DirectoryIterator := rhs

/-- `a == b`: two end iterators are equal; two non-end iterators are equal
when their current entries, pending names and directory agree; an end iterator
never equals a non-end iterator ([fs.class.directory.iterator.general]/5). -/
def beq (a b : DirectoryIterator) : Bool :=
  (atEnd a && atEnd b) ||
    (!atEnd a && !atEnd b &&
      (decide (a.entry = b.entry) && decide (a.remaining = b.remaining) &&
        decide (a.dir = b.dir)))

/-- `operator==` compares the current entry; end iterators are equal
([fs.class.directory.iterator.general]/5). -/
instance : BEq DirectoryIterator := ⟨beq⟩

/-- Unfold `==` to `beq`. -/
theorem beq_eq (a b : DirectoryIterator) : (a == b) = beq a b := rfl

/-- The file names an iterator still yields, in order: the current entry's
file name followed by the pending ones. -/
def yields (d : DirectoryIterator) : List String :=
  (match d.entry with
    | none => []
    | some e => [e.pathObject.filename]) ++ d.remaining

/-- A pending name is yielded by some later increment. -/
theorem mem_yields_of_mem_remaining (d : DirectoryIterator) {m : String} (h : m ∈ d.remaining) :
    m ∈ d.yields := by
  simp only [yields, List.mem_append]
  exact Or.inr h

/-- The current entry is yielded. -/
theorem mem_yields_of_entry (d : DirectoryIterator) (e : DirectoryEntry) (h : d.entry = some e) :
    e.pathObject.filename ∈ d.yields := by
  simp only [yields, h, List.mem_append, List.mem_singleton]
  exact Or.inl trivial


/-- The invariant maintained by the constructors and `operator++`: the
current entry, if any, is the directory argument with its file name appended
([fs.class.directory.iterator.general]/6), no yielded file name is `.` or
`..` ([fs.class.directory.iterator.general]/7) and a non-end iterator has a
directory argument. -/
structure Consistent (d : DirectoryIterator) : Prop where
  /-- `path()` of the current entry is the directory argument with the
  entry's file name appended. -/
  entryPath : ∀ e, d.deref = some e →
    d.dir = some e.pathObject.parentPath ∧ e.pathObject.filename ∈ d.yields
  /-- Neither the current nor a pending file name is `.` or `..`. -/
  notDot : ∀ n ∈ d.yields, n ≠ "." ∧ n ≠ ".."
  /-- A non-end iterator has a directory argument. -/
  dirOf : d.atEnd = false → d.dir.isSome = true
  /-- The end iterator has no pending names (an iterator advanced past the
  last element is the end iterator). -/
  endNoPending : d.atEnd = true → d.remaining = []

/-! ### [fs.class.directory.iterator.general] General requirements -/

/-- /4: The end iterator is not dereferenceable. -/
theorem not_derefable_atEnd (d : DirectoryIterator) (h : d.atEnd = true) : d.deref = none := by
  simp only [atEnd, deref] at h ⊢
  cases h' : d.entry with
  | none => rfl
  | some e => rw [h'] at h; simp at h

/-- /3: The default constructor creates the end iterator. -/
theorem endOf_atEnd (k : Ctx) : (endOf k).atEnd = true := rfl

/-- /5: An iterator equals the end iterator exactly when it is the end
iterator; in particular two end iterators are always equal and an end iterator
is not equal to a non-end iterator. -/
theorem eq_end_iff (a : DirectoryIterator) (k : Ctx) :
    (a == endOf k) = true ↔ a.atEnd = true := by
  simp only [beq_eq, beq, endOf, atEnd]
  cases h : a.entry.isNone <;> simp

/-- /6 and /7 for a consistent iterator: `path()` of a dereferenced entry is
the directory argument with the file name appended as if by `operator/=`,
and neither `.` nor `..` is yielded. -/
theorem consistent_entry_path (d : DirectoryIterator) (hc : d.Consistent) (e : DirectoryEntry)
    (h : d.deref = some e) : d.dir = some e.pathObject.parentPath ∧
    e.pathObject.filename ≠ "." ∧ e.pathObject.filename ≠ ".." := by
  exact ⟨(hc.entryPath e h).1, (hc.notDot _ (hc.entryPath e h).2).1, (hc.notDot _ (hc.entryPath e h).2).2⟩

/-- A consistent iterator never yields `.` or `..`
([fs.class.directory.iterator.general]/7). -/
theorem consistent_yields_not_dot (d : DirectoryIterator) (hc : d.Consistent) (n : String)
    (h : n ∈ d.yields) : n ≠ "." ∧ n ≠ ".." := hc.notDot n h

/-- The constructor yields a consistent iterator, whatever the file system
reports. -/
theorem constructEc_consistent (k : Ctx) (p : Path) (opts : DirectoryOptions) :
    (constructEc k p opts).1.Consistent := by
  have hend : (endOf k).Consistent :=
    ⟨(fun e h => nomatch h), (fun n hn => nomatch hn),
      fun h => absurd (show (endOf k).atEnd = true from rfl) (by rw [h]; simp), fun _ => rfl⟩
  simp only [constructEc]
  split
  · split <;> exact hend
  · rename_i names _
    cases hl : yieldedNames names with
    | nil => simp only [ofNames]; exact hend
    | cons n rest =>
      simp only [ofNames]
      show Consistent ⟨k, some p, some (DirectoryEntry.cached k (childPath p n)), rest, opts⟩
      refine ⟨fun e h => ?_, fun m hm => ?_, fun _ => rfl, fun h => absurd h (by simp [atEnd])⟩
      · simp only [deref] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        simp only [DirectoryEntry.cached_path, childPath_parent]
        refine ⟨trivial, ?_⟩
        have hy := mem_yields_of_entry
          (⟨k, some p, some (DirectoryEntry.cached k (childPath p n)), rest, opts⟩ : DirectoryIterator)
          (DirectoryEntry.cached k (childPath p n)) rfl
        rw [DirectoryEntry.cached_path, childPath_filename] at hy
        rw [childPath_filename]
        exact hy
      · rcases List.mem_append.1 hm with hm | hm
        · simp only [List.mem_singleton] at hm
          rw [DirectoryEntry.cached_path, childPath_filename] at hm
          subst hm
          exact yieldedNames_not_dot names (by rw [hl]; exact List.mem_cons_self)
        · exact yieldedNames_not_dot names (by rw [hl]; exact List.mem_cons_of_mem _ hm)

/-- `operator++` preserves the invariant: the next entry is the directory
argument with the next pending name appended. -/
theorem incrementEc_consistent (d : DirectoryIterator) (hc : d.Consistent) :
    (incrementEc d).1.Consistent := by
  have hend : (endOf d.ctx).Consistent :=
    ⟨(fun e h => nomatch h), (fun n hn => nomatch hn),
      fun h => absurd (show (endOf d.ctx).atEnd = true from rfl) (by rw [h]; simp), fun _ => rfl⟩
  cases hr : d.remaining with
  | nil => simp only [incrementEc, hr]; exact hend
  | cons n rest =>
    cases hd : d.dir with
    | none => simp only [incrementEc, hr, hd]; exact hend
    | some p =>
      simp only [incrementEc, hr, hd]
      show Consistent ⟨d.ctx, some p, some (DirectoryEntry.cached d.ctx (childPath p n)), rest, d.options⟩
      refine ⟨fun e h => ?_, fun m hm => ?_, fun _ => rfl, fun h => absurd h (by simp [atEnd])⟩
      · simp only [deref] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        simp only [DirectoryEntry.cached_path, childPath_parent]
        refine ⟨trivial, ?_⟩
        have hy := mem_yields_of_entry
          (⟨d.ctx, some p, some (DirectoryEntry.cached d.ctx (childPath p n)), rest, d.options⟩ : DirectoryIterator)
          (DirectoryEntry.cached d.ctx (childPath p n)) rfl
        rw [DirectoryEntry.cached_path, childPath_filename] at hy
        rw [childPath_filename]
        exact hy
      · rcases List.mem_append.1 hm with hm | hm
        · simp only [List.mem_singleton] at hm
          rw [DirectoryEntry.cached_path, childPath_filename] at hm
          subst hm
          exact hc.notDot _ (mem_yields_of_mem_remaining d (by rw [hr]; exact List.mem_cons_self))
        · simp only at hm
          exact hc.notDot m (mem_yields_of_mem_remaining d (by rw [hr]; exact List.mem_cons_of_mem _ hm))

/-- The prefix increment of the end iterator is outside its domain (the
input iterator requirements expect a dereferenceable iterator); for a
dereferenceable iterator the result is the end iterator exactly when no name
is pending. -/
theorem incrementEc_post (d : DirectoryIterator) (_h : d.atEnd = false)
    (hdir : d.dir.isSome = true) :
    ((incrementEc d).1.atEnd = true ↔ d.remaining = []) := by
  cases hr : d.remaining with
  | nil =>
    simp only [incrementEc, hr]
    exact Iff.intro (fun _ => trivial) (fun _ => rfl)
  | cons n rest =>
    cases hd : d.dir with
    | none => rw [hd] at hdir; simp at hdir
    | some p => simp [incrementEc, hr, hd, atEnd]

/-- [fs.class.directory.iterator.general]/3: an iterator advanced past the last
directory element becomes the end iterator. -/
theorem incrementEc_past_last (d : DirectoryIterator) (h : d.remaining = []) :
    (incrementEc d).1 = endOf d.ctx := by
  simp only [incrementEc, h]

/-- [fs.class.directory.iterator.general]/3: incrementing a dereferenceable
iterator with pending names yields the next entry, whose path is the directory
argument with that name appended. -/
theorem incrementEc_next (d : DirectoryIterator) (n : String) (rest : List String)
    (h : d.remaining = n :: rest) (hc : d.Consistent) :
    ∃ p, d.dir = some p ∧
      (incrementEc d).1.deref = some (DirectoryEntry.cached d.ctx (childPath p n)) ∧
      (incrementEc d).1.remaining = rest ∧ (incrementEc d).2 = ErrorCode.clear := by
  have hne : d.atEnd = false := by
    simp only [atEnd]
    cases he : d.entry with
    | none =>
      have := hc.endNoPending (by simp only [atEnd]; rw [he]; rfl)
      rw [h] at this
      exact absurd this (by simp)
    | some e => rfl
  have hd : d.dir.isSome = true := hc.dirOf hne
  cases hdir' : d.dir with
  | none => rw [hdir'] at hd; simp at hd
  | some p =>
    simp only [incrementEc, h, hdir']
    exact ⟨p, rfl, rfl, trivial, trivial⟩

/-! ### The throwing overloads ([fs.err.report]) -/

/-- [fs.dir.itr.members]/2: with `skip_permission_denied`, a permission error
for `p` constructs the end iterator and reports no error. -/
theorem constructEc_skip_denied (k : Ctx) (p : Path) (opts : DirectoryOptions)
    (hskip : opts.skipPermissionDenied = true)
    (hdenied : k.readdir p = Except.error k.impl.accessDenied) :
    constructEc k p opts = (endOf k, ErrorCode.clear) := by
  simp only [constructEc, hdenied]
  simp [hskip]

/-- [fs.class.directory.iterator.general]/3: an error reported by the
constructor makes it the end iterator. -/
theorem constructEc_error_end (k : Ctx) (p : Path) (opts : DirectoryOptions) (ec : ErrorCode)
    (h : k.readdir p = Except.error ec) : (constructEc k p opts).1 = endOf k := by
  simp only [constructEc, h]
  split
  · rfl
  · rfl

/-- The throwing constructor succeeds exactly when the `error_code` constructor
does ([fs.err.report]/3). -/
theorem constructResult_ok_iff (k : Ctx) (p : Path) (opts : DirectoryOptions) (d : DirectoryIterator) :
    constructResult k p opts = Except.ok d ↔
      (constructEc k p opts).1 = d ∧ (constructEc k p opts).2.isSuccess = true := by
  cases h : constructEc k p opts with
  | mk d' ec' =>
    simp only [constructResult, h]
    split
    · rename_i hs
      simp only [Except.ok.injEq]
      exact ⟨fun heq => ⟨heq, hs⟩, fun ⟨heq, _⟩ => heq ▸ rfl⟩
    · rename_i hs
      exact ⟨fun heq => absurd heq (by simp), fun ⟨_, hs'⟩ => absurd hs' hs⟩

/-- The throwing constructor reports exactly when the `error_code` constructor
does ([fs.err.report]/3). -/
theorem constructResult_error_iff (k : Ctx) (p : Path) (opts : DirectoryOptions) (ec : ErrorCode) :
    constructResult k p opts = Except.error ec ↔
      (constructEc k p opts).2 = ec ∧ ec.isSuccess = false := by
  cases h : constructEc k p opts with
  | mk d' ec' =>
    simp only [constructResult, h]
    split
    · rename_i hs
      exact ⟨fun heq => absurd heq (by simp), fun ⟨h2, hs'⟩ => by
        subst h2; simp_all⟩
    · rename_i hs
      simp only [Except.error.injEq]
      exact ⟨fun heq => by subst heq; exact ⟨rfl, Bool.eq_false_of_ne _ hs⟩, fun ⟨h2, _⟩ => h2⟩

/-- [fs.err.report]: the throwing constructor returns the iterator the
`error_code` constructor produces when no error is reported. -/
theorem construct_ok_iff (k : Ctx) (p : Path) (opts : DirectoryOptions) (d : DirectoryIterator) :
    construct k p opts = Except.ok d ↔ constructResult k p opts = Except.ok d :=
  throwing_agrees_with_ec _ _ _ _

/-- [fs.err.report]/2: the throwing constructor throws the reported error as
`filesystem_error` with `p` as its path. -/
theorem construct_error_iff (k : Ctx) (p : Path) (opts : DirectoryOptions) (ec : ErrorCode) :
    construct k p opts = Except.error ⟨ec, "", some p, none⟩ ↔
      (constructEc k p opts).2 = ec ∧ ec.isSuccess = false := by
  simp only [construct]
  cases hr : constructResult k p opts with
  | ok d =>
    have hok := (constructResult_ok_iff k p opts d).mp hr
    rw [reportAsException_ok]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨h2, hs⟩
      rw [← h2, hok.2] at hs; simp at hs
  | error ec' =>
    rw [reportAsException_error]
    simp only [Except.error.injEq, FileSystemError.mk.injEq, and_true]
    have h := constructResult_error_iff k p opts ec'
    constructor
    · intro heq
      obtain ⟨h2, hs⟩ := h.mp hr
      exact ⟨h2.trans heq, heq ▸ hs⟩
    · rintro ⟨h2, _⟩
      obtain ⟨h2', _⟩ := h.mp hr
      exact h2'.symm.trans h2

/-! ### Input iterator requirements ([input.iterators]) -/

/-- Reflexivity of `==` (input iterator requirement [input.iterators]). -/
theorem beq_refl (a : DirectoryIterator) : (a == a) = true := by
  simp only [beq_eq, beq]
  cases h : a.atEnd <;> simp

/-- `a == b` implies `*a` is equivalent to `*b` for dereferenceable `a`. -/
theorem eq_deref (a b : DirectoryIterator) (h : (a == b) = true) (hd : a.deref ≠ none) :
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
      have he := (Bool.and_eq_true _ _).mp h
      have he' := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp he.1).1
      simp only [deref]
      exact he'

/-- `++r` leaves `r` dereferenceable or past-the-end. -/
theorem incr_post (d : DirectoryIterator) (_hd : d.deref ≠ none) :
    (increment d).deref ≠ none ∨ (increment d).atEnd = true := by
  cases hr : d.remaining with
  | nil => simp only [increment, incrementEc, hr]; exact Or.inr rfl
  | cons n rest =>
    cases hdir : d.dir with
    | none => simp only [increment, incrementEc, hr, hdir]; exact Or.inr rfl
    | some p => simp only [increment, incrementEc, hr, hdir]; exact Or.inl (fun h => nomatch h)

/-- `a == b` with `b` the end iterator holds exactly when `a` is the end
iterator; `operator==(default_sentinel_t)` is `*this == directory_iterator()`. -/
theorem eq_atEnd (a b : DirectoryIterator) (h : b.atEnd = true) :
    (a == b) = true ↔ a.atEnd = true := by
  simp only [beq_eq, beq, h]
  cases ha : a.atEnd <;> simp

/-- `bool operator==(default_sentinel_t) const noexcept { return *this == directory_iterator(); }`. -/
theorem eq_sentinel (a : DirectoryIterator) :
    (a == endOf a.ctx) = true ↔ a.atEnd = true := eq_atEnd a _ rfl

/-- The dereferenceable sentinel for `directory_iterator` is the end iterator
([fs.class.directory.iterator.general]/4). -/
instance : InputIteratorOps DirectoryIterator DirectoryEntry where
  deref := DirectoryIterator.deref
  incr := DirectoryIterator.increment
  eq := fun a b => (a == b)
  atEnd := DirectoryIterator.atEnd

/-- `directory_iterator` satisfies the input iterator requirements
([fs.class.directory.iterator.general]/2). -/
instance : IsInputIterator DirectoryIterator DirectoryEntry where
  eq_deref := eq_deref
  incr_post := incr_post
  not_derefable_atEnd := not_derefable_atEnd
  eq_atEnd := eq_atEnd

/-! ### [fs.dir.itr.members] Copy and assignment -/

/-- The copy constructor copies the state ([fs.dir.itr.members]/5). -/
theorem copy_eq (d : DirectoryIterator) : copy d = d := rfl

/-- `*this` has the original value of `rhs`; for a self-assignment this is
the original value of `*this`, so the member has no effect. -/
theorem assign_eq (d rhs : DirectoryIterator) : assign d rhs = rhs := rfl

/-- Self-assignment has no effect ([fs.dir.itr.members]/6). -/
theorem assign_self (d : DirectoryIterator) : assign d d = d := rfl

/-! ### [fs.dir.itr.nonmembers] Non-member functions -/

/-- `begin(directory_iterator iter) noexcept`: returns `iter`. -/
def begin (iter : DirectoryIterator) : DirectoryIterator := iter

/-- `end(directory_iterator) noexcept`: returns `directory_iterator()`. -/
def rangeEnd (_ : DirectoryIterator) (k : Ctx) : DirectoryIterator := endOf k

/-- `begin` returns the iterator unchanged ([fs.dir.itr.nonmembers]/2). -/
theorem begin_eq (iter : DirectoryIterator) : begin iter = iter := rfl

/-- `end` returns the end iterator ([fs.dir.itr.nonmembers]/3). -/
theorem rangeEnd_eq (iter : DirectoryIterator) (k : Ctx) : rangeEnd iter k = endOf k := rfl

end DirectoryIterator

/-! ## Checks -/

#guard ((DirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).2 == {})
#guard (((DirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.remaining) == ["c"])
#guard ((DirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.deref
  == some (DirectoryEntry.cached exampleCtx "/a/b"))
#guard ((DirectoryIterator.constructEc exampleCtx "/a/x" DirectoryOptions.none).2 == ⟨2, 1⟩)
#guard ((DirectoryIterator.constructEc exampleCtx "/a/b" DirectoryOptions.none).2 == ⟨20, 1⟩)
#guard ((DirectoryIterator.constructEc exampleCtx "/a/c" DirectoryOptions.none).2 == ⟨13, 1⟩)
#guard ((DirectoryIterator.constructEc exampleCtx "/a/c" DirectoryOptions.skipPermissionDeniedMask).1
  == DirectoryIterator.endOf exampleCtx)
#guard ((DirectoryIterator.constructEc exampleCtx "/a/c" DirectoryOptions.skipPermissionDeniedMask).2 == {})
#guard (match DirectoryIterator.construct exampleCtx "/a/c" DirectoryOptions.none with
  | .error e => e.code == ⟨13, 1⟩ && e.path1 == some "/a/c"
  | _ => false)
-- iteration over /a yields /a/b then /a/c; incrementing past the last element gives the end iterator
#guard (((DirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1.increment.deref)
  == some (DirectoryEntry.cached exampleCtx "/a/c"))
#guard ((DirectoryIterator.constructEc exampleCtx "/a/b" DirectoryOptions.none).1.increment.atEnd)
#guard (DirectoryIterator.endOf exampleCtx).atEnd
#guard ((DirectoryIterator.endOf exampleCtx) == DirectoryIterator.endOf exampleCtx)
#guard (((DirectoryIterator.constructEc exampleCtx "/a" DirectoryOptions.none).1)
  != DirectoryIterator.endOf exampleCtx)
#guard (DirectoryIterator.begin (DirectoryIterator.endOf exampleCtx) == DirectoryIterator.endOf exampleCtx)

end CppStd.Iostreams.Part10

import CppStd.Memory.Part03.Enab

/-!
# Smart pointer adaptors: `out_ptr_t`, `out_ptr`, `inout_ptr_t`, `inout_ptr`
([smartptr.adapt], [out.ptr.t], [out.ptr], [inout.ptr.t], [inout.ptr]).
-/

namespace CppStd.Memory.Part03

namespace Adapt

/-! ## The smart pointer being adapted -/

/-- The observable state of a smart pointer `Smart` as seen by the adaptors:
the stored pointer `get()` and whether the object owns it (so that `reset()`
of a non-null pointer establishes ownership and `reset()` / `Smart()` /
`release()` relinquish it). -/
structure Smart where
  /-- `s.get()`. -/
  ptr : Addr := 0
  /-- Whether `s` owns `s.get()` (will dispose of it). -/
  owns : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `s.reset(p)` with `p != nullptr`: `s` owns `p`. -/
def Smart.reset (_s : Smart) (p : Addr) : Smart := ⟨p, decide (p ≠ 0)⟩

/-- `s.reset()` / `s = Smart()`: `s` is empty. -/
def Smart.empty : Smart := ⟨0, false⟩

theorem Smart.reset_eq_empty_of_null (s : Smart) {p : Addr} (h : p = 0) : s.reset p = Smart.empty := by
  simp [Smart.reset, h, Smart.empty]

theorem Smart.reset_of_nonnull (s : Smart) {p : Addr} (h : p ≠ 0) : s.reset p = ⟨p, true⟩ := by
  simp [Smart.reset, h]

/-- `s.release()`: relinquishes ownership of the stored pointer and returns it;
afterwards `get() == nullptr` ([unique.ptr.single.mod]/6). -/
def Smart.release (s : Smart) : Smart × Addr := (⟨0, false⟩, s.ptr)

theorem Smart.release_get (s : Smart) : (s.release).2 = s.ptr := rfl

/-- [unique.ptr.single.mod]/6: after `release()`, `get() == nullptr`. -/
theorem Smart.release_get_null (s : Smart) : (s.release).1.ptr = 0 := rfl

theorem Smart_release_not_owns (s : Smart) : (s.release).1.owns = false := rfl

/-- Storage for the `Pointer p` member of the adaptor objects. -/
structure Storage where
  /-- The value of `p`. -/
  p : Addr := 0
  deriving Repr, DecidableEq, Inhabited

/-! ## `out_ptr_t` ([out.ptr.t]) -/

/-- The constructor of `out_ptr_t<Smart, Pointer, Args...>`
([out.ptr.t]/1): `p` is value-initialized and `s` is reset (`s.reset()` if
well-formed, otherwise `s = Smart()`); both leave `s` empty. -/
def outPtrInit (_s : Smart) : Smart × Storage := (Smart.empty, ⟨0⟩)

/-- The destructor of `out_ptr_t` ([out.ptr.t]/3): `if (p) s.reset(p)`. -/
def outPtrDestroy (s : Smart) (st : Storage) : Smart :=
  if st.p ≠ 0 then s.reset st.p else s

/-- `out_ptr<Pointer, Smart, Args...>(s, args...)` ([out.ptr]/2): the function
receives a pointer to the storage and may set `*ps`; the result is the state
of `s` after the adaptor is destroyed. -/
def outPtr (s : Smart) (f : Storage → Storage) : Smart :=
  outPtrDestroy (outPtrInit s).1 (f (outPtrInit s).2)

/-- [out.ptr.t]/7 (note): the constructor is not `noexcept`; an implementation
may let an implementation-defined exception escape from it (for instance after
allocating a control block for a `shared_ptr`). In that case the constructor
has not modified `s`: no reset has happened and no pointer has been stored. -/
def outPtrCtorThrows (s : Smart) (e : Exception) : Smart × Storage × Option Exception :=
  (s, ⟨0⟩, some e)

theorem outPtrCtorThrows_no_effect (s : Smart) (e : Exception) :
    (outPtrCtorThrows s e).1 = s ∧ (outPtrCtorThrows s e).2.1 = (⟨0⟩ : Storage) ∧ (outPtrCtorThrows s e).2.2 = some e := by
  simp [outPtrCtorThrows]

/-- [out.ptr.t]/1: if `Smart` is `shared_ptr` and `sizeof...(Args) == 0`, the
program is ill-formed (resetting a `shared_ptr` without a deleter would
replace a custom deleter). -/
def OutPtrWellFormed (isShared : Bool) (nargs : Nat) : Prop := ¬ (isShared = true ∧ nargs = 0)

theorem outPtrWellFormed_shared_zero_args : ¬ OutPtrWellFormed true 0 := by
  intro h
  exact h ⟨rfl, rfl⟩

theorem outPtrWellFormed_shared_args (n : Nat) (hn : n ≠ 0) : OutPtrWellFormed true n := by
  rintro ⟨_, h⟩
  exact hn h

/-- The destructor leaves `s` untouched when `p` is null ([out.ptr.t]/3). -/
theorem outPtrDestroy_of_null (s : Smart) (st : Storage) (h : st.p = 0) : outPtrDestroy s st = s := by
  simp [outPtrDestroy, h]

/-- The destructor makes `s` own `p` when `p` is non-null ([out.ptr.t]/3). -/
theorem outPtrDestroy_of_set (s : Smart) (st : Storage) (h : ¬ st.p = 0) : outPtrDestroy s st = ⟨st.p, true⟩ := by
  rw [outPtrDestroy, ite_eq_left h]
  exact Smart.reset_of_nonnull _ h

/-- If the function does not set the output pointer, `s` is empty afterwards. -/
theorem outPtr_of_null (s : Smart) {f : Storage → Storage} (h : (f ⟨0⟩).p = 0) :
    outPtr s f = Smart.empty := by
  simp only [outPtr, outPtrInit]
  rw [outPtrDestroy_of_null _ _ h]

/-- If the function sets the output pointer to `p`, `s` owns `p`: the adaptor
establishes ownership of the new object ([out.ptr.t]/3). -/
theorem outPtr_of_set (s : Smart) {f : Storage → Storage} {p : Addr} (h : (f ⟨0⟩).p = p) (hp : p ≠ 0) :
    outPtr s f = ⟨p, true⟩ := by
  simp only [outPtr, outPtrInit]
  rw [outPtrDestroy_of_set _ _ (by rw [h]; exact hp), h]

/-! ## `inout_ptr_t` ([inout.ptr.t]) -/

/-- The constructor of `inout_ptr_t<Smart, Pointer, Args...>`
([inout.ptr.t]/1): `p` is initialized to `smart.get()` (for a non-pointer
`Smart`); an implementation may call `s.release()` first. -/
def inoutPtrInit (s : Smart) (callRelease : Bool) : Smart × Storage :=
  if callRelease then ((s.release).1, ⟨s.ptr⟩) else (s, ⟨s.ptr⟩)

/-- The destructor of `inout_ptr_t` ([inout.ptr.t]/3): the release-statement
(if `s.release()` was not called in the constructor), then `if (p)
s.reset(p)`. -/
def inoutPtrDestroy (s : Smart) (st : Storage) (callRelease : Bool) : Smart :=
  let s1 := if callRelease then s else (s.release).1
  if st.p ≠ 0 then s1.reset st.p else s1

/-- `inout_ptr<Pointer, Smart, Args...>(s, args...)` ([inout.ptr]/2). -/
def inoutPtr (s : Smart) (f : Storage → Storage) (callRelease : Bool) : Smart :=
  inoutPtrDestroy (inoutPtrInit s callRelease).1 (f (inoutPtrInit s callRelease).2) callRelease

/-- [inout.ptr.t]/1: if `Smart` is `shared_ptr`, the program is ill-formed
(ownership cannot be acquired from a `shared_ptr`). -/
def InoutPtrWellFormed (isShared : Bool) : Prop := ¬ isShared = true

theorem inoutPtrWellFormed_shared : ¬ InoutPtrWellFormed true := fun h => h rfl

theorem inoutPtrWellFormed_unique : InoutPtrWellFormed false := by
  intro h; cases h

/-- The state of `s` after the constructor: untouched, or — when the implementation
called `s.release()` — empty, with `get() == nullptr` ([unique.ptr.single.mod]/6). In
both cases `p` was initialized from the previous `s.get()` before. -/
theorem inoutPtr_init_ptr (s : Smart) (callRelease : Bool) :
    (inoutPtrInit s callRelease).1.ptr = if callRelease then 0 else s.ptr := by
  simp only [inoutPtrInit, Smart.release]
  cases callRelease <;> rfl

/-- After the constructor `s` never owns the old pointer any more when `release()` was
called in it: the ownership was relinquished there rather than in the destructor. -/
theorem inoutPtr_init_owns (s : Smart) (callRelease : Bool) :
    (inoutPtrInit s callRelease).1.owns = (s.owns && !callRelease) := by
  simp only [inoutPtrInit, Smart.release]
  cases callRelease <;> simp

/-- The initial storage passed to the function is the previous `s.get()`. -/
theorem inoutPtr_init_storage (s : Smart) (callRelease : Bool) : (inoutPtrInit s callRelease).2 = ⟨s.ptr⟩ := by
  simp only [inoutPtrInit]
  split
  · rfl
  · rfl

/-- The destructor of `inout_ptr_t` leaves `s` empty when `p` is null
([inout.ptr.t]/3): the release-statement has run and nothing is reset. -/
theorem inoutPtrDestroy_of_null (s : Smart) (st : Storage) (callRelease : Bool) (h : st.p = 0) :
    inoutPtrDestroy s st callRelease = if callRelease then s else ⟨0, false⟩ := by
  simp only [inoutPtrDestroy, h, Smart.release]
  cases callRelease <;> simp

/-- The destructor makes `s` own `p` when `p` is non-null ([inout.ptr.t]/3). -/
theorem inoutPtrDestroy_of_set (s : Smart) (st : Storage) (callRelease : Bool) (h : ¬ st.p = 0) :
    inoutPtrDestroy s st callRelease = ⟨st.p, true⟩ := by
  simp only [inoutPtrDestroy, ite_eq_left h]
  exact Smart.reset_of_nonnull _ h

/-- If the function leaves the pointer unchanged and non-null, `s` owns it again. -/
theorem inoutPtr_of_keep (s : Smart) {f : Storage → Storage} (h : (f ⟨s.ptr⟩).p = s.ptr) (hp : s.ptr ≠ 0)
    (callRelease : Bool) : inoutPtr s f callRelease = ⟨s.ptr, true⟩ := by
  simp only [inoutPtr, inoutPtr_init_storage]
  rw [inoutPtrDestroy_of_set _ _ callRelease (by rw [h]; exact hp), h]

/-- If the function sets the pointer to null, `s` is left empty whichever strategy
the implementation follows: the previously owned object has been deleted by the
function (or released), and `get() == nullptr` afterwards. -/
theorem inoutPtr_of_null (s : Smart) {f : Storage → Storage} (h : (f ⟨s.ptr⟩).p = 0) (callRelease : Bool) :
    inoutPtr s f callRelease = ⟨0, false⟩ := by
  simp only [inoutPtr, inoutPtr_init_storage]
  rw [inoutPtrDestroy_of_null _ _ callRelease h]
  simp only [inoutPtrInit, Smart.release]
  cases callRelease <;> rfl

/-- [out.ptr.t]/2 (example): `std::out_ptr<FILE*>(file_ptr)` for an empty
`unique_ptr<FILE, fclose_deleter> file_ptr` passed to `fopen_s`: when the
function succeeds it stores a non-null `FILE*` and `file_ptr` owns the file
afterwards (closed by the deleter in due course); when it fails it stores
null and `file_ptr` stays empty — no intermediate pointer has to be deleted
by hand. -/
theorem example_out_ptr_file (file : Addr) (success : Bool) (hfile : file ≠ 0) :
    let f : Storage → Storage := fun _ => if success then ⟨file⟩ else ⟨0⟩
    outPtr Smart.empty f = if success then ⟨file, true⟩ else Smart.empty := by
  intro f
  cases hs : success with
  | true =>
      have h : (f ⟨0⟩).p = file := by simp [f, hs]
      rw [outPtr_of_set Smart.empty h hfile]
      simp
  | false =>
      have h : (f ⟨0⟩).p = 0 := by simp [f, hs]
      rw [outPtr_of_null Smart.empty h]
      simp

/-- [inout.ptr.t]/2 (example): `std::inout_ptr(peach)` for
`star_fish_ptr peach(star_fish_alloc())`: the function deletes the original
value and stores a new one. Afterwards `peach` owns the new value, whichever
implementation strategy (releasing in the constructor or in the destructor)
is used; if the function fails and stores null, `peach` no longer owns the
original value (it has been deleted by the function or released). -/
theorem example_inout_ptr_starfish (old fish : Addr) (f : Storage → Storage) (hf : f ⟨old⟩ = ⟨fish⟩)
    (hfish : fish ≠ 0) (callRelease : Bool) : inoutPtr ⟨old, true⟩ f callRelease = ⟨fish, true⟩ := by
  have h : (f ⟨old⟩).p = fish := by rw [hf]
  have := inoutPtrDestroy_of_set (inoutPtrInit ⟨old, true⟩ callRelease).1 (f (inoutPtrInit ⟨old, true⟩ callRelease).2) callRelease
    (by rw [inoutPtr_init_storage, h]; exact hfish)
  rw [inoutPtr_init_storage, h] at this
  rw [inoutPtr, inoutPtr_init_storage]
  exact this

/-- The failure case of the [inout.ptr.t]/2 example: the function stores null
after deleting the original value; `peach` is left empty, for either
implementation strategy. -/
theorem example_inout_ptr_starfish_fail (old : Addr) (f : Storage → Storage) (hf : f ⟨old⟩ = ⟨0⟩)
    (callRelease : Bool) : inoutPtr ⟨old, true⟩ f callRelease = ⟨0, false⟩ :=
  inoutPtr_of_null _ (by rw [hf]) callRelease

end Adapt

end CppStd.Memory.Part03

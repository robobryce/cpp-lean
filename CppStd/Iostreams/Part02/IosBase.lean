import CppStd.Core
import CppStd.Iostreams.Part02.Bitmask
import CppStd.Iostreams.Part02.Types
import CppStd.Iostreams.Part02.IosTypes

/-!
# [ios.base]: class `ios_base` — state, flags, locales, storage, callbacks, constructors

The abstract state of an `ios_base` object ([ios.base.general]/2: state
information, control information, and additional information stored for the
program's private use) and the member functions of [fmtflags.state],
[ios.base.locales], [ios.members.static], [ios.base.storage], [ios.base.callback]
and [ios.base.cons], each as a function on the abstract state together with
the draft's postconditions as theorems. `locale` ([locale.locale]) is an
abstract type parameter `L`; the `static` data (`index` of [ios.base.general]/3
and the standard-stream synchronization state of [ios.members.static]) live in
a separate `IosGlobal` record because they are shared by all objects.
-/

namespace CppStd.Iostreams.Part02

/-- Behavior of an operation whose definedness depends on a decidable
precondition: defined when it holds, undefined otherwise ([intro.abstract]). -/
def behaviorUnless (precondition : Bool) : BehaviorClass :=
  if precondition then .defined else .undefined

/-! ## Callbacks: [ios.base.callback] -/

/-- `ios_base::event` ([ios.base.general], synopsis): the events during which
registered callbacks are called. -/
inductive Event where
  /-- During `~ios_base()`. -/
  | eraseEvent
  /-- During `imbue()`. -/
  | imbueEvent
  /-- During `copyfmt()`. -/
  | copyfmtEvent
  deriving Repr, DecidableEq, Inhabited

/-- An `ios_base::event_callback` function pointer: identified by an address.
Its behaviour is supplied by the environment (`IosEnv.runCallback`). -/
abbrev Callback := Nat

/-- A registered callback pair `(fn, idx)`. -/
structure CallbackPair where
  /-- The function. -/
  fn : Callback
  /-- The index argument passed to it. -/
  idx : Int
  deriving Repr, DecidableEq, Inhabited

/-! ## The abstract state -/

/-- A pointer stored by `pword` (`void*`): an abstract address; `none` is a null
pointer. -/
abbrev PValue := Nat

/-- The `ios_base` data ([ios.base.general]/2–3). -/
structure IosBase (L : Type) where
  /-- Format control information (`flags()`). -/
  flags : FmtFlags
  /-- `precision()`. -/
  precision : StreamSize
  /-- `width()`. -/
  width : StreamSize
  /-- The imbued locale; `none` while no locale has been imbued. -/
  loc : Option L
  /-- Exposition-only `iarray`: the `long` array of private storage. -/
  iarray : List StreamSize
  /-- Exposition-only `parray`: the `void*` array of private storage. -/
  parray : List (Option PValue)
  /-- The registered callback pairs, in registration order. -/
  callbacks : List CallbackPair
  /-- Whether the object has been initialized by `basic_ios::init`
  ([ios.base.cons]/1, [basic.ios.cons]); `false` right after construction. -/
  initialized : Bool
  deriving Repr, Inhabited

/-- The shared ("static") state of [ios.base]: the exposition-only `index`
([ios.base.general]/3), the standard-stream synchronization state
([ios.members.static]) and the `ios_base::Init` bookkeeping ([ios.init]). -/
structure IosGlobal where
  /-- `static int index`: next available unique index for `xalloc()`. Its
  initial value is unspecified ([ios.base.general]/3). -/
  index : Nat
  /-- Whether the standard iostream objects are currently synchronized with
  the standard C streams. -/
  synced : Bool
  /-- Whether `sync_with_stdio` has been called before: the first call
  returns `true` regardless of state ([ios.members.static]/2). -/
  calledBefore : Bool
  /-- Whether any input or output operation has occurred on the standard
  streams before the call ([ios.members.static]/1). -/
  ioOccurred : Bool
  /-- Whether the eight standard stream objects ([iostream.objects]) have been
  constructed and initialized ([ios.init]/2). -/
  stdStreamsConstructed : Bool
  /-- The number of live `ios_base::Init` objects ([ios.init]/3). -/
  liveInits : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Environment parameters for the member functions: the `locale()` in effect
at the object's construction ([ios.base.locales]/4) and the behaviour of
callback function pointers. -/
structure IosEnv (L : Type) where
  /-- A copy of the global C++ locale `locale()` in effect at the time of
  construction, returned by `getloc()` when nothing has been imbued. -/
  globalLocale : L
  /-- The behaviour `(*fn)(ev, s, idx)` of a callback function; callbacks are
  required not to throw ([ios.base.callback]/1), so no exception result. -/
  runCallback : Callback → Event → IosBase L → Int → IosBase L
  /-- The only way a callback can alter the callback list is by registering
  further pairs (there is no unregistering function in `ios_base`). -/
  runCallback_appends : ∀ fn ev s idx, ∃ e, (runCallback fn ev s idx).callbacks = s.callbacks ++ e

namespace IosBase

variable {L : Type}

/-- [ios.base.cons]/1: `ios_base()` leaves every member with an indeterminate
value, except that the object is not yet initialized; `u` is the unspecified
indeterminate content. -/
def ctor (u : IosBase L) : IosBase L := { u with initialized := false }

/-- [ios.base.cons]/1: the object's members shall be initialized by calling
`basic_ios::init` before first use or destruction; otherwise the behavior is
undefined. -/
def useBeforeInitIsUB (s : IosBase L) : BehaviorClass := behaviorUnless s.initialized

/-- `basic_ios::init` marks the object initialized ([basic.ios.cons]). -/
def markInitialized (s : IosBase L) : IosBase L := { s with initialized := true }

/-! ### [fmtflags.state] State functions -/

/-- [fmtflags.state]/1: `fmtflags flags() const` returns the format control
information for both input and output. -/
def getFlags (s : IosBase L) : FmtFlags := s.flags

/-- [fmtflags.state]/2–3: `fmtflags flags(fmtflags fmtfl)` sets `flags()` to
`fmtfl` and returns the previous value. -/
def flagsSet (s : IosBase L) (fmtfl : FmtFlags) : FmtFlags × IosBase L :=
  (s.flags, { s with flags := fmtfl })

/-- [fmtflags.state]/4–5: `fmtflags setf(fmtflags fmtfl)` sets `fmtfl` in
`flags()` and returns the previous value. -/
def setf (s : IosBase L) (fmtfl : FmtFlags) : FmtFlags × IosBase L :=
  (s.flags, { s with flags := Bitmask.union s.flags fmtfl })

/-- [fmtflags.state]/6–7: `fmtflags setf(fmtflags fmtfl, fmtflags mask)` clears
`mask` in `flags()`, sets `fmtfl & mask` in `flags()` and returns the previous
value. -/
def setfMask (s : IosBase L) (fmtfl mask : FmtFlags) : FmtFlags × IosBase L :=
  (s.flags, { s with flags := Bitmask.setMasked s.flags fmtfl mask })

/-- [fmtflags.state]/8: `void unsetf(fmtflags mask)` clears `mask` in `flags()`. -/
def unsetf (s : IosBase L) (mask : FmtFlags) : IosBase L :=
  { s with flags := Bitmask.clear s.flags mask }

/-- [fmtflags.state]/9: `streamsize precision() const` returns the precision to generate on certain output conversions. -/
def getPrecision (s : IosBase L) : StreamSize := s.precision

/-- [fmtflags.state]/10–11: `streamsize precision(streamsize prec)` sets `precision()` to `prec` (`prec == precision()`) and returns the previous value. -/
def precisionSet (s : IosBase L) (prec : StreamSize) : StreamSize × IosBase L :=
  (s.precision, { s with precision := prec })

/-- [fmtflags.state]/12: `streamsize width() const`: the minimum field width. -/
def getWidth (s : IosBase L) : StreamSize := s.width

/-- [fmtflags.state]/13–14: `streamsize width(streamsize wide)` sets `width()` to `wide` (`wide == width()`) and returns the previous value. -/
def widthSet (s : IosBase L) (wide : StreamSize) : StreamSize × IosBase L :=
  (s.width, { s with width := wide })

theorem flagsSet_ensures (s : IosBase L) (fmtfl : FmtFlags) : (flagsSet s fmtfl).2.flags = fmtfl := rfl
theorem flagsSet_returns (s : IosBase L) (fmtfl : FmtFlags) : (flagsSet s fmtfl).1 = s.flags := rfl
theorem setf_returns (s : IosBase L) (fmtfl : FmtFlags) : (setf s fmtfl).1 = s.flags := rfl
/-- `setf(fmtfl)` sets every element of `fmtfl` and leaves the others. -/
theorem setf_effect (s : IosBase L) (fmtfl : FmtFlags) (e : FmtElem) :
    Bitmask.mem e (setf s fmtfl).2.flags = (Bitmask.mem e s.flags || Bitmask.mem e fmtfl) :=
  Bitmask.mem_union e s.flags fmtfl
theorem setfMask_returns (s : IosBase L) (fmtfl mask : FmtFlags) : (setfMask s fmtfl mask).1 = s.flags := rfl
/-- After `setf(fmtfl, mask)`, the bits under `mask` are `fmtfl & mask`. -/
theorem setfMask_mask_bits (s : IosBase L) (fmtfl mask : FmtFlags) :
    Bitmask.inter (setfMask s fmtfl mask).2.flags mask = Bitmask.inter fmtfl mask :=
  Bitmask.inter_setMasked s.flags fmtfl mask
/-- After `setf(fmtfl, mask)`, the bits outside `mask` are unchanged. -/
theorem setfMask_other_bits (s : IosBase L) (fmtfl mask : FmtFlags) :
    Bitmask.clear (setfMask s fmtfl mask).2.flags mask = Bitmask.clear s.flags mask :=
  Bitmask.clear_setMasked s.flags fmtfl mask
theorem unsetf_effect (s : IosBase L) (mask : FmtFlags) (e : FmtElem) :
    Bitmask.mem e (unsetf s mask).flags = (Bitmask.mem e s.flags && !(Bitmask.mem e mask)) :=
  Bitmask.mem_clear e s.flags mask
/-- `unsetf(mask)` leaves flags outside `mask` unchanged and clears those inside. -/
theorem unsetf_clears (s : IosBase L) (mask : FmtFlags) :
    Bitmask.inter (unsetf s mask).flags mask = Bitmask.empty :=
  Bitmask.eq_of_mem fun x => by
    simp only [Bitmask.mem_inter, unsetf_effect]; cases Bitmask.mem x mask <;> simp
theorem precisionSet_ensures (s : IosBase L) (p : StreamSize) : (precisionSet s p).2.precision = p := rfl
theorem precisionSet_returns (s : IosBase L) (p : StreamSize) : (precisionSet s p).1 = s.precision := rfl
theorem widthSet_ensures (s : IosBase L) (w : StreamSize) : (widthSet s w).2.width = w := rfl
theorem widthSet_returns (s : IosBase L) (w : StreamSize) : (widthSet s w).1 = s.width := rfl

/-! ### [ios.base.callback] Callbacks -/

/-- [ios.base.callback]/2: `void register_callback(event_callback fn, int idx)`
registers the pair `(fn, idx)`; identical pairs are not merged (/3). -/
def registerCallback (s : IosBase L) (fn : Callback) (idx : Int) : IosBase L :=
  { s with callbacks := s.callbacks ++ [⟨fn, idx⟩] }

theorem registerCallback_appends (s : IosBase L) (fn : Callback) (idx : Int) :
    (registerCallback s fn idx).callbacks = s.callbacks ++ [⟨fn, idx⟩] := rfl

/-- [ios.base.callback]/3: a function registered twice is called twice. -/
theorem registerCallback_twice (s : IosBase L) (fn : Callback) (idx : Int) :
    ((registerCallback (registerCallback s fn idx) fn idx).callbacks.filter (· = ⟨fn, idx⟩)).length
      = (s.callbacks.filter (· = ⟨fn, idx⟩)).length + 2 := by
  simp [registerCallback, List.filter_append]

/-- [ios.base.callback]/2: during an event the registered functions are called
in opposite order of registration, each as `(*fn)(ev, *this, idx)` where
`*this` is the object state as updated by the calls before it. Functions
registered while a callback is active are not called until the next event
because the list is snapshotted before the event. -/
def runCallbacks (env : IosEnv L) (ev : Event) (s : IosBase L) : IosBase L :=
  s.callbacks.reverse.foldl (fun s p => env.runCallback p.fn ev s p.idx) s

/-- The callback list after an event contains at least the functions that were
registered before (callbacks may register more). -/
theorem foldl_callbacks_prefix (f : IosBase L → CallbackPair → IosBase L)
    (h : ∀ s p, ∃ e, (f s p).callbacks = s.callbacks ++ e) :
    ∀ (ps : List CallbackPair) (s : IosBase L), ∃ e, (List.foldl f s ps).callbacks = s.callbacks ++ e := by
  intro ps
  induction ps with
  | nil => intro s; exact ⟨[], by simp⟩
  | cons p ps ih =>
    intro s; obtain ⟨e1, h1⟩ := h s p; obtain ⟨e2, h2⟩ := ih (f s p)
    exact ⟨e1 ++ e2, by simp [List.foldl_cons, h1, h2]⟩

/-- The callback list after an event contains the pairs registered before the
event as a prefix (callbacks may register more). -/
theorem runCallbacks_callbacks_prefix (env : IosEnv L) (ev : Event) (s : IosBase L) :
    ∃ extra, (runCallbacks env ev s).callbacks = s.callbacks ++ extra :=
  foldl_callbacks_prefix _ (fun s p => env.runCallback_appends p.fn ev s p.idx) _ s
/-! ### [ios.base.locales] Functions -/

/-- The locale stored in `s` does not change under a fold whose steps keep it. -/
theorem foldl_keeps_loc (f : IosBase L → CallbackPair → IosBase L)
    (h : ∀ s p, (f s p).loc = s.loc) :
    ∀ (ps : List CallbackPair) (s : IosBase L), (List.foldl f s ps).loc = s.loc := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p ps ih => intro s; simp only [List.foldl_cons, ih, h]

/-- Every callback in `env` leaves the imbued locale alone (a callback does
not call `imbue` re-entrantly); this makes the `Ensures` of `imbue` derivable. -/
def CallbacksKeepLoc (env : IosEnv L) : Prop :=
  ∀ fn ev s idx, (env.runCallback fn ev s idx).loc = s.loc

/-- [ios.base.locales]/3: `locale getloc() const`: the imbued locale, or a copy
of the global C++ locale in effect at the time of construction if nothing has
been imbued. -/
def getloc (env : IosEnv L) (s : IosBase L) : L := s.loc.getD env.globalLocale

/-- [ios.base.locales]/1: `locale imbue(const locale& loc)` calls each
registered callback pair as `(*fn)(imbue_event, *this, idx)` at a time that
`getloc()` from within `fn` returns `loc`; ensures `loc == getloc()` and
returns the previous value of `getloc()`. -/
def imbue (env : IosEnv L) (s : IosBase L) (loc : L) : L × IosBase L :=
  (getloc env s, runCallbacks env .imbueEvent { s with loc := some loc })

theorem imbue_returns_previous (env : IosEnv L) (s : IosBase L) (loc : L) :
    (imbue env s loc).1 = getloc env s := rfl

/-- [ios.base.locales]/2: `imbue` ensures `loc == getloc()`. -/
theorem imbue_ensures (env : IosEnv L) (s : IosBase L) (loc : L) (h : CallbacksKeepLoc env) :
    getloc env (imbue env s loc).2 = loc := by
  simp only [imbue, runCallbacks, getloc]
  rw [foldl_keeps_loc _ (fun s p => h _ _ _ _) _ _]
  rfl

/-- The state passed to the `k`-th callback (counting from the first one called)
has `loc` as its locale. -/
theorem imbue_callback_states (env : IosEnv L) (s : IosBase L) (loc : L) (h : CallbacksKeepLoc env)
    (ps : List CallbackPair) :
    getloc env (ps.foldl (fun s p => env.runCallback p.fn .imbueEvent s p.idx)
      { s with loc := some loc }) = loc := by
  simp only [getloc]
  rw [foldl_keeps_loc _ (fun s p => h _ _ _ _) _ _]
  rfl

theorem getloc_no_imbue (env : IosEnv L) (s : IosBase L) (h : s.loc = none) :
    getloc env s = env.globalLocale := by simp [getloc, h]
theorem getloc_imbued (env : IosEnv L) (s : IosBase L) (loc : L) (h : s.loc = some loc) :
    getloc env s = loc := by simp [getloc, h]

/-! ### [ios.base.storage] Storage functions -/

/-- [ios.base.storage]/1: `static int xalloc()` returns `index++`. -/
def xalloc (g : IosGlobal) : Nat × IosGlobal := (g.index, { g with index := g.index + 1 })

theorem xalloc_returns (g : IosGlobal) : (xalloc g).1 = g.index := rfl
theorem xalloc_increments (g : IosGlobal) : (xalloc g).2.index = g.index + 1 := rfl
/-- [ios.base.storage]/2 and the synopsis's "unique index": two successive
calls return different indices. -/
theorem xalloc_unique (g : IosGlobal) : (xalloc (xalloc g).2).1 ≠ (xalloc g).1 := by
  simp [xalloc]

/-- [ios.base.storage]/2 remark: concurrent access does not result in a data
race ([intro.multithread]). The observable content: whatever the interleaving
of two calls, the indices they hand out are distinct, which holds for every
serial order of the two calls. -/
theorem xalloc_serial_orders_distinct (g : IosGlobal) :
    (xalloc (xalloc g).2).1 ≠ (xalloc g).1 ∧ (xalloc g).1 ≠ (xalloc (xalloc g).2).1 :=
  ⟨xalloc_unique g, fun e => xalloc_unique g (by rw [← e])⟩

/-- Extend a list with copies of `d` so that it has at least `n + 1` elements. -/
def extendWith {α : Type} [Inhabited α] (l : List α) (n : Nat) (d : α) : List α :=
  l ++ List.replicate (n + 1 - l.length) d

theorem extendWith_length {α : Type} [Inhabited α] (l : List α) (n : Nat) (d : α) :
    (extendWith l n d).length = max l.length (n + 1) := by
  simp only [extendWith, List.length_append, List.length_replicate]; omega

theorem extendWith_stable {α : Type} [Inhabited α] (l : List α) (n : Nat) (d : α) (h : n < l.length) :
    extendWith l n d = l := by
  simp [extendWith]; omega

theorem extendWith_prefix {α : Type} [Inhabited α] (l : List α) (n : Nat) (d : α) :
    ∃ e, extendWith l n d = l ++ e := ⟨_, rfl⟩

theorem extendWith_get_old {α : Type} [Inhabited α] (l : List α) (n : Nat) (d : α) (i : Nat)
    (hi : i < l.length) : (extendWith l n d)[i]? = l[i]? := by
  simp only [extendWith, List.getElem?_append_left hi]

theorem extendWith_get_new {α : Type} [Inhabited α] (l : List α) (n : Nat) (d : α) (i : Nat)
    (hlo : l.length ≤ i) (hhi : i < (extendWith l n d).length) :
    (extendWith l n d)[i]? = some d := by
  simp only [extendWith, List.getElem?_append_right hlo]
  rw [List.getElem?_replicate]
  have : i - l.length < n + 1 - l.length := by
    have := extendWith_length l n d; omega
  simp [this]

/-- [ios.base.storage]/3–5: `long& iword(int idx)` for an index obtained from
`xalloc()`: allocates or extends `iarray` to include element `idx`, each newly
allocated element being zero; the value stored is retained until the next
`copyfmt`. Returns `iarray[idx]`. (The failure case, where a `long&` initialized
to 0 is returned and `badbit` is set on the derived `basic_ios`, is not
modelled.) -/
def iword (s : IosBase L) (idx : Nat) : StreamSize × IosBase L :=
  let a := extendWith s.iarray idx 0
  ((a[idx]?).getD 0, { s with iarray := a })

/-- [ios.base.storage]/6–9: `void*& pword(int idx)` likewise for `parray`, new
elements being null pointers. -/
def pword (s : IosBase L) (idx : Nat) : Option PValue × IosBase L :=
  let a := extendWith s.parray idx none
  ((a[idx]?).getD none, { s with parray := a })

theorem iword_in_range (s : IosBase L) (idx : Nat) : idx < (iword s idx).2.iarray.length := by
  simp only [iword]; rw [extendWith_length]; omega
theorem pword_in_range (s : IosBase L) (idx : Nat) : idx < (pword s idx).2.parray.length := by
  simp only [pword]; rw [extendWith_length]; omega

/-- Existing elements are retained by `iword` / `pword`. -/
theorem iword_keeps_old (s : IosBase L) (idx i : Nat) (hi : i < s.iarray.length) :
    (iword s idx).2.iarray[i]? = s.iarray[i]? := extendWith_get_old _ _ _ _ hi
theorem pword_keeps_old (s : IosBase L) (idx i : Nat) (hi : i < s.parray.length) :
    (pword s idx).2.parray[i]? = s.parray[i]? := extendWith_get_old _ _ _ _ hi

/-- Newly allocated elements are zero ([ios.base.storage]/4). -/
theorem iword_new_elements_zero (s : IosBase L) (idx i : Nat)
    (hlo : s.iarray.length ≤ i) (hhi : i < (iword s idx).2.iarray.length) :
    (iword s idx).2.iarray[i]? = some 0 := by
  simp only [iword]; exact extendWith_get_new _ _ _ _ hlo hhi

/-- Newly allocated elements are null pointers ([ios.base.storage]/7). -/
theorem pword_new_elements_null (s : IosBase L) (idx i : Nat)
    (hlo : s.parray.length ≤ i) (hhi : i < (pword s idx).2.parray.length) :
    (pword s idx).2.parray[i]? = some none := by
  simp only [pword]; exact extendWith_get_new _ _ _ _ hlo hhi

/-- [ios.base.storage]/4, /7: until the next `copyfmt`, calling `iword` (resp.
`pword`) with the same index yields another reference to the same value. -/
theorem extendWith_idempotent {α : Type} [Inhabited α] (l : List α) (n : Nat) (d : α) :
    extendWith (extendWith l n d) n d = extendWith l n d := by
  rw [extendWith_stable _ _ _ (by rw [extendWith_length]; omega)]

theorem iword_retains (s : IosBase L) (idx : Nat) : (iword (iword s idx).2 idx).1 = (iword s idx).1 := by
  simp only [iword, extendWith_idempotent]
theorem pword_retains (s : IosBase L) (idx : Nat) : (pword (pword s idx).2 idx).1 = (pword s idx).1 := by
  simp only [pword, extendWith_idempotent]

/-- [ios.base.storage]/8 remark: after a subsequent call to `pword` for the same
object, the earlier return value may no longer be valid — the array may have
been reallocated by extension. -/
def pword_may_reallocate (s : IosBase L) (idx idx' : Nat) : Prop :=
  idx' ≥ s.parray.length ∧ idx' ≥ idx

/-! ### [ios.base.cons] Destructor -/

/-- [ios.base.cons]/2: `~ios_base()` calls each registered callback pair as
`(*fn)(erase_event, *this, idx)` at a time that any `ios_base` member function
called from within `fn` has well-defined results (the state is intact during
the callbacks), then deallocates the obtained memory. -/
def destroy (env : IosEnv L) (s : IosBase L) : IosBase L :=
  { (runCallbacks env .eraseEvent s) with iarray := [], parray := [] }

theorem destroy_deallocates (env : IosEnv L) (s : IosBase L) :
    (destroy env s).iarray = [] ∧ (destroy env s).parray = [] := ⟨rfl, rfl⟩

/-- Inside an `erase_event` callback the object still has its arrays: the state
passed to every callback of the snapshot is reached without deallocation. -/
theorem destroy_callbacks_see_arrays (env : IosEnv L) (s : IosBase L)
    (ps : List CallbackPair) :
    ∃ s', ps.foldl (fun s p => env.runCallback p.fn .eraseEvent s p.idx) s = s' := ⟨_, rfl⟩

/-! ### [ios.members.static] Static members -/

/-- [ios.members.static]/1–2: `static bool sync_with_stdio(bool sync = true)`.
If any input or output operation has occurred on the standard streams before
the call, the effect is implementation-defined (`impl`). Otherwise, with
`sync == false`, the standard streams operate independently of the standard C
streams. Returns whether the standard iostream objects were synchronized
before the call; the first call returns `true`. -/
def syncWithStdio (impl : IosGlobal → IosGlobal) (sync : Bool) (g : IosGlobal) : Bool × IosGlobal :=
  if g.ioOccurred then
    (g.synced, impl g)
  else
    ((if g.calledBefore then g.synced else true), { g with synced := sync, calledBefore := true })

theorem syncWithStdio_first_call_returns_true (impl : IosGlobal → IosGlobal) (sync : Bool)
    (g : IosGlobal) (h : g.calledBefore = false) (hio : g.ioOccurred = false) :
    (syncWithStdio impl sync g).1 = true := by simp [syncWithStdio, h, hio]
theorem syncWithStdio_returns_previous (impl : IosGlobal → IosGlobal) (sync : Bool)
    (g : IosGlobal) (h : g.calledBefore = true) (hio : g.ioOccurred = false) :
    (syncWithStdio impl sync g).1 = g.synced := by simp [syncWithStdio, h, hio]
theorem syncWithStdio_ensures (impl : IosGlobal → IosGlobal) (sync : Bool)
    (g : IosGlobal) (hio : g.ioOccurred = false) : (syncWithStdio impl sync g).2.synced = sync := by
  simp [syncWithStdio, hio]
theorem syncWithStdio_after_io_is_impldef (impl : IosGlobal → IosGlobal) (sync : Bool)
    (g : IosGlobal) (hio : g.ioOccurred = true) : (syncWithStdio impl sync g).2 = impl g := by
  simp [syncWithStdio, hio]

/-- The behaviour class of `sync_with_stdio`: implementation-defined when
input or output has already occurred, defined otherwise. -/
def syncWithStdio_behavior (g : IosGlobal) : BehaviorClass :=
  if g.ioOccurred then .implementationDefined else .defined

/-- The standard C stream operations whose effect a synchronized standard
iostream object shares ([ios.members.static]/3). -/
inductive COp where
  /-- `fputc(c, f)`. -/
  | putc (c : Char)
  /-- `fgetc(f)`. -/
  | getc
  /-- `ungetc(c, f)`. -/
  | ungetc (c : Char)
  deriving Repr, DecidableEq

/-- Result of one C-stream or stream-buffer operation: the character read (for
`getc`) and the updated state. -/
def OpResult (σ : Type) := Option Char × σ

/-- A sequence of operations run through an interpretation `step`. -/
def runOps (σ : Type) (step : COp → σ → OpResult σ) (ops : List COp) (s : σ) :
    List (Option Char) × σ :=
  ops.foldl (fun acc op => let (r, s') := step op acc.2; (acc.1 ++ [r], s')) ([], s)

/-- [ios.members.static]/3 remark: when `str` is synchronized with `f`, the
effect of `fputc`/`fgetc`/`ungetc` on `f` is the same as that of
`str.rdbuf()->sputc`/`sbumpc`/`sputbackc`, for any sequence of characters. -/
structure SynchronizedWith (σC σS : Type) (stdio : COp → σC → OpResult σC)
    (sbuf : COp → σS → OpResult σS) (rel : σC → σS → Prop) : Prop where
  /-- For all sequences of operations, both produce the same characters. -/
  same_results : ∀ ops sC sS, rel sC sS → (runOps σC stdio ops sC).1 = (runOps σS sbuf ops sS).1
  /-- ... and the two states remain coupled. -/
  same_relation : ∀ ops sC sS, rel sC sS → rel (runOps σC stdio ops sC).2 (runOps σS sbuf ops sS).2

/-- The footnote of /3: operations on a standard iostream object can be mixed
arbitrily with operations on the corresponding stdio stream, since each
single operation has the same effect. -/
def mixable (σC σS : Type) (stdio : COp → σC → OpResult σC) (sbuf : COp → σS → OpResult σS)
    (rel : σC → σS → Prop) : Prop :=
  ∀ (op : COp) sC sS, rel sC sS → (stdio op sC).1 = (sbuf op sS).1

theorem SynchronizedWith.mixable {σC σS} {stdio sbuf rel} (h : SynchronizedWith σC σS stdio sbuf rel) :
    mixable σC σS stdio sbuf rel := fun op sC sS hrel => by
  have h1 := h.same_results [op] sC sS hrel
  simp only [runOps, List.foldl_cons, List.foldl_nil, List.nil_append, List.singleton_append] at h1
  cases hC : stdio op sC with | mk rC sC' => cases hS : sbuf op sS with | mk rS sS' =>
  rw [hC, hS] at h1
  simp only [List.singleton_inj] at h1
  exact h1

/-! ### [ios.init] Class `ios_base::Init` -/

/-- [ios.init]/2: `Init()` constructs and initializes the eight standard stream
objects if they have not already been constructed, and counts the live `Init`
objects. -/
def initCtor (g : IosGlobal) : IosGlobal :=
  { g with stdStreamsConstructed := true, liveInits := g.liveInits + 1 }

/-- [ios.init]/3: `~Init()` calls `flush()` on `cout`, `cerr`, `clog`, `wcout`,
`wcerr` and `wclog` if no other `Init` objects remain; returns the streams to
flush. -/
def initDtor (g : IosGlobal) : List String × IosGlobal :=
  (if g.liveInits ≤ 1 then ["cout", "cerr", "clog", "wcout", "wcerr", "wclog"] else [],
   { g with liveInits := g.liveInits - 1 })

theorem initCtor_constructs (g : IosGlobal) : (initCtor g).stdStreamsConstructed = true := rfl
theorem initCtor_increments (g : IosGlobal) : (initCtor g).liveInits = g.liveInits + 1 := rfl
theorem initDtor_last_flushes (g : IosGlobal) (h : g.liveInits = 1) :
    (initDtor g).1 = ["cout", "cerr", "clog", "wcout", "wcerr", "wclog"] := by simp [initDtor, h]
theorem initDtor_not_last_does_not_flush (g : IosGlobal) (h : g.liveInits > 1) :
    (initDtor g).1 = [] := by simp [initDtor, show ¬ g.liveInits ≤ 1 by omega]
theorem initDtor_decrements (g : IosGlobal) (h : g.liveInits ≥ 1) : (initDtor g).2.liveInits = g.liveInits - 1 := by
  simp [initDtor, h]
/-- Constructing then destroying an `Init` leaves the count unchanged. -/
theorem initCtor_dtor_roundtrip (g : IosGlobal) : (initDtor (initCtor g)).2.liveInits = g.liveInits := by
  simp [initDtor, initCtor]

/-- The eight standard stream objects of [iostream.objects] that `Init`
constructs ([ios.init]/1). -/
def standardStreams : List String := ["cin", "cout", "cerr", "clog", "wcin", "wcout", "wcerr", "wclog"]
#guard standardStreams.length == 8
#guard (initDtor (initCtor (⟨0, true, false, false, false, 0⟩ : IosGlobal))).1 =
  ["cout", "cerr", "clog", "wcout", "wcerr", "wclog"]

end IosBase

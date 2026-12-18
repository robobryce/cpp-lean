import CppStd.Iostreams.Part06.Stringbuf

/-!
# [stringbuf.cons]: constructors of `basic_stringbuf`

Every constructor is an executable function on the abstract state, driven by
the overload's arguments (`CtorArgs`), together with the postcondition the
draft states for it. Constraints (`is_same_v<SAlloc, Allocator>` is `false`,
`is_convertible_v<const T&, basic_string_view<charT, traits>>` is `true`)
are properties of the argument types; they are modelled as flags of the
argument and `participates` says whether the overload may be selected.
-/

namespace CppStd.Iostreams.Part06

section
variable {α ι A : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq A]

/-! ### Implementation choices -/

/-- The implementation-defined and unspecified choices of [stringbuf]. -/
structure StringBufImpl (α ι A : Type) [DecidableEq α] [DecidableEq ι] [DecidableEq A] where
  /-- The allocator properties ([allocator.requirements]) of `Allocator`. -/
  alloc : AllocTraits A
  /-- [stringbuf.cons]/1: whether the sequence pointers of
  `basic_stringbuf(which)` are initialized to null pointers. -/
  nullPtrs : Bool
  /-- [stringbuf.cons]/13: whether the sequence pointers of a move-constructed
  stringbuf obtain the values `rhs` had. The ensured pointer *offsets* are the
  same either way; this records the choice about the pointer values. -/
  copiesPtrs : Bool
  /-- [stringbuf.virtuals] setbuf/1: the effect of `setbuf(s, n)` with a
  non-null `s` or nonzero `n`. -/
  setbufEffect : Option (List α) → Int → StringBuf α ι A → StringBuf α ι A
  /-- `setbuf(0, 0)` has no effect ([stringbuf.virtuals]/13). -/
  setbuf_zero (s : StringBuf α ι A) : setbufEffect none 0 s = s
  /-- [stringbuf.virtuals] overflow/5: the capacity chosen when a write
  position is made available; it holds the current array plus at least one
  additional write position. -/
  growth : Nat → Nat
  growth_ge (cap : Nat) : cap + 1 ≤ growth cap

/-! ### [stringbuf.members] getters used by the constructors -/

/-- `view() const noexcept` ([stringbuf.members]/8–9): a `basic_string_view`
referring to the underlying character sequence in `buf`:
`sv(pbase(), high_mark - pbase())` if `out` is set in `mode`, otherwise
`sv(eback(), egptr() - eback())` if `in` is set, otherwise `sv()`. -/
def view (s : StringBuf α ι A) : List α :=
  if s.mode.wr then
    let b := s.pbase.getD 0
    s.buf.store.drop b |>.take (s.highMark - b)
  else if s.mode.rd then
    let b := s.eback.getD 0
    s.buf.store.drop b |>.take ((s.egptr.getD b) - b)
  else []

/-- The end pointer of a consistent area, if non-null, is inside the storage. -/
theorem AreaInv.stop_le {cap : Nat} {a : Area} (h : AreaInv cap a) : a.stop.getD 0 ≤ cap := by
  rcases h with ⟨_, _, h3⟩ | ⟨b, n, e, _, _, he, _, _, hle⟩
  · simp [h3]
  · simp [he]; exact hle

theorem takeDrop_length (l : List α) (b n cap : Nat) (hl : l.length = cap) : (l.drop b |>.take n).length = min n (cap - b) := by
  simp only [List.length_take, List.length_drop, hl]

/-- Length of `view()` when `out` is set: from `pbase()` up to the high mark. -/
theorem view_length_wr (s : StringBuf α ι A) (hw : s.mode.wr = true) (h : s.highMark ≤ s.capacity) :
    (view s).length = s.highMark - s.pbase.getD 0 := by
  have hl : s.buf.store.length = s.capacity := rfl
  simp only [view, hw, ite_true]
  rw [takeDrop_length _ _ _ _ hl]
  omega

/-- Length of `view()` when only `in` is set: from `eback()` up to `egptr()`. -/
theorem view_length_rd (s : StringBuf α ι A) (hw : ¬ s.mode.wr = true) (hr : s.mode.rd = true)
    (h : StringBufInv s) :
    (view s).length = s.egptr.getD (s.eback.getD 0) - s.eback.getD 0 := by
  have hl : s.buf.store.length = s.capacity := rfl
  simp only [view, hw, Bool.false_eq_true, ite_false, hr, ite_true]
  rw [takeDrop_length _ _ _ _ hl]
  rcases h.2.2.2.1 with ⟨h1, h2, h3⟩ | ⟨b, n, e, hb, hn, he, hbn, hne, hle⟩
  · simp only [StringBuf.eback, StringBuf.egptr, h1, Option.getD_none, h3, Option.getD_none,
      Nat.sub_zero]
    omega
  · have he' : s.egptr.getD (s.eback.getD 0) ≤ s.buf.store.length := by
      simp only [StringBuf.eback, StringBuf.egptr, hb, Option.getD_some, he, Option.getD_some]
      exact hle
    omega

/-- `view()` when neither `in` nor `out` is set is `sv()`. -/
theorem view_none (s : StringBuf α ι A) (hw : ¬ s.mode.wr = true) (hr : ¬ s.mode.rd = true) :
    view s = [] := by
  simp only [view, hw, hr, Bool.false_eq_true, ite_false]

/-- `view()` of a stringbuf with empty storage is empty. -/
theorem view_empty (s : StringBuf α ι A) (h : s.buf.store = []) : view s = [] := by
  simp only [view]
  split <;> simp [h]

/-- `str() const &` ([stringbuf.members]/6): `basic_string<charT, traits,
Allocator>(view(), get_allocator())`, i.e. a copy of `view()` with the
buffer's allocator. -/
def strConst (s : StringBuf α ι A) : Buf α A := Buf.ofList (view s) s.buf.alloc

/-- `str() &&` ([stringbuf.members]/7): the string move-constructed from the
underlying character sequence (adjusted to have the content of `view()`),
and the state left behind: `buf` empty and the pointers as if by
`init-buf-ptrs()` with an empty `buf`. Returns the returned string's
characters and the moved-from state. -/
def strRvalue (s : StringBuf α ι A) : List α × StringBuf α ι A :=
  (view s, initBufPtrs { s with buf := Buf.empty s.buf.alloc })

theorem strRvalue_ensures (s : StringBuf α ι A) :
    (strRvalue s).2.buf = Buf.empty s.buf.alloc ∧
    (strRvalue s).2.get = (initBufPtrs { s with buf := Buf.empty s.buf.alloc } : StringBuf α ι A).get ∧
    (strRvalue s).2.put = (initBufPtrs { s with buf := Buf.empty s.buf.alloc } : StringBuf α ι A).put ∧
    (strRvalue s).2.highMark = 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [strRvalue, initBufPtrs, Buf.empty]

/-! ### Constructor overloads -/

/-- The arguments of the `basic_stringbuf` constructors ([stringbuf.cons]).
`which` is `some w` when supplied, `none` when defaulted to `in | out`;
`a` is `some x` when supplied, `none` when defaulted to `Allocator()`.
`sAllocIsAllocator` is `is_same_v<SAlloc, Allocator>` and `convertible` is
`is_convertible_v<const T&, basic_string_view<charT, traits>>`. -/
inductive CtorArgs (α A : Type) where
  /-- `explicit basic_stringbuf(ios_base::openmode which)` -/
  | mode (which : OpenMode)
  /-- `explicit basic_stringbuf(const basic_string& s, openmode which = in | out)`,
  `basic_stringbuf(basic_string&& s, which = in | out)`, and the `SAlloc`
  overloads `basic_stringbuf(const basic_string<SAlloc>& s, which = in | out)`
  and `(… s, which)`: all initialize `buf` from the characters `s`. -/
  | str (moved : Bool) (sAllocIsAllocator : Bool) (s : List α) (which : Option OpenMode)
  /-- `basic_stringbuf(openmode which, const Allocator& a)` and
  `template<class SAlloc> basic_stringbuf(const basic_string<SAlloc>& s, which, const Allocator& a)`. -/
  | modeAlloc (withStr : Bool) (s : List α) (which : OpenMode) (a : A)
  /-- The `const T& t` overloads ([stringbuf.cons]/10–12). -/
  | tView (t : List α) (which : Option OpenMode) (a : Option A) (convertible : Bool)

/-- The `which` actually used: the supplied one or `ios_base::in | ios_base::out`. -/
def CtorArgs.which : CtorArgs α A → OpenMode
  | .mode w => w
  | .str _ _ _ w => w.getD OpenMode.inOut
  | .modeAlloc _ _ w _ => w
  | .tView _ w _ _ => w.getD OpenMode.inOut

/-- [stringbuf.cons]/8, /11 (Constraints): the constrained overloads
participate in overload resolution only when `is_same_v<SAlloc, Allocator>`
is `false` resp. `is_convertible_v<const T&, basic_string_view<charT, traits>>`
is `true`. -/
def CtorArgs.participates : CtorArgs α A → Prop
  | .mode _ => True
  | .str _ same _ _ => same = false
  | .modeAlloc _ _ _ _ => True
  | .tView _ _ _ conv => conv = true

/-- `gptr() - eback()` etc. as used by the move constructor's ensures ([stringbuf.cons]/14). -/
def offsetDiff (x y : Option Nat) : Option Nat :=
  match x, y with
  | some x, some y => some (x - y)
  | _, _ => none

/-- Effect of the constructors of [stringbuf.cons]: initialize the base
class (not modelled beyond `basic_streambuf()`, which has no state the
stringbuf exposes), set `mode`, initialize `buf`, then call `init-buf-ptrs()`
with the implementation choices `impl`. -/
def construct (impl : StringBufImpl α ι A) (c : CtorArgs α A) : StringBuf α ι A :=
  match c with
  | .mode w =>
      let s := StringBuf.bare w (Buf.empty impl.alloc.default)
      if impl.nullPtrs then s else initBufPtrs s
  | .str _ _ chars w =>
      initBufPtrs (StringBuf.bare (w.getD OpenMode.inOut) (Buf.ofList chars impl.alloc.default))
  | .modeAlloc _ chars w a =>
      if chars.isEmpty then
        let s := StringBuf.bare w (Buf.empty a)
        if impl.nullPtrs then s else initBufPtrs s
      else initBufPtrs (StringBuf.bare w (Buf.ofList chars a))
  | .tView chars w a _ =>
      initBufPtrs (StringBuf.bare (w.getD OpenMode.inOut)
        (Buf.ofList chars (a.getD impl.alloc.default)))

/-- [stringbuf.cons]/1 (Effects) and /3, /4, /6, /7, /9, /12: `mode` is
`which` (with the default `in | out` where defaulted). -/
theorem construct_mode (impl : StringBufImpl α ι A) (c : CtorArgs α A) :
    (construct impl c).mode = c.which := by
  cases c with
  | mode w => by_cases h : impl.nullPtrs <;> simp [construct, initBufPtrs, h] <;> rfl
  | str _ _ _ w => simp [construct, initBufPtrs, CtorArgs.which]; rfl
  | modeAlloc _ chars w a =>
      by_cases hc : chars.isEmpty
      · by_cases h : impl.nullPtrs <;> simp [construct, initBufPtrs, hc, h, CtorArgs.which] <;> rfl
      · simp [construct, initBufPtrs, hc, CtorArgs.which]; rfl
  | tView chars w a _ => simp [construct, initBufPtrs, CtorArgs.which]; rfl

/-- [stringbuf.cons]/3, /6, /7, /9, /12: `buf` holds exactly the characters
of the argument string (or view) and `init-buf-ptrs()` was called. -/
theorem construct_str (impl : StringBufImpl α ι A) {moved same : Bool} {chars : List α}
    {w : Option OpenMode} :
    construct impl (.str moved same chars w) =
      initBufPtrs (StringBuf.bare (w.getD OpenMode.inOut) (Buf.ofList chars impl.alloc.default)) := by
  simp [construct]

theorem construct_modeAlloc (impl : StringBufImpl α ι A) {withStr : Bool} {chars : List α}
    {w : OpenMode} {a : A} (hc : ¬ chars.isEmpty) :
    construct impl (.modeAlloc withStr chars w a) =
      initBufPtrs (StringBuf.bare w (Buf.ofList chars a)) := by
  simp [construct, hc]

/-- [stringbuf.cons]/4: for `basic_stringbuf(which, a)` the buffer is
initialized with `a`. -/
theorem construct_modeAlloc' (impl : StringBufImpl α ι A) {withStr : Bool} {chars : List α}
    {w : OpenMode} {a : A} :
    construct impl (.modeAlloc withStr chars w a) =
      if chars.isEmpty then
        (let s := StringBuf.bare w (Buf.empty a); if impl.nullPtrs then s else initBufPtrs s)
      else initBufPtrs (StringBuf.bare w (Buf.ofList chars a)) := by
  simp [construct]

theorem construct_modeAlloc_buf (impl : StringBufImpl α ι A) {chars : List α}
    {w : OpenMode} {a : A} :
    (construct impl (.modeAlloc false chars w a)).buf = (if chars.isEmpty then Buf.empty a else Buf.ofList chars a) := by
  by_cases hc : chars.isEmpty
  · by_cases h : impl.nullPtrs <;> simp [construct, initBufPtrs, hc, h] <;> rfl
  · simp [construct, initBufPtrs, hc]; rfl

theorem construct_tView (impl : StringBufImpl α ι A) {chars : List α} {w : Option OpenMode}
    {a : Option A} {conv : Bool} :
    construct impl (.tView chars w a conv) =
      initBufPtrs (StringBuf.bare (w.getD OpenMode.inOut)
        (Buf.ofList chars (a.getD impl.alloc.default))) := by
  simp [construct]

/-- Every constructor yields a state satisfying the invariants. -/
theorem construct_inv (impl : StringBufImpl α ι A) (c : CtorArgs α A) : StringBufInv (construct impl c) := by
  cases c with
  | mode w =>
      simp only [construct]
      by_cases h : impl.nullPtrs
      · simp only [h, ite_true]
        exact bare_inv w (Buf.empty impl.alloc.default) rfl
      · simp only [h, Bool.false_eq_true, ite_false]
        exact initBufPtrs_inv _ (Nat.le_refl _)
  | str _ _ _ _ => rw [construct_str]; exact initBufPtrs_inv _ (Nat.le_refl _)
  | modeAlloc withStr chars w a =>
      rw [construct_modeAlloc' impl]
      split
      · next hc =>
        by_cases h : impl.nullPtrs
        · simp only [h, ite_true]
          exact bare_inv w (Buf.empty a) rfl
        · simp only [h, Bool.false_eq_true, ite_false]
          exact initBufPtrs_inv _ (Nat.le_refl _)
      · next hc => exact initBufPtrs_inv _ (Nat.le_refl _)
  | tView _ _ _ _ => rw [construct_tView]; exact initBufPtrs_inv _ (Nat.le_refl _)

/-- [stringbuf.cons]/2, /5 (Ensures): after `basic_stringbuf(which)` or
`basic_stringbuf(which, a)` (with no string), `str().empty()` is `true`. -/
theorem construct_ensures_empty (impl : StringBufImpl α ι A) (w : OpenMode) :
    (strConst (construct impl (.mode w))).store = [] ∧
    (strConst (construct impl (.modeAlloc false [] w impl.alloc.default))).store = [] := by
  constructor
  · have h : (construct impl (.mode w)).buf.store = [] := by
      simp only [construct]
      by_cases h : impl.nullPtrs
      · simp only [h, ite_true]; rfl
      · simp only [h, Bool.false_eq_true, ite_false]
        have := (initBufPtrs_mode (StringBuf.bare w (Buf.empty impl.alloc.default) : StringBuf α ι A)).2
        rw [this]; rfl
    rw [strConst, Buf.ofList, view_empty _ h]
  · have h : (construct impl (.modeAlloc false [] w impl.alloc.default)).buf.store = [] := by
      rw [construct_modeAlloc' impl]
      simp only [List.isEmpty_nil, ite_true]
      by_cases h : impl.nullPtrs
      · simp only [h, ite_true]; rfl
      · simp only [h, Bool.false_eq_true, ite_false]
        have := (initBufPtrs_mode (StringBuf.bare w (Buf.empty impl.alloc.default) : StringBuf α ι A)).2
        rw [this]; rfl
    rw [strConst, Buf.ofList, view_empty _ h]

/-- The object constructed by the move constructor ([stringbuf.cons]/13):
`mode` and the pointer offsets of `rhs` (before the construction), and `buf`
initialized from the characters `std::move(rhs).str()` returns (the content
of `view()`), with the allocator of the first form (`rhs`'s) or the given
one. The storage keeps the capacity of `rhs`'s storage so that the preserved
put-area offsets (`epptr() - pbase()`) stay inside it. -/
def moveConstructNew (rhs : StringBuf α ι A) (alloc : A) : StringBuf α ι A :=
  ⟨rhs.mode, ⟨(view rhs) ++ rhs.buf.store.drop (view rhs).length, (view rhs).length, alloc⟩,
    (view rhs).length, rhs.get, rhs.put⟩

/-- The move constructor `basic_stringbuf(basic_stringbuf&& rhs)` (`a = none`)
and `basic_stringbuf(basic_stringbuf&& rhs, const Allocator& a)`: returns
the new object and the state of `rhs` after the construction. -/
def moveConstruct (impl : StringBufImpl α ι A) (a : Option A) (rhs : StringBuf α ι A) :
    StringBuf α ι A × StringBuf α ι A :=
  (moveConstructNew rhs (a.getD rhs.buf.alloc), (strRvalue rhs).2)

/-- [stringbuf.cons]/14 (Ensures) of the move constructor, for `rhs_p` the
state of `rhs` just before and `rhs_a` the state just after construction.
The bullets about raw pointer values (`eback() != rhs_a.eback()` for
non-null pointers) are address properties not represented in the offset
model: both objects' pointers are offsets into their own storages, which
are distinct objects. -/
def MoveCtorPost (rhs_p rhs_a s : StringBuf α ι A) : Prop :=
  s.mode = rhs_p.mode ∧
  view s = view rhs_p ∧
  offsetDiff s.gptr s.eback = offsetDiff rhs_p.gptr rhs_p.eback ∧
  offsetDiff s.egptr s.eback = offsetDiff rhs_p.egptr rhs_p.eback ∧
  offsetDiff s.pptr s.pbase = offsetDiff rhs_p.pptr rhs_p.pbase ∧
  offsetDiff s.epptr s.pbase = offsetDiff rhs_p.epptr rhs_p.pbase ∧
  rhs_a = (strRvalue rhs_p).2

theorem pbase_getD_zero (rhs : StringBuf α ι A) (h : StringBufInv rhs) : rhs.pbase.getD 0 = 0 := by
  rcases hb : rhs.pbase with _ | b'
  · rfl
  · have := StringBufInv.pbase_zero rhs h b' hb; rw [this]; rfl

/-- `egptr() - eback()` never exceeds the length of `view()`. -/
theorem view_length_bounds (rhs : StringBuf α ι A) (h : StringBufInv rhs) :
    ∀ e b, rhs.egptr = some e → rhs.eback = some b → e - b ≤ (view rhs).length := by
  intro e b he hb
  have hb0 : b = 0 := StringBufInv.eback_zero rhs h b hb
  have hle : e - b ≤ rhs.highMark := StringBufInv.egptr_le rhs h e b he hb
  by_cases hw : rhs.mode.wr = true
  · have hv : (view rhs).length = rhs.highMark - rhs.pbase.getD 0 :=
      view_length_wr rhs hw (StringBufInv.highMark_le rhs h)
    rw [pbase_getD_zero rhs h, Nat.sub_zero] at hv
    simp only [hb0, Nat.sub_zero] at hle
    omega
  · by_cases hr : rhs.mode.rd = true
    · rw [view_length_rd rhs hw hr h]
      have he' : rhs.get.stop = some e := he
      have hb' : rhs.get.beg = some b := hb
      show e - b ≤ rhs.get.stop.getD (rhs.get.beg.getD 0) - rhs.get.beg.getD 0
      rw [he', hb']
      simp only [Option.getD_some]
      omega
    · have : rhs.get = Area.null := StringBufInv.get_null rhs h (by simpa using hr)
      have he' : rhs.get.stop = some e := he
      rw [this, Area.stop, Area.null] at he'
      contradiction

/-- The view of the object constructed by the move constructor is the view of
`rhs` before the construction. -/
theorem moveConstructNew_view (rhs : StringBuf α ι A) (h : StringBufInv rhs) (alloc : A) :
    view (moveConstructNew rhs alloc) = view rhs := by
  have h1 : view (moveConstructNew rhs alloc) =
      (if rhs.mode.wr = true then
        ((view rhs) ++ rhs.buf.store.drop (view rhs).length).drop (rhs.pbase.getD 0)
          |>.take ((view rhs).length - rhs.pbase.getD 0)
       else if rhs.mode.rd = true then
        ((view rhs) ++ rhs.buf.store.drop (view rhs).length).drop (rhs.eback.getD 0)
          |>.take (rhs.egptr.getD (rhs.eback.getD 0) - rhs.eback.getD 0)
       else []) := rfl
  rw [h1]
  by_cases hw : rhs.mode.wr = true
  · rw [if_pos hw, pbase_getD_zero rhs h]
    simp only [Nat.sub_zero, List.drop_zero, List.take_append, List.take_length, Nat.sub_self,
      List.take_zero, List.append_nil]
  · rw [if_neg hw]
    by_cases hr : rhs.mode.rd = true
    · rw [if_pos hr]
      have hl : (view rhs).length = rhs.egptr.getD (rhs.eback.getD 0) - rhs.eback.getD 0 :=
        view_length_rd rhs hw hr h
      rcases hb' : rhs.eback with _ | b'
      · have hnull : rhs.get = Area.null := by
          rcases StringBufInv.getArea rhs h with ⟨h1, h2, h3⟩ |
            ⟨b, n, e, hbb, hn, he, hbn, hne, hle⟩
          · have het : rhs.get = ⟨rhs.get.beg, rhs.get.next, rhs.get.stop⟩ := rfl
            rw [h1, h2, h3] at het
            exact het
          · have hbb' : rhs.eback = some b := hbb
            rw [hb'] at hbb'; contradiction
        have he' : rhs.egptr = none := congrArg Area.stop hnull
        simp only [hb', he', Option.getD_none] at hl ⊢
        simp only [Nat.sub_zero, List.drop_zero, List.take_zero]
        have hl0 : (view rhs).length = 0 := by omega
        rw [List.eq_nil_of_length_eq_zero hl0]
      · have hb0 : b' = 0 := StringBufInv.eback_zero rhs h b' hb'
        rcases StringBufInv.getArea rhs h with ⟨h1, h2, h3⟩ |
          ⟨b, n, e, hbb, hn, he, hbn, hne, hle⟩
        · have h1' : rhs.eback = none := h1
          rw [hb'] at h1'; exact absurd h1' (by simp)
        · have hbb' : rhs.eback = some b := hbb
          have he' : rhs.egptr = some e := he
          simp only [hb', he', Option.getD_some] at hl ⊢
          rw [hb0, Nat.sub_zero] at hl ⊢
          rw [List.drop_zero]
          rw [← hl]
          simp only [List.take_append, List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
    · rw [if_neg hr, view_none rhs hw hr]

theorem moveConstruct_post (impl : StringBufImpl α ι A) (a : Option A) {rhs : StringBuf α ι A}
    (h : StringBufInv rhs) :
    MoveCtorPost rhs (moveConstruct impl a rhs).2 (moveConstruct impl a rhs).1 := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  change view (moveConstructNew rhs _) = view rhs
  exact moveConstructNew_view rhs h _

/-- Both objects of a move construction satisfy the invariants. -/
theorem moveConstruct_inv (impl : StringBufImpl α ι A) (a : Option A) {rhs : StringBuf α ι A}
    (h : StringBufInv rhs) :
    StringBufInv (moveConstruct impl a rhs).1 ∧ StringBufInv (moveConstruct impl a rhs).2 := by
  have hbounds := view_length_bounds rhs h
  have hlen : (view rhs).length ≤ rhs.buf.store.length := by
    have hh : rhs.highMark ≤ rhs.buf.store.length := StringBufInv.highMark_le rhs h
    have he : rhs.get.stop.getD 0 ≤ rhs.buf.store.length := (StringBufInv.getArea rhs h).stop_le
    by_cases hw : rhs.mode.wr = true
    · rw [view_length_wr rhs hw (StringBufInv.highMark_le rhs h)]
      have hp : rhs.pbase.getD 0 = 0 := pbase_getD_zero rhs h
      rw [hp]; omega
    · by_cases hr : rhs.mode.rd = true
      · have hl : (view rhs).length = rhs.egptr.getD (rhs.eback.getD 0) - rhs.eback.getD 0 :=
          view_length_rd rhs hw hr h
        have heq : rhs.get.stop.getD (rhs.get.beg.getD 0) ≤ rhs.buf.store.length :=
          (StringBufInv.getArea rhs h).stop_le_any
        show (view rhs).length ≤ rhs.buf.store.length
        rw [hl]
        have heq' : rhs.egptr.getD (rhs.eback.getD 0) ≤ rhs.buf.store.length := heq
        have he0 : rhs.eback.getD 0 ≤ rhs.buf.store.length := by
          have hz := StringBufInv.eback_zero rhs h
          rcases hb : rhs.eback with _ | b'
          · simp only [Option.getD_none]; exact Nat.zero_le _
          · simp only [hb, hz b' hb, Option.getD_some]; exact Nat.zero_le _
        omega
      · rw [view_none rhs hw hr]; exact Nat.zero_le _
  have hcap : (moveConstructNew rhs (a.getD rhs.buf.alloc)).capacity = rhs.buf.store.length := by
    simp only [moveConstructNew, StringBuf.capacity]
    rw [List.length_append, List.length_drop]
    omega
  change StringBufInv (moveConstructNew rhs (a.getD rhs.buf.alloc)) ∧
    StringBufInv (strRvalue rhs).2
  constructor
  · have hs : (moveConstructNew rhs (a.getD rhs.buf.alloc)).buf.size = (view rhs).length := rfl
    refine ⟨?_, ?_, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs, hcap]; exact hlen
    · rw [hcap]; exact hlen
    · rcases StringBufInv.getArea rhs h with ⟨h1, h2, h3⟩ | ⟨b, n, e, hbb, hn, he, hbn, hne, hle⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · have hb0 : b = 0 := StringBufInv.eback_zero rhs h b hbb
        refine Or.inr ⟨b, n, e, hbb, hn, he, hbn, hne, ?_⟩
        have h2 := hbounds e b he hbb
        rw [hb0, Nat.sub_zero] at h2
        rw [hcap]
        omega
    · rcases StringBufInv.putArea rhs h with ⟨h1, h2, h3⟩ | ⟨b, n, e, hbb, hn, he, hbn, hne, hle⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · rw [hcap]
        exact Or.inr ⟨b, n, e, hbb, hn, he, hbn, hne, hle⟩
    · exact fun e b he hbb => hbounds e b he hbb
    · exact fun b hbb => StringBufInv.eback_zero rhs h b hbb
    · exact fun b hbb => StringBufInv.pbase_zero rhs h b hbb
    · intro hr
      have : rhs.get = Area.null := StringBufInv.get_null rhs h hr
      exact this
    · intro hw
      have : rhs.put = Area.null := StringBufInv.put_null rhs h hw
      exact this
  · exact initBufPtrs_inv _ (Nat.le_refl _)

/-- [stringbuf.cons]/13 (Effects): in the first form `buf` is initialized from
`std::move(rhs).str()`, in the second from `{std::move(rhs).str(), a}`. -/
theorem moveConstruct_buf (impl : StringBufImpl α ι A) (a : Option A) (rhs : StringBuf α ι A) :
    (moveConstruct impl a rhs).1.buf.size = (view rhs).length ∧
    (moveConstruct impl a rhs).1.buf.alloc = a.getD rhs.buf.alloc ∧
    (moveConstruct impl a rhs).1.mode = rhs.mode ∧
    (moveConstruct impl a rhs).1.get = rhs.get ∧ (moveConstruct impl a rhs).1.put = rhs.put ∧
    (moveConstruct impl a rhs).2 = (strRvalue rhs).2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end CppStd.Iostreams.Part06

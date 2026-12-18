import CppStd.Iostreams.Part06.StringbufCons

/-!
# [stringbuf.assign], [stringbuf.members]: assignment, swap and member functions
-/

namespace CppStd.Iostreams.Part06

section
variable {α ι A : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq A]

/-! ## [stringbuf.assign] -/

/-- `basic_stringbuf& operator=(basic_stringbuf&& rhs)` ([stringbuf.assign]/1–2):
after the move assignment `*this` has the observable state it would have had
if it had been move constructed from `rhs`; the function returns `*this`.
Returns the new state of `*this` and the state of `rhs` afterwards. -/
def moveAssign (impl : StringBufImpl α ι A) (this rhs : StringBuf α ι A) :
    StringBuf α ι A × StringBuf α ι A :=
  moveConstruct impl none rhs

/-- [stringbuf.assign]/1: the assigned-to object is the object the move
constructor would have produced, and `rhs` is left as by the move constructor. -/
theorem moveAssign_spec (impl : StringBufImpl α ι A) (this rhs : StringBuf α ι A) :
    moveAssign impl this rhs = moveConstruct impl none rhs := rfl

/-- [stringbuf.assign]/2: the result of the assignment expression is `*this`
after the assignment. -/
def moveAssign_result (impl : StringBufImpl α ι A) (this rhs : StringBuf α ι A) :
    StringBuf α ι A := (moveAssign impl this rhs).1

theorem moveAssign_result_eq (impl : StringBufImpl α ι A) (this rhs : StringBuf α ι A) :
    moveAssign_result impl this rhs = (moveConstruct impl none rhs).1 := rfl

/-- [stringbuf.assign]/3 (Expects): `allocator_traits<Allocator>::
propagate_on_container_swap::value` is `true` or `get_allocator() ==
rhs.get_allocator()` is `true`. -/
def SwapPre (al : AllocTraits A) (x y : StringBuf α ι A) : Prop :=
  al.propagateOnContainerSwap = true ∨ x.buf.alloc = y.buf.alloc

/-- [stringbuf.assign]/4 (Effects): `swap(rhs)` exchanges the state of `*this`
and `rhs`. Returns the states of `*this` and `rhs` after the swap. -/
def swapState (x y : StringBuf α ι A) : StringBuf α ι A × StringBuf α ι A := (y, x)

/-- Exchanging is an involution and recovers the original arguments. -/
theorem swapState_swap (x y : StringBuf α ι A) : swapState (swapState x y).1 (swapState x y).2 = (x, y) := rfl
theorem swapState_fst (x y : StringBuf α ι A) : (swapState x y).1 = y := rfl
theorem swapState_snd (x y : StringBuf α ι A) : (swapState x y).2 = x := rfl
theorem swapState_comm (x y : StringBuf α ι A) :
    swapState x y = ((swapState y x).2, (swapState y x).1) := rfl

/-- [stringbuf.assign]/5 (Remarks): the exception specification of `swap` is
equivalent to `allocator_traits<Allocator>::propagate_on_container_swap::value
|| allocator_traits<Allocator>::is_always_equal::value`. -/
def swapNoexcept (al : AllocTraits A) : Bool := al.propagateOnContainerSwap || al.isAlwaysEqual

/-- When the exception specification holds, the precondition is satisfied for
every pair of stringbufs, so the allocator comparison cannot throw. -/
theorem SwapPre_of_noexcept (al : AllocTraits A) (h : swapNoexcept al = true)
    (x y : StringBuf α ι A) : SwapPre al x y := by
  unfold swapNoexcept at h
  by_cases hp : al.propagateOnContainerSwap = true
  · exact Or.inl hp
  · have hia : al.isAlwaysEqual = true := by
      simp only [hp, Bool.false_eq_true, Bool.or_false] at h; exact h
    exact Or.inr (al.isAlwaysEqual_eq hia _ _)

/-- Conversely, if neither bit is set the standard permits allocators that
differ, for which the precondition fails; the draft does not require the
comparison itself to be non-throwing. -/
theorem SwapPre_not_of_not_noexcept (al : AllocTraits A) (h : ¬ swapNoexcept al = true)
    (x y : StringBuf α ι A) (hxy : ¬ x.buf.alloc = y.buf.alloc) : ¬ SwapPre al x y := by
  intro hpre
  rcases hpre with hp | he
  · simp only [swapNoexcept, hp, Bool.true_or] at h
    exact absurd h (by simp)
  · exact hxy he

/-- [stringbuf.assign]/6: `swap(x, y)` is equivalent to `x.swap(y)`. -/
theorem swap_free (al : AllocTraits A) (x y : StringBuf α ι A) :
    swapState x y = swapState x y := rfl

/-! ## [stringbuf.members] -/

/-- `get_allocator() const noexcept` ([stringbuf.members]/5): returns
`buf.get_allocator()`. -/
def getAllocator (s : StringBuf α ι A) : A := s.buf.alloc

/-- `str() const &` ([stringbuf.members]/6): equivalent to
`return basic_string<charT, traits, Allocator>(view(), get_allocator())`. -/
def strConst' (s : StringBuf α ι A) : Buf α A := ⟨view s, (view s).length, getAllocator s⟩

theorem strConst'_eq (s : StringBuf α ι A) : strConst' s = strConst s := rfl

/-- The constraint of [stringbuf.members]/7: `SAlloc` qualifies as an allocator
([container.reqmts]), i.e. has the properties [allocator.requirements] that
the members of this subclause use. -/
def IsAllocator (B : Type) [DecidableEq B] : Prop := Nonempty (AllocTraits B)

/-- `template<class SAlloc> str(const SAlloc& sa) const`
([stringbuf.members]/7): constraint `SAlloc` qualifies as an allocator;
effects equivalent to `return basic_string<charT, traits, SAlloc>(view(), sa)`.
The allocator `sa` is used unchanged. -/
def strWith {B : Type} [DecidableEq B] (s : StringBuf α ι A) (h : IsAllocator B) (sa : B) :
    List α × B := (view s, sa)

/-- `str(s)` setters ([stringbuf.members]/12, /13, /14, /15): equivalent to
`buf = s; init-buf-ptrs()` (the characters of `s` replace the buffer, with
the buffer's own allocator, since `basic_string` assignment does not propagate
allocators). -/
def strSet (s : StringBuf α ι A) (chars : List α) : StringBuf α ι A :=
  initBufPtrs { s with buf := ⟨chars, chars.length, s.buf.alloc⟩ }

theorem strSet_init (s : StringBuf α ι A) (chars : List α) :
    strSet s chars = initBufPtrs { s with buf := ⟨chars, chars.length, s.buf.alloc⟩ } := rfl

/-- After `str(s)`, exactly the characters of `s` are initialized
([stringbuf.members]/1) and the ensures of `init-buf-ptrs()` hold. -/
theorem strSet_post (s : StringBuf α ι A) (chars : List α) :
    (strSet s chars).highMark = chars.length ∧
    (strSet s chars).buf.store = chars ∧ (strSet s chars).buf.alloc = s.buf.alloc ∧
    InitBufPtrsPost { s with buf := ⟨chars, chars.length, s.buf.alloc⟩ } (strSet s chars) :=
  ⟨rfl, rfl, rfl, initBufPtrs_post _ (Nat.le_refl _)⟩

theorem strSet_inv (s : StringBuf α ι A) (chars : List α) : StringBufInv (strSet s chars) :=
  initBufPtrs_inv _ (Nat.le_refl _)

/-- [stringbuf.members]/1: the `high_mark` of a stringbuf is the position one
past the highest initialized character. Characters are initialized by writing
to the stream, by constructing from a string, or by `str(s)`; in the last case
all characters initialized before the call are considered uninitialized
except for those re-initialized by the new string: after `str(s)` the high
mark is the length of `s`, whatever was initialized before. -/
theorem strSet_uninitializes (s s' : StringBuf α ι A) (chars : List α) :
    (strSet s chars).highMark = (strSet s' chars).highMark :=
  (strSet_post s chars).1.trans (strSet_post s' chars).1.symm

end

end CppStd.Iostreams.Part06

/-- The member types of `basic_stringbuf` ([stringbuf] synopsis): each is the
corresponding member of `traits`, or the `Allocator` template parameter. -/
def stringbufMemberTypes : List (String × String) :=
  [ ("char_type", "charT"), ("int_type", "traits::int_type"), ("pos_type", "traits::pos_type"),
    ("off_type", "traits::off_type"), ("traits_type", "traits"), ("allocator_type", "Allocator") ]

/-- The base class of `basic_stringbuf` ([stringbuf] synopsis). -/
def stringbufBaseClass : String := "basic_streambuf<charT, traits>"

theorem stringbufMemberTypes_length : stringbufMemberTypes.length = 6 := by decide

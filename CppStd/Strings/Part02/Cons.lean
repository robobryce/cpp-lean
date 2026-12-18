import CppStd.Strings.Part02.Basic

/-!
# [string.cons] Constructors (paragraphs 1–27)

Each constructor is specified by the *value* of the constructed object (an
`Outcome (List C)`); `Constructed` relates that value and the allocator
argument to the resulting object. The assignment operators
([string.cons]/28–36) are in `CppStd.Strings.Part02.Modifiers`, next to `assign`.
-/

namespace CppStd.Strings.Part02

variable {C A : Type}

/-- [string.cons]/1 The object produced by a constructor whose specified value is `value`
and whose allocator argument is `a`: it holds that value and allocator and is
a valid string. -/
structure Constructed (I : Impl) (value : List C) (a : A) (obj : Str C A) : Prop where
  val_eq : obj.val = value
  alloc_eq : obj.alloc = a
  valid : obj.Valid I

/-- [string.cons]/3, /7, /24: after a constructor taking `basic_string&&`,
`str` "is left in a valid but unspecified state". -/
def MovedFrom (I : Impl) (str' : Str C A) : Prop := str'.Valid I

/-- [string.cons]/1 `explicit basic_string(const Allocator& a) noexcept`:
the value is empty. -/
def ctorAlloc : List C := []

/-- [string.cons]/1 *Postconditions:* `size()` is equal to `0`. -/
theorem ctorAlloc_size : (ctorAlloc : List C).length = 0 := rfl

/-- [string.cons]/2 `basic_string(const basic_string& str)` and
`basic_string(basic_string&& str) noexcept`: the value is that of `str` prior
to the call. -/
def ctorCopy (str : List C) : List C := str

/-- [string.cons]/2–3 the move constructor as a relation between `str` before
the call, the new object and `str` after the call. -/
def CtorMove (I : Impl) (str obj str' : Str C A) : Prop :=
  obj.val = ctorCopy str.val ∧ obj.Valid I ∧ MovedFrom I str'

/-- [string.cons]/4: `rlen` is `pos + min(n, s.size() - pos)` for the
overloads with parameter `n` (`some n`), and `s.size()` otherwise. -/
def ctorSubstrRlen (s : List C) (pos : Nat) : Option Nat → Nat
  | some n => pos + min n (s.length - pos)
  | none => s.length

/-- [string.cons]/5–6 `basic_string(const basic_string& str, size_type pos
[, size_type n], const Allocator& a)` and the `basic_string&&` forms: the
initial value is the range `[s.data() + pos, s.data() + rlen)`; throws
`out_of_range` if `pos > s.size()`. -/
def ctorSubstr (s : List C) (pos : Nat) (n : Option Nat) : Outcome (List C) :=
  if pos > s.length then .throws .outOfRange
  else .ok ((s.drop pos).take (ctorSubstrRlen s pos n - pos))

/-- [string.cons]/6: the constructor throws exactly when `pos > s.size()`. -/
theorem ctorSubstr_throws_iff (s : List C) (pos : Nat) (n : Option Nat) :
    (ctorSubstr s pos n).isThrow = true ↔ pos > s.length := by
  unfold ctorSubstr; split <;> simp_all [Outcome.isThrow]

/-- [string.cons]/4–5 Without `n` the value is the suffix starting at `pos`. -/
theorem ctorSubstr_none (s : List C) (pos : Nat) (h : pos ≤ s.length) :
    ctorSubstr s pos none = .ok (s.drop pos) := by
  simp only [ctorSubstr, ctorSubstrRlen, Nat.not_lt.mpr h, ite_false]
  rw [List.take_of_length_le (by simp)]

/-- [string.cons]/4–5 The constructed size is `rlen - pos = min(n, s.size() - pos)`. -/
theorem ctorSubstr_size (s : List C) (pos n : Nat) (v : List C)
    (h : ctorSubstr s pos (some n) = .ok v) : v.length = min n (s.length - pos) := by
  unfold ctorSubstr at h
  split at h
  · cases h
  · cases h; simp [ctorSubstrRlen]

/-- [string.cons]/7 the `basic_string&&` substring constructors: as
[string.cons]/5–6, and `str` is left in a valid but unspecified state. The
outcome carries the new object and `str` after the call. -/
def CtorSubstrMove (I : Impl) (str : Str C A) (pos : Nat) (n : Option Nat) (a : A) :
    Outcome (Str C A × Str C A) → Prop
  | .ok (obj, str') =>
    (∃ v, ctorSubstr str.val pos n = .ok v ∧ Constructed I v a obj) ∧ MovedFrom I str'
  | .throws e => e = .outOfRange ∧ pos > str.val.length
  | .undefined => False
  | .hardenedViolation => False

/-- [string.cons]/8 *Recommended practice:* for the `basic_string&&`
overloads implementations should avoid allocation if `s.get_allocator() == a`;
this is the condition under which the recommendation applies. -/
def ctorSubstrMove_shouldAvoidAllocation [DecidableEq A] (s : Str C A) (a : A) : Bool :=
  s.alloc == a

/-- [string.cons]/12–15 `basic_string(const charT* s, size_type n, const
Allocator& a)`: *Preconditions:* `[s, s + n)` is a valid range; the initial
value is that range. -/
def ctorPtrN (s : CharPtr C) (n : Nat) : Outcome (List C) := rangeOf s n

/-- [string.cons]/15 *Postconditions:* `size()` is equal to `n`, and
`traits::compare(data(), s, n)` is equal to `0`. -/
theorem ctorPtrN_ensures (t : Traits C) (ht : t.EqRefl) (s : CharPtr C) (n : Nat) (v : List C)
    (h : ctorPtrN s n = .ok v) : v.length = n ∧ t.compareN n (dataPtr t v) s = .eq := by
  unfold ctorPtrN rangeOf at h
  split at h
  · rename_i hn
    cases h
    refine ⟨by simp [Nat.min_eq_left hn], ?_⟩
    have : (dataPtr t (List.take n s)).take n = s.take n := by
      simp [dataPtr, Nat.min_eq_left hn]
    simp [Traits.compareN, this, Traits.compare_self t ht]
  · cases h

/-- [string.cons]/11–12 `explicit basic_string(const T& t, const Allocator& a)`:
with `sv` the view `t` converts to, behaves as
`basic_string(sv.data(), sv.size(), a)`. -/
def ctorView (sv : List C) : Outcome (List C) := ctorPtrN sv sv.length

/-- [string.cons]/12: the constructed value is exactly the viewed sequence. -/
theorem ctorView_eq (sv : List C) : ctorView sv = .ok sv := by
  simp [ctorView, ctorPtrN, rangeOf]

/-- [string.cons]/9–10 `basic_string(const T& t, size_type pos, size_type n,
const Allocator& a)`: behaves as `basic_string(sv.substr(pos, n), a)`. -/
def ctorViewPosN (sv : List C) (pos n : Nat) : Outcome (List C) := do
  let sub ← View.substr sv pos n
  ctorView sub

/-- [string.cons]/16–17 `basic_string(const charT* s, const Allocator& a)`:
equivalent to `basic_string(s, traits::length(s), a)`. -/
def ctorCStr (t : Traits C) (s : CharPtr C) : Outcome (List C) :=
  match t.length s with
  | some n => ctorPtrN s n
  | none => .undefined

/-- [string.cons]/17: the constructed value is the null-terminated sequence `[s, s + traits::length(s))`. -/
theorem ctorCStr_eq_ntbs (t : Traits C) (s : CharPtr C) : ctorCStr t s = ntbs t s := by
  unfold ctorCStr ntbs
  cases h : t.length s with
  | none => rfl
  | some n =>
    have : n < s.length := by
      unfold Traits.length at h
      exact (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
    simp [ctorPtrN, rangeOf, Nat.le_of_lt this]

/-- [string.cons]/18–19 `basic_string(size_type n, charT c, const Allocator& a)`:
the value consists of `n` copies of `c`. -/
def ctorFill (n : Nat) (c : C) : List C := List.replicate n c

/-- [string.cons]/20–21 `basic_string(InputIterator begin, InputIterator end,
const Allocator& a)`: constructed from the values in `[begin, end)`
([sequence.reqmts]); the range is given by its values. -/
def ctorIter (range : List C) : List C := range

/-- [string.cons]/22 `basic_string(from_range_t, R&& rg, const Allocator&)`:
constructed from the values in the range `rg` ([sequence.reqmts]). -/
def ctorFromRange (rg : List C) : List C := rg

/-- [string.cons]/23 `basic_string(initializer_list<charT> il, const
Allocator& a)`: equivalent to `basic_string(il.begin(), il.end(), a)`. -/
def ctorIl (il : List C) : List C := ctorIter il

/-- [string.cons]/24 `basic_string(const basic_string& str, const Allocator&
alloc)`: the value is that of `str`; the stored allocator is constructed
from `alloc`. -/
def CtorCopyAlloc (I : Impl) (str : Str C A) (alloc : A) (obj : Str C A) : Prop :=
  Constructed I (ctorCopy str.val) alloc obj

/-- [string.cons]/24–25 `basic_string(basic_string&& str, const Allocator&
alloc)`: as the copy form, `str` is left in a valid but unspecified state,
and nothing is thrown if `alloc == str.get_allocator()`. -/
def CtorMoveAlloc (I : Impl) (str : Str C A) (alloc : A) :
    Outcome (Str C A × Str C A) → Prop
  | .ok (obj, str') => Constructed I (ctorCopy str.val) alloc obj ∧ MovedFrom I str'
  | .throws _ => alloc ≠ str.alloc
  | .undefined => False
  | .hardenedViolation => False

/-- [string.cons]/25: with equal allocators the second form does not throw. -/
theorem ctorMoveAlloc_nothrow (I : Impl) (str : Str C A) (o : Outcome (Str C A × Str C A))
    (h : CtorMoveAlloc I str str.alloc o) : o.isThrow = false := by
  cases o with
  | ok p => rfl
  | throws e => exact absurd rfl h
  | undefined => rfl
  | hardenedViolation => rfl

/-! Checks. -/

#guard ctorSubstr "hello world".toList 6 none = .ok "world".toList
#guard ctorSubstr "hello world".toList 6 (some 3) = .ok "wor".toList
#guard ctorSubstr "hello world".toList 6 (some 100) = .ok "world".toList
#guard ctorSubstr "hello".toList 5 none = .ok []
#guard ctorSubstr "hello".toList 6 none = .throws .outOfRange
#guard ctorViewPosN "hello world".toList 0 5 = .ok "hello".toList
#guard ctorViewPosN "hello".toList 9 5 = .throws .outOfRange
#guard ctorPtrN "abc\x00".toList 2 = .ok "ab".toList
#guard ctorPtrN "abc".toList 4 = .undefined
#guard ctorCStr charTraits "abc\x00def".toList = .ok "abc".toList
#guard ctorCStr charTraits "abc".toList = .undefined
#guard ctorFill 3 'x' = "xxx".toList

end CppStd.Strings.Part02

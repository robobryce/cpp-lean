import CppStd.Strings.Part02.Seq

/-!
# [string.cons]/28–36 (assignment operators), [string.op.append],
# [string.append], [string.assign]

Modifiers are functions from the current value `s` of `*this` (and the
arguments) to the outcome carrying the new value; "*Returns:* `*this`" is the
object whose new value is returned.
-/

namespace CppStd.Strings.Part02

variable {C A : Type}

@[simp] theorem rangeOf_self (sv : List C) : rangeOf sv sv.length = .ok sv := by
  simp [rangeOf]

@[simp] theorem rangeOf_dataPtr (t : Traits C) (str : List C) :
    rangeOf (dataPtr t str) str.length = .ok str := by
  simp [rangeOf, dataPtr]

/-- The view `basic_string_view<charT, traits>(s)` of a null-terminated
sequence followed by `.substr(pos, n)`; shared by [string.append]/11,
[string.assign]/12. -/
def cstrSubstr (t : Traits C) (p : CharPtr C) (pos n : Nat) : Outcome (List C) := do
  let v ← ntbs t p
  View.substr v pos n

/-! ## [string.assign] and the assignment operators of [string.cons] -/

/-- [string.cons]/28–29 `operator=(const basic_string& str)`: if `*this` and
`str` are the same object, no effect; otherwise the value of `*this` is
replaced with a copy of `str`. Returns `*this`. -/
def opAssignCopy (s str : List C) (sameObject : Bool) : List C :=
  if sameObject then s else str

/-- [string.cons]/28: in either case the value afterwards is that of `str`
(the same object has the same value). -/
theorem opAssignCopy_eq (s str : List C) (same : Bool) (h : same = true → s = str) :
    opAssignCopy s str same = str := by
  cases same <;> simp_all [opAssignCopy]

/-- [string.cons]/30–31 `operator=(basic_string&& str)`: move assigns as a
sequence container ([sequence.reqmts]: `*this` gets the value `str` had, `str`
is left valid but unspecified), except that iterators, pointers and references
may be invalidated. Relates `str` before, and `*this` and `str` after. -/
def OpAssignMove (I : Impl) (str self' str' : Str C A) : Prop :=
  self'.val = str.val ∧ self'.Valid I ∧ MovedFrom I str'

/-- [string.cons]/30, [string.assign]/2, [string.swap]: the exception
specification `noexcept(allocator_traits<Allocator>::propagate_on_container_
move_assignment::value || allocator_traits<Allocator>::is_always_equal::value)`
(and the analogous one with `propagate_on_container_swap`). -/
def allocNoexcept (propagates isAlwaysEqual : Bool) : Bool := propagates || isAlwaysEqual

/-- [string.assign]/8–10 `assign(const charT* s, size_type n)`:
*Preconditions:* `[s, s + n)` is a valid range; replaces the string
controlled by `*this` with a copy of that range; returns `*this`. -/
def assignPtrN (p : CharPtr C) (n : Nat) : Outcome (List C) := rangeOf p n

/-- [string.assign]/4–5 `assign(const T& t)`: equivalent to
`return assign(sv.data(), sv.size());`. -/
def assignView (sv : List C) : Outcome (List C) := assignPtrN sv sv.length

/-- [string.assign]/5 with /9: the string becomes a copy of the viewed sequence. -/
theorem assignView_eq (sv : List C) : assignView sv = .ok sv := by
  simp [assignView, assignPtrN]

/-- [string.assign]/1 `assign(const basic_string& str)`: equivalent to
`return *this = str;`. -/
def assignStr (s str : List C) (sameObject : Bool) : List C := opAssignCopy s str sameObject

/-- [string.assign]/2 `assign(basic_string&& str)`: equivalent to
`return *this = std::move(str);`. -/
def AssignMove (I : Impl) (str self' str' : Str C A) : Prop := OpAssignMove I str self' str'

/-- [string.assign]/3 `assign(const basic_string& str, size_type pos,
size_type n = npos)`: equivalent to
`return assign(basic_string_view<charT, traits>(str).substr(pos, n));`. -/
def assignStrPosN (str : List C) (pos n : Nat) : Outcome (List C) := do
  let sub ← View.substr str pos n
  assignView sub

/-- [string.assign]/6–7 `assign(const T& t, size_type pos, size_type n = npos)`:
equivalent to `return assign(sv.substr(pos, n));`. -/
def assignViewPosN (sv : List C) (pos n : Nat) : Outcome (List C) := do
  let sub ← View.substr sv pos n
  assignView sub

/-- [string.assign]/11 `assign(const charT* s)`: equivalent to
`return assign(s, traits::length(s));`. -/
def assignCStr (t : Traits C) (p : CharPtr C) : Outcome (List C) :=
  match t.length p with
  | some n => assignPtrN p n
  | none => .undefined

/-- [string.assign]/12 `assign(const charT* s, size_type pos, size_type n)`:
equivalent to `return assign(basic_string_view<charT, traits>(s).substr(pos, n));`. -/
def assignCStrPosN (t : Traits C) (p : CharPtr C) (pos n : Nat) : Outcome (List C) := do
  let sub ← cstrSubstr t p pos n
  assignView sub

/-- [string.assign]/13 `assign(initializer_list<charT> il)`: equivalent to
`return assign(il.data(), il.size());`. -/
def assignIl (il : List C) : Outcome (List C) := assignPtrN il il.length

/-- [string.assign]/14 `assign(size_type n, charT c)`: equivalent to
`clear(); resize(n, c); return *this;`. -/
def assignFill (s : List C) (n : Nat) (c : C) : Outcome (List C) := do
  let s₁ ← clear s
  pure (resize s₁ n c)

/-- [string.assign]/14: the result is `n` copies of `c`. -/
theorem assignFill_eq (s : List C) (n : Nat) (c : C) :
    assignFill s n c = .ok (List.replicate n c) := by
  simp only [assignFill, clear_eq, bind, Outcome.bind, pure, resize]
  cases n <;> simp

/-- [string.assign]/15–16 `assign(InputIterator first, InputIterator last)`:
equivalent to `return assign(basic_string(first, last, get_allocator()));`
(assignment from a distinct temporary). -/
def assignIter (s range : List C) : List C := assignStr s (ctorIter range) false

/-- [string.assign]/17 `assign_range(R&& rg)`: equivalent to
`return assign(basic_string(from_range, std::forward<R>(rg), get_allocator()));`. -/
def assignRange (s rg : List C) : List C := assignStr s (ctorFromRange rg) false

/-- [string.cons]/32–33 `operator=(const T& t)`: equivalent to
`basic_string_view<charT, traits> sv = t; return assign(sv);`. -/
def opAssignView (sv : List C) : Outcome (List C) := assignView sv

/-- [string.cons]/34 `operator=(const charT* s)`: equivalent to
`return *this = basic_string_view<charT, traits>(s);`. -/
def opAssignCStr (t : Traits C) (p : CharPtr C) : Outcome (List C) := do
  let v ← ntbs t p
  opAssignView v

/-- [string.cons]/35 `operator=(charT c)`: equivalent to
`return *this = basic_string_view<charT, traits>(addressof(c), 1);`. -/
def opAssignChar (c : C) : Outcome (List C) := opAssignView [c]

/-- [string.cons]/36 `operator=(initializer_list<charT> il)`: equivalent to
`return *this = basic_string_view<charT, traits>(il.data(), il.size());`. -/
def opAssignIl (il : List C) : Outcome (List C) := opAssignView il

/-- [string.cons]/35: after `*this = c` the string is the single character `c`. -/
theorem opAssignChar_eq (c : C) : opAssignChar c = .ok [c] := by
  simp [opAssignChar, opAssignView, assignView_eq]

#guard assignStrPosN "hello world".toList 6 100 = .ok "world".toList
#guard assignStrPosN "hello".toList 6 1 = .throws .outOfRange
#guard assignCStr charTraits "abc\x00zz".toList = .ok "abc".toList
#guard assignCStrPosN charTraits "abcdef\x00zz".toList 2 3 = .ok "cde".toList
#guard assignFill "abc".toList 2 'z' = .ok "zz".toList
#guard opAssignCStr charTraits "hi\x00".toList = .ok "hi".toList
#guard assignIter "abc".toList "xy".toList = "xy".toList

/-! ## [string.append] -/

/-- [string.append]/7–9 `append(const charT* s, size_type n)`:
*Preconditions:* `[s, s + n)` is a valid range; appends a copy of that range
to the string; returns `*this`. -/
def appendPtrN (s : List C) (p : CharPtr C) (n : Nat) : Outcome (List C) := do
  let r ← rangeOf p n
  pure (s ++ r)

/-- [string.append]/1 `append(const basic_string& str)`: equivalent to
`return append(str.data(), str.size());`. -/
def appendStr (t : Traits C) (s str : List C) : Outcome (List C) :=
  appendPtrN s (dataPtr t str) str.length

/-- [string.append]/3–4 `append(const T& t)`: equivalent to
`return append(sv.data(), sv.size());`. -/
def appendView (s sv : List C) : Outcome (List C) := appendPtrN s sv sv.length

/-- [string.append]/2 `append(const basic_string& str, size_type pos,
size_type n = npos)`: equivalent to
`return append(basic_string_view<charT, traits>(str).substr(pos, n));`. -/
def appendStrPosN (s str : List C) (pos n : Nat) : Outcome (List C) := do
  let sub ← View.substr str pos n
  appendView s sub

/-- [string.append]/5–6 `append(const T& t, size_type pos, size_type n = npos)`:
equivalent to `return append(sv.substr(pos, n));`. -/
def appendViewPosN (s sv : List C) (pos n : Nat) : Outcome (List C) := do
  let sub ← View.substr sv pos n
  appendView s sub

/-- [string.append]/10 `append(const charT* s)`: equivalent to
`return append(s, traits::length(s));`. -/
def appendCStr (t : Traits C) (s : List C) (p : CharPtr C) : Outcome (List C) :=
  match t.length p with
  | some n => appendPtrN s p n
  | none => .undefined

/-- [string.append]/11 `append(const charT* s, size_type pos, size_type n)`:
equivalent to `return append(basic_string_view<charT, traits>(s).substr(pos, n));`. -/
def appendCStrPosN (t : Traits C) (s : List C) (p : CharPtr C) (pos n : Nat) :
    Outcome (List C) := do
  let sub ← cstrSubstr t p pos n
  appendView s sub

/-- [string.append]/12–13 `append(size_type n, charT c)`: appends `n` copies
of `c` to the string; returns `*this`. -/
def appendFill (s : List C) (n : Nat) (c : C) : List C := s ++ List.replicate n c

/-- [string.append]/14–15 `append(InputIterator first, InputIterator last)`:
equivalent to `return append(basic_string(first, last, get_allocator()));`. -/
def appendIter (t : Traits C) (s range : List C) : Outcome (List C) :=
  appendStr t s (ctorIter range)

/-- [string.append]/16 `append_range(R&& rg)`: equivalent to
`return append(basic_string(from_range, std::forward<R>(rg), get_allocator()));`. -/
def appendRange (t : Traits C) (s rg : List C) : Outcome (List C) :=
  appendStr t s (ctorFromRange rg)

/-- [string.append]/17 `append(initializer_list<charT> il)`: equivalent to
`return append(il.data(), il.size());`. -/
def appendIl (s il : List C) : Outcome (List C) := appendPtrN s il il.length

/-- [string.append]/18 `push_back(charT c)`: equivalent to
`append(size_type{1}, c)`. -/
def pushBack (s : List C) (c : C) : List C := appendFill s 1 c

/-- [string.append]/1: appending a string concatenates the values. -/
theorem appendStr_eq (t : Traits C) (s str : List C) : appendStr t s str = .ok (s ++ str) := by
  simp [appendStr, appendPtrN, bind, Outcome.bind, pure]

/-- [string.append]/4 with /8: appending a view concatenates the values. -/
theorem appendView_eq (s sv : List C) : appendView s sv = .ok (s ++ sv) := by
  simp [appendView, appendPtrN, bind, Outcome.bind, pure]

/-- [string.append]/8: the size grows by `n`. -/
theorem appendPtrN_size (s : List C) (p : CharPtr C) (n : Nat) (v : List C)
    (h : appendPtrN s p n = .ok v) : v.length = s.length + n := by
  unfold appendPtrN rangeOf at h
  split at h
  · rename_i hn
    simp [bind, Outcome.bind, pure] at h
    subst h; simp [Nat.min_eq_left hn]
  · cases h

/-- [string.append]/8: the existing characters are kept as a prefix. -/
theorem appendPtrN_prefix (s : List C) (p : CharPtr C) (n : Nat) (v : List C)
    (h : appendPtrN s p n = .ok v) : v.take s.length = s := by
  unfold appendPtrN rangeOf at h
  split at h
  · simp [bind, Outcome.bind, pure] at h
    subst h; simp
  · cases h

/-- [string.append]/18: `push_back(c)` appends the single character `c`. -/
theorem pushBack_eq (s : List C) (c : C) : pushBack s c = s ++ [c] := by
  simp [pushBack, appendFill]

/-- `push_back` then `pop_back` restores the value ([string.append]/18,
[string.erase]/13). -/
theorem popBack_pushBack (s : List C) (c : C) : popBack (pushBack s c) = .ok s := by
  rw [popBack_eq _ (by simp [pushBack_eq])]
  simp [pushBack_eq]

/-! ## [string.op.append] -/

/-- [string.op.append]/1 `operator+=(const basic_string& str)`: equivalent
to `return append(str);`. -/
def opAppendStr (t : Traits C) (s str : List C) : Outcome (List C) := appendStr t s str

/-- [string.op.append]/2–3 `operator+=(const T& t)`: equivalent to
`basic_string_view<charT, traits> sv = t; return append(sv);`. -/
def opAppendView (s sv : List C) : Outcome (List C) := appendView s sv

/-- [string.op.append]/4 `operator+=(const charT* s)`: equivalent to
`return append(s);`. -/
def opAppendCStr (t : Traits C) (s : List C) (p : CharPtr C) : Outcome (List C) :=
  appendCStr t s p

/-- [string.op.append]/5 `operator+=(charT c)`: equivalent to
`return append(size_type{1}, c);`. -/
def opAppendChar (s : List C) (c : C) : List C := appendFill s 1 c

/-- [string.op.append]/6 `operator+=(initializer_list<charT> il)`:
equivalent to `return append(il);`. -/
def opAppendIl (s il : List C) : Outcome (List C) := appendIl s il

/-- [string.op.append]/5 and [string.append]/18 agree. -/
theorem opAppendChar_eq_pushBack (s : List C) (c : C) : opAppendChar s c = pushBack s c := rfl

#guard appendStr charTraits "foo".toList "bar".toList = .ok "foobar".toList
#guard appendStrPosN "foo".toList "hello".toList 1 3 = .ok "fooell".toList
#guard appendStrPosN "foo".toList "hello".toList 6 3 = .throws .outOfRange
#guard appendPtrN "foo".toList "bar".toList 4 = .undefined
#guard appendCStr charTraits "foo".toList "bar\x00baz".toList = .ok "foobar".toList
#guard appendCStrPosN charTraits "foo".toList "bar\x00baz".toList 1 9 = .ok "fooar".toList
#guard appendFill "foo".toList 2 '!' = "foo!!".toList
#guard opAppendChar "foo".toList 'd' = "food".toList
#guard opAppendIl "a".toList "bc".toList = .ok "abc".toList

end CppStd.Strings.Part02

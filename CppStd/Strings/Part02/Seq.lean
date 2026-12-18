import CppStd.Strings.Part02.Cons

/-!
# [string.iterators], [string.capacity], [string.access], [string.erase]

`erase` is placed here because `clear()` ([string.capacity]/19) is specified
in terms of it.
-/

namespace CppStd.Strings.Part02

variable {C A : Type}

/-! ## [string.iterators] -/

/-- [string.iterators]/1 `begin()`/`cbegin()`: an iterator referring to the
first character (distance 0). -/
def begin_ (_s : List C) : Nat := 0

/-- [string.iterators]/2 `end()`/`cend()`: the past-the-end value. -/
def end_ (s : List C) : Nat := s.length

/-- "`p` is a valid iterator on `*this`" ([string.insert]/15). -/
def ValidIter (s : List C) (p : Nat) : Prop := p ≤ s.length

/-- "`p` is a valid dereferenceable iterator on `*this`" ([string.erase]/4). -/
def Dereferenceable (s : List C) (p : Nat) : Prop := p < s.length

/-- [string.iterators]/1 Dereferencing an iterator; undefined unless dereferenceable. -/
def deref (s : List C) (p : Nat) : Outcome C :=
  match s[p]? with
  | some c => .ok c
  | none => .undefined

/-- `reverse_iterator` ([reverse.iterators]): characterised by its `base()`. -/
structure RevIter where
  base : Nat
  deriving Repr, DecidableEq

/-- [reverse.iter.elem]: `*r` is `*prev(r.base())`. -/
def RevIter.deref (s : List C) (r : RevIter) : Outcome C :=
  if r.base = 0 then .undefined else Strings.Part02.deref s (r.base - 1)

/-- [reverse.iter.nav]: `++r` decrements the base. -/
def RevIter.next (r : RevIter) : RevIter := ⟨r.base - 1⟩

/-- [string.iterators]/3 `rbegin()`/`crbegin()`: semantically equivalent to
`reverse_iterator(end())`. -/
def rbegin (s : List C) : RevIter := ⟨end_ s⟩

/-- [string.iterators]/4 `rend()`/`crend()`: semantically equivalent to
`reverse_iterator(begin())`. -/
def rend (s : List C) : RevIter := ⟨begin_ s⟩

/-- [string.iterators]/1: `begin()` refers to the first character. -/
theorem deref_begin (c : C) (s : List C) : deref (c :: s) (begin_ (c :: s)) = .ok c := rfl

/-- [string.iterators]/1–2: the range `[begin(), end())` is empty exactly for
an empty string. -/
theorem begin_eq_end_iff (s : List C) : begin_ s = end_ s ↔ s = [] := by
  cases s <;> simp [begin_, end_]

/-- [string.iterators]/2: `end()` is past the end, hence not dereferenceable. -/
theorem deref_end (s : List C) : deref s (end_ s) = .undefined := by
  simp [deref, end_]

/-- [string.iterators]/3–4: advancing `rbegin()` `size()` times reaches `rend()`. -/
theorem rbegin_iterate (s : List C) : Nat.repeat RevIter.next s.length (rbegin s) = rend s := by
  have : ∀ n (r : RevIter), Nat.repeat RevIter.next n r = ⟨r.base - n⟩ := by
    intro n
    induction n with
    | zero => intro r; rfl
    | succ n ih =>
      intro r
      simp [Nat.repeat, ih, RevIter.next]; omega
  rw [this]; simp [rbegin, rend, begin_, end_]

/-- [string.iterators]/3: `*(rbegin() + k)` is the character at index
`size() - 1 - k`. -/
theorem rbegin_deref (s : List C) (k : Nat) (h : k < s.length) :
    RevIter.deref s ⟨(rbegin s).base - k⟩ = deref s (s.length - 1 - k) := by
  have : s.length - k ≠ 0 := by omega
  simp [RevIter.deref, rbegin, end_, this, Nat.sub_right_comm]

#guard deref "abc".toList (begin_ "abc".toList) = .ok 'a'
#guard RevIter.deref "abc".toList (rbegin "abc".toList) = .ok 'c'
#guard RevIter.deref "abc".toList (rbegin "abc".toList).next.next = .ok 'a'
#guard RevIter.deref "abc".toList (rend "abc".toList) = .undefined

/-! ## [string.erase] -/

/-- [string.erase]/1–3 `erase(size_type pos = 0, size_type n = npos)`: `xlen`
is the smaller of `n` and `size() - pos`; removes
`[begin() + pos, begin() + pos + xlen)`; returns `*this`; throws
`out_of_range` if `pos > size()`. -/
def erase (s : List C) (pos n : Nat) : Outcome (List C) :=
  if pos > s.length then .throws .outOfRange
  else .ok (s.take pos ++ s.drop (pos + min n (s.length - pos)))

/-- [string.erase]/4–7 `iterator erase(const_iterator p)`: *Preconditions:*
`p` is a valid dereferenceable iterator; removes the character referred to by
`p`; returns an iterator to the element that followed `p` (or `end()`), which
is at the same distance `p`. -/
def eraseIt (s : List C) (p : Nat) : Outcome (List C × Nat) :=
  if p < s.length then .ok (s.take p ++ s.drop (p + 1), p) else .undefined

/-- [string.erase]/8–11 `iterator erase(const_iterator first, const_iterator
last)`: *Preconditions:* `first` and `last` are valid iterators and
`[first, last)` is a valid range; removes that range; returns an iterator to
the element `last` pointed to (or `end()`). -/
def eraseRange (s : List C) (first last : Nat) : Outcome (List C × Nat) :=
  if first ≤ last ∧ last ≤ s.length then .ok (s.take first ++ s.drop last, first)
  else .undefined

/-- [string.erase]/12–14 `pop_back()`: *Hardened preconditions:* `empty()` is
`false`; equivalent to `erase(end() - 1)`. -/
def popBack (s : List C) : Outcome (List C) :=
  if s.isEmpty then .hardenedViolation
  else do
    let r ← eraseIt s (end_ s - 1)
    pure r.1

/-- [string.erase]/7 *Throws:* Nothing. -/
theorem eraseIt_nothrow (s : List C) (p : Nat) : (eraseIt s p).isThrow = false := by
  unfold eraseIt; split <;> rfl

/-- [string.erase]/11 *Throws:* Nothing. -/
theorem eraseRange_nothrow (s : List C) (first last : Nat) :
    (eraseRange s first last).isThrow = false := by
  unfold eraseRange; split <;> rfl

/-- [string.erase]/14 *Throws:* Nothing. -/
theorem popBack_nothrow (s : List C) : (popBack s).isThrow = false := by
  unfold popBack
  split
  · rfl
  · have h := eraseIt_nothrow s (end_ s - 1)
    cases he : eraseIt s (end_ s - 1) <;> simp_all [Outcome.isThrow, bind, Outcome.bind, pure]

/-- [string.erase]/3: `erase(pos, n)` throws exactly when `pos > size()`. -/
theorem erase_throws_iff (s : List C) (pos n : Nat) :
    (erase s pos n).isThrow = true ↔ pos > s.length := by
  unfold erase; split <;> simp_all [Outcome.isThrow]

/-- [string.erase]/1: exactly `xlen` characters are removed. -/
theorem erase_size (s : List C) (pos n : Nat) (v : List C) (h : erase s pos n = .ok v) :
    v.length = s.length - min n (s.length - pos) := by
  unfold erase at h
  split at h
  · cases h
  · cases h; simp; omega

/-- [string.erase]/6: the returned iterator is `end()` when no element
followed `p`. -/
theorem eraseIt_last (s : List C) (v : List C) (q : Nat)
    (h : eraseIt s (s.length - 1) = .ok (v, q)) : q = end_ v := by
  unfold eraseIt at h
  split at h
  · cases h; simp [end_]; omega
  · cases h

/-- [string.erase]/10: the returned iterator is valid on the result. -/
theorem eraseRange_iter_valid (s v : List C) (first last q : Nat)
    (h : eraseRange s first last = .ok (v, q)) : ValidIter v q := by
  unfold eraseRange at h
  split at h
  · cases h; simp [ValidIter]; omega
  · cases h

/-- [string.erase]/13 `pop_back()` on a nonempty string removes the last character. -/
theorem popBack_eq (s : List C) (h : s ≠ []) : popBack s = .ok s.dropLast := by
  have hl : 0 < s.length := List.length_pos_iff.mpr h
  have he : s.isEmpty = false := by cases s <;> simp_all
  have hd : s.length - 1 + 1 = s.length := by omega
  have hl' : s.length - 1 < s.length := by omega
  simp [popBack, he, eraseIt, end_, hl', bind, Outcome.bind, pure, hd, List.dropLast_eq_take]

#guard erase "hello world".toList 5 100 = .ok "hello".toList
#guard erase "hello world".toList 0 6 = .ok "world".toList
#guard erase "hello".toList 6 1 = .throws .outOfRange
#guard eraseIt "abc".toList 1 = .ok ("ac".toList, 1)
#guard eraseIt "abc".toList 3 = .undefined
#guard eraseRange "abcdef".toList 1 4 = .ok ("aef".toList, 1)
#guard popBack "abc".toList = .ok "ab".toList
#guard popBack ([] : List Char) = .hardenedViolation

/-! ## [string.capacity] -/

/-- [string.capacity]/1 `size()`/`length()`: the number of char-like objects
currently in the string. -/
def size (s : List C) : Nat := s.length

/-- [string.capacity]/3 `max_size()`: the largest possible number of
char-like objects that can be stored (implementation quantity). -/
def maxSize (I : Impl) : Nat := I.maxSize

/-- [string.capacity]/12 `capacity()`: the size of the allocated storage. -/
def capacity (s : Str C A) : Nat := s.cap

/-- [string.capacity]/2 Members of the range with a state-independent *Complexity:* element. -/
inductive ConstantTimeMember where
  /-- [string.capacity]/2 -/
  | size
  /-- [string.capacity]/4 -/
  | maxSize
  /-- [string.capacity]/13 -/
  | capacity
  /-- [string.access]/4 -/
  | subscript
  /-- [string.swap]/4 -/
  | swap
  /-- [string.accessors]/2 -/
  | data
  deriving Repr, DecidableEq

/-- [string.capacity]/2, /4, /13, [string.access]/4, [string.swap]/4,
[string.accessors]/2: "*Complexity:* Constant time." -/
def ConstantTimeMember.complexity : ConstantTimeMember → Complexity
  | _ => .constantTime

/-- [string.capacity]/5 `resize(size_type n, charT c)`: if `n <= size()`,
erases the last `size() - n` elements; if `n > size()`, appends `n - size()`
copies of `c`. -/
def resize (s : List C) (n : Nat) (c : C) : List C :=
  if n ≤ s.length then s.take n else s ++ List.replicate (n - s.length) c

/-- [string.capacity]/6 `resize(size_type n)`: equivalent to
`resize(n, charT())`. -/
def resizeDefault (t : Traits C) (s : List C) (n : Nat) : List C := resize s n t.null

/-- [string.capacity]/5: after `resize(n, c)`, `size() == n`. -/
theorem resize_size (s : List C) (n : Nat) (c : C) : (resize s n c).length = n := by
  unfold resize; split <;> simp <;> omega

/-- [string.capacity]/5: the first `min(n, size())` characters are kept. -/
theorem resize_prefix (s : List C) (n : Nat) (c : C) :
    (resize s n c).take (min n s.length) = s.take (min n s.length) := by
  unfold resize
  split
  · rename_i h; simp [Nat.min_eq_left h, List.take_take]
  · rename_i h
    have : min n s.length = s.length := by omega
    simp [this]

/-- The result of evaluating *OP* = `std::move(op)(p, m)` in
`resize_and_overwrite` ([string.capacity]/7). -/
structure OpResult (C : Type) where
  /-- Contents of `[p, p + n]` afterwards; `none` is an indeterminate value. -/
  buf : List (Option C)
  /-- `r`, the value of *OP*. -/
  r : Int
  /-- *OP* exited via an exception. -/
  threw : Bool
  /-- *OP* modified `p` or `m`. -/
  modifiedArgs : Bool

/-- [string.capacity]/7: the buffer `p` handed to `op`: `[p, p + n]` is a
valid range, `this->compare(0, k, p, k) == 0` with `k = min(o, n)`,
`o = size()`; the values in `[p + k, p + n]` may be indeterminate (`none`). -/
def RawBuffer (t : Traits C) (s : List C) (n : Nat) (p : List (Option C)) : Prop :=
  p.length = n + 1 ∧
  ∃ q : List C, p.take (min s.length n) = q.map some ∧
    View.compare t (s.take (min s.length n)) q = .eq

/-- [string.capacity]/9 All values determinate. -/
def determinate : List (Option C) → Option (List C)
  | [] => some []
  | some c :: r => (determinate r).map (c :: ·)
  | none :: _ => none

/-- [string.capacity]/8 *Mandates:* *OP* has an integer-like type
([iterator.concept.winc]). -/
def resizeAndOverwrite_mandates (opResultIsIntegerLike : Bool) : Conformance :=
  if opResultIsIntegerLike then .wellFormed else .illFormed

/-- [string.capacity]/9 *Preconditions:* *OP* does not throw or modify `p` or
`m`; `r ≥ 0`; `r ≤ m`; after *OP* there are no indeterminate values in
`[p, p + r)`. -/
def ResizeAndOverwritePre (n : Nat) (res : OpResult C) : Prop :=
  res.threw = false ∧ res.modifiedArgs = false ∧ 0 ≤ res.r ∧ res.r ≤ (n : Int) ∧
  (determinate (res.buf.take res.r.toNat)).isSome = true

/-- [string.capacity]/9: the preconditions on *OP*'s observed result are decidable. -/
instance (n : Nat) (res : OpResult C) : Decidable (ResizeAndOverwritePre n res) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [string.capacity]/7–10 `resize_and_overwrite(n, op)`: evaluates *OP* on
the buffer `p` with `m = n`, then replaces the contents of `*this` with
`[p, p + r)`. Violating the preconditions is undefined behavior. -/
def resizeAndOverwrite (n : Nat) (p : List (Option C))
    (op : List (Option C) → Nat → OpResult C) : Outcome (List C) :=
  let res := op p n
  if ResizeAndOverwritePre n res then
    match determinate (res.buf.take res.r.toNat) with
    | some v => .ok v
    | none => .undefined
  else .undefined

/-- [string.capacity]/9–10: a fully determinate buffer prefix yields as many characters as it has elements. -/
theorem determinate_length : ∀ (l : List (Option C)) (v : List C),
    determinate l = some v → v.length = l.length
  | [], v, h => by cases h; rfl
  | some c :: r, v, h => by
    simp only [determinate] at h
    cases hr : determinate r with
    | none => simp [hr] at h
    | some w =>
      simp [hr] at h; subst h
      simp [determinate_length r w hr]
  | none :: _, v, h => by cases h

/-- [string.capacity]/9–10: the new size is `r`, and `r ≤ n`. -/
theorem resizeAndOverwrite_size (n : Nat) (p : List (Option C))
    (op : List (Option C) → Nat → OpResult C) (v : List C)
    (hb : (op p n).buf.length = n + 1)
    (h : resizeAndOverwrite n p op = .ok v) : (v.length : Int) = (op p n).r ∧ v.length ≤ n := by
  unfold resizeAndOverwrite at h
  simp only at h
  split at h
  · rename_i hpre
    obtain ⟨_, _, h0, hn, _⟩ := hpre
    split at h
    · rename_i w hw
      cases h
      have := determinate_length _ _ hw
      simp at this
      omega
    · cases h
  · cases h

/-- The invalidation part of [string.capacity]/10 and /18: pointers,
references and iterators into the storage are invalidated when the storage
identity changes. -/
def ReferencesInvalidated (s s' : Str C A) : Prop := s.buf ≠ s'.buf

/-- [string.capacity]/14–15 `reserve(size_type res_arg)` as a relation
between the object before the call and the outcome. After the call
`capacity()` is `>= res_arg` if reallocation happens and unchanged otherwise;
reallocation happens iff the current capacity is less than `res_arg`. Throws
`length_error` if `res_arg > max_size()`, or whatever `allocate` throws
(only possible when reallocating). The value is unchanged. -/
def Reserve (I : Impl) (s : Str C A) (resArg : Nat) : Outcome (Str C A) → Prop
  | .ok s' =>
    resArg ≤ I.maxSize ∧ s'.val = s.val ∧ s'.alloc = s.alloc ∧
    (s.cap < resArg ↔ ReferencesInvalidated s s') ∧
    (if s.cap < resArg then resArg ≤ s'.cap else s'.cap = s.cap)
  | .throws .lengthError => resArg > I.maxSize
  | .throws .allocFailure => resArg ≤ I.maxSize ∧ s.cap < resArg
  | .throws .outOfRange => False
  | .undefined => False
  | .hardenedViolation => False

/-- [string.capacity]/14: after a successful `reserve`, `capacity()` is at
least the argument and at least the previous capacity is retained or grown
to the request. -/
theorem reserve_capacity (I : Impl) (s s' : Str C A) (resArg : Nat)
    (h : Reserve I s resArg (.ok s')) : resArg ≤ capacity s' := by
  obtain ⟨_, _, _, _, h5⟩ := h
  unfold capacity
  split at h5 <;> omega

/-- [string.capacity]/14: no reallocation happens when the capacity already
suffices, so references stay valid and the capacity is unchanged. -/
theorem reserve_noop (I : Impl) (s s' : Str C A) (resArg : Nat) (hc : resArg ≤ s.cap)
    (h : Reserve I s resArg (.ok s')) : s'.buf = s.buf ∧ s'.cap = s.cap := by
  obtain ⟨_, _, _, h4, h5⟩ := h
  have hn : ¬ s.cap < resArg := by omega
  simp only [hn, ite_false] at h5
  refine ⟨?_, h5⟩
  have : ¬ ReferencesInvalidated s s' := fun hr => hn (h4.mpr hr)
  unfold ReferencesInvalidated at this
  exact (Classical.not_not.mp this).symm

/-- [string.capacity]/16, /18 `shrink_to_fit()`: a non-binding request to
reduce `capacity()` to `size()`. It does not increase `capacity()`; it may
reduce it only by reallocating, which invalidates references, pointers and
iterators; without reallocation they remain valid. The value is unchanged. -/
def ShrinkToFit (s s' : Str C A) : Prop :=
  s'.val = s.val ∧ s'.alloc = s.alloc ∧ s'.cap ≤ s.cap ∧ s'.val.length ≤ s'.cap ∧
  (s'.cap < s.cap → ReferencesInvalidated s s')

/-- [string.capacity]/17 *Complexity:* if the size is not equal to the old
capacity, linear in the size of the sequence; otherwise constant. -/
def shrinkToFit_complexity (s : Str C A) : Complexity :=
  if s.val.length ≠ s.cap then .linearInSize else .constantTime

/-- [string.capacity]/16: doing nothing is a conforming `shrink_to_fit`
(the request is non-binding). -/
theorem shrinkToFit_noop (s : Str C A) (h : s.val.length ≤ s.cap) : ShrinkToFit s s :=
  ⟨rfl, rfl, Nat.le_refl _, h, fun h => absurd h (Nat.lt_irrefl _)⟩

/-- [string.capacity]/16: honouring the request exactly is conforming when
the storage is reallocated. -/
theorem shrinkToFit_exact (s : Str C A) (b : Nat) (h : s.val.length ≤ s.cap) (hb : s.buf ≠ b) :
    ShrinkToFit s { s with cap := s.val.length, buf := b } :=
  ⟨rfl, rfl, h, Nat.le_refl _, fun _ => hb⟩

/-- [string.capacity]/19 `clear()`: equivalent to `erase(begin(), end())`. -/
def clear (s : List C) : Outcome (List C) := do
  let r ← eraseRange s (begin_ s) (end_ s)
  pure r.1

/-- [string.capacity]/19 `clear()` leaves the string empty and never fails. -/
theorem clear_eq (s : List C) : clear s = .ok [] := by
  simp [clear, eraseRange, begin_, end_, bind, Outcome.bind, pure]

/-- [string.capacity]/20 `empty()`: equivalent to `return size() == 0;`. -/
def empty (s : List C) : Bool := size s == 0

/-- [string.capacity]/20: `empty()` is `true` exactly for the empty string (`size() == 0`). -/
theorem empty_iff (s : List C) : empty s = true ↔ s = [] := by
  cases s <;> simp [empty, size]

#guard resize "hello".toList 2 'x' = "he".toList
#guard resize "he".toList 5 'x' = "hexxx".toList
#guard resizeDefault charTraits "he".toList 3 = "he\x00".toList
#guard resizeAndOverwrite 3 ([some 'a', none, none, none])
    (fun p _m => ⟨p.set 1 (some 'b'), 2, false, false⟩) = .ok "ab".toList
#guard resizeAndOverwrite 3 ([some 'a', none, none, none])
    (fun p _m => ⟨p, 2, false, false⟩) = .undefined
#guard resizeAndOverwrite 3 ([some 'a', none, none, none])
    (fun p _m => ⟨p, 4, false, false⟩) = .undefined
#guard resizeAndOverwrite 3 ([some 'a', none, none, none])
    (fun p _m => ⟨p, -1, false, false⟩) = .undefined

/-! ## [string.access] -/

/-- [string.access]/1–2 `operator[](size_type pos)`: *Hardened
preconditions:* `pos <= size()`; returns `data()[pos]`. -/
def subscript (t : Traits C) (s : List C) (pos : Nat) : Outcome C :=
  match (dataPtr t s)[pos]? with
  | some c => .ok c
  | none => .hardenedViolation

/-- [string.access]/1: the hardened precondition holds iff `pos <= size()`. -/
theorem subscript_ok_iff (t : Traits C) (s : List C) (pos : Nat) :
    (subscript t s pos).isOk = true ↔ pos ≤ size s := by
  unfold subscript size
  cases h : (dataPtr t s)[pos]? with
  | some c =>
    have := (List.getElem?_eq_some_iff.mp h).1
    simp [dataPtr] at this
    simp [Outcome.isOk]; omega
  | none =>
    have := List.getElem?_eq_none_iff.mp h
    simp [dataPtr] at this
    simp [Outcome.isOk]; omega

/-- [string.access]/3 *Throws:* Nothing. -/
theorem subscript_nothrow (t : Traits C) (s : List C) (pos : Nat) :
    (subscript t s pos).isThrow = false := by
  unfold subscript; split <;> rfl

/-- [string.access]/2 with [basic.string.general]: `operator[](size())`
yields `charT()`. -/
theorem subscript_size (t : Traits C) (s : List C) : subscript t s (size s) = .ok t.null := by
  simp [subscript, dataPtr, size]

/-- [string.access]/5–6 `at(size_type pos)`: throws `out_of_range` if
`pos >= size()`; otherwise returns `operator[](pos)`. -/
def at_ (t : Traits C) (s : List C) (pos : Nat) : Outcome C :=
  if pos ≥ size s then .throws .outOfRange else subscript t s pos

/-- [string.access]/7–8 `front()`: *Hardened preconditions:* `empty()` is
`false`; equivalent to `return operator[](0);`. -/
def front (t : Traits C) (s : List C) : Outcome C :=
  if empty s then .hardenedViolation else subscript t s 0

/-- [string.access]/9–10 `back()`: *Hardened preconditions:* `empty()` is
`false`; equivalent to `return operator[](size() - 1);`. -/
def back (t : Traits C) (s : List C) : Outcome C :=
  if empty s then .hardenedViolation else subscript t s (size s - 1)

/-- [string.access]/5–6 `at` either throws `out_of_range` or returns the character at `pos`. -/
theorem at_eq (t : Traits C) (s : List C) (pos : Nat) (h : pos < size s) :
    at_ t s pos = .ok (s[pos]'h) := by
  unfold size at h
  simp [at_, size, Nat.not_le.mpr h, subscript, dataPtr, List.getElem?_append_left h, List.getElem?_eq_getElem h]

/-- [string.access]/7–8: `front()` of a nonempty string is its first character. -/
theorem front_eq (t : Traits C) (c : C) (s : List C) : front t (c :: s) = .ok c := by
  simp [front, empty, size, subscript, dataPtr]

/-- [string.access]/9–10: `back()` of a nonempty string is its last character. -/
theorem back_eq (t : Traits C) (s : List C) (h : s ≠ []) : back t s = .ok (s.getLast h) := by
  have hl : 0 < s.length := List.length_pos_iff.mpr h
  have he : empty s = false := by cases s <;> simp_all [empty, size]
  have hlt : s.length - 1 < s.length := by omega
  simp [back, he, size, subscript, dataPtr, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
    List.getLast_eq_getElem]

#guard subscript charTraits "abc".toList 1 = .ok 'b'
#guard subscript charTraits "abc".toList 3 = .ok '\x00'
#guard subscript charTraits "abc".toList 4 = .hardenedViolation
#guard at_ charTraits "abc".toList 3 = .throws .outOfRange
#guard at_ charTraits "abc".toList 2 = .ok 'c'
#guard front charTraits "abc".toList = .ok 'a'
#guard back charTraits "abc".toList = .ok 'c'
#guard front charTraits [] = .hardenedViolation
#guard (front charTraits []).behavior false = .undefined
#guard (front charTraits []).behavior true = .defined

end CppStd.Strings.Part02

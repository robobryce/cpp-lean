import CppStd.Strings.Part02.Modifiers

/-!
# [string.insert], [string.replace], [string.copy], [string.swap]
-/

namespace CppStd.Strings.Part02

variable {C A : Type}

/-! ## [string.insert] -/

/-- [string.insert]/7–10 `insert(size_type pos, const charT* s, size_type n)`:
*Preconditions:* `[s, s + n)` is a valid range. Inserts a copy of the range
immediately before the character at `pos` if `pos < size()`, or otherwise at
the end; returns `*this`. Throws `out_of_range` if `pos > size()`,
`length_error` if `n > max_size() - size()`. (When both conditions hold the
draft does not order them; `out_of_range` is reported.) -/
def insertPtrN (I : Impl) (s : List C) (pos : Nat) (p : CharPtr C) (n : Nat) :
    Outcome (List C) := do
  let r ← rangeOf p n
  if pos > s.length then .throws .outOfRange
  else if n > I.maxSize - s.length then .throws .lengthError
  else pure (s.take pos ++ r ++ s.drop pos)

/-- [string.insert]/1 `insert(size_type pos, const basic_string& str)`:
equivalent to `return insert(pos, str.data(), str.size());`. -/
def insertStr (I : Impl) (t : Traits C) (s : List C) (pos : Nat) (str : List C) :
    Outcome (List C) :=
  insertPtrN I s pos (dataPtr t str) str.length

/-- [string.insert]/3–4 `insert(size_type pos, const T& t)`: equivalent to
`return insert(pos, sv.data(), sv.size());`. -/
def insertView (I : Impl) (s : List C) (pos : Nat) (sv : List C) : Outcome (List C) :=
  insertPtrN I s pos sv sv.length

/-- [string.insert]/5–6 `insert(size_type pos1, const T& t, size_type pos2,
size_type n = npos)`: equivalent to `return insert(pos1, sv.substr(pos2, n));`. -/
def insertViewPosN (I : Impl) (s : List C) (pos1 : Nat) (sv : List C) (pos2 n : Nat) :
    Outcome (List C) := do
  let sub ← View.substr sv pos2 n
  insertView I s pos1 sub

/-- [string.insert]/2 `insert(size_type pos1, const basic_string& str,
size_type pos2, size_type n = npos)`: equivalent to
`return insert(pos1, basic_string_view<charT, traits>(str), pos2, n);`. -/
def insertStrPosN (I : Impl) (s : List C) (pos1 : Nat) (str : List C) (pos2 n : Nat) :
    Outcome (List C) :=
  insertViewPosN I s pos1 str pos2 n

/-- [string.insert]/11 `insert(size_type pos, const charT* s)`: equivalent
to `return insert(pos, s, traits::length(s));`. -/
def insertCStr (I : Impl) (t : Traits C) (s : List C) (pos : Nat) (p : CharPtr C) :
    Outcome (List C) :=
  match t.length p with
  | some n => insertPtrN I s pos p n
  | none => .undefined

/-- [string.insert]/12–14 `insert(size_type pos, size_type n, charT c)`:
inserts `n` copies of `c` before the character at `pos` if `pos < size()`, or
otherwise at the end; returns `*this`; throws `out_of_range` if
`pos > size()`, `length_error` if `n > max_size() - size()`. -/
def insertFill (I : Impl) (s : List C) (pos n : Nat) (c : C) : Outcome (List C) :=
  if pos > s.length then .throws .outOfRange
  else if n > I.maxSize - s.length then .throws .lengthError
  else .ok (s.take pos ++ List.replicate n c ++ s.drop pos)

/-- [string.insert]/15–17 `iterator insert(const_iterator p, charT c)`:
*Preconditions:* `p` is a valid iterator on `*this`; inserts a copy of `c` at
the position `p`; returns an iterator referring to the inserted character. -/
def insertItChar (s : List C) (p : Nat) (c : C) : Outcome (List C × Nat) :=
  if p ≤ s.length then .ok (s.take p ++ [c] ++ s.drop p, p) else .undefined

/-- [string.insert]/18–20 `iterator insert(const_iterator p, size_type n,
charT c)`: *Preconditions:* `p` is a valid iterator on `*this`; inserts `n`
copies of `c` at the position `p`; returns an iterator to the first inserted
character, or `p` if `n == 0` (both at distance `p`). -/
def insertItFill (s : List C) (p n : Nat) (c : C) : Outcome (List C × Nat) :=
  if p ≤ s.length then .ok (s.take p ++ List.replicate n c ++ s.drop p, p) else .undefined

/-- [string.insert]/21–24 `iterator insert(const_iterator p, InputIterator
first, InputIterator last)`: *Preconditions:* `p` is a valid iterator on
`*this`; equivalent to
`insert(p - begin(), basic_string(first, last, get_allocator()))`; returns an
iterator to the first inserted character, or `p` if `first == last`. -/
def insertItIter (I : Impl) (t : Traits C) (s : List C) (p : Nat) (range : List C) :
    Outcome (List C × Nat) :=
  if p ≤ s.length then do
    let v ← insertStr I t s (p - begin_ s) (ctorIter range)
    pure (v, p)
  else .undefined

/-- [string.insert]/25–27 `iterator insert_range(const_iterator p, R&& rg)`:
*Preconditions:* `p` is a valid iterator on `*this`; equivalent to
`insert(p - begin(), basic_string(from_range, std::forward<R>(rg),
get_allocator()))`; returns an iterator to the first inserted character, or
`p` if `rg` is empty. -/
def insertItRange (I : Impl) (t : Traits C) (s : List C) (p : Nat) (rg : List C) :
    Outcome (List C × Nat) :=
  if p ≤ s.length then do
    let v ← insertStr I t s (p - begin_ s) (ctorFromRange rg)
    pure (v, p)
  else .undefined

/-- [string.insert]/28 `iterator insert(const_iterator p,
initializer_list<charT> il)`: equivalent to
`return insert(p, il.begin(), il.end());`. -/
def insertItIl (I : Impl) (t : Traits C) (s : List C) (p : Nat) (il : List C) :
    Outcome (List C × Nat) :=
  insertItIter I t s p il

/-- [string.insert]/8, /10: on normal return the new value is the old one
with the range spliced in at `pos`, `pos <= size()`, and the new size
`size() + n` does not exceed `max_size()` (given the class invariant
`size() <= max_size()` on entry). -/
theorem insertPtrN_ok (I : Impl) (s : List C) (pos : Nat) (p : CharPtr C) (n : Nat)
    (v : List C) (hs : s.length ≤ I.maxSize) (h : insertPtrN I s pos p n = .ok v) :
    pos ≤ s.length ∧ v = s.take pos ++ p.take n ++ s.drop pos ∧
      v.length = s.length + n ∧ v.length ≤ I.maxSize := by
  unfold insertPtrN rangeOf at h
  split at h
  · rename_i hn
    simp only [bind, Outcome.bind, pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        rename_i h1 h2
        refine ⟨by omega, rfl, ?_, ?_⟩ <;>
          simp only [List.length_append, List.length_take, List.length_drop] <;> omega
  · cases h

/-- [string.insert]/10: `insert(pos, s, n)` throws `out_of_range` when
`pos > size()` (given the precondition). -/
theorem insertPtrN_outOfRange (I : Impl) (s : List C) (pos : Nat) (p : CharPtr C) (n : Nat)
    (hp : n ≤ p.length) (h : pos > s.length) : insertPtrN I s pos p n = .throws .outOfRange := by
  simp [insertPtrN, rangeOf, hp, bind, Outcome.bind, h]

/-- [string.insert]/10: `length_error` when `n > max_size() - size()`. -/
theorem insertPtrN_lengthError (I : Impl) (s : List C) (pos : Nat) (p : CharPtr C) (n : Nat)
    (hp : n ≤ p.length) (hpos : pos ≤ s.length) (h : n > I.maxSize - s.length) :
    insertPtrN I s pos p n = .throws .lengthError := by
  simp [insertPtrN, rangeOf, hp, bind, Outcome.bind, Nat.not_lt.mpr hpos, h]

/-- [string.insert]/17: the returned iterator refers to the inserted
character. -/
theorem insertItChar_deref (s : List C) (p : Nat) (c : C) (v : List C) (q : Nat)
    (h : insertItChar s p c = .ok (v, q)) : deref v q = .ok c := by
  unfold insertItChar at h
  split at h
  · rename_i hp
    cases h
    simp [deref, Nat.min_eq_left hp]
  · cases h

/-- [string.insert]/1 with /8: inserting a string at `pos`. -/
theorem insertStr_eq (I : Impl) (t : Traits C) (s : List C) (pos : Nat) (str : List C)
    (hpos : pos ≤ s.length) (hlen : str.length ≤ I.maxSize - s.length) :
    insertStr I t s pos str = .ok (s.take pos ++ str ++ s.drop pos) := by
  simp [insertStr, insertPtrN, bind, Outcome.bind, pure, Nat.not_lt.mpr hpos, Nat.not_lt.mpr hlen]

#guard insertStr exampleImpl charTraits "held".toList 2 "llo wor".toList = .ok "hello world".toList
#guard insertStr exampleImpl charTraits "abc".toList 3 "d".toList = .ok "abcd".toList
#guard insertStr exampleImpl charTraits "abc".toList 4 "d".toList = .throws .outOfRange
#guard insertFill exampleImpl "abc".toList 1 1000 'x' = .throws .lengthError
#guard insertFill exampleImpl "abc".toList 1 2 'x' = .ok "axxbc".toList
#guard insertStrPosN exampleImpl "abc".toList 1 "hello".toList 1 2 = .ok "aelbc".toList
#guard insertStrPosN exampleImpl "abc".toList 1 "hello".toList 9 2 = .throws .outOfRange
#guard insertCStr exampleImpl charTraits "abc".toList 0 "xy\x00".toList = .ok "xyabc".toList
#guard insertItChar "abc".toList 1 'x' = .ok ("axbc".toList, 1)
#guard insertItChar "abc".toList 4 'x' = .undefined
#guard insertItFill "abc".toList 3 2 'x' = .ok ("abcxx".toList, 3)
#guard insertItIl exampleImpl charTraits "abc".toList 2 "xy".toList = .ok ("abxyc".toList, 2)

/-! ## [string.replace] -/

/-- [string.replace]/7–10 `replace(size_type pos1, size_type n1, const charT*
s, size_type n2)`: *Preconditions:* `[s, s + n2)` is a valid range. `xlen` is
the smaller of `n1` and `size() - pos1`. Throws `out_of_range` if
`pos1 > size()`; if `size() - xlen >= max_size() - n2` throws `length_error`;
otherwise replaces `[begin() + pos1, begin() + pos1 + xlen)` with a copy of
the range; returns `*this`. -/
def replacePtrN (I : Impl) (s : List C) (pos1 n1 : Nat) (p : CharPtr C) (n2 : Nat) :
    Outcome (List C) := do
  let r ← rangeOf p n2
  if pos1 > s.length then .throws .outOfRange
  else
    let xlen := min n1 (s.length - pos1)
    if s.length - xlen ≥ I.maxSize - n2 then .throws .lengthError
    else pure (s.take pos1 ++ r ++ s.drop (pos1 + xlen))

/-- [string.replace]/1 `replace(size_type pos1, size_type n1, const
basic_string& str)`: equivalent to
`return replace(pos1, n1, str.data(), str.size());`. -/
def replaceStr (I : Impl) (t : Traits C) (s : List C) (pos1 n1 : Nat) (str : List C) :
    Outcome (List C) :=
  replacePtrN I s pos1 n1 (dataPtr t str) str.length

/-- [string.replace]/3–4 `replace(size_type pos1, size_type n1, const T& t)`:
equivalent to `return replace(pos1, n1, sv.data(), sv.size());`. -/
def replaceView (I : Impl) (s : List C) (pos1 n1 : Nat) (sv : List C) : Outcome (List C) :=
  replacePtrN I s pos1 n1 sv sv.length

/-- [string.replace]/5–6 `replace(size_type pos1, size_type n1, const T& t,
size_type pos2, size_type n2 = npos)`: equivalent to
`return replace(pos1, n1, sv.substr(pos2, n2));`. -/
def replaceViewPosN (I : Impl) (s : List C) (pos1 n1 : Nat) (sv : List C) (pos2 n2 : Nat) :
    Outcome (List C) := do
  let sub ← View.substr sv pos2 n2
  replaceView I s pos1 n1 sub

/-- [string.replace]/2 `replace(size_type pos1, size_type n1, const
basic_string& str, size_type pos2, size_type n2 = npos)`: equivalent to
`return replace(pos1, n1, basic_string_view<charT, traits>(str).substr(pos2, n2));`. -/
def replaceStrPosN (I : Impl) (s : List C) (pos1 n1 : Nat) (str : List C) (pos2 n2 : Nat) :
    Outcome (List C) := do
  let sub ← View.substr str pos2 n2
  replaceView I s pos1 n1 sub

/-- [string.replace]/11 `replace(size_type pos, size_type n, const charT* s)`:
equivalent to `return replace(pos, n, s, traits::length(s));`. -/
def replaceCStr (I : Impl) (t : Traits C) (s : List C) (pos n : Nat) (p : CharPtr C) :
    Outcome (List C) :=
  match t.length p with
  | some n2 => replacePtrN I s pos n p n2
  | none => .undefined

/-- [string.replace]/12–14 `replace(size_type pos1, size_type n1, size_type
n2, charT c)`: as [string.replace]/8, replacing with `n2` copies of `c`. -/
def replaceFill (I : Impl) (s : List C) (pos1 n1 n2 : Nat) (c : C) : Outcome (List C) :=
  if pos1 > s.length then .throws .outOfRange
  else
    let xlen := min n1 (s.length - pos1)
    if s.length - xlen ≥ I.maxSize - n2 then .throws .lengthError
    else .ok (s.take pos1 ++ List.replicate n2 c ++ s.drop (pos1 + xlen))

/-- [string.replace]/17, /21 *Preconditions:* `[begin(), i1)` and `[i1, i2)`
are valid ranges. -/
def ReplaceItPre (s : List C) (i1 i2 : Nat) : Prop := i1 ≤ i2 ∧ i2 ≤ s.length

/-- [string.replace]/17, /21: the iterator precondition is decidable. -/
instance (s : List C) (i1 i2 : Nat) : Decidable (ReplaceItPre s i1 i2) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [string.replace]/16–18 `replace(const_iterator i1, const_iterator i2,
const T& t)`: equivalent to
`return replace(i1 - begin(), i2 - i1, sv.data(), sv.size());`. -/
def replaceItView (I : Impl) (s : List C) (i1 i2 : Nat) (sv : List C) : Outcome (List C) :=
  if ReplaceItPre s i1 i2 then replacePtrN I s (i1 - begin_ s) (i2 - i1) sv sv.length
  else .undefined

/-- [string.replace]/15 `replace(const_iterator i1, const_iterator i2, const
basic_string& str)`: equivalent to
`return replace(i1, i2, basic_string_view<charT, traits>(str));`. -/
def replaceItStr (I : Impl) (s : List C) (i1 i2 : Nat) (str : List C) : Outcome (List C) :=
  replaceItView I s i1 i2 str

/-- [string.replace]/19 `replace(const_iterator i1, const_iterator i2, const
charT* s, size_type n)`: equivalent to
`return replace(i1, i2, basic_string_view<charT, traits>(s, n));`. -/
def replaceItPtrN (I : Impl) (s : List C) (i1 i2 : Nat) (p : CharPtr C) (n : Nat) :
    Outcome (List C) := do
  let sv ← rangeOf p n
  replaceItView I s i1 i2 sv

/-- [string.replace]/20 `replace(const_iterator i1, const_iterator i2, const
charT* s)`: equivalent to
`return replace(i1, i2, basic_string_view<charT, traits>(s));`. -/
def replaceItCStr (I : Impl) (t : Traits C) (s : List C) (i1 i2 : Nat) (p : CharPtr C) :
    Outcome (List C) := do
  let sv ← ntbs t p
  replaceItView I s i1 i2 sv

/-- [string.replace]/21–22 `replace(const_iterator i1, const_iterator i2,
size_type n, charT c)`: equivalent to
`return replace(i1 - begin(), i2 - i1, n, c);`. -/
def replaceItFill (I : Impl) (s : List C) (i1 i2 n : Nat) (c : C) : Outcome (List C) :=
  if ReplaceItPre s i1 i2 then replaceFill I s (i1 - begin_ s) (i2 - i1) n c else .undefined

/-- [string.replace]/23–24 `replace(const_iterator i1, const_iterator i2,
InputIterator j1, InputIterator j2)`: equivalent to
`return replace(i1, i2, basic_string(j1, j2, get_allocator()));`. -/
def replaceItIter (I : Impl) (s : List C) (i1 i2 : Nat) (range : List C) : Outcome (List C) :=
  replaceItStr I s i1 i2 (ctorIter range)

/-- [string.replace]/25 `replace_with_range(const_iterator i1, const_iterator
i2, R&& rg)`: equivalent to
`return replace(i1, i2, basic_string(from_range, std::forward<R>(rg), get_allocator()));`. -/
def replaceWithRange (I : Impl) (s : List C) (i1 i2 : Nat) (rg : List C) : Outcome (List C) :=
  replaceItStr I s i1 i2 (ctorFromRange rg)

/-- [string.replace]/26 `replace(const_iterator i1, const_iterator i2,
initializer_list<charT> il)`: equivalent to
`return replace(i1, i2, il.data(), il.size());`. -/
def replaceItIl (I : Impl) (s : List C) (i1 i2 : Nat) (il : List C) : Outcome (List C) :=
  replaceItPtrN I s i1 i2 il il.length

/-- [string.replace]/8–10: on normal return `pos1 <= size()`, the value is
the old one with `xlen` characters at `pos1` replaced by the range, the new
size is `size() - xlen + n2`, and it does not exceed `max_size()` (the
`length_error` bullet of /10). -/
theorem replacePtrN_ok (I : Impl) (s : List C) (pos1 n1 : Nat) (p : CharPtr C) (n2 : Nat)
    (v : List C) (h : replacePtrN I s pos1 n1 p n2 = .ok v) :
    pos1 ≤ s.length ∧
      v = s.take pos1 ++ p.take n2 ++ s.drop (pos1 + min n1 (s.length - pos1)) ∧
      v.length = s.length - min n1 (s.length - pos1) + n2 ∧ v.length ≤ I.maxSize := by
  unfold replacePtrN rangeOf at h
  split at h
  · rename_i hn
    simp only [bind, Outcome.bind, pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        have : min n2 p.length = n2 := Nat.min_eq_left hn
        refine ⟨by omega, rfl, ?_, ?_⟩ <;> simp [this] <;> omega
  · cases h

/-- [string.replace]/10: `out_of_range` if `pos1 > size()`. -/
theorem replacePtrN_outOfRange (I : Impl) (s : List C) (pos1 n1 : Nat) (p : CharPtr C)
    (n2 : Nat) (hp : n2 ≤ p.length) (h : pos1 > s.length) :
    replacePtrN I s pos1 n1 p n2 = .throws .outOfRange := by
  simp [replacePtrN, rangeOf, hp, bind, Outcome.bind, h]

/-- [string.replace]/8 vs [string.erase]/1: replacing with an empty range
erases, whenever `replace` does not report `length_error`. -/
theorem replacePtrN_empty_eq_erase (I : Impl) (s : List C) (pos n : Nat) (p : CharPtr C)
    (v : List C) (h : replacePtrN I s pos n p 0 = .ok v) : erase s pos n = .ok v := by
  obtain ⟨hpos, hv, _, _⟩ := replacePtrN_ok I s pos n p 0 v h
  simp [erase, Nat.not_lt.mpr hpos, hv]

/-- [string.replace]/8 vs [string.insert]/8: replacing zero characters
inserts, whenever `replace` returns normally. -/
theorem replacePtrN_zero_eq_insert (I : Impl) (s : List C) (pos : Nat) (p : CharPtr C)
    (n2 : Nat) (v : List C) (h : replacePtrN I s pos 0 p n2 = .ok v) :
    insertPtrN I s pos p n2 = .ok v := by
  obtain ⟨hpos, hv, hl, hm⟩ := replacePtrN_ok I s pos 0 p n2 v h
  have hp : n2 ≤ p.length := by
    unfold replacePtrN rangeOf at h
    split at h
    · assumption
    · cases h
  have hn : ¬ n2 > I.maxSize - s.length := by simp at hl; omega
  simp [insertPtrN, rangeOf, hp, bind, Outcome.bind, pure, Nat.not_lt.mpr hpos, hn, hv]

#guard replaceStr exampleImpl charTraits "hello world".toList 6 5 "there".toList
    = .ok "hello there".toList
#guard replaceStr exampleImpl charTraits "hello".toList 1 100 "i".toList = .ok "hi".toList
#guard replaceStr exampleImpl charTraits "hello".toList 6 1 "i".toList = .throws .outOfRange
#guard replaceFill exampleImpl "hello".toList 1 3 2 'x' = .ok "hxxo".toList
#guard replaceFill exampleImpl "hello".toList 1 3 998 'x' = .throws .lengthError
#guard replaceStrPosN exampleImpl "hello".toList 0 1 "JKLM".toList 1 2 = .ok "KLello".toList
#guard replaceCStr exampleImpl charTraits "hello".toList 4 1 "p!\x00".toList = .ok "hellp!".toList
#guard replaceItView exampleImpl "hello".toList 1 4 "ipp".toList = .ok "hippo".toList
#guard replaceItView exampleImpl "hello".toList 4 1 "ipp".toList = .undefined
#guard replaceItFill exampleImpl "hello".toList 0 5 2 'z' = .ok "zz".toList
#guard replaceItIl exampleImpl "hello".toList 5 5 "!".toList = .ok "hello!".toList
#guard replaceItCStr exampleImpl charTraits "hello".toList 0 1 "J\x00".toList = .ok "Jello".toList

/-! ## [string.copy] -/

/-- [string.copy]/1 `copy(charT* s, size_type n, size_type pos = 0) const`:
equivalent to `return basic_string_view<charT, traits>(*this).copy(s, n, pos);`.
`dest` is the array `s` points to; the result is that array afterwards and the
number of characters copied. -/
def copy (s : List C) (dest : List C) (n pos : Nat) : Outcome (List C × Nat) :=
  View.copy s dest n pos

/-- [string.copy]/1 note: no terminating null object is written — the
destination keeps its length and its contents past `rlen`. -/
theorem copy_ok (s dest : List C) (n pos : Nat) (d : List C) (r : Nat)
    (h : copy s dest n pos = .ok (d, r)) :
    r = min n (s.length - pos) ∧ d.length = dest.length ∧ d.drop r = dest.drop r ∧
      d.take r = (s.drop pos).take r := by
  unfold copy View.copy at h
  split at h
  · cases h
  · simp only at h
    split at h
    · rename_i hpos hr
      cases h
      have hL : (List.take (min n (s.length - pos)) (List.drop pos s)).length
          = min n (s.length - pos) := by
        simp only [List.length_take, List.length_drop]; omega
      refine ⟨rfl, ?_, List.drop_left' hL, List.take_left' hL⟩
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    · cases h

#guard copy "hello".toList "XXXXXXXX".toList 3 1 = .ok ("ellXXXXX".toList, 3)
#guard copy "hello".toList "XXXXXXXX".toList 30 1 = .ok ("elloXXXX".toList, 4)
#guard copy "hello".toList "XX".toList 3 1 = .undefined
#guard copy "hello".toList "XX".toList 3 6 = .throws .outOfRange

/-! ## [string.swap] -/

/-- [string.swap]/1–3 `swap(basic_string& s)`: *Preconditions:*
`allocator_traits<Allocator>::propagate_on_container_swap::value` is `true`
or `get_allocator() == s.get_allocator()` (else undefined behavior).
*Postconditions:* `*this` contains the sequence that was in `s` and `s` the
one that was in `*this`. The allocators are exchanged iff they propagate
([container.reqmts]). -/
def swap [DecidableEq A] (pocs : Bool) (a b : Str C A) : Outcome (Str C A × Str C A) :=
  if pocs || a.alloc == b.alloc then
    .ok ({ b with alloc := if pocs then b.alloc else a.alloc },
         { a with alloc := if pocs then a.alloc else b.alloc })
  else .undefined

/-- [string.swap]/2 *Postconditions*. -/
theorem swap_ensures [DecidableEq A] (pocs : Bool) (a b a' b' : Str C A)
    (h : swap pocs a b = .ok (a', b')) : a'.val = b.val ∧ b'.val = a.val := by
  unfold swap at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- [string.swap]/3 *Throws:* Nothing. -/
theorem swap_nothrow [DecidableEq A] (pocs : Bool) (a b : Str C A) :
    (swap pocs a b).isThrow = false := by
  unfold swap; split <;> rfl

/-- [string.swap]/2 `swap` is an involution on the values, capacities and storage. -/
theorem swap_swap [DecidableEq A] (pocs : Bool) (a b a' b' : Str C A)
    (h : swap pocs a b = .ok (a', b')) : swap pocs a' b' = .ok (a, b) := by
  unfold swap at h ⊢
  split at h
  · rename_i hc
    cases h
    cases pocs
    · have : a.alloc = b.alloc := by simpa using hc
      cases a; cases b; simp_all
    · simp
  · cases h

/-- [string.swap] declaration: `noexcept(propagate_on_container_swap::value ||
is_always_equal::value)`. -/
def swapNoexcept (pocs isAlwaysEqual : Bool) : Bool := allocNoexcept pocs isAlwaysEqual

end CppStd.Strings.Part02

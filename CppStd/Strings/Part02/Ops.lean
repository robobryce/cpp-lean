import CppStd.Strings.Part02.Insert

/-!
# [string.ops]: [string.accessors], [string.find], [string.substr],
# [string.compare], [string.starts.with], [string.ends.with], [string.contains]

[string.ops] itself has no paragraphs; it is the heading for these subclauses.
-/

namespace CppStd.Strings.Part02

variable {C A : Type}

/-! ## [string.accessors] -/

/-- [string.accessors]/1 `c_str()` / `data()`: *Returns:*
`to_address(begin())` — a pointer to the first character of the stored
sequence, which is followed by the terminating `charT()`. -/
def data (t : Traits C) (s : List C) : CharPtr C := dataPtr t s

/-- [string.accessors]/1 `c_str()`: the same pointer as `data()`. -/
def cStr (t : Traits C) (s : List C) : CharPtr C := data t s

/-- [string.accessors]/2 *Complexity:* constant time. -/
theorem data_complexity : ConstantTimeMember.data.complexity = .constantTime := rfl

/-- [string.accessors]/1: `[data(), data() + size())` is a valid range holding
the characters of the string. -/
theorem data_range (t : Traits C) (s : List C) : rangeOf (data t s) s.length = .ok s := by
  simp [data]

/-- [string.accessors]/1: `data() + i == addressof(operator[](i))` for
`i` in `[0, size()]`: both designate the same character. -/
theorem data_subscript (t : Traits C) (s : List C) (i : Nat) (h : i ≤ s.length) :
    ∃ c, (data t s)[i]? = some c ∧ subscript t s i = .ok c := by
  have hi : i < (dataPtr t s).length := by simp [dataPtr]; omega
  exact ⟨(dataPtr t s)[i], by simp [data, List.getElem?_eq_getElem hi],
    by simp [subscript, List.getElem?_eq_getElem hi]⟩

/-- [string.accessors]/3 `operator basic_string_view<charT, traits>()`:
equivalent to `return basic_string_view<charT, traits>(data(), size());`. -/
def toView (t : Traits C) (s : List C) : Outcome (List C) := rangeOf (data t s) s.length

/-- [string.accessors]/3: the view has exactly the string's characters. -/
theorem toView_eq (t : Traits C) (s : List C) : toView t s = .ok s := data_range t s

/-- [string.accessors]/4 `get_allocator()`: a copy of the `Allocator` object
used to construct the string or, if that allocator has been replaced, a copy
of the most recent replacement — the `alloc` component of the object state,
which constructors set and propagating assignment/swap replace. -/
def getAllocator (s : Str C A) : A := s.alloc

/-- [string.accessors]/4 with [string.cons]: after construction with
allocator `a`, `get_allocator()` returns `a`. -/
theorem getAllocator_constructed (I : Impl) (v : List C) (a : A) (obj : Str C A)
    (h : Constructed I v a obj) : getAllocator obj = a :=
  h.alloc_eq

/-- [string.accessors]/4 with [string.swap]: a propagating swap replaces the
allocator, a non-propagating one keeps it. -/
theorem getAllocator_swap [DecidableEq A] (pocs : Bool) (a b a' b' : Str C A)
    (h : swap pocs a b = .ok (a', b')) :
    getAllocator a' = (if pocs then b.alloc else a.alloc) := by
  unfold swap at h
  split at h
  · cases h; rfl
  · cases h

#guard cStr charTraits "ab".toList = ['a', 'b', '\x00']
#guard toView charTraits "ab".toList = .ok "ab".toList

/-! ## [string.find] -/

/-- [string.find]/1: the `basic_string_view` member `G` named by each `F`
([string.view.find]); `none` is the view's `npos`. -/
def Finder.view (f : Finder) (t : Traits C) (s sv : List C) (pos : Nat) : Option Nat :=
  match f with
  | .find => View.find t s sv pos
  | .rfind => View.rfind t s sv pos
  | .findFirstOf => View.findFirstOf t s sv pos
  | .findLastOf => View.findLastOf t s sv pos
  | .findFirstNotOf => View.findFirstNotOf t s sv pos
  | .findLastNotOf => View.findLastNotOf t s sv pos

/-- [string.find] declarations: the default argument for `pos` — `0` for the
forward searches, `npos` for the backward ones. -/
def Finder.defaultPos (I : Impl) : Finder → Nat
  | .find | .findFirstOf | .findFirstNotOf => 0
  | .rfind | .findLastOf | .findLastNotOf => I.npos

/-- [string.find]/3 `F(const T& t, size_type pos)`: equivalent to
`basic_string_view<charT, traits> s = *this, sv = t;
if (auto result = s.G(sv, pos); result == s.npos) return npos; else return result;`. -/
def findView (I : Impl) (f : Finder) (t : Traits C) (s sv : List C) (pos : Nat) : Nat :=
  match f.view t s sv pos with
  | none => I.npos
  | some result => result

/-- [string.find]/1 first bullet, `F(const basic_string& str, size_type pos)
noexcept`: equivalent to `return F(basic_string_view<charT, traits>(str), pos);`. -/
def findStr (I : Impl) (f : Finder) (t : Traits C) (s str : List C) (pos : Nat) : Nat :=
  findView I f t s str pos

/-- [string.find]/1 second bullet, `F(const charT* s, size_type pos)`:
equivalent to `return F(basic_string_view<charT, traits>(s), pos);`. -/
def findCStr (I : Impl) (f : Finder) (t : Traits C) (s : List C) (p : CharPtr C) (pos : Nat) :
    Outcome Nat := do
  let sv ← ntbs t p
  pure (findView I f t s sv pos)

/-- [string.find]/1 third bullet, `F(const charT* s, size_type pos, size_type n)`:
equivalent to `return F(basic_string_view<charT, traits>(s, n), pos);`. -/
def findPtrN (I : Impl) (f : Finder) (t : Traits C) (s : List C) (p : CharPtr C)
    (pos n : Nat) : Outcome Nat := do
  let sv ← rangeOf p n
  pure (findView I f t s sv pos)

/-- [string.find]/1 fourth bullet, `F(charT c, size_type pos) noexcept`:
equivalent to `return F(basic_string_view<charT, traits>(addressof(c), 1), pos);`. -/
def findChar (I : Impl) (f : Finder) (t : Traits C) (s : List C) (c : C) (pos : Nat) : Nat :=
  findView I f t s [c] pos

/-- [string.find]/2 *Constraints* of `F(const T&, size_type)`. -/
theorem findT_constraint (f : Finder) (p : TProfile) :
    (Constrained.findT f).satisfied p = (p.toView && !p.toCharPtr) := rfl

/-- [string.find]/4 *Remarks:* the exception specification is equivalent to
`is_nothrow_convertible_v<const T&, basic_string_view<charT, traits>>`. -/
theorem findT_noexcept (f : Finder) (p : TProfile) :
    (Constrained.findT f).noexceptSpec p = some p.nothrowToView := rfl

/-- [string.find]/3: the result is `npos` exactly when the view search finds
nothing, provided positions in the string are below `npos` (which
`max_size() <= npos` and a successful search position `<= size()` give). -/
theorem findView_eq_npos_iff (I : Impl) (f : Finder) (t : Traits C) (s sv : List C)
    (pos : Nat) (h : ∀ x, f.view t s sv pos = some x → x < I.npos) :
    findView I f t s sv pos = I.npos ↔ f.view t s sv pos = none := by
  unfold findView
  cases hv : f.view t s sv pos with
  | none => simp
  | some x => have := h x hv; simp; omega

/-- [string.find]/1: the `charT` overload agrees with the string overload on
a one-character string. -/
theorem findChar_eq_findStr (I : Impl) (f : Finder) (t : Traits C) (s : List C) (c : C)
    (pos : Nat) : findChar I f t s c pos = findStr I f t s [c] pos := rfl

#guard findStr exampleImpl .find charTraits "hello world".toList "o".toList 0 = 4
#guard findStr exampleImpl .find charTraits "hello world".toList "o".toList 5 = 7
#guard findStr exampleImpl .find charTraits "hello world".toList "xyz".toList 0 = exampleImpl.npos
#guard findStr exampleImpl .find charTraits "hello".toList "".toList 5 = 5
#guard findStr exampleImpl .find charTraits "hello".toList "".toList 6 = exampleImpl.npos
#guard findStr exampleImpl .rfind charTraits "hello world".toList "o".toList
    (Finder.defaultPos exampleImpl .rfind) = 7
#guard findStr exampleImpl .rfind charTraits "hello world".toList "o".toList 6 = 4
#guard findStr exampleImpl .findFirstOf charTraits "hello world".toList "ow".toList 0 = 4
#guard findStr exampleImpl .findLastOf charTraits "hello world".toList "ow".toList
    exampleImpl.npos = 7
#guard findStr exampleImpl .findFirstNotOf charTraits "hello world".toList "hel".toList 0 = 4
#guard findStr exampleImpl .findLastNotOf charTraits "hello world".toList "dl".toList
    exampleImpl.npos = 8
#guard findChar exampleImpl .find charTraits "hello".toList 'l' 0 = 2
#guard findChar exampleImpl .rfind charTraits "hello".toList 'l' exampleImpl.npos = 3
#guard findCStr exampleImpl .find charTraits "hello".toList "lo\x00xx".toList 0 = .ok 3
#guard findCStr exampleImpl .find charTraits "hello".toList "lo".toList 0 = .undefined
#guard findPtrN exampleImpl .find charTraits "hello".toList "lox".toList 0 2 = .ok 3
#guard findPtrN exampleImpl .find charTraits "hello".toList "lox".toList 0 4 = .undefined

/-! ## [string.substr] -/

/-- [string.substr]/1 `substr(size_type pos = 0, size_type n = npos) const &`:
equivalent to `return basic_string(*this, pos, n);`. -/
def substr (s : List C) (pos n : Nat) : Outcome (List C) := ctorSubstr s pos (some n)

/-- [string.substr]/2 `substr(size_type pos = 0, size_type n = npos) &&`:
equivalent to `return basic_string(std::move(*this), pos, n);` — the result is
constructed with a default-constructed allocator `a` and `*this` is left in a
valid but unspecified state. -/
def SubstrMove (I : Impl) (self : Str C A) (pos n : Nat) (a : A) :
    Outcome (Str C A × Str C A) → Prop :=
  CtorSubstrMove I self pos (some n) a

/-- [string.substr]/3 `subview(size_type pos = 0, size_type n = npos) const`:
equivalent to `return basic_string_view<charT, traits>(*this).subview(pos, n);`. -/
def subview (s : List C) (pos n : Nat) : Outcome (List C) := View.substr s pos n

/-- [string.substr]/1: `substr` throws `out_of_range` exactly when
`pos > size()`. -/
theorem substr_throws_iff (s : List C) (pos n : Nat) :
    (substr s pos n).isThrow = true ↔ pos > s.length := ctorSubstr_throws_iff s pos (some n)

/-- [string.substr]/1, /3: `substr` and `subview` denote the same characters. -/
theorem substr_eq_subview (s : List C) (pos n : Nat) : substr s pos n = subview s pos n := by
  unfold substr subview ctorSubstr View.substr
  split
  · rfl
  · congr 2
    simp [ctorSubstrRlen]

/-- [string.substr] default arguments: `substr()` is the whole string. -/
theorem substr_default (I : Impl) (s : List C) (h : s.length ≤ I.npos) :
    substr s 0 I.npos = .ok s := by
  rw [substr_eq_subview]; exact View.substr_all s I.npos h

#guard substr "hello world".toList 6 3 = .ok "wor".toList
#guard substr "hello world".toList 6 exampleImpl.npos = .ok "world".toList
#guard substr "hello".toList 5 1 = .ok []
#guard substr "hello".toList 6 1 = .throws .outOfRange
#guard subview "hello".toList 1 3 = .ok "ell".toList

/-! ## [string.compare] -/

/-- [string.compare]/2 `compare(const T& t)`: equivalent to
`return basic_string_view<charT, traits>(*this).compare(t);`. The sign of the
`int` result is the `Ordering`. -/
def compareView (t : Traits C) (s sv : List C) : Ordering := View.compare t s sv

/-- [string.compare]/5 `compare(size_type pos1, size_type n1, const T& t)`:
equivalent to
`return basic_string_view<charT, traits>(*this).substr(pos1, n1).compare(t);`. -/
def comparePosView (t : Traits C) (s : List C) (pos1 n1 : Nat) (sv : List C) :
    Outcome Ordering := do
  let sub ← View.substr s pos1 n1
  pure (View.compare t sub sv)

/-- [string.compare]/7 `compare(size_type pos1, size_type n1, const T& t,
size_type pos2, size_type n2 = npos)`: equivalent to
`basic_string_view<charT, traits> s = *this, sv = t;
return s.substr(pos1, n1).compare(sv.substr(pos2, n2));`. -/
def comparePosViewPos (t : Traits C) (s : List C) (pos1 n1 : Nat) (sv : List C)
    (pos2 n2 : Nat) : Outcome Ordering := do
  let a ← View.substr s pos1 n1
  let b ← View.substr sv pos2 n2
  pure (View.compare t a b)

/-- [string.compare]/8 `compare(const basic_string& str) noexcept`:
equivalent to `return compare(basic_string_view<charT, traits>(str));`. -/
def compareStr (t : Traits C) (s str : List C) : Ordering := compareView t s str

/-- [string.compare]/9 `compare(size_type pos1, size_type n1, const
basic_string& str)`: equivalent to
`return compare(pos1, n1, basic_string_view<charT, traits>(str));`. -/
def comparePosStr (t : Traits C) (s : List C) (pos1 n1 : Nat) (str : List C) :
    Outcome Ordering :=
  comparePosView t s pos1 n1 str

/-- [string.compare]/10 `compare(size_type pos1, size_type n1, const
basic_string& str, size_type pos2, size_type n2 = npos)`: equivalent to
`return compare(pos1, n1, basic_string_view<charT, traits>(str), pos2, n2);`. -/
def comparePosStrPos (t : Traits C) (s : List C) (pos1 n1 : Nat) (str : List C)
    (pos2 n2 : Nat) : Outcome Ordering :=
  comparePosViewPos t s pos1 n1 str pos2 n2

/-- [string.compare]/11 `compare(const charT* s)`: equivalent to
`return compare(basic_string_view<charT, traits>(s));`. -/
def compareCStr (t : Traits C) (s : List C) (p : CharPtr C) : Outcome Ordering := do
  let sv ← ntbs t p
  pure (compareView t s sv)

/-- [string.compare]/12 `compare(size_type pos, size_type n1, const charT* s)`:
equivalent to `return compare(pos, n1, basic_string_view<charT, traits>(s));`. -/
def comparePosCStr (t : Traits C) (s : List C) (pos n1 : Nat) (p : CharPtr C) :
    Outcome Ordering := do
  let sv ← ntbs t p
  comparePosView t s pos n1 sv

/-- [string.compare]/13 `compare(size_type pos, size_type n1, const charT* s,
size_type n2)`: equivalent to
`return compare(pos, n1, basic_string_view<charT, traits>(s, n2));`. -/
def comparePosPtrN (t : Traits C) (s : List C) (pos n1 : Nat) (p : CharPtr C) (n2 : Nat) :
    Outcome Ordering := do
  let sv ← rangeOf p n2
  comparePosView t s pos n1 sv

/-- [string.compare]/1, /4, /6 *Constraints* of the three `const T&`
overloads. -/
theorem compareT_constraints (p : TProfile) :
    Constrained.compareT.satisfied p = (p.toView && !p.toCharPtr) ∧
    Constrained.comparePosT.satisfied p = (p.toView && !p.toCharPtr) ∧
    Constrained.comparePosTPos.satisfied p = (p.toView && !p.toCharPtr) := ⟨rfl, rfl, rfl⟩

/-- [string.compare]/3 *Remarks:* the exception specification of
`compare(const T&)` is equivalent to
`is_nothrow_convertible_v<const T&, basic_string_view<charT, traits>>`; the
position-taking overloads have none. -/
theorem compareT_noexcept (p : TProfile) :
    Constrained.compareT.noexceptSpec p = some p.nothrowToView ∧
    Constrained.comparePosT.noexceptSpec p = none := ⟨rfl, rfl⟩

/-- [string.compare]/8: a string compares equal to itself (for traits whose
`eq` is reflexive). -/
theorem compareStr_self (t : Traits C) (h : t.EqRefl) (s : List C) : compareStr t s s = .eq :=
  View.compare_self t h s

/-- [string.compare]/5: the position overloads throw `out_of_range` when
`pos1 > size()`. -/
theorem comparePosView_outOfRange (t : Traits C) (s : List C) (pos1 n1 : Nat) (sv : List C)
    (h : pos1 > s.length) : comparePosView t s pos1 n1 sv = .throws .outOfRange := by
  simp [comparePosView, View.substr, h, bind, Outcome.bind]

/-- [string.compare]/5 with /2: comparing the whole string through the
position overload is the plain comparison. -/
theorem comparePosView_whole (t : Traits C) (s sv : List C) (n : Nat) (h : s.length ≤ n) :
    comparePosView t s 0 n sv = .ok (compareView t s sv) := by
  simp [comparePosView, View.substr_all s n h, bind, Outcome.bind, pure, compareView]

#guard compareStr charTraits "abc".toList "abd".toList = .lt
#guard compareStr charTraits "abc".toList "ab".toList = .gt
#guard compareStr charTraits "ab".toList "abc".toList = .lt
#guard compareStr charTraits "abc".toList "abc".toList = .eq
#guard compareStr charTraits "b".toList "abc".toList = .gt
#guard comparePosStr charTraits "hello world".toList 6 5 "world".toList = .ok .eq
#guard comparePosStr charTraits "hello".toList 6 5 "world".toList = .throws .outOfRange
#guard comparePosStrPos charTraits "hello world".toList 0 5 "say hello".toList 4 99 = .ok .eq
#guard comparePosStrPos charTraits "hello world".toList 0 5 "say hello".toList 10 1
    = .throws .outOfRange
#guard compareCStr charTraits "abc".toList "abc\x00def".toList = .ok .eq
#guard compareCStr charTraits "abc".toList "abc".toList = .undefined
#guard comparePosCStr charTraits "xabc".toList 1 3 "abd\x00".toList = .ok .lt
#guard comparePosPtrN charTraits "xabc".toList 1 3 "abcd".toList 3 = .ok .eq
#guard comparePosPtrN charTraits "xabc".toList 1 3 "abcd".toList 5 = .undefined

/-! ## [string.starts.with], [string.ends.with], [string.contains] -/

/-- The three argument forms shared by `starts_with`, `ends_with` and
`contains` ([string.starts.with]/1, [string.ends.with]/1,
[string.contains]/1): `basic_string_view<charT, traits> x`, `charT x`,
`const charT* x`. -/
inductive Needle (C : Type) where
  | view (x : List C)
  | char (x : C)
  | cstr (x : CharPtr C)

/-- The declarations of [string.starts.with], [string.ends.with],
[string.contains]: the `basic_string_view` and `charT` overloads are
`noexcept`, the `const charT*` overload is not. -/
def Needle.isNoexcept : Needle C → Bool
  | .view _ | .char _ => true
  | .cstr _ => false

/-- [string.starts.with]/1 `starts_with(x)`: equivalent to
`return basic_string_view<charT, traits>(data(), size()).starts_with(x);`. -/
def startsWith (t : Traits C) (s : List C) : Needle C → Outcome Bool
  | .view x => do let v ← toView t s; pure (View.startsWith t v x)
  | .char x => do let v ← toView t s; pure (View.startsWithChar t v x)
  | .cstr p => do let v ← toView t s; let x ← ntbs t p; pure (View.startsWith t v x)

/-- [string.ends.with]/1 `ends_with(x)`: equivalent to
`return basic_string_view<charT, traits>(data(), size()).ends_with(x);`. -/
def endsWith (t : Traits C) (s : List C) : Needle C → Outcome Bool
  | .view x => do let v ← toView t s; pure (View.endsWith t v x)
  | .char x => do let v ← toView t s; pure (View.endsWithChar t v x)
  | .cstr p => do let v ← toView t s; let x ← ntbs t p; pure (View.endsWith t v x)

/-- [string.contains]/1 `contains(x)`: equivalent to
`return basic_string_view<charT, traits>(data(), size()).contains(x);`
(for `charT x` the view's `contains` is `find(x) != npos`). -/
def contains (t : Traits C) (s : List C) : Needle C → Outcome Bool
  | .view x => do let v ← toView t s; pure (View.contains t v x)
  | .char x => do let v ← toView t s; pure (View.contains t v [x])
  | .cstr p => do let v ← toView t s; let x ← ntbs t p; pure (View.contains t v x)

/-- [string.starts.with]/1: the `noexcept` overloads never throw (nor have
undefined behavior). -/
theorem startsWith_view_ok (t : Traits C) (s x : List C) :
    startsWith t s (.view x) = .ok (View.startsWith t s x) := by
  simp [startsWith, toView_eq, bind, Outcome.bind, pure]

/-- [string.ends.with]/1: likewise for `ends_with`. -/
theorem endsWith_view_ok (t : Traits C) (s x : List C) :
    endsWith t s (.view x) = .ok (View.endsWith t s x) := by
  simp [endsWith, toView_eq, bind, Outcome.bind, pure]

/-- [string.contains]/1: `contains(x)` is `find(x) != npos`. -/
theorem contains_view_eq_find (t : Traits C) (s x : List C) :
    contains t s (.view x) = .ok (Finder.find.view t s x 0).isSome := by
  simp [contains, toView_eq, bind, Outcome.bind, pure, View.contains, Finder.view]

#guard startsWith charTraits "hello".toList (.view "he".toList) = .ok true
#guard startsWith charTraits "hello".toList (.view "hello!".toList) = .ok false
#guard startsWith charTraits "hello".toList (.view []) = .ok true
#guard startsWith charTraits "hello".toList (.char 'h') = .ok true
#guard startsWith charTraits "".toList (.char 'h') = .ok false
#guard startsWith charTraits "hello".toList (.cstr "hel\x00zz".toList) = .ok true
#guard startsWith charTraits "hello".toList (.cstr "hel".toList) = .undefined
#guard endsWith charTraits "hello".toList (.view "llo".toList) = .ok true
#guard endsWith charTraits "hello".toList (.view "hel".toList) = .ok false
#guard endsWith charTraits "hello".toList (.char 'o') = .ok true
#guard endsWith charTraits "hello".toList (.cstr "lo\x00".toList) = .ok true
#guard contains charTraits "hello".toList (.view "ell".toList) = .ok true
#guard contains charTraits "hello".toList (.view "elo".toList) = .ok false
#guard contains charTraits "hello".toList (.char 'l') = .ok true
#guard contains charTraits "hello".toList (.char 'z') = .ok false
#guard contains charTraits "hello".toList (.cstr "lo\x00".toList) = .ok true

end CppStd.Strings.Part02

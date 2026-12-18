import CppStd.Core

/-!
# [string.cons] – [string.contains]: shared model

Abstract model used by the formalization of the `basic_string` member
specifications (source/strings.tex, lines 2448–4726).

* The *value* of a string is a `List C` of char-like objects.
* A `const charT*` argument is modelled by the list of objects readable from
  the pointer onwards (`CharPtr`).
* An iterator is modelled by its distance from `begin()` (a `Nat`).
* A call produces an `Outcome`: a normal result, an exception, undefined
  behavior (violated precondition) or a violated hardened precondition.
* What the range borrows from [char.traits.require], [string.view.ops] and
  [string.view.find] is given minimal local definitions.
-/

namespace CppStd.Strings.Part02

/-! ## Outcomes of a library call -/

/-- The exceptions named by *Throws:* elements in [string.cons]–[string.contains]:
`out_of_range`, `length_error`, and whatever
`allocator_traits<Allocator>::allocate` throws ([string.insert]/10,
[string.replace]/10, [string.capacity]/15). -/
inductive Exn where
  | outOfRange
  | lengthError
  | allocFailure
  deriving Repr, DecidableEq, Inhabited

/-- Result of evaluating a library call ([structure.specifications]/3):
normal completion, exit via an exception (*Throws:*), undefined behavior
(violated *Preconditions:*), or a violated *Hardened preconditions:* element. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  | throws (e : Exn)
  | undefined
  | hardenedViolation
  deriving Repr, DecidableEq, Inhabited

namespace Outcome

/-- Sequencing: used to state "*Effects:* Equivalent to: ..." elements
([structure.specifications]/4). -/
def bind {α β : Type} : Outcome α → (α → Outcome β) → Outcome β
  | ok a, f => f a
  | throws e, _ => throws e
  | undefined, _ => undefined
  | hardenedViolation, _ => hardenedViolation

/-- Sequencing of calls in the "Equivalent to" code blocks of [string.cons]–[string.contains]: the first non-normal outcome propagates. -/
instance : Monad Outcome where
  pure := ok
  bind := bind

/-- [structure.specifications]/3.4–3.5: classification of an outcome. A
violated hardened precondition is a contract violation (defined) in a hardened
implementation and undefined behavior otherwise. -/
def behavior {α : Type} (hardenedImpl : Bool) : Outcome α → BehaviorClass
  | ok _ => .defined
  | throws _ => .defined
  | undefined => .undefined
  | hardenedViolation => if hardenedImpl then .defined else .undefined

/-- [string.cons]–[string.contains] *Throws:* The call exits via an exception. -/
def isThrow {α : Type} : Outcome α → Bool
  | throws _ => true
  | _ => false

/-- [string.cons]–[string.contains] *Returns:* The call returns normally. -/
def isOk {α : Type} : Outcome α → Bool
  | ok _ => true
  | _ => false

/-- Conformance of an observed outcome `actual` to the outcome `spec` computed
by the model. Undefined behavior permits anything; a member whose *Throws:*
element lists "any exceptions thrown by `allocator_traits<Allocator>::allocate`"
(`mayAllocate`) may additionally exit with that exception
([string.insert]/10, [string.replace]/10, [string.capacity]/15). -/
def Conforms {α : Type} (hardenedImpl mayAllocate : Bool) (spec actual : Outcome α) : Prop :=
  match spec with
  | undefined => True
  | hardenedViolation => hardenedImpl = true → actual = hardenedViolation
  | s => actual = s ∨ (mayAllocate = true ∧ actual = throws .allocFailure)

/-- [string.cons]–[string.contains]: every specified outcome conforms to itself. -/
theorem conforms_refl {α : Type} (h m : Bool) (o : Outcome α) : Conforms h m o o := by
  cases o <;> simp [Conforms]

end Outcome

/-! ## Character traits ([char.traits.require]) -/

/-- The part of the character traits requirements ([char.traits.require],
Table [tab:char.traits.req]) that the members in this range use: `eq`, `lt`
and the value `charT()`. -/
structure Traits (C : Type) where
  eq : C → C → Bool
  lt : C → C → Bool
  /-- `charT()`, the terminating null character. -/
  null : C

namespace Traits
variable {C : Type}

/-- [char.traits.require] `X::compare(p, q, n)` on two sequences of the same
length `n`: `.eq` if all are `eq`; else the sign given by `lt` at the first
position that differs. Only the sign is specified, so the result is an
`Ordering`. -/
def compare (t : Traits C) : List C → List C → Ordering
  | a :: as, b :: bs => if t.eq a b then compare t as bs else if t.lt a b then .lt else .gt
  | _, _ => .eq

/-- [char.traits.require] `traits::compare(p, q, n)`. -/
def compareN (t : Traits C) (n : Nat) (p q : List C) : Ordering :=
  t.compare (p.take n) (q.take n)

/-- [char.traits.require] `X::length(p)`: the smallest `i` such that
`eq(p[i], charT())`; `none` when no terminator is readable (precondition
violated). -/
def length (t : Traits C) (p : List C) : Option Nat :=
  p.findIdx? (fun c => t.eq c t.null)

/-- `eq` is reflexive (it is an equivalence by [char.traits.require]). -/
def EqRefl (t : Traits C) : Prop := ∀ c, t.eq c c = true

/-- [char.traits.require], used by [string.compare]: comparing a sequence with itself yields zero when `eq` is reflexive. -/
theorem compare_self (t : Traits C) (h : t.EqRefl) (l : List C) : t.compare l l = .eq := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [compare, h a, ih]

end Traits

/-- `char_traits<char>` restricted to the operations used ([char.traits.specializations.char]). -/
def charTraits : Traits Char := ⟨fun a b => a == b, fun a b => decide (a < b), '\x00'⟩

/-! ## Implementation quantities -/

/-- Implementation-defined quantities of `basic_string` used in this range:
the width of `size_type` (so that `npos`, [basic.string.general], is
`size_type(-1)`) and `max_size()` ([string.capacity]/3). -/
structure Impl where
  /-- Width in bits of `size_type`. -/
  sizeWidth : Nat
  /-- [string.capacity]/3: the largest possible number of char-like objects
  that can be stored in a `basic_string`. -/
  maxSize : Nat
  /-- `max_size()` has type `size_type`. -/
  maxSize_le : maxSize ≤ 2 ^ sizeWidth - 1

/-- `npos`: `size_type(-1)` ([basic.string.general]). -/
def Impl.npos (I : Impl) : Nat := 2 ^ I.sizeWidth - 1

/-- [string.capacity]/3 A small implementation used for checks. -/
def exampleImpl : Impl := ⟨16, 1000, by decide⟩

/-! ## Pointers and ranges -/

/-- [string.cons]/13 A `const charT*` argument: the objects readable from the pointer on. -/
abbrev CharPtr (C : Type) := List C

variable {C : Type}

/-- "`[s, s + n)` is a valid range" ([iterator.requirements.general]); the
range is returned, a violated precondition is undefined behavior. -/
def rangeOf (s : CharPtr C) (n : Nat) : Outcome (List C) :=
  if n ≤ s.length then .ok (s.take n) else .undefined

/-- The range `[s, s + traits::length(s))` for a pointer to a
null-terminated sequence; undefined when there is no terminator
([char.traits.require]). -/
def ntbs (t : Traits C) (s : CharPtr C) : Outcome (List C) :=
  match t.length s with
  | some n => .ok (s.take n)
  | none => .undefined

/-- [string.accessors]/1 with [basic.string.general]: what `data()`/`c_str()`
point to — the characters followed by `charT()`. -/
def dataPtr (t : Traits C) (s : List C) : CharPtr C := s ++ [t.null]

/-! ## Bounded search -/

/-- [string.view.find] The lowest `x` in `[lo, lo + n)` with `p x`. -/
def least (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | lo, n + 1 => if p lo then some lo else least p (lo + 1) n

/-- [string.view.find] The highest `x` in `[0, n)` with `p x`. -/
def greatest (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => if p n then some n else greatest p n

/-- [string.view.find], used by [string.find]/3: `least` returns a position in range satisfying `p`, and no smaller one does ("lowest position"). -/
theorem least_some {p : Nat → Bool} : ∀ {n lo x}, least p lo n = some x →
    lo ≤ x ∧ x < lo + n ∧ p x = true ∧ ∀ y, lo ≤ y → y < x → p y = false := by
  intro n
  induction n with
  | zero => intro lo x h; simp [least] at h
  | succ n ih =>
    intro lo x h
    simp only [least] at h
    split at h
    · rename_i hp
      cases h
      exact ⟨Nat.le_refl _, by omega, hp, fun y h1 h2 => by omega⟩
    · rename_i hp
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨by omega, by omega, h3, ?_⟩
      intro y hy hyx
      by_cases hy' : y = lo
      · subst hy'; simpa using hp
      · exact h4 y (by omega) hyx

/-- [string.view.find], used by [string.find]/3: `least` fails only if no position in range satisfies `p`. -/
theorem least_none {p : Nat → Bool} : ∀ {n lo}, least p lo n = none →
    ∀ y, lo ≤ y → y < lo + n → p y = false := by
  intro n
  induction n with
  | zero => intro lo _ y h1 h2; omega
  | succ n ih =>
    intro lo h y h1 h2
    simp only [least] at h
    split at h
    · cases h
    · rename_i hp
      by_cases hy' : y = lo
      · subst hy'; simpa using hp
      · exact ih h y (by omega) (by omega)

/-- [string.view.find], used by [string.find]/3: `greatest` returns a position below the bound satisfying `p`, and no larger one does ("highest position"). -/
theorem greatest_some {p : Nat → Bool} : ∀ {n x}, greatest p n = some x →
    x < n ∧ p x = true ∧ ∀ y, x < y → y < n → p y = false := by
  intro n
  induction n with
  | zero => intro x h; simp [greatest] at h
  | succ n ih =>
    intro x h
    simp only [greatest] at h
    split at h
    · rename_i hp
      cases h
      exact ⟨by omega, hp, fun y h1 h2 => by omega⟩
    · rename_i hp
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, h2, ?_⟩
      intro y hy hyn
      by_cases hy' : y = n
      · subst hy'; simpa using hp
      · exact h3 y hy (by omega)

/-- [string.view.find], used by [string.find]/3: `greatest` fails only if no position below the bound satisfies `p`. -/
theorem greatest_none {p : Nat → Bool} : ∀ {n}, greatest p n = none →
    ∀ y, y < n → p y = false := by
  intro n
  induction n with
  | zero => intro _ y h; omega
  | succ n ih =>
    intro h y hy
    simp only [greatest] at h
    split at h
    · cases h
    · rename_i hp
      by_cases hy' : y = n
      · subst hy'; simpa using hp
      · exact ih h y (by omega)

/-! ## `basic_string_view` operations used by the range -/

namespace View

/-- [string.view.ops]/5–8 `substr(pos, n)` / `subview(pos, n)`: `rlen` is the
smaller of `n` and `size() - pos`; throws `out_of_range` if `pos > size()`. -/
def substr (s : List C) (pos n : Nat) : Outcome (List C) :=
  if pos > s.length then .throws .outOfRange
  else .ok ((s.drop pos).take (min n (s.length - pos)))

/-- [string.view.ops] Table [tab:string.view.compare]: (relation of `size()` to `str.size()`,
sign of the return value). -/
def compareTable : List (Ordering × Ordering) :=
  [(.lt, .lt), (.eq, .eq), (.gt, .gt)]

/-- [string.view.ops]/9–12 `compare(str)`: the nonzero result of
`traits::compare(data(), str.data(), rlen)` with `rlen = min(size(),
str.size())`, otherwise the entry of Table [tab:string.view.compare]. -/
def compare (t : Traits C) (s str : List C) : Ordering :=
  match t.compareN (min s.length str.length) s str with
  | .eq => (compareTable.lookup (Ord.compare s.length str.length)).getD .eq
  | r => r

/-- [string.view.comparison] `operator==`: `compare` yields zero. -/
def beq (t : Traits C) (a b : List C) : Bool := compare t a b == .eq

/-- [string.view.ops]/1–5 `copy(s, n, pos)`: `rlen = min(n, size() - pos)`;
throws `out_of_range` if `pos > size()`; requires `[s, s + rlen)` valid;
`traits::copy(s, data() + pos, rlen)`; returns `rlen`. The first component is
the destination array afterwards. -/
def copy (s : List C) (dest : List C) (n pos : Nat) : Outcome (List C × Nat) :=
  if pos > s.length then .throws .outOfRange
  else
    let rlen := min n (s.length - pos)
    if rlen ≤ dest.length then .ok ((s.drop pos).take rlen ++ dest.drop rlen, rlen)
    else .undefined

/-- [string.view.ops] `starts_with(basic_string_view x)`:
`basic_string_view(data(), rlen) == x` with `rlen = min(size(), x.size())`. -/
def startsWith (t : Traits C) (s x : List C) : Bool :=
  beq t (s.take (min s.length x.length)) x

/-- [string.view.ops] `starts_with(charT x)`: `!empty() && traits::eq(front(), x)`. -/
def startsWithChar (t : Traits C) (s : List C) (x : C) : Bool :=
  match s.head? with
  | some a => t.eq a x
  | none => false

/-- [string.view.ops] `ends_with(basic_string_view x)`:
`basic_string_view(data() + (size() - rlen), rlen) == x`. -/
def endsWith (t : Traits C) (s x : List C) : Bool :=
  let rlen := min s.length x.length
  beq t ((s.drop (s.length - rlen)).take rlen) x

/-- [string.view.ops] `ends_with(charT x)`: `!empty() && traits::eq(back(), x)`. -/
def endsWithChar (t : Traits C) (s : List C) (x : C) : Bool :=
  match s.getLast? with
  | some a => t.eq a x
  | none => false

/-- [string.view.find]/3 conditions 2 and 3 for `find`/`rfind`:
`xpos + str.size() <= size()` and `traits::eq(data_[xpos + I], str[I])` for
all elements `I` of `str`. -/
def matchAt (t : Traits C) (s str : List C) (xpos : Nat) : Bool :=
  decide (xpos + str.length ≤ s.length) &&
  (List.range str.length).all fun i =>
    match s[xpos + i]?, str[i]? with
    | some a, some b => t.eq a b
    | _, _ => false

/-- [string.view.find]/3–5 `find(str, pos)`: the lowest `xpos` with
`pos <= xpos` and `matchAt`; `none` stands for `npos`. -/
def find (t : Traits C) (s str : List C) (pos : Nat) : Option Nat :=
  least (matchAt t s str) pos (s.length + 1 - pos)

/-- [string.view.find]/6–8 `rfind(str, pos)`: the highest `xpos` with
`xpos <= pos` and `matchAt`. -/
def rfind (t : Traits C) (s str : List C) (pos : Nat) : Option Nat :=
  greatest (matchAt t s str) (min pos s.length + 1)

/-- [string.view.find] `xpos < size()` and the character at `xpos` satisfies `q`. -/
def charAt (q : C → Bool) (s : List C) (xpos : Nat) : Bool :=
  match s[xpos]? with
  | some a => q a
  | none => false

/-- Lowest `xpos` with `pos <= xpos`, `xpos < size()`, `q (data_[xpos])`. -/
def firstPos (q : C → Bool) (s : List C) (pos : Nat) : Option Nat :=
  least (charAt q s) pos (s.length - pos)

/-- Highest `xpos` with `xpos <= pos`, `xpos < size()`, `q (data_[xpos])`. -/
def lastPos (q : C → Bool) (s : List C) (pos : Nat) : Option Nat :=
  greatest (charAt q s) (min pos s.length + 1)

/-- "`traits::eq(data_[xpos], str[I])` for some element `I` of `str`". -/
def oneOf (t : Traits C) (str : List C) (a : C) : Bool := str.any (t.eq a)

/-- [string.view.find]/9–11 `find_first_of(str, pos)`. -/
def findFirstOf (t : Traits C) (s str : List C) (pos : Nat) : Option Nat :=
  firstPos (oneOf t str) s pos

/-- [string.view.find]/12–14 `find_last_of(str, pos)`. -/
def findLastOf (t : Traits C) (s str : List C) (pos : Nat) : Option Nat :=
  lastPos (oneOf t str) s pos

/-- [string.view.find]/15–17 `find_first_not_of(str, pos)`: `eq` holds for
no element of `str`. -/
def findFirstNotOf (t : Traits C) (s str : List C) (pos : Nat) : Option Nat :=
  firstPos (fun a => !oneOf t str a) s pos

/-- [string.view.find]/18–20 `find_last_not_of(str, pos)`. -/
def findLastNotOf (t : Traits C) (s str : List C) (pos : Nat) : Option Nat :=
  lastPos (fun a => !oneOf t str a) s pos

/-- [string.view.ops] `contains(x)`: `find(x) != npos`. -/
def contains (t : Traits C) (s x : List C) : Bool := (find t s x 0).isSome

/-! ### The search functions meet their specifications -/

/-- [string.view.find]/3, used by [string.find]/3: a match at `x` satisfies `x + str.size() <= size()`. -/
theorem matchAt_bound {t : Traits C} {s str : List C} {x : Nat}
    (h : matchAt t s str x = true) : x + str.length ≤ s.length := by
  simp [matchAt] at h; exact h.1

/-- [string.view.find]/3: a found `xpos` satisfies the conditions and is the
lowest such position. -/
theorem find_some {t : Traits C} {s str : List C} {pos x : Nat}
    (h : find t s str pos = some x) :
    pos ≤ x ∧ matchAt t s str x = true ∧
      ∀ y, pos ≤ y → y < x → matchAt t s str y = false := by
  obtain ⟨h1, _, h3, h4⟩ := least_some h
  exact ⟨h1, h3, h4⟩

/-- [string.view.find]/5: `npos` is returned only if no position qualifies. -/
theorem find_none {t : Traits C} {s str : List C} {pos : Nat}
    (h : find t s str pos = none) : ∀ y, pos ≤ y → matchAt t s str y = false := by
  intro y hy
  by_cases hb : y < pos + (s.length + 1 - pos)
  · exact least_none h y hy hb
  · cases hm : matchAt t s str y with
    | false => rfl
    | true => have := matchAt_bound hm; omega

/-- [string.view.find]/6: a found `xpos` is the highest qualifying one. -/
theorem rfind_some {t : Traits C} {s str : List C} {pos x : Nat}
    (h : rfind t s str pos = some x) :
    x ≤ pos ∧ matchAt t s str x = true ∧
      ∀ y, x < y → y ≤ pos → matchAt t s str y = false := by
  obtain ⟨h1, h2, h3⟩ := greatest_some h
  refine ⟨by omega, h2, ?_⟩
  intro y hxy hy
  by_cases hb : y < min pos s.length + 1
  · exact h3 y hxy hb
  · cases hm : matchAt t s str y with
    | false => rfl
    | true => have := matchAt_bound hm; omega

/-- [string.view.find]/8. -/
theorem rfind_none {t : Traits C} {s str : List C} {pos : Nat}
    (h : rfind t s str pos = none) : ∀ y, y ≤ pos → matchAt t s str y = false := by
  intro y hy
  by_cases hb : y < min pos s.length + 1
  · exact greatest_none h y hb
  · cases hm : matchAt t s str y with
    | false => rfl
    | true => have := matchAt_bound hm; omega

/-- [string.view.find], used by [string.find]/3: a matching character position satisfies `xpos < size()`. -/
theorem charAt_bound {q : C → Bool} {s : List C} {x : Nat}
    (h : charAt q s x = true) : x < s.length := by
  unfold charAt at h
  split at h
  · rename_i a ha
    exact (List.getElem?_eq_some_iff.mp ha).1
  · cases h

/-- [string.view.find]/9, /15: lowest qualifying position. -/
theorem firstPos_some {q : C → Bool} {s : List C} {pos x : Nat}
    (h : firstPos q s pos = some x) :
    pos ≤ x ∧ x < s.length ∧ charAt q s x = true ∧
      ∀ y, pos ≤ y → y < x → charAt q s y = false := by
  obtain ⟨h1, _, h3, h4⟩ := least_some h
  exact ⟨h1, charAt_bound h3, h3, h4⟩

/-- [string.view.find], used by [string.find]/3: `npos` is returned only if no position at or after `pos` matches. -/
theorem firstPos_none {q : C → Bool} {s : List C} {pos : Nat}
    (h : firstPos q s pos = none) : ∀ y, pos ≤ y → charAt q s y = false := by
  intro y hy
  by_cases hb : y < pos + (s.length - pos)
  · exact least_none h y hy hb
  · cases hm : charAt q s y with
    | false => rfl
    | true => have := charAt_bound hm; omega

/-- [string.view.find]/12, /18: highest qualifying position. -/
theorem lastPos_some {q : C → Bool} {s : List C} {pos x : Nat}
    (h : lastPos q s pos = some x) :
    x ≤ pos ∧ x < s.length ∧ charAt q s x = true ∧
      ∀ y, x < y → y ≤ pos → charAt q s y = false := by
  obtain ⟨h1, h2, h3⟩ := greatest_some h
  refine ⟨by omega, charAt_bound h2, h2, ?_⟩
  intro y hxy hy
  by_cases hb : y < min pos s.length + 1
  · exact h3 y hxy hb
  · cases hm : charAt q s y with
    | false => rfl
    | true => have := charAt_bound hm; omega

/-- [string.view.find], used by [string.find]/3: `npos` is returned only if no position at or before `pos` matches. -/
theorem lastPos_none {q : C → Bool} {s : List C} {pos : Nat}
    (h : lastPos q s pos = none) : ∀ y, y ≤ pos → charAt q s y = false := by
  intro y hy
  by_cases hb : y < min pos s.length + 1
  · exact greatest_none h y hb
  · cases hm : charAt q s y with
    | false => rfl
    | true => have := charAt_bound hm; omega

/-- [string.view.ops] `substr(0, n)` with `n >= size()` (in particular `npos`) is the whole view. -/
theorem substr_all (s : List C) (n : Nat) (h : s.length ≤ n) : substr s 0 n = .ok s := by
  simp [substr, Nat.min_eq_right h]

/-- [string.view.ops] A view compares equal to itself. -/
theorem compare_self (t : Traits C) (h : t.EqRefl) (s : List C) : compare t s s = .eq := by
  simp [compare, Traits.compareN, Traits.compare_self t h, compareTable, List.lookup]

end View

/-! ## Finders ([string.find]/1) -/

/-- [string.find]/1: "Let *F* be one of `find`, `rfind`, `find_first_of`,
`find_last_of`, `find_first_not_of`, and `find_last_not_of`." -/
inductive Finder where
  | find | rfind | findFirstOf | findLastOf | findFirstNotOf | findLastNotOf
  deriving Repr, DecidableEq, Inhabited

/-! ## Constraints on templates -/

/-- [string.cons]/9, /11 The facts about template arguments that the *Constraints:* elements of
the range test. -/
structure TProfile where
  /-- `is_convertible_v<const T&, basic_string_view<charT, traits>>`. -/
  toView : Bool
  /-- `is_convertible_v<const T&, const charT*>`. -/
  toCharPtr : Bool
  /-- `is_nothrow_convertible_v<const T&, basic_string_view<charT, traits>>`. -/
  nothrowToView : Bool
  /-- `InputIterator` qualifies as an input iterator ([container.reqmts]). -/
  inputIterator : Bool
  /-- `Allocator` qualifies as an allocator ([container.reqmts]). -/
  allocator : Bool
  deriving Repr, DecidableEq

/-- The shared constraint "`is_convertible_v<const T&, basic_string_view<charT,
traits>>` is `true` and `is_convertible_v<const T&, const charT*>` is `false`"
([string.cons]/11, /32, [string.op.append]/2, [string.append]/3, /5,
[string.assign]/4, /6, [string.insert]/3, /5, [string.replace]/3, /5, /16,
[string.find]/2, [string.compare]/1, /4, /6). -/
def TProfile.viewLike (p : TProfile) : Bool := p.toView && !p.toCharPtr

/-- [string.cons]–[string.compare] Every function template and deduction guide in the range that has a
*Constraints:* element. -/
inductive Constrained where
  /-- [string.cons]/9 `basic_string(const T&, size_type, size_type, const Allocator&)`. -/
  | ctorViewPosN
  /-- [string.cons]/11 `explicit basic_string(const T&, const Allocator&)`. -/
  | ctorView
  /-- [string.cons]/16 `basic_string(const charT*, const Allocator&)`. -/
  | ctorCStr
  /-- [string.cons]/18 `basic_string(size_type, charT, const Allocator&)`. -/
  | ctorFill
  /-- [string.cons]/20 `basic_string(InputIterator, InputIterator, const Allocator&)`. -/
  | ctorIter
  /-- [string.cons]/26 deduction guide from an iterator pair. -/
  | guideIter
  /-- [string.cons]/27 deduction guides from `basic_string_view`. -/
  | guideView
  /-- [string.cons]/32 `operator=(const T&)`. -/
  | assignOpT
  /-- [string.op.append]/2 `operator+=(const T&)`. -/
  | opAppendT
  /-- [string.append]/3 `append(const T&)`. -/
  | appendT
  /-- [string.append]/5 `append(const T&, size_type, size_type)`. -/
  | appendTPosN
  /-- [string.append]/14 `append(InputIterator, InputIterator)`. -/
  | appendIter
  /-- [string.assign]/4 `assign(const T&)`. -/
  | assignT
  /-- [string.assign]/6 `assign(const T&, size_type, size_type)`. -/
  | assignTPosN
  /-- [string.assign]/15 `assign(InputIterator, InputIterator)`. -/
  | assignIter
  /-- [string.insert]/3 `insert(size_type, const T&)`. -/
  | insertT
  /-- [string.insert]/5 `insert(size_type, const T&, size_type, size_type)`. -/
  | insertTPosN
  /-- [string.insert]/21 `insert(const_iterator, InputIterator, InputIterator)`. -/
  | insertIter
  /-- [string.replace]/3 `replace(size_type, size_type, const T&)`. -/
  | replaceT
  /-- [string.replace]/5 `replace(size_type, size_type, const T&, size_type, size_type)`. -/
  | replaceTPosN
  /-- [string.replace]/16 `replace(const_iterator, const_iterator, const T&)`. -/
  | replaceItT
  /-- [string.replace]/23 `replace(const_iterator, const_iterator, InputIterator, InputIterator)`. -/
  | replaceIter
  /-- [string.find]/2 `F(const T&, size_type)` for each finder. -/
  | findT (f : Finder)
  /-- [string.compare]/1 `compare(const T&)`. -/
  | compareT
  /-- [string.compare]/4 `compare(size_type, size_type, const T&)`. -/
  | comparePosT
  /-- [string.compare]/6 `compare(size_type, size_type, const T&, size_type, size_type)`. -/
  | comparePosTPos
  deriving Repr, DecidableEq

/-- The *Constraints:* element of each constrained template: whether the
template participates in overload resolution for the given arguments
([structure.specifications]/3.1). -/
def Constrained.satisfied : Constrained → TProfile → Bool
  | .ctorViewPosN, p => p.toView
  | .ctorCStr, p | .ctorFill, p | .guideView, p => p.allocator
  | .ctorIter, p | .appendIter, p | .assignIter, p | .insertIter, p | .replaceIter, p =>
    p.inputIterator
  | .guideIter, p => p.inputIterator && p.allocator
  | .ctorView, p | .assignOpT, p | .opAppendT, p | .appendT, p | .appendTPosN, p
  | .assignT, p | .assignTPosN, p | .insertT, p | .insertTPosN, p | .replaceT, p
  | .replaceTPosN, p | .replaceItT, p | .findT _, p | .compareT, p | .comparePosT, p
  | .comparePosTPos, p => p.viewLike

/-- [string.find]/4, [string.compare]/3: the exception specification of
`F(const T&, size_type)` and `compare(const T&)` is equivalent to
`is_nothrow_convertible_v<const T&, basic_string_view<charT, traits>>`. -/
def Constrained.noexceptSpec : Constrained → TProfile → Option Bool
  | .findT _, p | .compareT, p => some p.nothrowToView
  | _, _ => none

/-- `const charT*` is view-convertible but is excluded from the `const T&`
overloads, which is what makes `s = "abc"` select the `const charT*`
overloads. -/
example : (Constrained.appendT.satisfied ⟨true, true, true, false, false⟩) = false := by decide
example : (Constrained.appendT.satisfied ⟨true, false, true, false, false⟩) = true := by decide
example : (Constrained.ctorViewPosN.satisfied ⟨true, true, true, false, false⟩) = true := by decide

/-! ## Objects -/

/-- [basic.string.general] A `basic_string` object: its value, `capacity()`, the identity of its
allocated storage (references, pointers and iterators are valid exactly while
it is unchanged), and its allocator. -/
structure Str (C A : Type) where
  val : List C
  cap : Nat
  buf : Nat
  alloc : A
  deriving Repr, DecidableEq

/-- A valid `basic_string` state: `size() <= capacity()` and
`size() <= max_size()`. "Valid but unspecified state" ([defns.valid]) is
any state satisfying this. -/
def Str.Valid {A : Type} (I : Impl) (s : Str C A) : Prop :=
  s.val.length ≤ s.cap ∧ s.val.length ≤ I.maxSize

/-- [string.capacity]/2 Complexity classes used by the *Complexity:* elements of the range. -/
inductive Complexity where
  | constantTime
  /-- Linear in the size of the sequence. -/
  | linearInSize
  deriving Repr, DecidableEq, Inhabited

end CppStd.Strings.Part02

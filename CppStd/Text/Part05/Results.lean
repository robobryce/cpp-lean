import CppStd.Text.Part05.SubMatch
/-!
# [re.results]: class template `match_results`
-/

namespace CppStd.Text.Part05

/-- [re.results.general]/2, [container.alloc.reqmts] (context): the
properties of the `Allocator` template argument that this subclause's
specification depends on. -/
structure AllocModel (A : Type) where
  /-- `allocator_traits<A>::select_on_container_copy_construction`. -/
  selectOnCopy : A → A
  /-- [re.results.size]/2: the maximum number of `sub_match` elements that
  can be stored using the allocator. -/
  maxSize : A → Nat
  /-- `propagate_on_container_copy_assignment`. -/
  propagateOnCopyAssign : Bool
  /-- `propagate_on_container_move_assignment`. -/
  propagateOnMoveAssign : Bool
  /-- `propagate_on_container_swap`. -/
  propagateOnSwap : Bool

/-- [re.results.general]/1, /3 and synopsis: the abstract state of a
`match_results<BidirectionalIterator, Allocator>` object: "a collection of
character sequences representing the result of a regular expression match".
`value_type` is `SubMatch C`, `char_type` is `C`, `string_type` is `List C`,
`difference_type` is `Int`, `size_type` is `Nat`, `allocator_type` is `A`;
the implementation-defined `const_iterator` (= `iterator`) is modeled by an
index into the stored sequence. -/
structure MatchResults (C A : Type) where
  /-- [re.results.all]/1: the stored `Allocator` value. -/
  alloc : A
  /-- [re.results.general]/3: whether the result state is fully established. -/
  isReady : Bool
  /-- The target sequence that was matched/searched. -/
  target : List C
  /-- [re.results.general]/4: the stored `sub_match` objects, index 0 first. -/
  subs : List (SubMatch C)
  /-- [re.results.acc]/10: the `sub_match` returned by `prefix()`. -/
  prefixSub : SubMatch C
  /-- [re.results.acc]/12: the `sub_match` returned by `suffix()`. -/
  suffixSub : SubMatch C

/-- [re.results.general]/4: the iterator to "the end of the sequence that
was searched". -/
def endIter {C : Type} (t : List C) : Iter C := ⟨t, t.length⟩

/-- [re.results.general]/4, [re.results.acc]/8: a `sub_match` "representing
an unmatched sub-expression": `matched` is `false` and `first` and `second`
"point to the end of the sequence that was searched". -/
def unmatchedSub {C : Type} (t : List C) : SubMatch C := ⟨endIter t, endIter t, false⟩

/-- [re.results.general]/4: what the `sub_match` stored for a sub-expression
looks like, relative to the target sequence `t`: if it participated,
`[first, second)` is the range of characters of `t` which formed the match;
otherwise `first` and `second` point to the end of `t`. -/
def SubOk {C : Type} (t : List C) (s : SubMatch C) : Prop :=
  (s.matched = true →
    s.first.seq = t ∧ s.second.seq = t ∧ s.first.pos ≤ s.second.pos ∧ s.second.pos ≤ t.length) ∧
  (s.matched = false → s.first = endIter t ∧ s.second = endIter t)

namespace MatchResults
variable {C A : Type}

/-! ### [re.results.state], [re.results.size], [re.results.all] -/

/-- [re.results.state]/1: `ready()`: "`true` if `*this` has a fully
established result state, otherwise `false`". -/
def ready (m : MatchResults C A) : Bool := m.isReady

/-- [re.results.size]/1: `size()`: the number of stored `sub_match`
objects: "One plus the number of marked sub-expressions in the regular
expression that was matched if `*this` represents the result of a
successful match. Otherwise returns `0`" (see `size_ofMatch`,
`size_ofNoMatch`, `ctorAlloc_post`). -/
def size (m : MatchResults C A) : Nat := m.subs.length

/-- [re.results.size]/2: `max_size()`: "The maximum number of `sub_match`
elements that can be stored in `*this`." -/
def maxSize (AM : AllocModel A) (m : MatchResults C A) : Nat := AM.maxSize m.alloc

/-- [re.results.size]/3: `empty()`: "`size() == 0`". -/
def empty (m : MatchResults C A) : Bool := m.size == 0

/-- [re.results.all]/1: `get_allocator()`: "A copy of the Allocator that
was passed to the object's constructor or, if that allocator has been
replaced, a copy of the most recent replacement." -/
def getAllocator (m : MatchResults C A) : A := m.alloc

/-! ### [re.results.general] -/

/-- [re.results.general]/3–/4 with [re.results.acc]/10, /12: the class
invariant. A match result that is not ready stores no sub-matches; in one
that represents a successful match, index 0 is the whole match and
"`matched` is always `true`", every stored `sub_match` satisfies `SubOk`,
`prefix()` runs from the start of the target to the start of the match and
`suffix()` from the end of the match to the end of the target. -/
structure Invariant (m : MatchResults C A) : Prop where
  /-- /3: no result state before a match has completed. -/
  notReady : m.isReady = false → m.subs = []
  /-- /4: "the `sub_match` member `matched` is always `true`" at index 0. -/
  whole : ∀ s, m.subs.head? = some s → s.matched = true
  /-- /4: every stored `sub_match` denotes a range of the target, or its end. -/
  subsOk : ∀ s, s ∈ m.subs → SubOk m.target s
  /-- [re.results.acc]/10. -/
  prefixOk : ∀ s, m.subs.head? = some s →
    m.prefixSub.first = ⟨m.target, 0⟩ ∧ m.prefixSub.second = s.first
  /-- [re.results.acc]/12. -/
  suffixOk : ∀ s, m.subs.head? = some s →
    m.suffixSub.first = s.second ∧ m.suffixSub.second = endIter m.target

/-- [re.results.general]/3: "The effects of calling most member functions
from a `match_results` object that is not ready are undefined": the
behavior class of the members with *Preconditions*: `ready() == true`
([re.results.acc]/1, /3, /5, /7, /9, /11; [re.results.form]/1, /5, /8). -/
def readyBehavior (m : MatchResults C A) : BehaviorClass := callBehavior m.ready

/-- [re.results.general]/3: on an object that is not ready, those calls
are undefined behavior. -/
theorem readyBehavior_undefined (m : MatchResults C A) (h : m.ready = false) :
    m.readyBehavior = .undefined := by
  simp [readyBehavior, callBehavior, preconditionViolation, h]

/-- [re.results.general]/2: the sequence-container view: the elements
enumerated by `[begin(), end())`. Only the operations "defined for
const-qualified sequence containers" (and copy/move assignment) exist. -/
def elements (m : MatchResults C A) : List (SubMatch C) := m.subs

/-! ### [re.results.acc] -/

/-- [re.results.acc]/8: `operator[](n)`: "the `sub_match` object
representing the character sequence that matched marked sub-expression
`n`. If `n == 0` ... the whole regular expression. If `n >= size()` then
returns a `sub_match` object representing an unmatched sub-expression." -/
def get (m : MatchResults C A) (n : Nat) : SubMatch C := m.subs.getD n (unmatchedSub m.target)

/-- [re.results.acc]/2: `length(sub = 0)`: "`(*this)[sub].length()`". -/
def length (m : MatchResults C A) (sub : Nat := 0) : Int := (m.get sub).length

/-- [re.results.acc]/4: `position(sub = 0)`: "The distance from the start
of the target sequence to `(*this)[sub].first`." -/
def position (m : MatchResults C A) (sub : Nat := 0) : Int :=
  distance ⟨m.target, 0⟩ (m.get sub).first

/-- [re.results.acc]/6: `str(sub = 0)`: "`string_type((*this)[sub])`". -/
def str (m : MatchResults C A) (sub : Nat := 0) : List C := (m.get sub).toStringType

/-- [re.results.acc]/10: `prefix()`: "the `sub_match` object representing
the character sequence from the start of the string being matched/searched
to the start of the match found". -/
def getPrefix (m : MatchResults C A) : SubMatch C := m.prefixSub

/-- [re.results.acc]/12: `suffix()`: "the `sub_match` object representing
the character sequence from the end of the match found to the end of the
string being matched/searched". -/
def getSuffix (m : MatchResults C A) : SubMatch C := m.suffixSub

/-- [re.results.acc]/13: `begin()`, `cbegin()`: "A starting iterator that
enumerates over all the sub-expressions stored in `*this`." -/
def «begin» (_m : MatchResults C A) : Nat := 0

/-- [re.results.acc]/14: `end()`, `cend()`: "A terminating iterator that
enumerates over all the sub-expressions stored in `*this`." -/
def «end» (m : MatchResults C A) : Nat := m.size

/-- [re.results.acc]/13–/14: dereferencing a `const_iterator`. -/
def deref (m : MatchResults C A) (i : Nat) : Option (SubMatch C) := m.subs[i]?

/-- [re.results.acc]/13–/14, [re.results.general]/2: `[begin(), end())`
enumerates exactly the stored elements, in index order, and agrees with
`operator[]`. -/
theorem deref_eq_get (m : MatchResults C A) (i : Nat) (h : m.begin ≤ i ∧ i < m.end) :
    m.deref i = some (m.get i) := by
  have hi : i < m.subs.length := h.2
  simp [deref, get, List.getD, List.getElem?_eq_getElem hi]

/-- [re.results.general]/2, [re.results.size]/3: the container is empty
exactly when `begin() == end()`. -/
theorem empty_iff_begin_eq_end (m : MatchResults C A) : m.empty = true ↔ m.begin = m.end := by
  simp only [empty, «begin», «end», beq_iff_eq]
  exact eq_comm

/-- [re.results.acc]/8: "If `n >= size()` then returns a `sub_match`
object representing an unmatched sub-expression." -/
theorem get_of_size_le (m : MatchResults C A) (n : Nat) (h : m.size ≤ n) :
    m.get n = unmatchedSub m.target ∧ (m.get n).matched = false ∧ (m.get n).length = 0 ∧
      m.str n = [] := by
  have hn : m.subs.length ≤ n := h
  have : m.get n = unmatchedSub m.target := by
    simp [get, List.getD, List.getElem?_eq_none hn]
  simp [str, this, unmatchedSub, SubMatch.length, SubMatch.toStringType]

/-- [re.results.acc]/2, /6: `length(n)` is the number of characters of
`str(n)` in an object satisfying the invariant. -/
theorem length_eq_str_length (m : MatchResults C A) (inv : m.Invariant) (n : Nat) :
    m.length n = (m.str n).length := by
  unfold length str
  rw [SubMatch.toStringType_eq_str]
  by_cases hn : n < m.subs.length
  · have hmem : m.get n ∈ m.subs := by
      simp [get, List.getD, List.getElem?_eq_getElem hn]
    by_cases hm : (m.get n).matched = true
    · obtain ⟨h1, h2, h3, h4⟩ := (inv.subsOk _ hmem).1 hm
      exact SubMatch.length_eq_str_length _ ⟨h1.trans h2.symm, h3, by rw [h2]; exact h4⟩
    · simp [SubMatch.length, SubMatch.str, hm]
  · have := (m.get_of_size_le n (Nat.le_of_not_lt hn)).2.1
    simp [SubMatch.length, SubMatch.str, this]

/-! ### [re.results.const] -/

/-- [re.results.const]/2: `explicit match_results(const Allocator& a)`:
"The stored `Allocator` value is constructed from `a`." -/
def ctorAlloc (a : A) : MatchResults C A := ⟨a, false, [], [], SubMatch.ctor, SubMatch.ctor⟩

/-- [re.results.general] synopsis: `match_results() :
match_results(Allocator()) {}`, `defaultAlloc` being `Allocator()`. -/
def ctorDefault (defaultAlloc : A) : MatchResults C A := ctorAlloc defaultAlloc

/-- [re.results.const]/3: *Postconditions*: "`ready()` returns `false`.
`size()` returns `0`." (and [re.results.general]/3: "A default-constructed
`match_results` object has no fully established result state"). -/
theorem ctorAlloc_post (a : A) :
    (ctorAlloc a : MatchResults C A).ready = false ∧ (ctorAlloc a : MatchResults C A).size = 0 ∧
    (ctorAlloc a : MatchResults C A).getAllocator = a ∧
    (ctorAlloc a : MatchResults C A).empty = true := ⟨rfl, rfl, rfl, rfl⟩

/-- [re.results.general]/3: a default-constructed object satisfies the
invariant. -/
theorem ctorAlloc_invariant (a : A) : (ctorAlloc a : MatchResults C A).Invariant := by
  constructor <;> simp [ctorAlloc]

/-- Table [re.results.const] ("`match_results` copy/move operation
postconditions"): the rows, named by their *Element* column. -/
inductive CopyRow where
  | ready | size | str | «prefix» | suffix | index | length | position
  deriving Repr, DecidableEq

/-- Table [re.results.const]: all eight rows, in order. -/
def CopyRow.all : List CopyRow :=
  [.ready, .size, .str, .prefix, .suffix, .index, .length, .position]

/-- Table [re.results.const]: the *Value* column: what row `row` requires
of the result `r` given the source `m` (for move operations, `m` as it was
before the call, [re.results.const]/1). -/
def CopyRow.Holds : CopyRow → MatchResults C A → MatchResults C A → Prop
  | .ready, r, m => r.ready = m.ready
  | .size, r, m => r.size = m.size
  | .str, r, m => ∀ n, n < m.size → r.str n = m.str n
  | .prefix, r, m => r.getPrefix = m.getPrefix
  | .suffix, r, m => r.getSuffix = m.getSuffix
  | .index, r, m => ∀ n, n < m.size → r.get n = m.get n
  | .length, r, m => ∀ n, n < m.size → r.length n = m.length n
  | .position, r, m => ∀ n, n < m.size → r.position n = m.position n

/-- [re.results.const]/1, /5, /7, /9, /10: "As specified in Table
[re.results.const]". -/
def CopyPost (r m : MatchResults C A) : Prop := ∀ row : CopyRow, row.Holds r m

/-- Two objects with the same result state (allocators aside). -/
def SameContents (r m : MatchResults C A) : Prop :=
  r.isReady = m.isReady ∧ r.target = m.target ∧ r.subs = m.subs ∧
  r.prefixSub = m.prefixSub ∧ r.suffixSub = m.suffixSub

/-- Table [re.results.const]: copying the result state establishes every
row. -/
theorem copyPost_of_sameContents (r m : MatchResults C A) (h : SameContents r m) :
    CopyPost r m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  intro row
  cases row <;>
    simp [CopyRow.Holds, ready, size, str, get, getPrefix, getSuffix, length, position,
      h1, h2, h3, h4, h5]

/-- Table [re.results.const]: the table has eight rows. -/
theorem CopyRow.mem_all (row : CopyRow) : row ∈ CopyRow.all := by
  cases row <;> simp [CopyRow.all]

/-- [re.results.const]/4: `match_results(const match_results& m)`: "the
stored `Allocator` value is obtained as specified in [container.reqmts]"
(by `select_on_container_copy_construction`). -/
def ctorCopy (AM : AllocModel A) (m : MatchResults C A) : MatchResults C A :=
  { m with alloc := AM.selectOnCopy m.alloc }

/-- [re.results.const]/4: `match_results(const match_results& m, const
Allocator& a)`: "the stored `Allocator` value is constructed from `a`". -/
def ctorCopyAlloc (m : MatchResults C A) (a : A) : MatchResults C A := { m with alloc := a }

/-- [re.results.const]/5: *Postconditions* of both copy constructors. -/
theorem ctorCopy_post (AM : AllocModel A) (m : MatchResults C A) (a : A) :
    CopyPost (ctorCopy AM m) m ∧ CopyPost (ctorCopyAlloc m a) m ∧
    (ctorCopy AM m).getAllocator = AM.selectOnCopy m.getAllocator ∧
    (ctorCopyAlloc m a).getAllocator = a :=
  ⟨copyPost_of_sameContents _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
   copyPost_of_sameContents _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- [re.results.const]/6: `match_results(match_results&& m) noexcept`: "the
stored `Allocator` value is move constructed from `m.get_allocator()`".
The pair is (new object, `m` afterwards); the latter is the
implementation's choice `residue`. -/
def ctorMove (m residue : MatchResults C A) : MatchResults C A × MatchResults C A := (m, residue)

/-- [re.results.const]/6: `match_results(match_results&& m, const
Allocator& a)`: "the stored `Allocator` value is constructed from `a`". -/
def ctorMoveAlloc (m residue : MatchResults C A) (a : A) :
    MatchResults C A × MatchResults C A := ({ m with alloc := a }, residue)

/-- [re.results.const]/7: *Postconditions* of both move constructors,
relative to the value of `m` before the call ([re.results.const]/1). -/
theorem ctorMove_post (m residue : MatchResults C A) (a : A) :
    CopyPost (ctorMove m residue).1 m ∧ CopyPost (ctorMoveAlloc m residue a).1 m ∧
    (ctorMove m residue).1.getAllocator = m.getAllocator ∧
    (ctorMoveAlloc m residue a).1.getAllocator = a :=
  ⟨copyPost_of_sameContents _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
   copyPost_of_sameContents _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- [re.results.const]/8: *Throws*: "The second form throws nothing if
`a == m.get_allocator()` is `true`": whether the allocator-extended move
constructor is permitted to throw. -/
def ctorMoveAllocMayThrow [DecidableEq A] (m : MatchResults C A) (a : A) : Bool :=
  a != m.getAllocator

/-- [re.results.const]/8. -/
theorem ctorMoveAlloc_nothrow [DecidableEq A] (m : MatchResults C A) :
    ctorMoveAllocMayThrow m m.getAllocator = false := by
  simp [ctorMoveAllocMayThrow]

/-- [re.results.const]/9: `operator=(const match_results& m)`; the
allocator is replaced as [container.alloc.reqmts] specifies
([re.results.general]/2). -/
def opAssignCopy (AM : AllocModel A) (self m : MatchResults C A) : MatchResults C A :=
  { m with alloc := if AM.propagateOnCopyAssign then m.alloc else self.alloc }

/-- [re.results.const]/10: `operator=(match_results&& m)`; the pair is
(`*this` afterwards, `m` afterwards). -/
def opAssignMove (AM : AllocModel A) (self m residue : MatchResults C A) :
    MatchResults C A × MatchResults C A :=
  ({ m with alloc := if AM.propagateOnMoveAssign then m.alloc else self.alloc }, residue)

/-- [re.results.const]/9–/10: *Postconditions* of the assignment operators. -/
theorem opAssign_post (AM : AllocModel A) (self m residue : MatchResults C A) :
    CopyPost (opAssignCopy AM self m) m ∧ CopyPost (opAssignMove AM self m residue).1 m :=
  ⟨copyPost_of_sameContents _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
   copyPost_of_sameContents _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- [re.results.all]/1: after assignment, `get_allocator()` is the
constructor's allocator "or, if that allocator has been replaced, ... the
most recent replacement". -/
theorem opAssignCopy_allocator (AM : AllocModel A) (self m : MatchResults C A) :
    (opAssignCopy AM self m).getAllocator =
      if AM.propagateOnCopyAssign then m.getAllocator else self.getAllocator := rfl

/-! ### Establishing a result state ([re.results.size]/1) -/

/-- [re.results.size]/1 (with [re.alg.match], [re.alg.search], which own the
details): the state after "a successful match" of `[start, stop)` in the
target `t`, where `groups` lists, for each marked sub-expression, the range
it matched if it participated. -/
def ofMatch (a : A) (t : List C) (start stop : Nat) (groups : List (Option (Nat × Nat))) :
    MatchResults C A where
  alloc := a
  isReady := true
  target := t
  subs := ⟨⟨t, start⟩, ⟨t, stop⟩, true⟩ ::
    groups.map fun g =>
      match g with
      | some (b, e) => ⟨⟨t, b⟩, ⟨t, e⟩, true⟩
      | none => unmatchedSub t
  prefixSub := ⟨⟨t, 0⟩, ⟨t, start⟩, start != 0⟩
  suffixSub := ⟨⟨t, stop⟩, endIter t, stop != t.length⟩

/-- [re.results.size]/1: the state after a completed, unsuccessful match:
ready, but with no sub-matches (the other members are unspecified by
[re.alg.match]; a choice is made here). -/
def ofNoMatch (a : A) (t : List C) : MatchResults C A :=
  ⟨a, true, t, [], unmatchedSub t, unmatchedSub t⟩

/-- [re.results.size]/1: "One plus the number of marked sub-expressions in
the regular expression that was matched". -/
theorem size_ofMatch (a : A) (t : List C) (start stop : Nat)
    (groups : List (Option (Nat × Nat))) :
    (ofMatch a t start stop groups).size = 1 + groups.length := by
  simp [ofMatch, size]; omega

/-- [re.results.size]/1: "Otherwise returns `0`." -/
theorem size_ofNoMatch (a : A) (t : List C) :
    (ofNoMatch a t).size = 0 ∧ (ofNoMatch a t).ready = true ∧ (ofNoMatch a t).empty = true :=
  ⟨rfl, rfl, rfl⟩

/-- [re.results.general]/4: a successful match over well-formed ranges
yields an object satisfying the invariant. -/
theorem ofMatch_invariant (a : A) (t : List C) (start stop : Nat)
    (groups : List (Option (Nat × Nat))) (h1 : start ≤ stop) (h2 : stop ≤ t.length)
    (hg : ∀ b e, some (b, e) ∈ groups → b ≤ e ∧ e ≤ t.length) :
    (ofMatch a t start stop groups).Invariant := by
  constructor
  · intro h; cases h
  · intro s hs
    simp [ofMatch] at hs
    rw [← hs]
  · intro s hs
    simp only [ofMatch, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨g, hgm, rfl⟩
    · exact ⟨fun _ => ⟨rfl, rfl, h1, h2⟩, fun h => by cases h⟩
    · cases g with
      | none => exact ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
      | some p =>
        obtain ⟨b, e⟩ := p
        exact ⟨fun _ => ⟨rfl, rfl, (hg b e hgm).1, (hg b e hgm).2⟩, fun h => by cases h⟩
  · intro s hs
    simp [ofMatch] at hs
    rw [← hs]
    exact ⟨rfl, rfl⟩
  · intro s hs
    simp [ofMatch] at hs
    rw [← hs]
    exact ⟨rfl, rfl⟩

/-- [re.results.general]/4: in a successful match, index 0 is the whole
match and is matched. -/
theorem ofMatch_whole (a : A) (t : List C) (start stop : Nat)
    (groups : List (Option (Nat × Nat))) :
    ((ofMatch a t start stop groups).get 0).matched = true ∧
    (ofMatch a t start stop groups).position 0 = start := by
  simp [ofMatch, get, position, distance]

/-! ### [re.results.form] -/

/-- [re.results.form]/2: the characters with a special meaning in format
strings, and the decimal value of digit characters, for the character type
`C` (in C++ these are the widened `'$'`, `'&'`, `` '`' ``, `'\''`, `'\\'`
and `'0'`–`'9'`). -/
structure FormatChars (C : Type) where
  dollar : C
  amp : C
  backtick : C
  quote : C
  backslash : C
  /-- The value of a decimal digit character. -/
  digit : C → Option Nat

/-- [re.results.form]/2: "the sequence of characters within `*this` to
which it refers" for sub-expression number `n`; `outOfRange` supplies the
result for references beyond the last sub-expression, which ECMA-262
leaves implementation-defined and POSIX leaves undefined. -/
def capture (m : MatchResults C A) (outOfRange : Nat → List C) (n : Nat) : List C :=
  if n < m.size then m.str n else outOfRange n

/-- [re.results.form]/2 with Table [re.matchflag] (`format_default`):
ECMA-262 15.5.4.11: the sub-expression reference `$n` / `$nn` at the head
of `rest` (the text after a `$`), if any: `nn` is a two-digit number
01–99, `n` a single digit 1–9 not followed by a digit. Returns the number
and the remaining text. -/
def captureRef (K : FormatChars C) (rest : List C) : Option (Nat × List C) :=
  match rest with
  | [] => none
  | [d] =>
    match K.digit d with
    | some a => if a = 0 then none else some (a, [])
    | none => none
  | d :: e :: r =>
    match K.digit d, K.digit e with
    | some a, some b => if 10 * a + b = 0 then none else some (10 * a + b, r)
    | some a, none => if a = 0 then none else some (a, e :: r)
    | none, _ => none

/-- A recognized reference consumes at least one character. -/
theorem captureRef_length (K : FormatChars C) (rest r : List C) (n : Nat)
    (h : captureRef K rest = some (n, r)) : r.length < rest.length := by
  unfold captureRef at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; simp
    · cases h
  · split at h
    · split at h
      · cases h
      · cases h; simp; omega
    · split at h
      · cases h
      · cases h; simp
    · cases h

/-- [re.results.form]/2 with Table [re.matchflag] (`format_default`):
"the rules used by the ECMAScript replace function in ECMA-262, part
15.5.4.11 String.prototype.replace": `$$` is `$`, `$&` the matched
substring, `` $` `` the prefix, `$'` the suffix, `$n`/`$nn` the n-th
capture (empty if it did not participate); anything else is copied. -/
def formatEcma [DecidableEq C] (K : FormatChars C) (m : MatchResults C A)
    (outOfRange : Nat → List C) : List C → List C
  | [] => []
  | c :: rest =>
    if c ≠ K.dollar then c :: formatEcma K m outOfRange rest
    else
      match hr : captureRef K rest with
      | some (n, r) =>
        have : r.length < rest.length := captureRef_length K rest r n hr
        m.capture outOfRange n ++ formatEcma K m outOfRange r
      | none =>
        match rest with
        | [] => [c]
        | d :: rest' =>
          if d = K.dollar then K.dollar :: formatEcma K m outOfRange rest'
          else if d = K.amp then m.str 0 ++ formatEcma K m outOfRange rest'
          else if d = K.backtick then m.getPrefix.str ++ formatEcma K m outOfRange rest'
          else if d = K.quote then m.getSuffix.str ++ formatEcma K m outOfRange rest'
          else c :: d :: formatEcma K m outOfRange rest'
termination_by l => l.length
decreasing_by all_goals simp_wf <;> omega

/-- [re.results.form]/2 with Table [re.matchflag] (`format_sed`): "the
rules used by the sed utility in POSIX": `&` is the matched string, `\n`
(n a digit 1–9) the n-th sub-expression, `\c` the character `c` itself;
anything else is copied. -/
def formatSed [DecidableEq C] (K : FormatChars C) (m : MatchResults C A)
    (outOfRange : Nat → List C) : List C → List C
  | [] => []
  | [c] => if c = K.amp then m.str 0 else [c]
  | c :: d :: rest =>
    if c = K.amp then m.str 0 ++ formatSed K m outOfRange (d :: rest)
    else if c = K.backslash then
      (match K.digit d with
        | some n => if n = 0 then outOfRange 0 else m.capture outOfRange n
        | none => [d]) ++ formatSed K m outOfRange rest
    else c :: formatSed K m outOfRange (d :: rest)
termination_by l => l.length

/-- [re.results.form]/2: "Replaces each format specifier or escape sequence
in the copied range with either the character(s) it represents or the
sequence of characters within `*this` to which it refers. The bitmasks
specified in `flags` determine which format specifiers and escape
sequences are recognized." The characters produced for the format string
`fmt`. -/
def formatted [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (outOfRange : Nat → List C) (m : MatchResults C A) (fmt : List C)
    (flags : MatchFlagType) : List C :=
  match (matchConfig I flags).formatRules with
  | .ecmaScript => formatEcma K m outOfRange fmt
  | .sed => formatSed K m outOfRange fmt

/-- [re.results.form]/1: *Preconditions* of the `OutputIter` overloads:
"`ready() == true` and `OutputIter` meets the requirements for a
*Cpp17OutputIterator*". -/
def formatOutBehavior (m : MatchResults C A) (isOutputIterator : Bool) : BehaviorClass :=
  callBehavior (m.ready && isOutputIterator)

/-- [re.results.form]/2–/3: `format(out, fmt_first, fmt_last, flags =
format_default)`: copies the (substituted) range `[fmt_first, fmt_last)` to
`out`; *Returns*: `out`. The output iterator is modeled by the characters
written through it so far. -/
def formatOut [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (outOfRange : Nat → List C) (m : MatchResults C A) (out : List C) (fmt : List C)
    (flags : MatchFlagType := MatchConstant.format_default.value I) : List C :=
  out ++ formatted K I outOfRange m fmt flags

/-- [re.results.form]/4: `format(out, const basic_string& fmt, flags)`:
"Equivalent to: `return format(out, fmt.data(), fmt.data() + fmt.size(),
flags);`". -/
def formatOutString [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (outOfRange : Nat → List C) (m : MatchResults C A) (out : List C) (fmt : List C)
    (flags : MatchFlagType := MatchConstant.format_default.value I) : List C :=
  formatOut K I outOfRange m out fmt flags

/-- [re.results.form]/6–/7: `format(const basic_string& fmt, flags)`:
"Constructs an empty string `result` ... and calls
`format(back_inserter(result), fmt, flags);`"; *Returns*: `result`. -/
def formatString [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (outOfRange : Nat → List C) (m : MatchResults C A) (fmt : List C)
    (flags : MatchFlagType := MatchConstant.format_default.value I) : List C :=
  formatOutString K I outOfRange m [] fmt flags

/-- [re.results.form]/9–/10: `format(const char_type* fmt, flags)`:
"Constructs an empty string `result` ... and calls
`format(back_inserter(result), fmt, fmt + char_traits<char_type>::length(fmt),
flags);`"; *Returns*: `result`. -/
def formatPtr [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (outOfRange : Nat → List C) (m : MatchResults C A) (nul : C) (fmt : List C)
    (flags : MatchFlagType := MatchConstant.format_default.value I) : List C :=
  formatOut K I outOfRange m [] (ntbs nul fmt) flags

/-- [re.results.form]/3: the `OutputIter` overload only appends to `out`. -/
theorem formatOut_prefix [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (oor : Nat → List C) (m : MatchResults C A) (out fmt : List C) (flags : MatchFlagType) :
    formatOut K I oor m out fmt flags = out ++ formatString K I oor m fmt flags := by
  simp [formatOut, formatString, formatOutString]

/-- [re.results.form]/9: the pointer overload is the string overload on
the null-terminated sequence. -/
theorem formatPtr_eq [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (oor : Nat → List C) (m : MatchResults C A) (nul : C) (fmt : List C)
    (flags : MatchFlagType) :
    formatPtr K I oor m nul fmt flags = formatString K I oor m (ntbs nul fmt) flags := rfl

/-- [re.results.form]/2, Table [re.matchflag]: with the default flags the
ECMAScript rules are used, whatever the bit assignment. -/
theorem formatted_default [DecidableEq C] (K : FormatChars C) (I : MatchFlagImpl)
    (oor : Nat → List C) (m : MatchResults C A) (fmt : List C) :
    formatted K I oor m fmt (MatchConstant.format_default.value I) =
      formatEcma K m oor fmt := by
  have h : (matchConfig I (MatchConstant.format_default.value I)).formatSed = false :=
    (MatchConstant.default_empty I .format_sed).2
  simp [formatted, MatchConfig.formatRules, h]

/-! ### [re.results.swap] -/

/-- [re.results.swap]/1: `void swap(match_results& that)`: "Swaps the
contents of the two sequences." Input and output are (`*this`, `that`);
the allocators are exchanged as [container.alloc.reqmts] specifies. -/
def swap (AM : AllocModel A) (p : MatchResults C A × MatchResults C A) :
    MatchResults C A × MatchResults C A :=
  if AM.propagateOnSwap then (p.2, p.1)
  else ({ p.2 with alloc := p.1.alloc }, { p.1 with alloc := p.2.alloc })

/-- [re.results.swap]/2: *Postconditions*: "`*this` contains the sequence
of matched sub-expressions that were in `that`, `that` contains the
sequence of matched sub-expressions that were in `*this`." -/
theorem swap_post (AM : AllocModel A) (a b : MatchResults C A) :
    SameContents (swap AM (a, b)).1 b ∧ SameContents (swap AM (a, b)).2 a := by
  unfold swap
  split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- [re.results.swap]/2: swapping twice restores both objects. -/
theorem swap_swap (AM : AllocModel A) (p : MatchResults C A × MatchResults C A) :
    swap AM (swap AM p) = p := by
  unfold swap
  split <;> rfl

/-- [re.results.swap]/3: *Complexity*: "Constant time." -/
def swapComplexity : ComplexityBound := .constantTime

/-- [re.results.swap]/4: non-member `swap(m1, m2)`: "As if by
`m1.swap(m2)`." -/
def nonMemberSwap (AM : AllocModel A) (m1 m2 : MatchResults C A) :
    MatchResults C A × MatchResults C A := swap AM (m1, m2)

/-! ### [re.results.nonmember] -/

/-- [re.results.nonmember]/1: `equal(m1.begin(), m1.end(), m2.begin())`
([alg.equal]) with `sub_match`'s `operator==`, for ranges of equal size. -/
def equalSubs (cmp : C → C → Ordering) : List (SubMatch C) → List (SubMatch C) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => SubMatch.opEq cmp a b && equalSubs cmp as bs

/-- [re.results.nonmember]/1: `operator==(m1, m2)`: "`true` if neither
match result is ready, `false` if one match result is ready and the other
is not. If both match results are ready, returns `true` only if
`m1.empty() && m2.empty()`, or `!m1.empty() && !m2.empty()`, and
`m1.prefix() == m2.prefix()`, `m1.size() == m2.size() &&
equal(m1.begin(), m1.end(), m2.begin())`, and `m1.suffix() ==
m2.suffix()`." ("only if" is read as "if and only if".) -/
def opEq (cmp : C → C → Ordering) (m1 m2 : MatchResults C A) : Bool :=
  if !m1.ready && !m2.ready then true
  else if m1.ready != m2.ready then false
  else
    (m1.empty && m2.empty) ||
    (!m1.empty && !m2.empty &&
      SubMatch.opEq cmp m1.getPrefix m2.getPrefix &&
      (m1.size == m2.size && equalSubs cmp m1.elements m2.elements) &&
      SubMatch.opEq cmp m1.getSuffix m2.getSuffix)

/-- [re.results.nonmember]/1: `equal` of a range with itself. -/
theorem equalSubs_refl (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (l : List (SubMatch C)) : equalSubs cmp l l = true := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [equalSubs, SubMatch.opEq_refl cmp h, ih]

/-- [re.results.nonmember]/1: "`true` if neither match result is ready". -/
theorem opEq_not_ready (cmp : C → C → Ordering) (m1 m2 : MatchResults C A)
    (h1 : m1.ready = false) (h2 : m2.ready = false) : opEq cmp m1 m2 = true := by
  simp [opEq, h1, h2]

/-- [re.results.nonmember]/1: "`false` if one match result is ready and
the other is not". -/
theorem opEq_ready_mismatch (cmp : C → C → Ordering) (m1 m2 : MatchResults C A)
    (h : m1.ready ≠ m2.ready) : opEq cmp m1 m2 = false := by
  unfold opEq
  cases h1 : m1.ready <;> cases h2 : m2.ready <;> simp_all

/-- [re.results.nonmember]/1: `==` is reflexive. -/
theorem opEq_refl (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (m : MatchResults C A) : opEq cmp m m = true := by
  unfold opEq
  cases hr : m.ready <;> cases he : m.empty <;>
    simp [SubMatch.opEq_refl cmp h, equalSubs_refl cmp h]

/-- [re.results.nonmember]/1 with Table [re.results.const]: a copy
compares equal to its source (the allocator does not take part). -/
theorem opEq_of_sameContents (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (r m : MatchResults C A) (hs : SameContents r m) : opEq cmp r m = true := by
  obtain ⟨h1, _, h3, h4, h5⟩ := hs
  have := opEq_refl cmp h m
  simpa [opEq, ready, empty, size, elements, getPrefix, getSuffix, h1, h3, h4, h5] using this

end MatchResults

/-! ### Checks -/

namespace Sample

/-- The format-string characters of `char`. -/
def formatChars : MatchResults.FormatChars Char where
  dollar := '$'
  amp := '&'
  backtick := '`'
  quote := '\''
  backslash := '\\'
  digit := fun c => if c.isDigit then some (c.toNat - '0'.toNat) else none

/-- `std::allocator`-like properties, for the checks. -/
def allocModel : AllocModel Unit := ⟨id, fun _ => 1000, false, true, false⟩

/-- The result of matching `(\w+)@(\w+)(\.com)?` against the middle of
`"mail bob@example now"`. -/
def mr : MatchResults Char Unit :=
  .ofMatch () "mail bob@example now".toList 5 16 [some (5, 8), some (9, 16), none]

/-- Abbreviation used by the checks below; not a draft entity. -/
private abbrev MI := sampleMatchImpl
/-- Abbreviation used by the checks below; not a draft entity. -/
private def fmt (s : String) (flags : MatchFlagType := 0) : String :=
  String.ofList (mr.formatString formatChars MI (fun _ => []) s.toList flags)

#guard mr.ready && mr.size == 4 && !mr.empty
#guard mr.str == "bob@example".toList
#guard mr.str 1 == "bob".toList && mr.str 2 == "example".toList && mr.str 3 == []
#guard mr.length == 11 && mr.length 1 == 3 && mr.length 3 == 0 && mr.length 7 == 0
#guard mr.position == 5 && mr.position 2 == 9 && mr.position 3 == 20
#guard (mr.get 0).matched && !(mr.get 3).matched && mr.get 9 == unmatchedSub mr.target
#guard mr.getPrefix.str == "mail ".toList && mr.getSuffix.str == " now".toList
#guard mr.begin == 0 && mr.end == 4 && mr.deref 1 == some (mr.get 1) && mr.deref 4 == none
#guard mr.maxSize allocModel == 1000
#guard fmt "<$&>" == "<bob@example>"
#guard fmt "$2 at $1" == "example at bob"
#guard fmt "$$1 $` | $'" == "$1 mail  |  now"
#guard fmt "$01-$3-$0-$x$" == "bob--$0-$x$"
#guard fmt "<&> \\2 \\& $1" (MI.elem .format_sed) == "<bob@example> example & $1"
#guard String.ofList (mr.formatOut formatChars MI (fun _ => []) "out: ".toList "$1".toList)
  == "out: bob"
#guard String.ofList (mr.formatPtr formatChars MI (fun _ => []) '\x00' "$2\x00$1".toList)
  == "example"
#guard MatchResults.opEq charCmp mr mr
#guard MatchResults.opEq charCmp (MatchResults.ctorAlloc () : MatchResults Char Unit)
  (MatchResults.ctorAlloc ())
#guard !MatchResults.opEq charCmp mr (MatchResults.ctorAlloc ())
#guard MatchResults.opEq charCmp (MatchResults.ofNoMatch () "a".toList)
  (MatchResults.ofNoMatch () "b".toList : MatchResults Char Unit)
#guard !MatchResults.opEq charCmp mr (MatchResults.ofNoMatch () "a".toList)
-- Equality compares matched text, not positions.
#guard MatchResults.opEq charCmp
  (MatchResults.ofMatch () "xab".toList 1 3 [] : MatchResults Char Unit)
  (MatchResults.ofMatch () "xab".toList 1 3 [])
#guard !MatchResults.opEq charCmp
  (MatchResults.ofMatch () "xab".toList 1 3 [] : MatchResults Char Unit)
  (MatchResults.ofMatch () "yab".toList 1 3 [])
#guard (MatchResults.swap allocModel (mr, MatchResults.ctorAlloc ())).1.size == 0
#guard (MatchResults.swap allocModel (mr, MatchResults.ctorAlloc ())).2.size == 4
#guard (MatchResults.opAssignCopy allocModel (MatchResults.ctorAlloc ()) mr).str 1 == "bob".toList

end Sample

end CppStd.Text.Part05

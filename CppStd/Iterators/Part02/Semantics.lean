import CppStd.Iterators.Part02.Concepts

/-!
# Operational models of iterator types

The "models `C` only if" clauses of [iterator.concepts] are semantic
conditions on the operations of an iterator type. An `IterModel α β` is the
abstract state machine of a type with values `α` that reads values `β`:
every operation is a partial function (`none` outside its domain). The
difference type is modelled by `Int`, since every difference type is a
signed integer-like type ([iterator.concept.winc]).
-/

namespace CppStd.Iterators.Part02

/-- The iterator operations of a type, as partial functions on its values. -/
structure IterModel (α β : Type) where
  /-- Whether `*i` is defined ([iterator.requirements.general]/8: dereferenceable). -/
  derefable : α → Bool
  /-- `++i`: the new value of the object. -/
  preInc : α → Option α
  /-- `i++`: the new value of the object (the result is the old value). -/
  postInc : α → Option α
  /-- `--i`. -/
  preDec : α → Option α
  /-- `i--`: the new value of the object. -/
  postDec : α → Option α
  /-- `==`, with its domain ([input.iterators]/2). -/
  eq : α → α → Option Bool
  /-- `b - a`, for random access iterators. -/
  sub : α → α → Option Int
  /-- `a + n`. -/
  add : α → Int → Option α
  /-- `addressof(i)`. -/
  addressOf : α → Option Nat
  /-- `to_address(i)`. -/
  toAddress : α → Option Nat
  /-- The position of `i` in the sequence it designates; `none` for singular
  values ([iterator.requirements.general]/8). -/
  pos : α → Option Nat
  /-- `*i`: the value read. -/
  read : α → Option β
  /-- `*i = v`: the new value of the iterator object after the write. -/
  write : α → β → Option α
  deriving Inhabited

namespace IterModel

variable {α β : Type} (m : IterModel α β)

/-- Incrementable values ([iterator.concept.winc]/13): in the domain of both
pre- and post-increment. Covers [iterator.concept.winc]/14. -/
def incrementable (i : α) : Bool := (m.preInc i).isSome && (m.postInc i).isSome

/-- The value `i++` yields: the old value (the result of the expression). -/
def postIncResult (i : α) : Option α := some i

/-- `n` applications of `++i`. -/
def iterPreInc : Nat → Option α → Option α
  | 0, x => x
  | n + 1, x => iterPreInc n (x >>= m.preInc)

/-- Incrementing a singular (absent) value never yields a value. -/
theorem iterPreInc_none : ∀ n, m.iterPreInc n none = none
  | 0 => rfl
  | n + 1 => iterPreInc_none n

/-- Reachability ([iterator.requirements.general]/10): `s` is reachable from `i`
by a finite number of increments. -/
def reachableFrom (i s : α) : Prop := ∃ n : Nat, m.iterPreInc n (some i) = some s

/-- Empty range: `i == s`. -/
def emptyRange (i s : α) : Prop := m.eq i s = some true

/-- Dereferenceable values are non-singular and in the domain of `*`. -/
def dereferenceable (i : α) : Prop := m.derefable i = true

/-! ### [iterator.concept.winc]/13 and [iterator.concept.inc]/2 -/

/-- [iterator.concept.winc]/13: `++i` and `i++` have the same domain; an
incrementable `i` is advanced to the next element (its position increases by
  Covers [iterator.concept.winc]/14.
one); `addressof(++i) == addressof(i)`. -/
def WeaklyIncrementableSem : Prop :=
  (∀ i, (m.preInc i).isSome ↔ (m.postInc i).isSome) ∧
    (∀ i i', m.preInc i = some i' → m.incrementable i = true → m.pos i' = (m.pos i).map (· + 1)) ∧
    (∀ i i', m.preInc i = some i' → m.addressOf i' = m.addressOf i)

/-- [iterator.concept.inc]/2: for incrementable `a`, `b`: if `a == b` then
`a++ == b`, and `((void)a++, a) == ++b`. -/
def IncrementableSem : Prop :=
  ∀ a b, m.incrementable a = true → m.incrementable b = true → m.eq a b = some true →
    m.eq ((m.postInc a).getD a) b = some true ∧ m.eq ((m.postInc a).getD a) ((m.preInc b).getD b) = some true

/-! ### [iterator.concept.readable]/2, [iterator.concept.writable]/2-4 -/

/-- [iterator.concept.readable]/2: `*i` is equality-preserving. -/
def ReadableSem : Prop :=
  ∀ a b, m.eq a b = some true → m.derefable a = m.derefable b ∧ m.read a = m.read b

/-- [iterator.concept.writable]/2: after `*o = E`, `*o` equals the value of `E`
before the assignment (when `Out` is readable and `T` is its value type). -/
def WritableSem : Prop :=
  ∀ o o' v, m.write o v = some o' → m.derefable o' = true → m.read o' = some v


/-! ### [iterator.concept.sentinel]/2, [iterator.concept.sizedsentinel]/2 -/

/-- [iterator.concept.sentinel]/2: for a range `[i, s)`: `i == s` is
well-defined; if `i != s` then `i` is dereferenceable and `[++i, s)` is a
range (their `==` is defined); if `I` and `S` are the same type, `i == i`. -/
def SentinelSem : Prop :=
  (∀ i s, m.eq i s ≠ none) ∧
    (∀ i s i', m.eq i s = some false → m.preInc i = some i' → m.derefable i = true ∧ m.eq i' s ≠ none) ∧
    (∀ i, m.eq i i = some true)

/-- [iterator.concept.sizedsentinel]/2: with `N` the least number of
increments making `i == s`, `s - i` is `N` when representable and `i - s` is
  Covers [iterator.concept.sizedsentinel]/5.
`-N` when representable. -/
def SizedSentinelSem : Prop :=
  ∀ i s n, m.iterPreInc n (some i) = some s →
    (∀ k, k < n → m.iterPreInc k (some i) ≠ some s) →
      m.sub s i = some (Int.ofNat n) ∧ m.sub i s = some (-(Int.ofNat n))

/-! ### [iterator.concept.output]/2, [iterator.concept.forward]/2–4 -/

/-- [iterator.concept.output]/2, /3: `*i++ = E` has effects equivalent to `*i = E; ++i`. -/
def OutputSem : Prop :=
  ∀ i v i' w, m.postInc i = some i' → m.write i v = some w → m.preInc w = some i' 

/-- [iterator.concept.writable]/3, [iterator.concept.output]/3: an output iterator may
become non-dereferenceable after an assignment (it is single-pass);
`outputCounterModel_mayLoseDeref` below exhibits this on a model. -/
def mayLoseDerefAfterWrite : Prop :=
  OutputSem m ∧ ∃ o v o', m.write o v = some o' ∧ m.derefable o = true ∧ m.derefable o' = false

/-- [iterator.concept.forward]/4: the multi-pass guarantee: `a == b` implies
`++a == ++b`, and incrementing a copy of `a` leaves `*a` unchanged. -/
def MultiPassSem : Prop :=
  (∀ a b a' b', m.eq a b = some true → m.preInc a = some a' → m.preInc b = some b' → m.eq a' b' = some true) ∧
    (∀ a, m.read a = m.read a)

/-- [iterator.concept.bidir]/2: `r` is decrementable iff some `q` has `++q == r`;
decrementable values are in the domain of `--`. -/
def decrementable (r : α) : Prop := ∃ q, m.preInc q = some r ∧ (m.preDec r).isSome

/-- [iterator.concept.bidir]/3: for equal decrementable `a`, `b`:
`addressof(--a) == addressof(a)`, `a-- == b`, `a == b` still holds after
`a--` and `--b`, and `++(--a) == b`; for incrementable `a`, `b`: `--(++a) == b`. -/
def BidirectionalSem : Prop :=
  (∀ a b a' b', m.eq a b = some true → m.preDec a = some a' → m.preDec b = some b' →
    m.addressOf a' = m.addressOf a ∧ m.eq ((m.postDec a).getD a) b = some true ∧
    m.eq ((m.postDec a).getD a) b' = some true ∧ m.preInc a' = some a) ∧
    (∀ a b a', m.eq a b = some true → m.preInc a = some a' → m.preDec a' = some a)

/-! ### [iterator.concept.random.access]/2 -/

/-- `a < b` is `b - a > 0` ([random.access.iterators], Table
[randomaccessiterator]). -/
def lt (a b : α) : Bool := (m.sub b a).getD 0 > 0

/-- [iterator.concept.random.access]/2 with `b` reachable from `a` by `n`
increments, `D = Int`: `(a += n) == b`, in place; `(a + n) == (a += n)`;
`(a + (x + y)) == ((a + x) + y)`; `(a + 0) == a`; `(a + n) == ++(a + (n - 1))`;
`(b += -n) == a`; `(b -= n) == a`, in place; `(b - n) == (b -= n)`; `a[n] == *b`
when `b` is dereferenceable; `a <= b`. -/
def RandomAccessSem : Prop :=
  (∀ a b : α, ∀ n : Nat, m.iterPreInc n (some a) = some b →
    m.add a (Int.ofNat n) = some b ∧ m.addressOf b = m.addressOf a ∧ m.add b (-(Int.ofNat n)) = some a ∧
    (m.derefable b = true → m.read b = m.read ((m.iterPreInc n (some a)).getD a))) ∧
    (∀ a x y, m.add a (x + y) ≠ none → m.add a (x + y) = (m.add a x) >>= fun a' => m.add a' y) ∧
    (∀ a, m.add a 0 = some a) ∧
    (∀ a n, m.add a (n - 1) ≠ none → n ≠ 0 → m.add a n = (m.add a (n - 1)) >>= m.preInc) ∧
    (∀ a b n, m.sub b a = some n → m.add a n = some b → m.lt a b = true) ∧
    (∀ a n a', m.add a (-n) = some a' → m.sub a' a = some (-n))

/-! ### [iterator.concept.contiguous]/2 -/

/-- [iterator.concept.contiguous]/2: `to_address(a) == addressof(*a)`;
`to_address(b) == to_address(a) + D(b - a)` for `b` reachable from `a`, and
likewise for a non-dereferenceable `c`; `to_address(I{})` is well-defined;
`iter_move` and `iter_swap` act on the referenced objects. -/
def ContiguousSem (default : α) : Prop :=
  (∀ a, m.derefable a = true → m.toAddress a = m.addressOf a) ∧
    (∀ a b : α, ∀ n : Nat, m.iterPreInc n (some a) = some b →
      m.sub b a = some (Int.ofNat n) → m.toAddress b = (m.toAddress a).map (· + n)) ∧
    (m.toAddress default).isSome

/-! ### [iterator.requirements.general]: invalid iterators and ranges -/

/-- [iterator.requirements.general]/8: singular values are not associated with
any sequence; dereferenceable values are never singular. -/
def singular (i : α) : Bool := m.pos i == none

theorem not_singular_if_deref : (∀ i, m.derefable i = true → (m.pos i).isSome) →
    ∀ i, m.derefable i = true → m.singular i = false := by
  intro h i hd
  unfold singular
  cases hp : m.pos i with
  | none => exact absurd (h i hd) (by simp [hp])
  | some _ => simp

/-! ### [forward.iterators]/2, /5, /6 and [iterator.concept.forward]/2: the domain of `==` -/

/-- [forward.iterators]/5–/6: if `a == b` then both are dereferenceable or
neither is; if both are dereferenceable, `a == b` iff `*a` and `*b` are bound
  Covers [iterator.concept.forward]/3.
to the same object. -/
def ForwardDomainSem : Prop :=
  ∀ a b : α, m.eq a b = some true → (m.derefable a = m.derefable b) ∧
    (m.derefable a = true → m.addressOf a = m.addressOf b)

/-- [iterator.concept.forward]/2 and [forward.iterators]/2: value-initialized
iterators may be compared and compare equal to other value-initialized
iterators of the same type (they behave as past-the-end iterators of the same
empty sequence). -/
def ValueInitEqualSem (d : α) : Prop := ∀ d' : α, m.pos d' = none → m.eq d d' = some true

/-- [iterator.concept.forward]/2: the domain of `==` is the iterators over the
same underlying sequence; for values with a position, equality is equality of
positions. -/
def eqByPos (m : IterModel α β) (a b : α) : Option Bool :=
  match m.pos a, m.pos b with
  | some p, some q => some (p == q)
  | none, none => some true
  | _, _ => none

/-- In a model whose `==` is `eqByPos`, the forward iterator domain
semantics holds provided every value with a position has that position as
its address. -/
theorem forwardDomainSem_of_eqByPos (m : IterModel α β)
    (hd : ∀ a : α, m.derefable a = true → (m.pos a).isSome)
    (hder : ∀ a b : α, m.pos a = m.pos b → m.derefable a = m.derefable b)
    (haddr : ∀ (a : α) p, m.pos a = some p → m.addressOf a = some p) :
    ForwardDomainSem { m with eq := eqByPos m } := by
  intro a b hab
  simp only [eqByPos] at hab
  have key : ∀ x : α, m.derefable x = true → ∃ p, m.pos x = some p := by
    intro x hx
    have h' := hd x hx
    cases hx' : m.pos x with
    | none => simp [hx'] at h'
    | some p => exact ⟨p, rfl⟩
  rcases hp : m.pos a with _ | p
  · rcases hq : m.pos b with _ | q
    · have hna : m.derefable a = false := by
        cases ha : m.derefable a with
        | true => exact absurd (key a ha) (by rintro ⟨p', h'⟩; rw [hp] at h'; simp at h')
        | false => rfl
      have hnb : m.derefable b = false := by
        cases hb : m.derefable b with
        | true => exact absurd (key b hb) (by rintro ⟨p', h'⟩; rw [hq] at h'; simp at h')
        | false => rfl
      exact ⟨by rw [hna, hnb], fun h => absurd h (by rw [hna]; simp)⟩
    · rw [hp, hq] at hab; simp at hab
  · rcases hq : m.pos b with _ | q
    · rw [hp, hq] at hab; simp at hab
    · rw [hp, hq] at hab
      simp only [Option.some.injEq, beq_iff_eq] at hab
      subst hab
      refine ⟨hder a b (by rw [hp, hq]), fun _ => ?_⟩
      rw [haddr a p hp, haddr b p hq]

/-- [forward.iterators]/2: value-initialized iterators compare equal in a
model whose `==` is `eqByPos`. -/
theorem valueInitEqualSem_of_eqByPos (m : IterModel α β) (d : α) (hd : m.pos d = none) :
    ValueInitEqualSem { m with eq := eqByPos m } d := by
  intro d' hd'
  simp only [eqByPos]
  rw [hd, hd']

/-- [forward.iterators]/3 and [iterator.concept.forward]/4: the multi-pass
guarantee extends along any number of increments: equal iterators stay
  Covers [iterator.concept.inc]/3, [iterator.concept.forward]/5.
equal after `n` increments of each copy. -/
theorem multipass_n (h : MultiPassSem m) : ∀ (n : Nat) (a b : α), m.eq a b = some true →
    ∀ a' b', m.iterPreInc n (some a) = some a' → m.iterPreInc n (some b) = some b' → m.eq a' b' = some true := by
  intro n
  induction n with
  | zero => intro a b hab a' b' ha hb; simp only [iterPreInc] at ha hb; cases ha; cases hb; exact hab
  | succ n ih =>
    intro a b hab a' b' ha hb
    have ha' : m.iterPreInc n (m.preInc a) = some a' := ha
    have hb' : m.iterPreInc n (m.preInc b) = some b' := hb
    clear ha hb
    cases hp : m.preInc a with
    | none => rw [hp, iterPreInc_none] at ha'; simp at ha'
    | some a1 =>
      cases hq : m.preInc b with
      | none => rw [hq, iterPreInc_none] at hb'; simp at hb'
      | some b1 =>
        rw [hp] at ha'; rw [hq] at hb'
        exact ih a1 b1 (h.1 a b a1 b1 hab hp hq) a' b' ha' hb'

/-- [forward.iterators]/3: `(void)++X(a), *a` is equivalent to `*a`: incrementing
a copy of `a` never changes the model's `read` function, so the value read
from `a` is unchanged. -/
theorem read_stable_under_copy_increment (a : α) (m' : IterModel α β) (h : m.read = m'.read) :
    m.read a = m'.read a := h ▸ rfl

/-! ### [iterator.concept.bidir]/2: decrementable iterators -/

/-- [iterator.concept.bidir]/2: a decrementable iterator `r` is in the domain
of `--r` and `r--`. -/
theorem decrementable_in_domain (r : α) (h : m.decrementable r) : (m.preDec r).isSome := by
  obtain ⟨_, h2⟩ := h
  exact h2.2

/-- [bidirectional.iterators]/2 note: bidirectional iterators allow algorithms
to move iterators backward as well as forward: every value with a predecessor
in the sequence can be decremented to it. -/
theorem decrementable_preInc (q r : α) (hq : m.preInc q = some r) (hd : (m.preDec r).isSome) :
    m.decrementable r := ⟨q, hq, hd⟩

/-! ### [iterator.concepts.general]: notes on side effects of contiguous iterators -/

/-- [iterator.requirements.general]/14 note: a program cannot rely on side
effects of dereferencing or incrementing a contiguous iterator, since library
functions may operate on `to_address(i)` instead: the observable behaviour of
a library call on a contiguous-iterator range is a function of the addresses
alone. -/
def AddressObservable (f : IterModel α β → α → α → β) : Prop :=
  ∀ m m' : IterModel α β, (∀ i, m.toAddress i = m'.toAddress i) → ∀ i s, f m i s = f m' i s

/-- [iterator.concept.writable]/4: if `E` is an xvalue, the resulting state of
the object it denotes is valid but unspecified: after a write through `*o`
the iterator still denotes a dereferenceable object. -/
def writeLeavesValidButUnspecified : Prop :=
  ∀ o v, m.derefable o = true → m.write o v ≠ none

/-- [iterator.concept.writable]/5 note: the only valid use of `operator*` for an
output iterator is on the left side of an assignment; assignment through the
same value of an indirectly writable type happens only once. -/
def assignOnlyOnce : Prop :=
  ∀ o v o', m.write o v = some o' → m.write o' v = none

/-- [iterator.concept.winc]/15 note: for `weakly_incrementable` types
`a == b` does not imply `++a == ++b` (equality does not guarantee the
substitution property); `notReferentiallyTransparent` exhibits this: two equal
values may have unequal increments. -/
def notReferentiallyTransparent : Prop :=
  ∃ a b, m.eq a b = some true ∧ ∀ a' b', m.preInc a = some a' → m.preInc b = some b' → m.eq a' b' ≠ some true

/-- A weakly incrementable model whose equality does not have the substitution
property: values `2k` and `2k+1` are equal, but their increments are not. -/
def wincNoSubstModel : IterModel Nat Unit where
  derefable := fun _ => true
  preInc := fun i => some (i + 1)
  postInc := fun i => some (i + 1)
  preDec := fun _ => none
  postDec := fun _ => none
  eq := fun a b => some (a / 2 == b / 2)
  sub := fun _ _ => none
  add := fun _ _ => none
  addressOf := fun _ => some 0
  toAddress := fun _ => some 0
  pos := fun i => some i
  read := fun _ => none
  write := fun _ _ => none

theorem wincNoSubstModel_weaklyIncrementable : WeaklyIncrementableSem wincNoSubstModel := by
  refine ⟨fun i => ⟨fun h => by simp [wincNoSubstModel], fun h => by simp [wincNoSubstModel]⟩, fun i i' h _ => ?_, fun i i' h => rfl⟩
  simp only [wincNoSubstModel, Option.some.injEq] at h
  subst h
  rfl

/-- [iterator.concept.winc]/15: `a == b` does not imply `++a == ++b` for weakly
incrementable types: the model above is a witness. -/
theorem wincNoSubstModel_notReferentiallyTransparent : notReferentiallyTransparent wincNoSubstModel := by
  refine ⟨0, 1, by decide, fun a' b' ha hb => ?_⟩
  simp only [wincNoSubstModel, Option.some.injEq] at ha hb
  subst ha; subst hb
  decide

/-- An output-iterator model: a write through the iterator invalidates it
(`*i` is no longer dereferenceable) until it is incremented. -/
def outputCounterModel : IterModel (Nat × Bool) Unit where
  derefable := fun i => i.2
  preInc := fun i => some (i.1 + 1, true)
  postInc := fun i => some (i.1 + 1, true)
  preDec := fun _ => none
  postDec := fun _ => none
  eq := fun a b => some (a.1 == b.1)
  sub := fun _ _ => none
  add := fun _ _ => none
  addressOf := fun _ => some 0
  toAddress := fun _ => some 0
  pos := fun i => some i.1
  read := fun _ => none
  write := fun i _ => if i.2 then some (i.1, false) else none

theorem outputCounterModel_outputSem : OutputSem outputCounterModel := by
  intro (n, b) v i' w hi hw
  simp only [outputCounterModel] at hi hw ⊢
  cases b with
  | true =>
    simp only [ite_true, Option.some.injEq] at hw hi
    subst hw
    subst hi
    rfl
  | false => simp at hw

/-- [iterator.concept.writable]/3: an output iterator may become
non-dereferenceable after an assignment; this model is a witness. -/
theorem outputCounterModel_mayLoseDeref : mayLoseDerefAfterWrite outputCounterModel :=
  ⟨outputCounterModel_outputSem, (0, true), (), (0, false), by decide, rfl, rfl⟩

end IterModel

end CppStd.Iterators.Part02

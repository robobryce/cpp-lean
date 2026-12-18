import CppStd.Core

/-!
# Shared vocabulary for unit ranges-02

Local definitions that many subclauses of [range.utility]–[range.move.wrap] use:
the exposition-only conversions `to-unsigned-like` / `make-unsigned-like-t`,
a minimal model of object pointers, and the iterator operations that
`ranges::advance` / `ranges::distance` ([iterator.primitives.range]) provide
for `subrange`'s members.
-/

namespace CppStd.Ranges.Part02

/-! ## Requirements on library programs -/

/-- A requirement of the library clauses whose violation has a run-time or
translation-time consequence ([res.on.required], [structure.requirements]):
a proposition together with the class of behavior when it does not hold. -/
structure BehaviorRequirement where
  /-- The stated precondition / expectation. -/
  holds : Prop
  /-- Behavior when it does not hold ([defns.undefined], [defns.unspecified]). -/
  onViolation : CppStd.BehaviorClass := .undefined

/-- A "hard" precondition: violating it is undefined behavior
([structure.requirements]/3, "Expects"). -/
def hardExpects (p : Prop) : BehaviorRequirement := ⟨p, .undefined⟩

/-! ## `to-unsigned-like`, `make-unsigned-like-t` -/

/-- `make-unsigned-like-t<T>` for the integral types used here: the unsigned
type of the same width. A width of `w` bits is an implementation parameter
([basic.fundamental]/3). -/
structure UnsignedWidth where
  /-- Width in bits of the unsigned type, at least 1. -/
  width : Nat
  width_pos : 1 ≤ width
  deriving DecidableEq

instance : Inhabited UnsignedWidth where default := ⟨32, by decide⟩

/-- The modulus `2^width` of an unsigned integer type. -/
def UnsignedWidth.modulus (w : UnsignedWidth) : Nat := 2 ^ w.width

theorem UnsignedWidth.modulus_pos (w : UnsignedWidth) : 1 ≤ w.modulus := Nat.one_le_two_pow

/-- `to-unsigned-like(x)`: the value of `x` converted to the corresponding
unsigned type (`make_unsigned_like_t`), i.e. `x` modulo `2^width`
([expr.conv.integral], [basic.fundamental]/2). -/
def toUnsignedLike (w : UnsignedWidth) (x : Int) : Nat :=
  (x % (w.modulus : Int)).toNat

/-- `to-unsigned-like` of a value in range is the identity. -/
theorem toUnsignedLike_of_lt (w : UnsignedWidth) {x : Int} (h0 : 0 ≤ x)
    (hm : x < w.modulus) : toUnsignedLike w x = x.toNat := by
  unfold toUnsignedLike
  rw [Int.emod_eq_of_lt h0 (by exact_mod_cast hm)]

theorem toUnsignedLike_ofNat (w : UnsignedWidth) {n : Nat} (hm : n < w.modulus) :
    toUnsignedLike w n = n := by
  rw [toUnsignedLike_of_lt w (Int.natCast_nonneg n) (by exact_mod_cast hm)]
  rfl

theorem toUnsignedLike_le (w : UnsignedWidth) (x : Int) : toUnsignedLike w x < w.modulus := by
  unfold toUnsignedLike
  rw [Int.toNat_lt' (by exact_mod_cast w.modulus_pos)]
  exact Int.emod_lt_of_pos x (by exact_mod_cast w.modulus_pos)

/-- Unsigned addition wraps modulo `2^width`. -/
def uadd (w : UnsignedWidth) (a b : Nat) : Nat := toUnsignedLike w (a + b)

/-- Unsigned subtraction wraps modulo `2^width`. -/
def usub (w : UnsignedWidth) (a b : Nat) : Nat := toUnsignedLike w (a - b)

theorem uadd_eq (w : UnsignedWidth) (a b : Nat) : uadd w a b = (a + b) % w.modulus := by
  unfold uadd toUnsignedLike
  have h0 : 0 ≤ ((a : Int) + (b : Int)) := Int.natCast_nonneg (a + b)
  rw [Int.toNat_emod h0 (Int.natCast_nonneg w.modulus)]
  rw [Int.toNat_add (Int.natCast_nonneg a) (Int.natCast_nonneg b), Int.toNat_natCast,
    Int.toNat_natCast, Int.toNat_natCast]

/-- Unsigned subtraction without wrap. -/
theorem usub_of_le (w : UnsignedWidth) {a b : Nat} (hb : b ≤ a) (ha : a < w.modulus) :
    usub w a b = a - b := by
  unfold usub
  have hle : ((a - b : Nat) : Int) ≤ (a : Int) := by rw [Int.natCast_sub hb]; omega
  have hlt : ((a : Int) - (b : Int)) < w.modulus := by
    rw [← Int.natCast_sub hb]; omega
  rw [toUnsignedLike_of_lt w (by omega) hlt]
  rw [← Int.natCast_sub hb]
  rfl

/-- A `difference_type` value converted to unsigned and back, when it is in
range, is unchanged. -/
theorem toUnsignedLike_inj (w : UnsignedWidth) {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : toUnsignedLike w x = toUnsignedLike w y) (hxlt : x < w.modulus)
    (hylt : y < w.modulus) : x = y := by
  rw [toUnsignedLike_of_lt w hx hxlt, toUnsignedLike_of_lt w hy hylt] at h
  omega

/-! ## Object pointers -/

/-- A minimal model of an object pointer `T*`: an address (0 is the null
pointer) and, if it points to an object, that object. Only the properties the
views of this unit use are modelled ([expr.unary.op]/`&`, [conv.ptr]). -/
structure Ptr (T : Type) where
  /-- Address; `0` is `nullptr`. -/
  addr : Nat
  /-- The object pointed to, if any (a past-the-end pointer has none). -/
  obj? : Option T
  deriving Repr

namespace Ptr

/-- The null pointer. -/
def null (T : Type) : Ptr T := ⟨0, none⟩

/-- A pointer to an object at `addr` (`addressof`, `operator->` on an engaged
`movable-box`, [range.move.wrap]). -/
def obj (addr : Nat) (a : T) : Ptr T := ⟨addr, some a⟩

/-- Pointer arithmetic `p + n` ([expr.add]/3): the result is past-the-end
and has no object in this model. -/
def add (p : Ptr T) (n : Nat) : Ptr T := ⟨p.addr + n, none⟩

/-- `p == q` compares addresses ([expr.eq.arrow]). -/
def eq (p q : Ptr T) : Bool := p.addr == q.addr

/-- `*p` when `p` points to an object. -/
def deref? (p : Ptr T) : Option T := p.obj?

theorem add_null (T : Type) (n : Nat) : add (null T) n = ⟨n, none⟩ := by
  simp [add, null]

theorem eq_iff (p q : Ptr T) : eq p q = true ↔ p.addr = q.addr := by simp [eq]

theorem add_ne (p : Ptr T) {n : Nat} (hn : n ≠ 0) : eq (add p n) p = false :=
  beq_false_of_ne (by simp [add]; omega)

end Ptr

/-! ## Iterator operations used by `subrange` -/

/-- The operations on an iterator `I` and sentinel `S` that the members of
`subrange` ([range.subrange]) use; they are the primitive iterator operations
of [iterator.concepts] and the algorithms of [iterator.primitives.range]. -/
structure IterOps (I S : Type) where
  /-- `++i`. -/
  inc : I → I
  /-- `--i` (used only when `bidirectional_iterator<I>`). -/
  dec : I → I
  /-- `i == s`. -/
  eq : I → S → Bool
  /-- `s - i` when `sized_sentinel_for<S, I>` ([iterator.concepts.sizedsentinel]). -/
  diff : I → S → Int
  /-- Whether `I` models `bidirectional_iterator`. -/
  bidirectional : Bool
  /-- Whether `I` models `forward_iterator`. -/
  forward : Bool
  /-- Whether `I` models `copyable`. -/
  copyable : Bool
  /-- Whether `S` models `sized_sentinel_for<S, I>`. -/
  sizedSentinel : Bool

/-- `Steps o i s n`: `s` is reachable from `i` in exactly `n` applications of
`++` ([range.subrange.ctor] "reachable"). -/
inductive IterOps.Steps (o : IterOps I S) : I → S → Nat → Prop where
  | zero {i : I} {s : S} : o.eq i s = true → o.Steps i s 0
  | succ {i : I} {s : S} {n : Nat} : o.eq i s = false → o.Steps (o.inc i) s n → o.Steps i s (n + 1)

namespace IterOps

theorem steps_unique (o : IterOps I S) {i : I} {s : S} {n m : Nat}
    (h₁ : o.Steps i s n) (h₂ : o.Steps i s m) : n = m := by
  induction n generalizing i m with
  | zero =>
    cases h₁ with | zero heq =>
    cases h₂ with
    | zero _ => rfl
    | succ h _ => rw [heq] at h; exact absurd h (by decide)
  | succ n ih =>
    cases h₁ with | succ hne h₁' =>
    cases h₂ with
    | zero heq => rw [heq] at hne; exact absurd hne (by decide)
    | succ _ h₂' => exact congrArg Nat.succ (ih h₁' h₂')

/-- `inc` applied `n` times. -/
def repeatInc (o : IterOps I S) : Nat → I → I
  | 0, i => i
  | n + 1, i => o.repeatInc n (o.inc i)

theorem repeatInc_succ (o : IterOps I S) (n : Nat) (i : I) :
    o.repeatInc n (o.inc i) = o.inc (o.repeatInc n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [repeatInc]; rw [ih (o.inc i), ih i]

/-- `ranges::advance(i, n, s)` for a non-random-access iterator
([iterator.primitives.range]/2.5): increments `i` until `n` increments have
been done or `i == s`, and returns the number of increments not done. -/
def advanceBound (o : IterOps I S) : I → S → Nat → I × Nat
  | i, _, 0 => (i, 0)
  | i, s, n + 1 =>
      if o.eq i s then (i, n + 1) else
        let r := o.advanceBound (o.inc i) s n
        (r.1, r.2)

theorem advanceBound_remaining_le (o : IterOps I S) (i : I) (s : S) (n : Nat) :
    (o.advanceBound i s n).2 ≤ n := by
  induction n generalizing i with
  | zero => simp [advanceBound]
  | succ n ih =>
    simp only [advanceBound]
    split
    · simp
    · have := ih (o.inc i); simp only; omega

/-- `ranges::advance(i, n, s)` advances by `min n k` where `k` is the number of
increments from `i` to `s`. -/
theorem advanceBound_eq (o : IterOps I S) {i : I} {s : S} {k n : Nat}
    (h : o.Steps i s k) :
    ∃ m, m ≤ n ∧ o.advanceBound i s n = (o.repeatInc m i, n - m) ∧
      (k ≤ n → m = k) ∧ (n ≤ k → m = n) := by
  induction n generalizing i k with
  | zero =>
    cases h with
    | zero _ => exact ⟨0, Nat.zero_le _, rfl, fun _ => rfl, fun _ => rfl⟩
    | succ _ _ => exact ⟨0, Nat.zero_le _, rfl, fun hk => absurd hk (by omega), fun _ => rfl⟩
  | succ n ih =>
    cases h with
    | zero heq =>
      simp only [advanceBound]
      rw [ite_eq_left heq]
      exact ⟨0, Nat.zero_le _, rfl, fun _ => rfl, fun h => absurd h (by omega)⟩
    | succ hne hstep =>
      simp only [advanceBound]
      have hnc : ¬(o.eq i s = true) := fun h => Bool.noConfusion (hne ▸ h)
      rw [ite_eq_right hnc]
      obtain ⟨m, hm, hval, hk, hn⟩ := ih hstep
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_, ?_, ?_⟩
      · simp only [hval]
        rw [show o.repeatInc (m + 1) i = o.repeatInc m (o.inc i) from rfl]
        congr 1 <;> omega
      · intro hk'; exact congrArg Nat.succ (hk (Nat.le_of_succ_le_succ hk'))
      · intro hn'; rw [hn (Nat.le_of_succ_le_succ hn')]

/-- `ranges::distance(i, s)` ([iterator.primitives.range]/3): `s - i` when
`S` models `sized_sentinel_for<S, I>`, otherwise the number of increments
needed to reach `s` from `i`, computed with `fuel` increments at most. -/
def rangesDistance (o : IterOps I S) (fuel : Nat) (i : I) (s : S) : Int :=
  if o.sizedSentinel then o.diff i s else
    (fuel - (o.advanceBound i s fuel).2 : Nat)

theorem rangesDistance_sized (o : IterOps I S) (h : o.sizedSentinel = true) (fuel : Nat) (i : I) (s : S) :
    o.rangesDistance fuel i s = o.diff i s := by simp [rangesDistance, h]

theorem rangesDistance_not_sized (o : IterOps I S) (h : o.sizedSentinel = false) (fuel : Nat) (i : I) (s : S) :
    o.rangesDistance fuel i s = (fuel - (o.advanceBound i s fuel).2 : Nat) := by simp [rangesDistance, h]

/-- When `s` is reachable from `i` in `k ≤ fuel` increments, the counting
form of `ranges::distance` returns `k`. -/
theorem rangesDistance_count_of_steps (o : IterOps I S) {i : I} {s : S} {k : Nat}
    (h : o.Steps i s k) {fuel : Nat} (hk : k ≤ fuel) :
    (fuel - (o.advanceBound i s fuel).2 : Nat) = k := by
  obtain ⟨m, hm, hval, hk', _⟩ := advanceBound_eq o h
  rw [hval]
  show (fuel - (fuel - m) : Nat) = k
  rw [hk' hk]
  omega

/-- `decN o k i` applies `--` `k` times (`ranges::advance(i, -k)` for a
bidirectional iterator, [iterator.primitives.range]/2.2). -/
def decN (o : IterOps I S) : Nat → I → I
  | 0, i => i
  | k + 1, i => o.decN k (o.dec i)

/-- `repeatInc` and `decN` are inverse when `--` undoes `++` (the
`decrementable` requirement `--(++a) == b` for `a == b`,
[range.iota.view]/3). -/
theorem IterOps.decN_repeatInc (o : IterOps I S) (h : ∀ i, o.dec (o.inc i) = i) (k : Nat) (i : I) :
    o.decN k (o.repeatInc k i) = i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hr : o.repeatInc (k + 1) i = o.inc (o.repeatInc k i) := by
      rw [show o.repeatInc (k + 1) i = o.repeatInc k (o.inc i) from rfl, o.repeatInc_succ]
    rw [hr, decN, h, ih i]

end IterOps

end CppStd.Ranges.Part02

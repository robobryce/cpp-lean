import CppStd.Strings.Part02.Seq

/-!
# [string.capacity]/11: recommended implementation of `resize_and_overwrite`

The paragraph is a *Recommended* element: it constrains implementation strategy
(no unnecessary copies or allocations; `p` pointing into internal storage;
`*(p + r)` restored to `charT()`), not observable behaviour. It is formalized
by modelling the physical storage of a `basic_string` object, the in-place
strategy the paragraph recommends, and proofs that the strategy is feasible
(it meets the requirements [string.capacity]/7 places on `p`), correct (it
yields exactly the value of the abstract specification), cheap (no reallocation
when `n <= capacity()`, and a larger storage is unavoidable otherwise) and
that restoring `*(p + r)` is what keeps the `data()[size()] == charT()`
invariant of [basic.string.general].
-/

namespace CppStd.Strings.Part02

variable {C A : Type}

/-! ## Physical storage -/

/-- Slots of a `basic_string` object reachable from `data()`; `none` is an
indeterminate value ([basic.indet]). -/
abbrev Storage (C : Type) := List (Option C)

/-- [basic.string.general] The layout of an object with value `v` and
`capacity()` `cap`: `capacity() + 1` slots reachable from `data()`, the first
`size()` holding the characters and slot `size()` holding `charT()`, so that
`data()[i] == operator[](i)` for every `i` in `[0, size()]`. -/
def Layout (t : Traits C) (v : List C) (cap : Nat) (st : Storage C) : Prop :=
  st.length = cap + 1 ∧ st.take v.length = v.map some ∧ st[v.length]? = some (some t.null)

/-- [basic.string.general]: a layout never has `size() > capacity()`. -/
theorem Layout.size_le_cap {t : Traits C} {v : List C} {cap : Nat} {st : Storage C}
    (h : Layout t v cap st) : v.length ≤ cap := by
  obtain ⟨_, _, h3⟩ := h
  have := (List.getElem?_eq_some_iff.mp h3).1
  omega

/-- [basic.string.general]: every value with `size() <= capacity()` has a
layout (the characters, indeterminate slack, and the terminator). -/
theorem Layout.exists (t : Traits C) (v : List C) (cap : Nat) (_h : v.length ≤ cap) :
    Layout t v cap (v.map some ++ [some t.null] ++ List.replicate (cap - v.length) none) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_replicate]; omega
  · simp
  · simp

/-- [string.capacity]/11 "`p` is a pointer into internal storage": the range
`[p, p + n]` is the prefix of the object's own storage, so no character is
copied into `p`. -/
def IntoStorage (st : Storage C) (n : Nat) (p : Storage C) : Prop := p = st.take (n + 1)

/-- Taking the first `n + 1` elements of `b ++ d` gives `b` when `b` has
`n + 1` elements. -/
theorem take_append_of_length_eq : ∀ (b d : List C) (n : Nat), b.length = n + 1 → (b ++ d).take (n + 1) = b
  | [], _, _, h => by simp at h
  | a :: t, d, 0, h => by
    simp only [List.length_cons] at h
    have h0 : t.length = 0 := by omega
    have : t = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp
  | a :: t, d, n + 1, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, List.take_succ_cons, take_append_of_length_eq t d n (by omega)]

/-- Dropping the first `n + 1` elements of `b ++ d` gives `d` when `b` has
`n + 1` elements. -/
theorem drop_append_of_length_eq : ∀ (b d : List C) (n : Nat), b.length = n + 1 → (b ++ d).drop (n + 1) = d
  | [], _, _, h => by simp at h
  | a :: t, d, 0, h => by
    simp only [List.length_cons] at h
    have : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp
  | a :: t, d, n + 1, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, List.drop_succ_cons, drop_append_of_length_eq t d n (by omega)]

/-- [string.capacity]/11 Restoring `*(p + r)` to `charT()` after evaluating *OP*. -/
def restore (t : Traits C) (p : Storage C) (r : Nat) : Storage C := p.set r (some t.null)

/-- [string.capacity]/11 The naive alternative: `p` is a fresh buffer holding a
copy of the characters followed by `n + 1 - size()` indeterminate slots. -/
def copyBuffer (v : List C) (n : Nat) (_h : v.length ≤ n) : Storage C :=
  v.map some ++ List.replicate (n + 1 - v.length) none

/-! ## Feasibility: buffers that meet the requirements of [string.capacity]/7 -/

/-- [string.capacity]/7: a copy buffer meets the requirements on `p`. -/
theorem copyBuffer_rawBuffer (t : Traits C) (hr : t.EqRefl) (v : List C) (n : Nat) (hv : v.length ≤ n) :
    RawBuffer t v n (copyBuffer v n hv) := by
  refine ⟨?_, v.take (min v.length n), ?_, View.compare_self t hr _⟩
  · simp [copyBuffer, List.length_replicate]; omega
  · have hk : min v.length n = v.length := Nat.min_eq_left hv
    have h2 : v.length ≤ (List.map some v).length := by simp
    simp only [copyBuffer, hk, List.take_append_of_le_length h2]
    rw [← List.map_take]

/-- [string.capacity]/11 with /7: when `n <= capacity()` the prefix of the
internal storage is a valid `p`: `[p, p + n]` is a valid range and
`this->compare(0, k, p, k) == 0` for `k = min(size(), n)`. -/
theorem intoStorage_rawBuffer (t : Traits C) (hr : t.EqRefl) {v : List C} {cap : Nat} {st : Storage C}
    (hl : Layout t v cap st) (n : Nat) (hn : n ≤ cap) : RawBuffer t v n (st.take (n + 1)) := by
  obtain ⟨h1, h2, _⟩ := hl
  refine ⟨?_, v.take (min v.length n), ?_, View.compare_self t hr _⟩
  · simp only [List.length_take, h1]
    exact Nat.min_eq_left (by omega)
  · have hk : min v.length n ≤ v.length := Nat.min_le_left _ _
    have e1 : (st.take (n + 1)).take (min v.length n) = st.take (min v.length n) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have e2 : st.take (min v.length n) = (st.take v.length).take (min v.length n) := by
      rw [List.take_take, Nat.min_eq_left hk]
    rw [e1, e2, h2, List.map_take]

/-- [string.capacity]/11: an internal `p` needs storage for `n + 1` slots, so
the capacity of the storage it points into is at least `n`; with the capacity
of the original storage this is possible exactly when `n <= capacity()`. -/
theorem intoStorage_capacity {v' : List C} {cap' : Nat} {st' : Storage C} {n : Nat} {p : Storage C}
    (hl : Layout t v' cap' st') (hp : IntoStorage st' n p) (hraw : RawBuffer t v' n p) : n ≤ cap' := by
  obtain ⟨h1, _, _⟩ := hl
  obtain ⟨hlen, _⟩ := hraw
  rw [hp, List.length_take, h1] at hlen
  omega

/-! ## The recommended strategy -/

/-- Second component of a successful outcome; other outcomes are unchanged. -/
def Outcome.snd {α β : Type} : Outcome (α × β) → Outcome β
  | .ok (_, b) => .ok b
  | .throws e => .throws e
  | .undefined => .undefined
  | .hardenedViolation => .hardenedViolation

/-- [string.capacity]/10–11 The recommended implementation of
`resize_and_overwrite(n, op)` on an object with storage `st` when
`n <= capacity()`: no copy and no allocation — `p` is the prefix `[data(),
data() + n]` of the internal storage, *OP* is evaluated there with `m = n`,
its buffer becomes the new prefix of the storage (slots beyond `p + n` are
untouched), and `*(p + r)` is restored to `charT()`. Returns the storage and
the value afterwards; undefined when *OP*'s preconditions are violated. -/
def inPlace (t : Traits C) (st : Storage C) (n : Nat) (op : Storage C → Nat → OpResult C) :
    Outcome (Storage C × List C) :=
  if ResizeAndOverwritePre n (op (st.take (n + 1)) n) then
    match determinate ((op (st.take (n + 1)) n).buf.take (op (st.take (n + 1)) n).r.toNat) with
    | some v =>
      .ok (restore t ((op (st.take (n + 1)) n).buf ++ st.drop (n + 1)) (op (st.take (n + 1)) n).r.toNat, v)
    | none => .undefined
  else .undefined

/-- [string.capacity]/10–11: the value produced by the in-place strategy is
exactly the value `[p, p + r)` of the abstract specification applied to the
same buffer, so the recommendation is unobservable. -/
theorem inPlace_value (t : Traits C) (st : Storage C) (n : Nat)
    (op : Storage C → Nat → OpResult C) :
    (inPlace t st n op).snd = resizeAndOverwrite n (st.take (n + 1)) op := by
  unfold inPlace resizeAndOverwrite
  simp only [Outcome.snd]
  cases hp : decide (ResizeAndOverwritePre n (op (st.take (n + 1)) n))
  · simp only [ite_eq_right (by simpa using hp)]
  · simp only [ite_eq_left (by simpa using hp)]
    cases hd : determinate ((op (st.take (n + 1)) n).buf.take (op (st.take (n + 1)) n).r.toNat)
    · rfl
    · rfl

/-- [string.capacity]/9: `determinate l = some w` says exactly that `l` is `w`
with every character wrapped. -/
theorem determinate_map : ∀ {l : List (Option C)} {w : List C},
    determinate l = some w → l = w.map some
  | [], w, h => by cases h; rfl
  | some c :: r, w, h => by
    cases w with
    | nil => simp [determinate, Option.map_eq_some_iff] at h
    | cons d q =>
      simp only [determinate, Option.map_eq_some_iff] at h
      obtain ⟨q', hr, hw⟩ := h
      cases hw
      simp only [List.map_cons]
      rw [determinate_map (l := r) (w := q) hr]
  | none :: _, _, h => by simp [determinate] at h

/-- [string.capacity]/10–11: when the preconditions hold, the in-place
strategy succeeds, keeps the capacity (hence the storage, i.e. no allocation),
leaves the slots beyond `p + n` untouched, and leaves a valid layout whose
terminator is the restored `*(p + r)`. -/
theorem inPlace_ok (t : Traits C) (v : List C) (cap : Nat) (st : Storage C) (n : Nat)
    (op : Storage C → Nat → OpResult C) (hl : Layout t v cap st) (hn : n ≤ cap)
    (hb : (op (st.take (n + 1)) n).buf.length = n + 1)
    (hp : ResizeAndOverwritePre n (op (st.take (n + 1)) n)) :
    ∃ st' w, inPlace t st n op = .ok (st', w) ∧
      Layout t w cap st' ∧ st'.drop (n + 1) = st.drop (n + 1) ∧
      st'.take (n + 1) = restore t (op (st.take (n + 1)) n).buf (op (st.take (n + 1)) n).r.toNat ∧
      w.length = (op (st.take (n + 1)) n).r.toNat := by
  obtain ⟨h1, _, _⟩ := hl
  have hp' : ResizeAndOverwritePre n (op (st.take (n + 1)) n) := hp
  unfold ResizeAndOverwritePre at hp
  obtain ⟨-, -, h0, hn', hd⟩ := hp
  have hlen : st.length = cap + 1 := h1
  have hrn : (op (st.take (n + 1)) n).r.toNat ≤ n := Int.toNat_le_toNat hn'
  have hrbuf : (op (st.take (n + 1)) n).r.toNat ≤ (op (st.take (n + 1)) n).buf.length := by
    omega
  have ht : ((op (st.take (n + 1)) n).buf ++ st.drop (n + 1)).take (op (st.take (n + 1)) n).r.toNat
      = (op (st.take (n + 1)) n).buf.take (op (st.take (n + 1)) n).r.toNat := by
    simp only [List.take_append_of_le_length hrbuf]
  have hbuflen : ((op (st.take (n + 1)) n).buf ++ st.drop (n + 1)).length = st.length := by
    simp [List.length_append, List.length_drop]; omega
  have hprefix : ((op (st.take (n + 1)) n).buf ++ st.drop (n + 1)).take (n + 1)
      = (op (st.take (n + 1)) n).buf := take_append_of_length_eq _ _ _ hb
  obtain ⟨w, hw⟩ : ∃ w, determinate ((op (st.take (n + 1)) n).buf.take (op (st.take (n + 1)) n).r.toNat)
      = some w := by
    cases hw : determinate ((op (st.take (n + 1)) n).buf.take (op (st.take (n + 1)) n).r.toNat)
    · simp [hw] at hd
    · exact ⟨_, rfl⟩
  have hwm : (op (st.take (n + 1)) n).buf.take (op (st.take (n + 1)) n).r.toNat = w.map some :=
    determinate_map hw
  have hwlen : w.length = (op (st.take (n + 1)) n).r.toNat := by
    have := determinate_length _ _ hw
    simp only [List.length_take] at this
    omega
  have hrlt : (op (st.take (n + 1)) n).r.toNat <
      ((op (st.take (n + 1)) n).buf ++ st.drop (n + 1)).length := by omega
  refine ⟨restore t ((op (st.take (n + 1)) n).buf ++ st.drop (n + 1)) (op (st.take (n + 1)) n).r.toNat,
    w, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, hwlen⟩
  · unfold inPlace
    rw [ite_eq_left hp', hw]
  · simp [restore, hbuflen, hlen]
  · rw [hwlen, restore, List.take_set, ht, hwm]
    exact List.set_eq_of_length_le (by simp [hwlen])
  · rw [hwlen, restore, List.getElem?_set_self hrlt]
  · unfold restore
    rw [List.drop_set, ite_eq_left (Nat.lt_succ_of_le hrn), drop_append_of_length_eq _ _ _ hb]
  · unfold restore
    rw [List.take_set, hprefix]

/-- [string.capacity]/10–11: after an in-place call the object is valid
(`size() <= capacity()`, `size() <= max_size()` when `n <= max_size()`), keeps
its capacity and storage identity (no allocation), so nothing outside the range
`[p, p + n)` named in /10 is invalidated. -/
theorem inPlace_post_valid (I : Impl) (t : Traits C) (s : Str C A) (v : List C) (cap : Nat) (st : Storage C)
    (n : Nat) (op : Storage C → Nat → OpResult C) (hl : Layout t v cap st) (hcap : s.cap = cap)
    (hn : n ≤ cap) (hm : n ≤ I.maxSize) (hb : (op (st.take (n + 1)) n).buf.length = n + 1)
    (hp : ResizeAndOverwritePre n (op (st.take (n + 1)) n)) :
    ∃ st' w, inPlace t st n op = .ok (st', w) ∧ Str.Valid I { s with val := w } ∧
      capacity { s with val := w } = cap ∧ ¬ ReferencesInvalidated s { s with val := w } := by
  obtain ⟨st', w, hok, hlay, - , -, hwlen⟩ := inPlace_ok t v cap st n op hl hn hb hp
  have hrn : w.length ≤ n := by
    unfold ResizeAndOverwritePre at hp
    rw [hwlen]
    exact Int.toNat_le_toNat hp.2.2.2.1
  refine ⟨st', w, hok, ?_, hcap, ?_⟩
  · simp only [Str.Valid]
    exact ⟨by rw [hcap]; exact Layout.size_le_cap hlay, by omega⟩
  · simp [ReferencesInvalidated]

/-- [string.capacity]/11: *OP* may write anywhere in `[p, p + n]`; if it
writes something other than `charT()` into `p + r` and the implementation
does not restore that slot, the `data()[size()] == charT()` invariant of
[basic.string.general] is broken. -/
theorem noRestore_breaks_layout : ¬ Layout charTraits ['a'] 3 [some 'a', some 'x', none, some '\x00'] := by
  unfold Layout
  decide

/-- [string.capacity]/11: the in-place strategy with exactly that *OP*
restores the slot and leaves a valid layout, with the specified value. -/
example : inPlace charTraits [some 'a', some 'b', none, some '\x00'] 3
    (fun p _ => ⟨p.set 1 (some 'x'), 1, false, false⟩) =
    .ok ([some 'a', some '\x00', none, some '\x00'], ['a']) := by decide

example : Layout charTraits ['a'] 3 [some 'a', some '\x00', none, some '\x00'] := by
  unfold Layout
  decide

/-- [string.capacity]/11: when `n > capacity()` the prefix of the old storage
is too short to be `p`, so `p` cannot point into it: a new, larger storage (a
reallocation) is necessary exactly in this case, and only then. -/
theorem intoStorage_old_too_small {t : Traits C} {v : List C} {cap : Nat} {st : Storage C} {n : Nat}
    {p : Storage C} (hl : Layout t v cap st) (hp : IntoStorage st n p) (hn : cap < n) :
    ¬ RawBuffer t v n p := by
  obtain ⟨h1, _, _⟩ := hl
  intro hraw
  obtain ⟨hlen, _⟩ := hraw
  rw [hp, List.length_take, h1, Nat.min_eq_right (by omega)] at hlen
  omega

/-- [string.capacity]/11: if `p` points into the storage that exists when *OP*
runs, that storage has capacity at least `n`; so for `n > capacity()` every
strategy following the recommendation has a larger capacity afterwards. -/
theorem intoStorage_grows {t : Traits C} {_v v' : List C} {cap cap' : Nat} {_st st' : Storage C}
    {n : Nat} {p : Storage C} (hl : Layout t v' cap' st') (hp : IntoStorage st' n p)
    (hraw : RawBuffer t v' n p) (hn : cap < n) : cap < cap' := by
  have := intoStorage_capacity hl hp hraw
  omega

end CppStd.Strings.Part02

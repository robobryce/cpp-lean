import CppStd.Ranges.Part05.Concat

/-!
# [range.concat.iterator] Class `concat_view::iterator`
-/

namespace CppStd.Ranges.Part05

/-- The state of a `concat_view::iterator<Const>` ([range.concat.iterator]/1):
the exposition-only members `parent_` (the view; a pointer in the draft) and
`it_`, the `variant<iterator_t<maybe-const<Const, Views>>...>` modeled as the
index of the alternative together with the underlying iterator's offset;
`none` is `valueless_by_exception()`. -/
structure ConcatIter (α : Type) where
  /-- `parent_` -/
  parent : ConcatView α
  /-- `it_` -/
  it : Option (Nat × Nat)
  deriving Repr

/-! ### Private members -/

/-- [range.concat.iterator]/3: `satisfy<N>()`: if `N` is not the last view and
the iterator of view `N` is at its end, move to the begin of view `N + 1` and
recurse. -/
def Pack.satisfy (P : Pack α) (n : Nat) (p : Nat) : Nat × Nat :=
  if n + 1 < P.count ∧ p == P.sizeAt n then P.satisfy (n + 1) 0 else (n, p)
termination_by P.count - n
decreasing_by
  · rename_i h; omega

theorem Pack.satisfy_eq (P : Pack α) (n p : Nat) :
    P.satisfy n p = if n + 1 < P.count ∧ p == P.sizeAt n then P.satisfy (n + 1) 0 else (n, p) := by
  rw [Pack.satisfy]

/-- [range.concat.iterator]/4: `prev<N>()`. -/
def Pack.prev (P : Pack α) (n : Nat) (p : Nat) : Nat × Nat :=
  if n = 0 then (0, p - 1)
  else if p = 0 then P.prev (n - 1) (P.sizeAt (n - 1))
  else (n, p - 1)
termination_by n

theorem Pack.prev_eq (P : Pack α) (n p : Nat) :
    P.prev n p = if n = 0 then (0, p - 1)
  else if p = 0 then P.prev (n - 1) (P.sizeAt (n - 1))
  else (n, p - 1) := by
  rw [Pack.prev]

/-- [range.concat.iterator]/5: `advance-fwd<N>(offset, steps)` with an explicit
fuel (the number of views after `N`); the offset is the position of the current
iterator in view `N`. -/
def Pack.advanceFwdAux (P : Pack α) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, n, p, steps => (n, p + steps)
  | fuel + 1, n, p, steps =>
      if n + 1 = P.count then (n, p + steps)
      else if p + steps < P.sizeAt n then (n, p + steps)
      else P.advanceFwdAux fuel (n + 1) 0 (p + steps - P.sizeAt n)

theorem Pack.advanceFwdAux_zero (P : Pack α) (n p steps : Nat) :
    P.advanceFwdAux 0 n p steps = (n, p + steps) := rfl

theorem Pack.advanceFwdAux_succ (P : Pack α) (fuel n p steps : Nat) :
    P.advanceFwdAux (fuel + 1) n p steps =
      if n + 1 = P.count then (n, p + steps)
      else if p + steps < P.sizeAt n then (n, p + steps)
      else P.advanceFwdAux fuel (n + 1) 0 (p + steps - P.sizeAt n) := rfl

/-- [range.concat.iterator]/5: `advance-fwd<N>(offset, steps)` for an iterator
in view `n` of the pack. -/
def Pack.advanceFwd (P : Pack α) (n p steps : Nat) : Nat × Nat :=
  P.advanceFwdAux (P.count - n) n p steps

theorem Pack.advanceFwd_eq (P : Pack α) (n p steps : Nat) (hn : n < P.count) :
    P.advanceFwd n p steps = if n + 1 = P.count then (n, p + steps)
  else if p + steps < P.sizeAt n then (n, p + steps)
  else P.advanceFwd (n + 1) 0 (p + steps - P.sizeAt n) := by
  obtain ⟨m, hm⟩ : ∃ m, P.count - n = m + 1 := ⟨P.count - (n + 1), by omega⟩
  rw [show P.advanceFwd n p steps = P.advanceFwdAux (P.count - n) n p steps from rfl, hm,
    P.advanceFwdAux_succ]
  have hm' : m = P.count - (n + 1) := by omega
  rw [hm']
  rfl

/-- [range.concat.iterator]/6: `advance-bwd<N>(offset, steps)`. -/
def Pack.advanceBwd (P : Pack α) (n : Nat) (p : Nat) (steps : Nat) : Nat × Nat :=
  if n = 0 then (n, p - steps)
  else if p ≥ steps then (n, p - steps)
  else P.advanceBwd (n - 1) (P.sizeAt (n - 1)) (steps - p)
termination_by n

theorem Pack.advanceBwd_eq (P : Pack α) (n p steps : Nat) :
    P.advanceBwd n p steps = if n = 0 then (n, p - steps)
  else if p ≥ steps then (n, p - steps)
  else P.advanceBwd (n - 1) (P.sizeAt (n - 1)) (steps - p) := by
  rw [Pack.advanceBwd]

/-! ### Public members -/

/-- [range.concat.view]/7: `begin()` constructs
`iterator(this, in_place_index<0>, ranges::begin(std::get<0>(views_)))` and
calls `satisfy<0>()`. -/
def ConcatView.begin' (P : ConcatView α) : ConcatIter α :=
  { parent := P, it := some (P.satisfy 0 0) }

/-- [range.concat.view]/8: the result of `end()`. -/
inductive ConcatEnd (α : Type) where
  /-- `iterator<is-const>(this, in_place_index<N - 1>, ranges::end(...))`. -/
  | iterator (last : Nat × Nat)
  /-- `default_sentinel`. -/
  | defaultSentinel
  deriving Repr

/-- [range.concat.view]/8: `end()` returns an iterator at the end of the last
view if `all-forward<is-const, Views...>` and the last view is common, and
`default_sentinel` otherwise. -/
def ConcatView.end' (P : ConcatView α) (c : Bool) (vs : List ViewType) : ConcatEnd α :=
  if allForward c vs ∧ (vs.getLast?.map (·.commonAt c) |>.getD true) then
    .iterator (P.count - 1, P.sizeAt (P.count - 1))
  else .defaultSentinel

/-- [range.concat.iterator]/8: the converting constructor from `iterator<!Const>`
keeps the alternative and the underlying iterator. -/
def ConcatIter.toConst (x : ConcatIter α) : ConcatIter α := x

/-- [range.concat.iterator]/10: `operator*` returns `std::visit([](auto&& it) { return *it; }, it_)`;
`none` when the iterator is valueless or out of range. -/
def ConcatIter.deref (x : ConcatIter α) : Option α :=
  x.it.bind fun (n, p) => x.parent.readAt n p

/-- [range.concat.iterator]/12: `operator++`: `++std::get<i>(it_); satisfy<i>(); return *this`. -/
def ConcatIter.next (x : ConcatIter α) : ConcatIter α :=
  { x with it := x.it.map fun (n, p) => x.parent.satisfy n (p + 1) }

/-- [range.concat.iterator]/14: `operator++(int)` returns void and is `++*this`. -/
def ConcatIter.postInc (x : ConcatIter α) : Unit × ConcatIter α := ((), x.next)

/-- [range.concat.iterator]/15: `operator--`: `prev<i>(); return *this`. -/
def ConcatIter.prevIter (x : ConcatIter α) : ConcatIter α :=
  { x with it := x.it.map fun (n, p) => x.parent.prev n p }

/-- [range.concat.iterator]/17: `operator+=(n)`: for `n > 0`,
`advance-fwd<i>(std::get<i>(it_) - ranges::begin(...), n)`; for `n < 0`,
`advance-bwd<i>(..., -n)`; nothing for `n = 0`. -/
def ConcatIter.add (x : ConcatIter α) (n : Int) : ConcatIter α :=
  if 0 < n then
    { x with it := x.it.map fun (n', p) => x.parent.advanceFwd n' p n.toNat }
  else if n < 0 then
    { x with it := x.it.map fun (n', p) => x.parent.advanceBwd n' p (-n).toNat }
  else x

/-- [range.concat.iterator]/19: `operator-=(n)` is `*this += -n`. -/
def ConcatIter.sub (x : ConcatIter α) (n : Int) : ConcatIter α := x.add (-n)

/-- [range.concat.iterator]/20: `operator[](n)` is `*((*this) + n)`. -/
def ConcatIter.getElem (x : ConcatIter α) (n : Int) : Option α := (x.add n).deref

/-- [range.concat.iterator]/21: `operator==(x, y)` is `x.it_ == y.it_`. -/
def ConcatIter.equal (x y : ConcatIter α) : Bool := x.it == y.it

/-- [range.concat.iterator]/23: `operator==(it, default_sentinel)`: the
alternative is the last view and the iterator is at its end. -/
def ConcatIter.eqDefaultSentinel (x : ConcatIter α) : Bool :=
  match x.it with
  | some (n, p) => n == x.parent.count - 1 && p == x.parent.sizeAt n
  | none => false

/-- The order of two variants: different alternatives are ordered by index,
the same alternative by its value. -/
def variantLt (nx px ny py : Nat) : Bool :=
  if nx ≠ ny then nx < ny else px < py

/-- [range.concat.iterator]/25: `operator<` on iterators is `x.it_ < y.it_`;
`>`, `<=` and `>=` are defined from it. -/
def ConcatIter.lt (x y : ConcatIter α) : Bool :=
  match x.it, y.it with
  | some (nx, px), some (ny, py) => variantLt nx px ny py
  | _, _ => false

/-- [range.concat.iterator]/38: `iter_move(it)` is `ranges::iter_move` on the
underlying iterator; in the model the rvalue reference is the value. -/
def ConcatIter.iterMove (x : ConcatIter α) : Option α := x.deref

/-- Replace the element at offset `p` of a range object. -/
def Under.setElem (u : Under α) (p : Nat) (v : α) : Under α := { u with elems := u.elems.set p v }

theorem Under.setElem_self [Inhabited α] (u : Under α) (p : Nat) (h : p < u.elems.length) :
    u.setElem p (u.elems.getD p default) = u := by
  simp only [setElem, List.getD_eq_getElem u.elems p h, List.set_getElem_self u.elems p h]

/-- Setting an element to itself has no effect. -/
theorem Under.setElem_getElem (u : Under α) (p : Nat) (h : p < u.elems.length) :
    u.setElem p u.elems[p] = u := by
  simp only [setElem, List.set_getElem_self u.elems p h]

/-- The effect of [range.concat.iterator]/41 `iter_swap(x, y)` on the pack:
`ranges::iter_swap` when both iterators are over the same view (the same
alternative), `ranges::swap(*x, *y)` otherwise; either way the two elements
are exchanged and nothing else changes. -/
def Pack.swapAt [Inhabited α] (P : Pack α) (nx px ny py : Nat) : Pack α :=
  let u := (P.views.getD nx default).setElem px ((P.views.getD ny default).elems.getD py default)
  let v := (P.views.getD ny default).setElem py ((P.views.getD nx default).elems.getD px default)
  { views := (P.views.set nx u).set ny v
    notEmpty := by
      intro h
      have hl := congrArg List.length h
      simp only [List.length_set, List.length_nil] at hl
      have hc := P.count_pos
      rw [count] at hc
      omega }

/-! ### Properties of the private members -/

/-- The global offset of a non-valueless iterator (`0` when valueless). -/
def ConcatIter.global (x : ConcatIter α) : Nat :=
  x.it.map (fun (n, p) => x.parent.global n p) |>.getD 0

theorem ConcatIter.global_of (x : ConcatIter α) (q : Nat × Nat) (hit : x.it = some q) :
    x.global = x.parent.global q.1 q.2 := by simp only [global, hit, Option.map_some, Option.getD_some]

theorem ConcatIter.global_eq (x : ConcatIter α) {n p : Nat} (hit : x.it = some (n, p)) :
    x.global = x.parent.global n p := x.global_of (n, p) hit

theorem ConcatIter.global_mk (P : Pack α) (q : Nat × Nat) :
    (⟨P, some q⟩ : ConcatIter α).global = P.global q.1 q.2 := rfl

/-- `satisfy<N>()` keeps the position in the concatenation: the global offset
is unchanged. -/
theorem Pack.satisfy_global (P : Pack α) : ∀ (m n p : Nat), n + m = P.count → n < P.count →
    P.global (P.satisfy n p).1 (P.satisfy n p).2 = P.global n p := by
  intro m
  induction m with
  | zero => intro n p h hn; omega
  | succ m ih =>
      intro n p h hn
      rw [P.satisfy_eq]
      by_cases hcond : n + 1 < P.count ∧ p == P.sizeAt n
      · rw [ite_eq_left hcond]
        rw [ih (n + 1) 0 (by omega) (by omega)]
        have hp : p = P.sizeAt n := of_decide_eq_true hcond.2
        rw [P.global_succ]
        simp only [global_def, hp]
      · rw [ite_eq_right hcond]

/-- After `satisfy<N>()` the iterator is normalized: it is inside a view of the
pack, and either at the last view or not at the end of its view. -/
theorem Pack.satisfy_normalized (P : Pack α) : ∀ (m n p : Nat), n + m = P.count → n < P.count →
    (P.satisfy n p).1 < P.count ∧
      ((P.satisfy n p).1 + 1 = P.count ∨ (P.satisfy n p).2 ≠ P.sizeAt (P.satisfy n p).1) := by
  intro m
  induction m with
  | zero => intro n p h hn; omega
  | succ m ih =>
      intro n p h hn
      rw [P.satisfy_eq]
      by_cases hcond : n + 1 < P.count ∧ p == P.sizeAt n
      · rw [ite_eq_left hcond]; exact ih (n + 1) 0 (by omega) (by omega)
      · rw [ite_eq_right hcond]
        simp only
        refine ⟨hn, ?_⟩
        by_cases hc : n + 1 = P.count
        · exact Or.inl hc
        · exact Or.inr fun hp => hcond ⟨by omega, beq_iff_eq.2 hp⟩

/-- For a valid iterator (at or before the end of its view), `satisfy<N>()`
leaves it strictly inside its view unless it is at the last view. -/
theorem Pack.satisfy_normalized' (P : Pack α) : ∀ (m n p : Nat), n + m = P.count → n < P.count →
    p ≤ P.sizeAt n →
    (P.satisfy n p).1 < P.count ∧
      ((P.satisfy n p).1 + 1 = P.count ∨ (P.satisfy n p).2 < P.sizeAt (P.satisfy n p).1) := by
  intro m
  induction m with
  | zero => intro n p h hn _; omega
  | succ m ih =>
      intro n p h hn hp
      rw [P.satisfy_eq]
      by_cases hcond : n + 1 < P.count ∧ p == P.sizeAt n
      · rw [ite_eq_left hcond]
        exact ih (n + 1) 0 (by omega) (by omega) (Nat.zero_le _)
      · rw [ite_eq_right hcond]
        simp only
        refine ⟨hn, ?_⟩
        by_cases hc : n + 1 = P.count
        · exact Or.inl hc
        · refine Or.inr ?_
          have hpne : p ≠ P.sizeAt n := fun hp' => hcond ⟨by omega, beq_iff_eq.2 hp'⟩
          omega

/-- `prev<N>()` steps back by one element of the concatenation, provided the
iterator is not at the begin of the concatenation. -/
theorem Pack.prev_global (P : Pack α) : ∀ (n p : Nat), n < P.count → 0 < P.global n p →
    P.global (P.prev n p).1 (P.prev n p).2 = P.global n p - 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro p hn hg
      rw [P.prev_eq]
      by_cases h0 : n = 0
      · subst h0
        rw [ite_eq_left rfl]
        simp only [global_def, Pack.offsetOf_zero, Nat.zero_add] at hg ⊢ <;> omega
      · by_cases hp : p = 0
        · rw [ite_eq_right h0, ite_eq_left hp]
          subst hp
          have hprev : n - 1 < P.count := by omega
          have hn' : n - 1 + 1 = n := by omega
          have hpos : 0 < P.global (n - 1) (P.sizeAt (n - 1)) := by
            rw [← P.global_succ, hn']
            simp only [global_def, Nat.add_zero] at hg ⊢ <;> omega
          rw [ih (n - 1) (by omega) (P.sizeAt (n - 1)) hprev hpos]
          rw [← P.global_succ, hn']
        · rw [ite_eq_right h0, ite_eq_right hp]
          simp only [global_def] <;> omega

/-- `advance-fwd<N>` advances by `steps` elements of the concatenation. -/
theorem Pack.advanceFwd_global (P : Pack α) : ∀ (m n p steps : Nat), n + m = P.count → n < P.count →
    P.global (P.advanceFwd n p steps).1 (P.advanceFwd n p steps).2 = P.global n p + steps := by
  intro m
  induction m with
  | zero => intro n p steps h hn; omega
  | succ m ih =>
      intro n p steps h hn
      rw [P.advanceFwd_eq n p steps hn]
      by_cases hc : n + 1 = P.count
      · rw [ite_eq_left hc]; simp only [global_def]; omega
      · rw [ite_eq_right hc]
        by_cases hl : p + steps < P.sizeAt n
        · rw [ite_eq_left hl]; simp only [global_def]; omega
        · rw [ite_eq_right hl]
          rw [ih (n + 1) 0 (p + steps - P.sizeAt n) (by omega) (by omega), P.global_succ n]
          simp only [global_def]
          omega

/-- `advance-bwd<N>` moves back by `steps` elements of the concatenation. -/
theorem Pack.advanceBwd_global (P : Pack α) : ∀ (n p steps : Nat), n < P.count → p ≤ P.sizeAt n →
    P.global (P.advanceBwd n p steps).1 (P.advanceBwd n p steps).2 = P.global n p - steps := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro p steps hn hp
      rw [P.advanceBwd_eq]
      by_cases h0 : n = 0
      · subst h0
        rw [ite_eq_left rfl]
        simp only [global_def, Pack.offsetOf_zero, Nat.zero_add] <;> omega
      · rw [ite_eq_right h0]
        by_cases hge : p ≥ steps
        · rw [ite_eq_left hge]; simp only [global_def]; omega
        · rw [ite_eq_right hge]
          have hprev : n - 1 < P.count := by omega
          have hn' : n - 1 + 1 = n := by omega
          rw [ih (n - 1) (by omega) (P.sizeAt (n - 1)) (steps - p) hprev (Nat.le_refl _)]
          rw [← P.global_succ, hn']
          simp only [global_def]
          omega

/-! ### Properties of the public members -/

/-- `operator*` yields the element of the concatenation at the iterator's
global offset. -/
theorem ConcatIter.deref_eq (x : ConcatIter α) {n p : Nat} (hn : n < x.parent.count)
    (hp : p < x.parent.sizeAt n) (hit : x.it = some (n, p)) :
    x.deref = x.parent.elementAt (x.parent.global n p) := by
  simp only [deref, hit, Option.bind_some]
  rw [x.parent.global_def, x.parent.elementAt_eq hn hp]

/-- `begin()` is at global offset `0`. -/
theorem ConcatView.begin_global (P : ConcatView α) : P.begin'.global = 0 := by
  rw [show P.begin' = (⟨P, some (P.satisfy 0 0)⟩ : ConcatIter α) from rfl, ConcatIter.global_mk,
    ← P.offsetOf_zero]
  exact Pack.satisfy_global P (P.count - 0) 0 0 (by omega) (P.count_pos)

/-- `begin()` is normalized. -/
theorem ConcatView.begin_normalized (P : ConcatView α) :
    (P.satisfy 0 0).1 < P.count ∧
      ((P.satisfy 0 0).1 + 1 = P.count ∨ (P.satisfy 0 0).2 < P.sizeAt (P.satisfy 0 0).1) :=
  Pack.satisfy_normalized' P (P.count - 0) 0 0 (by omega) (P.count_pos) (Nat.zero_le _)

/-- `operator++` advances the global offset by one. -/
theorem ConcatIter.next_global (x : ConcatIter α) {n p : Nat} (hn : n < x.parent.count)
    (hit : x.it = some (n, p)) : x.next.global = x.global + 1 := by
  simp only [next, hit, Option.map_some, ConcatIter.global_mk]
  rw [Pack.satisfy_global x.parent (x.parent.count - n) n (p + 1) (by omega) hn,
    ConcatIter.global_eq x hit]
  simp only [x.parent.global_def]
  omega

/-- `operator++` keeps the iterator inside the pack. -/
theorem ConcatIter.next_lt (x : ConcatIter α) {n p : Nat} (hn : n < x.parent.count)
    (hit : x.it = some (n, p)) :
    ∃ n' p', x.next.it = some (n', p') ∧ n' < x.parent.count := by
  rw [next, hit]
  simp only [Option.map_some]
  exact ⟨_, _, rfl, (Pack.satisfy_normalized x.parent (x.parent.count - n) n (p + 1) (by omega) hn).1⟩

/-- `operator--` steps back by one element when not at the begin. -/
theorem ConcatIter.prevIter_global (x : ConcatIter α) {n p : Nat} (hn : n < x.parent.count)
    (hg : 0 < x.global) (hit : x.it = some (n, p)) : x.prevIter.global = x.global - 1 := by
  simp only [prevIter, hit, Option.map_some, ConcatIter.global_mk]
  rw [ConcatIter.global_eq x hit] at hg ⊢
  exact Pack.prev_global x.parent n p hn hg

/-- `operator+=(n)` with `n > 0` advances the global offset by `n`. -/
theorem ConcatIter.add_global_pos (x : ConcatIter α) {n p : Nat} (hn : n < x.parent.count)
    (k : Nat) (hk : 0 < k) (hit : x.it = some (n, p)) :
    (x.add k).global = x.global + k := by
  rw [add, hit, ite_eq_left (by omega), Int.toNat_natCast]
  simp only [Option.map_some, ConcatIter.global_mk]
  rw [ConcatIter.global_eq x hit]
  exact Pack.advanceFwd_global x.parent (x.parent.count - n) n p k (by omega) hn

/-- `operator+=(n)` with `n < 0` moves the global offset back by `-n`. -/
theorem ConcatIter.add_global_neg (x : ConcatIter α) {n p : Nat} (hn : n < x.parent.count)
    (hp : p ≤ x.parent.sizeAt n) (k : Int) (hk : k < 0) (hit : x.it = some (n, p)) :
    (x.add k).global = x.global - (-k).toNat := by
  rw [add, hit, ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [Option.map_some, ConcatIter.global_mk]
  rw [ConcatIter.global_eq x hit]
  exact Pack.advanceBwd_global x.parent n p (-k).toNat hn hp

/-- `operator+=(0)` does nothing. -/
theorem ConcatIter.add_zero (x : ConcatIter α) : (x.add 0).global = x.global := by
  simp [add, Int.lt_irrefl]

/-- `operator-=` moves back by `n`. -/
theorem ConcatIter.sub_eq (x : ConcatIter α) (n : Int) : x.sub n = x.add (-n) := rfl

/-- `operator-=(n)` with `n > 0` moves back by `n`. -/
theorem ConcatIter.sub_global (x : ConcatIter α) {n p : Nat} (hn : n < x.parent.count)
    (hp : p ≤ x.parent.sizeAt n) (k : Nat) (hk : 0 < k) (hit : x.it = some (n, p)) :
    (x.sub k).global = x.global - k := by
  rw [sub_eq, add_global_neg x hn hp (-(k : Int)) (by omega) hit]
  simp

/-- The sum of the sizes of the views with index in `[a, b)`. -/
def Pack.sumSizes (P : Pack α) (a b : Nat) : Nat := P.offsetOf b - P.offsetOf a

/-- [range.concat.iterator]/31: `operator-(x, y)`: when `x` is in a later view
than `y`, `d_y + s + d_x` where `d_y` is the distance from `y`'s iterator to
the end of its view, `s` the sum of the sizes of the views with index in
`[i_y + 1, i_x)` and `d_x` the offset of `x`'s iterator in its view; when `x`
is in an earlier view, `-(y - x)`; in the same view, the difference of the
underlying iterators. -/
def Pack.diffIter (P : Pack α) (nx px ny py : Nat) : Int :=
  if nx > ny then
    ((P.sizeAt ny - py) + P.sumSizes (ny + 1) nx + px : Int)
  else if nx < ny then -(P.diffIter ny py nx px)
  else (px : Int) - (py : Int)

/-- [range.concat.iterator]/33: `operator-(x, default_sentinel)` is
`-(d_x + s)` where `d_x` is the distance from `x`'s iterator to the end of its
view and `s` the sum of the sizes of the views with index in
`[i_x + 1, sizeof...(Views))`. -/
def Pack.diffDefault (P : Pack α) (nx px : Nat) : Int :=
  -((P.sizeAt nx - px) + P.sumSizes (nx + 1) P.count : Int)

/-- [range.concat.iterator]/36: `operator-(default_sentinel, x)` is `-(x - default_sentinel)`. -/
def Pack.diffDefaultRev (P : Pack α) (nx px : Nat) : Int := -(P.diffDefault nx px)

/-- [range.concat.iterator]/31: for iterators inside their views,
`x - y` is the difference of global offsets. -/
theorem Pack.diffIter_eq (P : Pack α) (nx px ny py : Nat) (hnx : nx < P.count)
    (hny : ny < P.count) (hpx : px ≤ P.sizeAt nx) (hpy : py ≤ P.sizeAt ny) :
    P.diffIter nx px ny py = (P.global nx px : Int) - (P.global ny py : Int) := by
  induction nx using Nat.strongRecOn with
  | _ nx ih =>
      rw [diffIter]
      by_cases h1 : nx > ny
      · rw [ite_eq_left h1]
        have hsucc : P.offsetOf (ny + 1) = P.offsetOf ny + P.sizeAt ny := P.offsetOf_succ ny
        have hle : P.offsetOf (ny + 1) ≤ P.offsetOf nx := P.offsetOf_le_of_le _ _ (by omega)
        simp only [sumSizes, global_def, Int.natCast_add, Int.natCast_sub hle]
        omega
      · rw [ite_eq_right h1]
        by_cases h2 : nx < ny
        · rw [ite_eq_left h2]
          rw [P.diffIter_eq ny py nx px hny hnx hpy hpx]
          simp only [global_def]; omega
        · rw [ite_eq_right h2]
          have hnx' : nx = ny := by omega
          subst hnx'
          simp only [global_def]; omega

/-- [range.concat.iterator]/33: `x - default_sentinel` is the negative distance
from `x` to the end of the concatenation. -/
theorem Pack.diffDefault_eq (P : Pack α) (nx px : Nat) (hnx : nx < P.count) :
    P.diffDefault nx px = (P.global nx px : Int) - (P.size : Int) := by
  rw [diffDefault]
  simp only [sumSizes, size, global_def]
  have hsucc : P.offsetOf (nx + 1) = P.offsetOf nx + P.sizeAt nx := P.offsetOf_succ nx
  have hle : P.offsetOf (nx + 1) ≤ P.offsetOf P.count := P.offsetOf_le_of_le _ _ (by omega)
  omega

/-- [range.concat.iterator]/36: `default_sentinel - x` is the distance from `x`
to the end of the concatenation. -/
theorem Pack.diffDefaultRev_eq (P : Pack α) (nx px : Nat) (hnx : nx < P.count) :
    P.diffDefaultRev nx px = (P.size : Int) - (P.global nx px : Int) := by
  rw [diffDefaultRev, P.diffDefault_eq nx px hnx]; omega

/-- For a normalized iterator, `it == default_sentinel` iff its global offset
is the size of the concatenation. -/
theorem ConcatIter.eqDefaultSentinel_iff (P : Pack α) (n p : Nat) (hn : n < P.count)
    (hnorm : n + 1 = P.count ∨ p < P.sizeAt n) :
    (⟨P, some (n, p)⟩ : ConcatIter α).eqDefaultSentinel = true ↔ P.global n p = P.size := by
  simp only [eqDefaultSentinel]
  by_cases hlast : n + 1 = P.count
  · have hcn : (n == P.count - 1) = true := by simp; omega
    rw [hcn, Bool.true_and]
    have hsz : P.offsetOf n + P.sizeAt n = P.offsetOf P.count := by
      rw [← P.offsetOf_succ n, hlast]
    constructor
    · intro h
      have hp : p = P.sizeAt n := of_decide_eq_true h
      simp only [Pack.global_def, hp, Pack.size]
      exact hsz
    · intro hg
      have hp : p = P.sizeAt n := by
        simp only [Pack.global_def, Pack.size] at hg
        omega
      exact decide_eq_true hp
  · have hp : p < P.sizeAt n := hnorm.resolve_left hlast
    have hlt : P.offsetOf n + p < P.offsetOf (n + 1) := by
      rw [P.offsetOf_succ n]; exact Nat.add_lt_add_left hp _
    have hle2 : P.offsetOf (n + 1) ≤ P.offsetOf P.count := P.offsetOf_le_of_le _ _ (by omega)
    have hnl : n ≠ P.count - 1 := by omega
    constructor
    · intro h
      exact absurd (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1) hnl
    · intro hg
      rw [Pack.global_def, Pack.size] at hg
      omega

/-- [range.concat.iterator]/25: for iterators at or before the end of their
views and normalized, `x < y` compares the global offsets. -/
theorem ConcatIter.lt_iff (P : Pack α) (nx px ny py : Nat)
    (hnx : nx < P.count) (hny : ny < P.count) (hpy : py ≤ P.sizeAt ny)
    (hnormx : nx + 1 = P.count ∨ px < P.sizeAt nx)
    (hnormy : ny + 1 = P.count ∨ py < P.sizeAt ny) :
    (⟨P, some (nx, px)⟩ : ConcatIter α).lt ⟨P, some (ny, py)⟩ = true ↔
      P.global nx px < P.global ny py := by
  simp only [lt]
  rw [variantLt]
  by_cases hne : nx ≠ ny
  · rw [ite_eq_left hne]
    by_cases hlt : nx < ny
    · rw [decide_eq_true hlt]
      have hpx' : px < P.sizeAt nx := hnormx.resolve_left (by omega)
      have hlt1 : P.offsetOf nx + px < P.offsetOf (nx + 1) := by
        rw [P.offsetOf_succ nx]; exact Nat.add_lt_add_left hpx' _
      have hle1 : P.offsetOf (nx + 1) ≤ P.offsetOf ny := P.offsetOf_le_of_le _ _ (by omega)
      simp only [Pack.global_def, true_iff]
      omega
    · have hgt : ny < nx := by omega
      rw [decide_eq_false (by omega : ¬ nx < ny)]
      have hpy' : py < P.sizeAt ny := hnormy.resolve_left (by omega)
      have hlt2 : P.offsetOf ny + py < P.offsetOf (ny + 1) := by
        rw [P.offsetOf_succ ny]; exact Nat.add_lt_add_left hpy' _
      have hle2 : P.offsetOf (ny + 1) ≤ P.offsetOf nx := P.offsetOf_le_of_le _ _ (by omega)
      simp only [Pack.global_def, Bool.false_eq_true, false_iff]
      omega
  · have heq : nx = ny := by omega
    subst heq
    rw [ite_eq_right hne]
    simp only [decide_eq_true_eq, Pack.global_def]
    omega

theorem Pack.swapAt_views [Inhabited α] (P : Pack α) (nx px ny py : Nat) :
    (P.swapAt nx px ny py).views =
      (P.views.set nx ((P.views.getD nx default).setElem px ((P.views.getD ny default).elems.getD py default))).set ny
        ((P.views.getD ny default).setElem py ((P.views.getD nx default).elems.getD px default)) := rfl

/-- `count` is unchanged by `iter_swap`. -/
theorem Pack.swapAt_count [Inhabited α] (P : Pack α) (nx px ny py : Nat) :
    (P.swapAt nx px ny py).count = P.count := by
  simp [swapAt, count, List.length_set]

/-- Looking up an index in a doubly set list. -/
theorem List.getElem?_set_set {α : Type} (l : List α) (i j : Nat) (a b : α) (n : Nat) :
    ((l.set i a).set j b)[n]? =
      if n = j ∧ n < l.length then some b
      else if n = i ∧ n < l.length then some a
      else l[n]? := by
  have hl1 : ∀ (m : Nat) (c : α), m < (l.set i c).length ↔ m < l.length := fun m c => by
    simp only [List.length_set]
  have hl2 : ∀ (m : Nat) (c : α), m < ((l.set i a).set j c).length ↔ m < l.length := fun m c => by
    simp only [List.length_set]
  by_cases h1 : n = j ∧ n < l.length
  · rw [ite_eq_left h1, h1.1, List.getElem?_set_self ((hl1 j a).2 (h1.1 ▸ h1.2))]
  · rw [ite_eq_right h1]
    by_cases hj : n = j
    · have hjl : ¬ j < l.length := fun h => h1 ⟨hj, by rw [hj]; exact h⟩
      rw [hj, List.getElem?_eq_none (by simp only [List.length_set]; omega),
        List.getElem?_eq_none (by omega), ite_eq_right (fun h => hjl h.2)]
    · by_cases h2 : n = i ∧ n < l.length
      · have hji : j ≠ i := by
          intro h
          apply hj
          rw [h2.1]
          exact h.symm
        rw [ite_eq_left h2, h2.1, List.getElem?_set_ne hji,
          List.getElem?_set_self (by rw [← h2.1]; exact h2.2)]
      · rw [ite_eq_right h2, List.getElem?_set_ne (Ne.symm hj)]
        by_cases hnl : n < l.length
        · have hi : n ≠ i := fun h => h2 ⟨h, hnl⟩
          rw [List.getElem?_set_ne (Ne.symm hi)]
        · rw [List.getElem?_eq_none (by simp only [List.length_set]; omega),
            List.getElem?_eq_none (by omega)]

/-- `iter_swap` exchanges the two elements and leaves every other element
unchanged. -/
theorem Pack.swapAt_readAt [Inhabited α] (P : Pack α) (nx px ny py : Nat)
    (hnx : nx < P.count) (hny : ny < P.count) (hpx : px < P.sizeAt nx) (hpy : py < P.sizeAt ny)
    (hne : nx ≠ ny) :
    (P.swapAt nx px ny py).readAt nx px = P.readAt ny py ∧
      (P.swapAt nx px ny py).readAt ny py = P.readAt nx px ∧
      ∀ n p, n ≠ nx → n ≠ ny → (P.swapAt nx px ny py).readAt n p = P.readAt n p := by
  have hl : nx < P.views.length := by rw [← count]; exact hnx
  have hl' : ny < P.views.length := by rw [← count]; exact hny
  have hpx' : px < (P.views.getD nx default : Under α).elems.length := by
    have h := hpx
    rw [P.sizeAt_eq nx hnx] at h
    rw [List.getD_eq_getElem _ _ hl]; exact h
  have hpy' : py < (P.views.getD ny default : Under α).elems.length := by
    have h := hpy
    rw [P.sizeAt_eq ny hny] at h
    rw [List.getD_eq_getElem _ _ hl']; exact h
  have hval : ((P.views.getD nx default).setElem px ((P.views.getD ny default).elems.getD py default)).read px
      = (P.views.getD ny default).read py := by
    simp only [Under.setElem, Under.read]
    rw [List.getElem?_set_self hpx', List.getD_eq_getElem _ _ hpy']
    exact (List.getElem?_eq_getElem hpy').symm
  have hval' : ((P.views.getD ny default).setElem py ((P.views.getD nx default).elems.getD px default)).read py
      = (P.views.getD nx default).read px := by
    simp only [Under.setElem, Under.read]
    rw [List.getElem?_set_self hpy', List.getD_eq_getElem _ _ hpx']
    exact (List.getElem?_eq_getElem hpx').symm
  have horig : P.readAt ny py = (P.views.getD ny default).read py ∧
      P.readAt nx px = (P.views.getD nx default).read px := by
    constructor
    · rw [P.readAt_eq ny py hny, List.getD_eq_getElem _ _ hl']; rfl
    · rw [P.readAt_eq nx px hnx, List.getD_eq_getElem _ _ hl]; rfl
  have hswap : ∀ n p, (P.swapAt nx px ny py).readAt n p =
      (match
        ((P.views.set nx ((P.views.getD nx default).setElem px ((P.views.getD ny default).elems.getD py default))).set ny
          ((P.views.getD ny default).setElem py ((P.views.getD nx default).elems.getD px default)))[n]? with
      | some u => u.read p
      | none => none) := by
    intro n p
    show (match (P.swapAt nx px ny py).views[n]? with | some u => u.read p | none => none) = _
    rw [P.swapAt_views]
  constructor
  · rw [hswap nx px, List.getElem?_set_set, ite_eq_right (by simp [hne]), ite_eq_left (by simp [hl])]
    dsimp only
    rw [horig.1]
    exact hval
  · constructor
    · rw [hswap ny py, List.getElem?_set_set, ite_eq_left (by simp [hl'])]
      dsimp only
      rw [horig.2]
      exact hval'
    · intro n p hn1 hn2
      rw [hswap n p, List.getElem?_set_set, ite_eq_right (by simp [hn2]), ite_eq_right (by simp [hn1])]
      show (match P.views[n]? with | some u => u.read p | none => none) = P.readAt n p
      rfl

/-- `iter_swap` preserves the sizes of the views. -/
theorem Pack.swapAt_sizeAt [Inhabited α] (P : Pack α) (nx px ny py : Nat) (n : Nat) :
    (P.swapAt nx px ny py).sizeAt n = P.sizeAt n := by
  show (match (P.swapAt nx px ny py).views[n]? with | some u => u.size | none => 0) = P.sizeAt n
  rw [P.swapAt_views, List.getElem?_set_set]
  by_cases h1 : n = ny ∧ n < P.views.length
  · have hny' : ny < P.views.length := by rw [← h1.1]; exact h1.2
    rw [ite_eq_left h1, P.sizeAt_eq n (by rw [count]; exact h1.2), List.getD_eq_getElem _ _ hny']
    dsimp only
    simp only [Under.setElem, Under.size, List.length_set, h1.1]
  · rw [ite_eq_right h1]
    by_cases h2 : n = nx ∧ n < P.views.length
    · have hnx' : nx < P.views.length := by rw [← h2.1]; exact h2.2
      rw [ite_eq_left h2, P.sizeAt_eq n (by rw [count]; exact h2.2), List.getD_eq_getElem _ _ hnx']
      dsimp only
      simp only [Under.setElem, Under.size, List.length_set, h2.1]
    · rw [ite_eq_right h2]
      rfl

/-- Two packs with the same views are equal. -/
theorem Pack.views_ext {α : Type} {P Q : Pack α} (h : P.views = Q.views) : P = Q := by
  cases P
  cases Q
  subst h
  rfl

/-- `iter_swap` on the same element has no effect. -/
theorem Pack.swapAt_same [Inhabited α] (P : Pack α) (nx px : Nat) (hnx : nx < P.count)
    (hpx : px < P.sizeAt nx) : P.swapAt nx px nx px = P := by
  have hl : nx < P.views.length := hnx
  have hpx' : px < (P.views.getD nx default : Under α).elems.length := by
    have h := hpx
    rw [P.sizeAt_eq nx hnx] at h
    rw [List.getD_eq_getElem _ _ hl]; exact h
  have hpx'' : px < (P.views[nx] : Under α).elems.length := by
    rw [← List.getD_eq_getElem _ _ hl]; exact hpx'
  refine Pack.views_ext ?_
  simp only [swapAt]
  rw [List.set_set, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hpx'', Under.setElem_getElem]
  exact List.set_getElem_self _ _ hl

end CppStd.Ranges.Part05

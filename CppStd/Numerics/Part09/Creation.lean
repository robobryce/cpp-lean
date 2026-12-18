import CppStd.Numerics.Part09.Permute

/-!
# [simd.creation] Creation and [simd.alg] Algorithms
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-! ## Creation -/

theorem size_nil {T : Type} : (SimdVec.nil : SimdVec T).size = 0 := rfl

theorem append_nil {T : Type} (x : SimdVec T) : (SimdVec.nil.append x) = x := rfl

theorem getElem_eq_of_idx_eq {T : Type} {x : SimdVec T} {i j : Nat} (h : i = j)
    (h1 : i < x.size) (h2 : j < x.size) : x[i]'h1 = x[j]'h2 := by
  subst h; rfl

theorem append_nil_right {T : Type} (x : SimdVec T) : (x.append SimdVec.nil) = x :=
  SimdVec.ext (List.append_nil _)

/-- Helper: sizes stay below `n` after dropping a positive width, while
`x.size ≤ n + 1`. -/
theorem drop_size_le {T : Type} {x : SimdVec T} {w n : Nat} (hw : 0 < w) (h : x.size ≤ n + 1) :
    (x.drop w).size ≤ n := by
  rw [size_drop]
  calc x.size - w ≤ (n + 1) - w := Nat.sub_le_sub_right h w
    _ ≤ (n + 1) - 1 := Nat.sub_le_sub_left hw _
    _ = n := Nat.add_sub_cancel n 1

theorem drop_size_pos {T : Type} {x : SimdVec T} {w : Nat} (h : w < x.size) : 0 < (x.drop w).size := by
  rw [size_drop]; exact Nat.sub_pos_of_lt h

theorem getElem_take {T : Type} {x : SimdVec T} {n i : Nat} (h : i < (x.take n).size) :
    (x.take n)[i]'(h) = x[i]'(by
      rw [size_take] at h; exact Nat.lt_of_lt_of_le h (Nat.min_le_right n x.size)) :=
  List.getElem_take (xs := x.elems) (h := h)

theorem getElem_drop {T : Type} {x : SimdVec T} {n i : Nat} (h : i < (x.drop n).size) :
    (x.drop n)[i]'(h) = x[n + i]'(by rw [size_drop] at h; omega) :=
  List.getElem_drop (xs := x.elems) (h := h)

theorem sub_div {w n : Nat} (h : w ≤ n) (hw : w ≠ 0) : (n - w) / w = n / w - 1 := by
  have hw' : 0 < w := Nat.pos_of_ne_zero hw
  have h1 : n / w ≥ 1 := (Nat.one_le_div_iff hw').2 h
  have h5 : n = w * (n / w - 1 + 1) + n % w := by
    rw [Nat.sub_add_cancel h1]; exact (Nat.div_add_mod n w).symm
  rw [Nat.mul_add, Nat.mul_one] at h5
  have h2 : n - w = n % w + w * (n / w - 1) := by omega
  have h3 : (n % w + w * (n / w - 1)) / w = n % w / w + (n / w - 1) :=
    Nat.add_mul_div_left _ _ hw'
  rw [Nat.div_eq_of_lt (Nat.mod_lt _ hw')] at h3
  rw [← h2] at h3
  omega

/-- Auxiliary for `chunks`: splits off chunks of width `w` while the vector
has more than `w` elements; `fuel` is an upper bound on the remaining size. -/
def chunksAux {T : Type} (w : Nat) : Nat → SimdVec T → List (SimdVec T)
  | 0, _ => []
  | fuel + 1, x =>
      if x.size ≤ w then [x]
      else x.take w :: chunksAux w fuel (x.drop w)

/-- The chunks of `x` of width `w` ([simd.creation]/1-3): `x.size() / w`
chunks of width `w`, plus one final chunk of width `x.size() % w` when that
is not `0`. -/
def chunks {T : Type} (w : Nat) (x : SimdVec T) : List (SimdVec T) :=
  if x.size = 0 then [] else chunksAux w x.size x

theorem nil_eq_of_size_zero {T : Type} {x : SimdVec T} (h : x.size = 0) : x = SimdVec.nil :=
  SimdVec.ext (List.eq_nil_of_length_eq_zero (by simpa only [size_eq] using h))

/-- Every chunk has width `w`, except possibly the last one ([simd.creation]/3). -/
theorem chunksAux_size {T : Type} (w : Nat) (hw : 0 < w) :
    ∀ (fuel : Nat) (x : SimdVec T), x.size ≤ fuel →
      ∀ c ∈ chunksAux w fuel x, c.size = w ∨ c.size < w := by
  intro fuel
  induction fuel with
  | zero =>
    intro x _ c hc
    exact absurd hc (List.not_mem_nil (a := c))
  | succ n ih =>
    intro x hf c hc
    rw [chunksAux] at hc
    by_cases hlt : x.size ≤ w
    · rw [ite_eq_left hlt] at hc
      rw [List.mem_singleton.1 hc]
      rcases Nat.lt_or_eq_of_le hlt with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [ite_eq_right hlt] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inl (by rw [size_take]; exact Nat.min_eq_left (Nat.le_of_lt (Nat.not_le.1 hlt)))
      · exact ih _ (drop_size_le hw hf) _ hc

/-- [simd.creation]/4-6: `cat` / `concat_with` concatenates a list of
vectors (right fold of `append`). -/
def catList {T : Type} (xs : List (SimdVec T)) : SimdVec T :=
  xs.foldr SimdVec.append (SimdVec.nil)

@[simp] theorem catList_cons {T : Type} (a : SimdVec T) (as : List (SimdVec T)) :
    catList (a :: as) = a.append (catList as) := rfl

@[simp] theorem catList_nil {T : Type} : catList ([] : List (SimdVec T)) = SimdVec.nil := rfl

theorem catList_size {T : Type} (xs : List (SimdVec T)) :
    (catList xs).size = (xs.map SimdVec.size).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [catList_cons, List.map_cons, List.sum_cons, size_append, ih]

theorem catList_getElem {T : Type} (a : SimdVec T) (as : List (SimdVec T)) {i : Nat}
    (h : i < (catList (a :: as)).size) (hi : i < a.size) :
    (catList (a :: as))[i]'(h) = a[i]'(hi) := by
  show (a.append (catList as))[i]'(by rw [← catList_cons]; exact h) = _
  exact getElem_append_left hi

theorem catList_getElem_right {T : Type} (a : SimdVec T) (as : List (SimdVec T)) {i : Nat}
    (h : i < (catList (a :: as)).size) (hi : a.size ≤ i) :
    (catList (a :: as))[i]'(h) = (catList as)[i - a.size]'(by
      rw [catList_size]
      have h2 := catList_size (a :: as)
      simp only [List.map_cons, List.sum_cons] at h2 ⊢
      omega) := by
  show (a.append (catList as))[i]'(by rw [← catList_cons]; exact h) = _
  exact List.getElem_append_right hi

/-- The chunks of `x` concatenated give back `x` ([simd.creation]/3). -/
theorem chunksAux_append {T : Type} (w : Nat) (hw : 0 < w) :
    ∀ (fuel : Nat) (x : SimdVec T), x.size ≤ fuel →
      catList (chunksAux w fuel x) = x := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hf
    have hx : x = SimdVec.nil := nil_eq_of_size_zero (Nat.le_zero.1 (by simpa only [size_eq] using hf))
    rw [hx, chunksAux]
    rfl
  | succ n ih =>
    intro x hf
    simp only [chunksAux]
    by_cases hlt : x.size ≤ w
    · rw [ite_eq_left hlt, catList_cons, catList_nil]; exact append_nil_right _
    · rw [ite_eq_right hlt, catList_cons, ih (x.drop w) (drop_size_le hw hf),
        take_append_drop w x]

/-- [simd.creation]/3: the `i`-th element of the `j`-th chunk is `x[i + j * w]`. -/
theorem chunksAux_getElem {T : Type} (w : Nat) (hw : 0 < w) :
    ∀ (fuel : Nat) (x : SimdVec T) (j i : Nat), (hf : x.size ≤ fuel) →
      (hj : j < (chunksAux w fuel x).length) → (hi : i < w) →
      (hi' : i < ((chunksAux w fuel x)[j]'hj).size) → (hlt : i + j * w < x.size) →
      ((chunksAux w fuel x)[j]'hj)[i]'hi' = x[i + j * w]'hlt := by
  intro fuel
  induction fuel with
  | zero => intro x j i _ hj; simp [chunksAux] at hj
  | succ n ih =>
    intro x j i hf
    by_cases hx : x.size ≤ w
    · have hdef : chunksAux w (n + 1) x = [x] := by rw [chunksAux, ite_eq_left hx]
      rw [hdef]
      intro hj hi hi' hlt
      have hj0 : j = 0 := by rw [List.length_singleton] at hj; omega
      subst hj0
      show x[i]'hi' = x[i + 0 * w]'hlt
      simp only [Nat.zero_mul, Nat.add_zero]
    · have hdef : chunksAux w (n + 1) x = x.take w :: chunksAux w n (x.drop w) := by
        rw [chunksAux, ite_eq_right hx]
      rw [hdef]
      intro hj hi hi' hlt
      cases j with
      | zero =>
        have hi2 : i < (x.take w).size := hi'
        show (x.take w)[i]'hi' = x[i + 0 * w]'hlt
        rw [getElem_take hi2]
        simp only [Nat.zero_mul, Nat.add_zero]
      | succ m =>
        have hi2 : i + m * w < (x.drop w).size := by
          rw [size_drop]
          refine Nat.lt_sub_iff_add_lt.2 ?_
          have e : i + m * w + w = i + (m + 1) * w := by rw [Nat.succ_mul]; omega
          exact e ▸ hlt
        have hjm : m < (chunksAux w n (x.drop w)).length := by rw [List.length_cons] at hj; omega
        show ((chunksAux w n (x.drop w))[m]'hjm)[i]'hi' = _
        rw [ih (x.drop w) m i (drop_size_le hw hf) hjm hi hi' hi2, getElem_drop hi2]
        simp only [Nat.succ_mul]
        have e : w + (i + m * w) = i + (m * w + w) := by omega
        exact getElem_eq_of_idx_eq e _ _

/-- The chunks concatenated give back `x` ([simd.creation]/3). -/
theorem chunks_append {T : Type} (w : Nat) (hw : 0 < w) (x : SimdVec T) :
    catList (chunks w x) = x := by
  unfold chunks
  by_cases h0 : x.size = 0
  · rw [ite_eq_left h0]
    rw [nil_eq_of_size_zero h0]
    rfl
  · rw [ite_eq_right h0]
    exact chunksAux_append w hw x.size x (Nat.le_refl _)

/-- [simd.creation]/2-3: the number of chunks is `x.size() / w` plus one if
`x.size() % w ≠ 0`. -/
theorem chunksAux_length {T : Type} (w : Nat) (hw : w ≠ 0) :
    ∀ (fuel : Nat) (x : SimdVec T), 0 < x.size → x.size ≤ fuel →
      (chunksAux w fuel x).length = x.size / w + if x.size % w = 0 then 0 else 1 := by
  intro fuel
  induction fuel with
  | zero => intro x h hf; omega
  | succ n ih =>
    intro x hpos hf
    simp only [chunksAux]
    by_cases hx : x.size ≤ w
    · rw [ite_eq_left hx, List.length_singleton]
      rcases Nat.lt_or_eq_of_le hx with h | h
      · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, ite_eq_right (by omega)]
      · rw [h, Nat.div_self (Nat.pos_of_ne_zero hw), ite_eq_left (Nat.mod_self w)]
    · have hxw : w ≤ x.size := Nat.le_of_lt (Nat.not_le.1 hx)
      rw [ite_eq_right hx, List.length_cons,
        ih (x.drop w) (drop_size_pos (Nat.not_le.1 hx)) (drop_size_le (Nat.pos_of_ne_zero hw) hf)]
      rw [size_drop, sub_div hxw hw, ← Nat.mod_eq_sub_mod hxw]
      have : 1 ≤ x.size / w := (Nat.one_le_div_iff (Nat.pos_of_ne_zero hw)).2 hxw
      omega

/-- [simd.creation]/2-3 for `chunks`. -/
theorem chunks_length {T : Type} (w : Nat) (x : SimdVec T) (hw : w ≠ 0) :
    (chunks w x).length = x.size / w + if x.size % w = 0 then 0 else 1 := by
  unfold chunks
  by_cases h0 : x.size = 0
  · rw [ite_eq_left h0, h0]
    simp
  · rw [ite_eq_right h0]
    exact chunksAux_length w hw x.size x (Nat.pos_of_ne_zero h0) (Nat.le_refl _)

/-- Auxiliary for `chunks_of_dvd`: if the size is divisible by `w`, all chunks
have width `w`. -/
theorem chunksAux_size_of_dvd {T : Type} (w : Nat) (hw : w ≠ 0) :
    ∀ (fuel : Nat) (x : SimdVec T), 0 < x.size → x.size ≤ fuel → x.size % w = 0 →
      ∀ c ∈ chunksAux w fuel x, c.size = w := by
  intro fuel
  induction fuel with
  | zero => intro x h hf hd c hc; omega
  | succ n ih =>
    intro x hpos hf hd c hc
    rw [chunksAux] at hc
    by_cases hx : x.size ≤ w
    · rw [ite_eq_left hx] at hc
      have : x.size = w := by
        rcases Nat.lt_or_eq_of_le hx with h | h
        · rw [Nat.mod_eq_of_lt h] at hd; omega
        · exact h
      rw [List.mem_singleton.1 hc, this]
    · rw [ite_eq_right hx] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [size_take, Nat.min_eq_left (Nat.le_of_lt (Nat.not_le.1 hx))]
      · exact ih (x.drop w) (drop_size_pos (Nat.not_le.1 hx)) (drop_size_le (Nat.pos_of_ne_zero hw) hf)
          (by rw [size_drop, ← Nat.mod_eq_sub_mod (Nat.le_of_lt (Nat.not_le.1 hx))]; exact hd) c hc

/-- [simd.creation]/3: if `x.size() % w == 0` the result is an array of
`x.size() / w` chunks, each of width `w`. -/
theorem chunks_of_dvd {T : Type} (w : Nat) (x : SimdVec T) (hw : w ≠ 0) (hd : x.size % w = 0) :
    (chunks w x).length = x.size / w ∧ ∀ c ∈ chunks w x, c.size = w := by
  unfold chunks
  by_cases h0 : x.size = 0
  · rw [ite_eq_left h0, h0]
    exact ⟨by simp, fun c hc => absurd hc (List.not_mem_nil (a := c))⟩
  · rw [ite_eq_right h0]
    have h := chunksAux_length w hw x.size x (Nat.pos_of_ne_zero h0) (Nat.le_refl _)
    rw [ite_eq_left hd] at h
    exact ⟨h, chunksAux_size_of_dvd w hw x.size x (Nat.pos_of_ne_zero h0) (Nat.le_refl _) hd⟩

/-- [simd.creation]/3: `split_by` is `chunks` with `T::size() == w`, and `cat`
of the chunks recovers the input. -/
theorem catList_chunks {T : Type} (w : Nat) (hw : 0 < w) (x : SimdVec T) :
    catList (chunks w x) = x := chunks_append w hw x

/-- [simd.creation]/8: `iota<T>` with `T::size() == n` and an arithmetic element type:
`T([](typename T::value_type i) { return i; })`, i.e. the generator applied to each index. -/
def iota (n : Nat) : SimdVec Nat := SimdVec.ofFn n (fun i => i)

theorem iota_size (n : Nat) : (iota n).size = n := SimdVec.size_ofFn n _

/-- [simd.creation]/8: `iota<T>[i] = i`. -/
theorem iota_nth {n i : Nat} (h : i < (iota n).size) : (iota n)[i]'h = i := by
  have h' : i < n := by rw [← iota_size n]; exact h
  exact SimdVec.getElem_ofFn n (fun i => i) i h'

/-- [simd.creation]/7 (Mandates): for an enabled `basic_vec` specialization `T` with arithmetic
value type, `T::size() - 1 ≤ numeric_limits<value_type>::max()`; `max` is the largest
representable value of the element type. -/
def IotaMandates (n max : Nat) : Prop := n - 1 ≤ max

/-- [simd.creation]/7-8: the mandate makes every index of `iota<T>` representable. -/
theorem iota_lt_of_mandates {n max : Nat} (h : IotaMandates n max) {i : Nat} (hi : i < n) : i ≤ max := by
  have : 0 < n := Nat.zero_lt_of_lt hi
  unfold IotaMandates at h
  omega

/-- A vector constructed from a generator is `SimdVec.ofFn`. -/
theorem ofFn_eq {T : Type} (n : Nat) (f : Nat → T) : SimdVec.ofFn n f = ⟨List.range n |>.map f⟩ := rfl

end CppStd.Numerics.Part09

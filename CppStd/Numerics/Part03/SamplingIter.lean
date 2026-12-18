/-
Copyright 2025

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Authors: ...
-/
/-
This file is part of the formalization of the C++ working draft in Lean 4.

We follow the conventions of
<https://github.com/theostationaryjensen/CxxStd>,
and we use the following terminology:

* The "core language" refers to clauses [lex] through [i18n] of the
  working draft, plus [extensions].
* The "library" refers to clauses [libraries] through [exec].
* A "unit" is a top-level section of the library (e.g. [strings]) that is
  not a subclause of the "core language".

This file formalizes unit `numerics-03` of the C++ working draft:
`numerics.tex` lines 4482 to 6972, covering [rand.dist] through
[c.math.rand].

See `CppStd/Numerics/Part03.lean` for an overview.

This module completes [rand.dist.samp.discrete], [rand.dist.samp.pconst]
and [rand.dist.samp.plinear]:

* the Mandates paragraphs (`is_convertible_v`, `is_invocable_r_v`) as type
  traits, and the constructors obtained from them;
* the `InputIterator` requirements of the expects paragraphs, as a structure
  of iterator ranges from which the constructors take their sequences (the
  `List R` model of `CppStd.Numerics.Part03.Sampling` is the special case of an
  iterator over a list);
* the normalization of the densities of `piecewise_constant_distribution`
  and `piecewise_linear_distribution`: the density is constant, respectively
  affine, on each subinterval, and its integral over `[b_0, b_n)` is `1`.
-/

import CppStd.Numerics.Part03.SamplingLinear

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R]
  [OrderedRing R]

/-! ## The type traits of the Mandates paragraphs -/

/-- `is_convertible_v<From, To>` ([meta.unary.prop]): `true` exactly when an
implicit conversion from `From` to `To` exists. The trait is modelled by the
existence of the conversion. -/
def IsConvertible (From To : Type) : Prop := Nonempty (From → To)

/-- `is_convertible_v<T, T>` is `true`. -/
theorem isConvertible_refl (A : Type) : IsConvertible A A := ⟨id⟩

/-- The implicit conversion that makes `is_convertible_v<From, To>` `true`. -/
noncomputable def convertOf {From To : Type} (h : IsConvertible From To) : From → To :=
  Classical.choice h

/-- `is_invocable_r_v<Ret, Fn, Arg>` ([func.invoc], [meta.unary.prop]): the
invocation `INVOKE(declval<Fn>(), declval<Arg>())` is well-formed and its
result is implicitly convertible to `Ret`. The invocation followed by that
conversion is a call `Fn → Arg → Ret`, which is the content of the trait. -/
def IsInvocableR (Ret Fn Arg : Type) : Prop := Nonempty (Fn → Arg → Ret)

/-- An operation whose call already returns `Ret` meets
`is_invocable_r_v<Ret, _, Arg>`. -/
theorem isInvocableR_apply {Ret Arg : Type} : IsInvocableR Ret (Arg → Ret) Arg := ⟨fun f => f⟩

/-- The call `INVOKE(f, a)` of an operation meeting a Mandates paragraph,
returning a `Ret`. -/
noncomputable def invokeOf {Ret Fn Arg : Type} (h : IsInvocableR Ret Fn Arg) : Fn → Arg → Ret :=
  Classical.choice h

/-- The invocation of a `UnaryOperation` meeting the Mandates paragraph
`is_invocable_r_v<double, UnaryOperation&, double>`: a call with a `double`
returning a `double`. -/
noncomputable def unaryInvoke {OpT : Type} (op : OpT)
    (h : IsInvocableR R OpT R) : R → R :=
  fun x => Classical.choice h op x

theorem IsInvocableR.convert {Ret Fn Arg : Type} (h : IsInvocableR Ret Fn Arg)
    (hconv : IsConvertible Ret Ret') : IsInvocableR Ret' Fn Arg :=
  ⟨fun f a => convertOf hconv (invokeOf h f a)⟩

/-- A "Mandates" paragraph of this subclause: a compile-time predicate on the
caller's types. It is a constant expression, so a call for which it fails is
ill-formed; a diagnostic is required ([intro.compliance.general]). -/
def Mandate (p : Prop) : CppStd.Requirement := ⟨p, .illFormed⟩

/-- [rand.dist.samp.discrete]/4 and the first bullet pair of
[rand.dist.samp.pconst]/4, [rand.dist.samp.plinear]/4 (for each of the two
iterator types): `is_convertible_v<V, double>` is `true`, where `V` is the
`value_type` of the iterator and `double` is the field `R`. -/
def iterMandate (V : Type) : CppStd.Requirement := Mandate (IsConvertible V R)

theorem iterMandate_refl : (iterMandate (R := R) R).holds := isConvertible_refl R

/-- [rand.dist.samp.discrete]/8, [rand.dist.samp.pconst]/7, /10 and
[rand.dist.samp.plinear]/7, /10: `is_invocable_r_v<double, UnaryOperation&, double>`
is `true` for the `UnaryOperation` type `Op` (`UnaryOperation&` is an lvalue
of that type). -/
def unaryOpMandate (OpT : Type) : CppStd.Requirement := Mandate (IsInvocableR R OpT R)

/-- The function model `R → R` of a `UnaryOperation` meets the Mandate. -/
theorem unaryOpMandate_function : (unaryOpMandate (R := R) (R → R)).holds :=
  isInvocableR_apply (Ret := R) (Arg := R)

/-! ## The `InputIterator` requirements of the expects paragraphs -/

section Iter

variable {V : Type}

/-- The `InputIterator` requirements ([input.iterators]) for a range
`[first, last)`, as far as the constructors of [rand.dist.samp] use them:
`*i` yields a value of the iterator's value type, `++i` advances, and the
range is finite: `dist i` is the number of increments that bring `i` to
`last` (so `i == last` iff `dist i = 0`), and `++i` consumes one value of a
non-empty range. -/
structure IterRange (I V : Type) where
  /-- `*i`, a value of `iterator_traits<InputIterator>::value_type` `V`. -/
  deref : I → V
  /-- `++i`. -/
  next : I → I
  /-- `first`. -/
  first : I
  /-- The number of values in `[i, last)`. -/
  dist : I → Nat
  /-- `++i` consumes one value when `i ≠ last`. -/
  dist_next : ∀ i, 0 < dist i → dist (next i) + 1 = dist i

/-- The first `n` values from `i`: `*i`, `*(++i)`, …. -/
def IterRange.walk (r : IterRange I V) : Nat → I → List V
  | 0, _ => []
  | n + 1, i => r.deref i :: r.walk n (r.next i)

/-- The sequence that `[first, last)` forms ([rand.dist.samp.discrete]/5:
"`[firstW, lastW)` forms a sequence `w`"). -/
def IterRange.values (r : IterRange I V) : List V :=
  r.walk (r.dist r.first) r.first

theorem IterRange.walk_length (r : IterRange I V) (n : Nat) (i : I) : (r.walk n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show (r.deref i :: r.walk n (r.next i)).length = n + 1
    rw [List.length_cons, ih (r.next i)]

/-- The sequence `[first, last)` has `dist first` elements. -/
theorem IterRange.values_length (r : IterRange I V) : r.values.length = r.dist r.first :=
  r.walk_length _ _

/-- `first == last`: the range is empty. -/
def IterRange.IsEmpty (r : IterRange I V) : Prop := r.dist r.first = 0

theorem IterRange.values_of_isEmpty {r : IterRange I V} (h : r.IsEmpty) : r.values = [] := by
  unfold IterRange.values
  rw [h]
  rfl

/-- The input iterator over a list: an iterator is the remaining suffix of
the list and `last` is the empty suffix; `*i` is the head (`d` for the empty
suffix, which is never dereferenced in a walk). -/
def listRange (d : V) (l : List V) : IterRange (List V) V where
  deref := fun s => match s with
    | [] => d
    | a :: _ => a
  next := fun s => s.tail
  first := l
  dist := fun s => s.length
  dist_next := by
    intro i h
    match i with
    | [] => exact absurd h (Nat.not_lt_zero 0)
    | a :: t => rfl

theorem listRange_walk (d : V) (l : List V) (n : Nat) : ∀ i : List V, i.length = n →
    (listRange d l).walk n i = i := by
  induction n with
  | zero =>
    intro i h
    have hi : i = [] := List.eq_nil_of_length_eq_zero h
    rw [hi]
    rfl
  | succ m ih =>
    intro i h
    match i with
    | [] => exact absurd h.symm (Nat.succ_ne_zero m)
    | a :: t =>
      have htl : t.length = m := by
        simp only [List.length_cons] at h
        omega
      change a :: (listRange d l).walk m t = a :: t
      rw [ih t htl]

/-- Walking the iterator range of a list yields the list: the `List R` model of
the weight and boundary sequences is the special case of an input iterator
over a list. -/
theorem listRange_values (d : V) (l : List V) : (listRange d l).values = l :=
  listRange_walk d l l.length l rfl

theorem listRange_dist_length (d : V) (l : List V) (s : List V) : (listRange d l).dist s = s.length := rfl

theorem listRange_isEmpty_iff {d : V} {l : List V} : (listRange d l).IsEmpty ↔ l = [] := by
  unfold IterRange.IsEmpty listRange
  simp only [List.length_eq_zero_iff]

end Iter

/-! ## [rand.dist.samp.discrete]: Mandates, iterators and the `UnaryOperation` constructor -/

section Discrete

variable {I V : Type}

/-- [rand.dist.samp.discrete]/4 to /6: the iterator constructor under the
Mandate `is_convertible_v<iterator_traits<InputIterator>::value_type, double>`:
the values `*i`, `i ∈ [firstW, lastW)`, are converted to `double` and form the
weight sequence `w`; an empty range yields the default object (`n = 1`,
`w_0 = 1`). -/
def discreteOfIterRange (r : IterRange I V) (conv : V → R) : DiscreteParam R :=
  discreteOfWeights (r.values.map conv)

/-- The iterator constructor obtained from the Mandates paragraph /4: the
conversion is the one whose existence the mandate asserts. -/
noncomputable def discreteOfIterMandated (r : IterRange I V)
    (h : (iterMandate (R := R) V).holds) : DiscreteParam R :=
  discreteOfIterRange r (convertOf h)

/-- [rand.dist.samp.discrete]/5: `firstW == lastW` constructs the default
object. -/
theorem discreteOfIterRange_of_isEmpty {r : IterRange I V} (h : r.IsEmpty) (conv : V → R) :
    discreteOfIterRange r conv = DiscreteParam.default := by
  unfold discreteOfIterRange
  rw [IterRange.values_of_isEmpty h, List.map_nil]
  exact discreteOfWeights_nil

/-- [rand.dist.samp.discrete]/5 to /6: otherwise the weights are the converted
sequence `[firstW, lastW)`, of length `n > 0`, with `w_0` the converted
`*firstW`. -/
theorem discreteOfIterRange_of_nonempty {r : IterRange I V} (h : ¬ r.IsEmpty) (conv : V → R) :
    (discreteOfIterRange r conv).weights = r.values.map conv
      ∧ (discreteOfIterRange r conv).weights.getD 0 0 = conv (r.deref r.first)
      ∧ 0 < (discreteOfIterRange r conv).n := by
  have hpos : 0 < r.dist r.first := by
    unfold IterRange.IsEmpty at h
    omega
  have hwalk : r.values = r.deref r.first :: r.walk (r.dist r.first - 1) (r.next r.first) := by
    unfold IterRange.values
    rw [show r.dist r.first = (r.dist r.first - 1) + 1 by omega, IterRange.walk]
    rfl
  unfold discreteOfIterRange
  rw [hwalk, List.map_cons, discreteOfWeights_cons, List.getD_cons_zero]
  refine ⟨rfl, rfl, Nat.succ_pos _⟩

/-- [rand.dist.samp.discrete]/7, `discrete_distribution(initializer_list<double> wl)`:
"same as `discrete_distribution(wl.begin(), wl.end())`" — the list is an input
iterator range whose value type is already `double`. -/
theorem discreteOfIterRange_listRange (w : List R) :
    discreteOfIterRange (listRange (0 : R) w) id = discreteOfWeights w := by
  unfold discreteOfIterRange
  rw [listRange_values, List.map_id]

/-- [rand.dist.samp.discrete]/4 to /6: the iterator constructor yields a valid
parameter set when the converted weights are non-negative with a positive
sum. -/
theorem discreteOfIterRange_valid {r : IterRange I V} (h : ¬ r.IsEmpty) (conv : V → R)
    (hnn : ∀ v ∈ r.values, (0 : R) ≤ conv v)
    (hS : 0 < weightSum (r.values.map conv)) : (discreteOfIterRange r conv).Valid := by
  apply discreteOfWeights_valid (w := r.values.map conv) (hnn := ?_) (hS := hS)
  · intro he
    apply h
    unfold IterRange.IsEmpty
    rw [← IterRange.values_length r, ← List.length_map]
    rw [he]
    rfl
  · intro v hv
    obtain ⟨x, hx, hx'⟩ := List.mem_map.mp hv
    rw [← hx']; exact hnn x hx

/-- The points at which the `UnaryOperation` of [rand.dist.samp.discrete]/10
is invoked: `x_k = xmin + k · δ + δ / 2` for `k = 0, …, n - 1`, where
`n = nw` and `δ = (xmax - xmin) / n`. -/
def discreteUniformArgs (nw : Nat) (xmin xmax : R) : List R :=
  (List.range nw).map (fun k => xmin + natR k * discreteDelta xmin xmax nw
    + discreteDelta xmin xmax nw / 2)

theorem discreteUniformArgs_length (nw : Nat) (xmin xmax : R) :
    (discreteUniformArgs nw xmin xmax).length = nw := by
  unfold discreteUniformArgs
  rw [List.length_map, List.length_range]

/-- [rand.dist.samp.discrete]/10: the weights are `fw(x_k)` over the points
`x_k` of the range `[xmin, xmax)`, each invoked once. -/
theorem discreteOfUniform_weights {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) :
    (discreteOfUniform nw xmin xmax fw).weights = (discreteUniformArgs nw xmin xmax).map fw := by
  unfold discreteOfUniform discreteUniformArgs
  rw [if_neg hn, List.map_map]
  rfl

/-- [rand.dist.samp.discrete]/8 to /11: the `UnaryOperation` constructor under
the Mandate `is_invocable_r_v<double, UnaryOperation&, double>`: the
operation `op` is invoked through `INVOKE` at the points of /10. -/
noncomputable def discreteOfUnaryOp (nw : Nat) (xmin xmax : R) {OpT : Type} (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) : DiscreteParam R :=
  discreteOfUniform nw xmin xmax (unaryInvoke op h)

/-- [rand.dist.samp.discrete]/11 (Complexity): the number of invocations of
`fw` is `n` when `nw ≠ 0` (so it does not exceed `n`), and `0` when `nw = 0`
(where `n = 1`). -/
theorem discreteOfUnaryOp_invocations {nw : Nat} (xmin xmax : R) (OpT : Type) (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) (hn : nw ≠ 0) :
    (discreteOfUnaryOp nw xmin xmax op h).weights
      = (discreteUniformArgs nw xmin xmax).map (unaryInvoke op h)
      ∧ ((discreteUniformArgs nw xmin xmax).map (unaryInvoke op h)).length = nw := by
  rw [discreteOfUnaryOp, discreteOfUniform_weights _ _ _ hn]
  exact ⟨rfl, by rw [List.length_map, discreteUniformArgs_length]⟩

theorem discreteOfUnaryOp_zero (xmin xmax : R) (OpT : Type) (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) : discreteOfUnaryOp 0 xmin xmax op h = DiscreteParam.default := by
  unfold discreteOfUnaryOp
  exact discreteOfUniform_zero _ _ _

/-- Under the mandate, the operation is invoked exactly once at each of the
`n` points of /10. -/
theorem discreteOfUnaryOp_invoked {nw : Nat} (xmin xmax : R) (OpT : Type) (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) (hn : nw ≠ 0) {x : R}
    (hx : x ∈ discreteUniformArgs nw xmin xmax) :
    unaryInvoke op h x ∈ (discreteOfUnaryOp nw xmin xmax op h).weights := by
  rw [discreteOfUnaryOp, discreteOfUniform_weights _ _ _ hn]
  exact List.mem_map_of_mem hx

end Discrete

/-! ## The weights `w_k` for `k ≥ n` are ignored -/

/-- Taking `n` elements of `w.take n ++ u` takes them from `w`: the elements of
`u` are ignored. -/
theorem List_take_append_take_self (n : Nat) : ∀ (w u : List R), n ≤ w.length →
    ((w.take n ++ u).take n) = w.take n := by
  induction n with
  | zero => intro w u _; rfl
  | succ m ih =>
    intro w u hlen
    match w with
    | [] => exact absurd hlen (by simp)
    | a :: t =>
      show a :: (t.take m ++ u).take m = a :: t.take m
      rw [ih t u (by simp at hlen; omega)]

/-- [rand.dist.samp.pconst]/5: the weights `w_k` for `k ≥ n` are ignored by
the distribution: appending values to the weight sequence beyond the first `n`
does not change the constructed object. -/
theorem pconstOfBounds_ignore_tail {b w u : List R} (h : ¬ b.length < 2)
    (hw : b.length - 1 ≤ w.length) : pconstOfBounds b (w.take (b.length - 1) ++ u) = pconstOfBounds b w := by
  rw [pconstOfBounds, pconstOfBounds, if_neg h, if_neg h, List_take_append_take_self _ _ _ hw]

/-- [rand.dist.samp.plinear]/5: the weights `w_k` for `k ≥ n + 1` are ignored by
the distribution. -/
theorem plinearOfBounds_ignore_tail {b w u : List R} (h : ¬ b.length < 2)
    (hw : b.length ≤ w.length) : plinearOfBounds b (w.take b.length ++ u) = plinearOfBounds b w := by
  rw [plinearOfBounds, plinearOfBounds, if_neg h, if_neg h, List_take_append_take_self _ _ _ hw]

/-! ## [rand.dist.samp.pconst]: Mandates, iterators and the constructors -/

section Pconst

variable {I J VB VW : Type}

/-- [rand.dist.samp.pconst]/4 to /6: the iterator constructor under the
Mandates (both value types convertible to `double`): the boundaries are the
converted `[firstB, lastB)`, the weights the converted sequence starting at
`firstW`, of which the first `n` are used. -/
def pconstOfIterRanges (rb : IterRange I VB) (rw : IterRange J VW) (convB : VB → R)
    (convW : VW → R) : PiecewiseParam R :=
  pconstOfBounds (rb.values.map convB) (rw.values.map convW)

/-- The iterator constructor obtained from the Mandates paragraph /4. -/
noncomputable def pconstOfIterMandated (rb : IterRange I VB) (rw : IterRange J VW)
    (hb : (iterMandate (R := R) VB).holds)
    (hw : (iterMandate (R := R) VW).holds) : PiecewiseParam R :=
  pconstOfIterRanges rb rw (convertOf hb) (convertOf hw)

/-- [rand.dist.samp.pconst]/5: if `firstB == lastB` or `++firstB == lastB`
(there are fewer than two boundaries) the default object is constructed. -/
theorem pconstOfIterRanges_of_short {rb : IterRange I VB} (h : rb.dist rb.first < 2) (rw : IterRange J VW)
    (convB : VB → R) (convW : VW → R) :
    pconstOfIterRanges rb rw convB convW = PiecewiseParam.default := by
  unfold pconstOfIterRanges
  apply pconstOfBounds_of_short
  rw [List.length_map, IterRange.values_length]; exact h

/-- [rand.dist.samp.pconst]/5 to /6: otherwise `[firstB, lastB)` forms the
boundary sequence `b` of length `n + 1`; the weight sequence has length at
least `n` and the weights `w_k` for `k ≥ n` are ignored. -/
theorem pconstOfIterRanges_of_long {rb : IterRange I VB} (h : ¬ rb.dist rb.first < 2)
    (rw : IterRange J VW) (convB : VB → R) (convW : VW → R) :
    (pconstOfIterRanges rb rw convB convW).bounds = rb.values.map convB
      ∧ (pconstOfIterRanges rb rw convB convW).weights = (rw.values.map convW).take (rb.values.length - 1) := by
  unfold pconstOfIterRanges
  have hb : ¬ (rb.values.map convB).length < 2 := by
    rw [List.length_map, IterRange.values_length]; exact h
  obtain ⟨h1, h2⟩ := pconstOfBounds_of_long hb
  rw [List.length_map] at h1
  exact ⟨h2, h1⟩

/-- [rand.dist.samp.pconst]/5 to /6: the iterator constructor yields a valid
parameter set when the converted boundaries strictly increase, the converted
weights are non-negative and the weight sum of the used weights is positive. -/
theorem pconstOfIterRanges_valid {rb : IterRange I VB} (h : 2 ≤ rb.dist rb.first) {rw : IterRange J VW}
    (hw : rb.values.length - 1 ≤ rw.values.length)
    (convB : VB → R) (convW : VW → R)
    (hinc : ∀ k, k + 1 < rb.values.length → (rb.values.map convB).getD k 0 < (rb.values.map convB).getD (k + 1) 0)
    (hnn : ∀ v ∈ rw.values, (0 : R) ≤ convW v)
    (hS : 0 < weightSum ((rw.values.map convW).take (rb.values.length - 1))) :
    (pconstOfIterRanges rb rw convB convW).Valid := by
  unfold pconstOfIterRanges
  have hlenB : (rb.values.map convB).length = rb.values.length := by rw [List.length_map]
  refine pconstOfBounds_valid (b := rb.values.map convB) (w := rw.values.map convW)
    (hb := ?_) (hw := ?_) (hS := by rw [hlenB]; exact hS) (hinc := ?_) ?_
  · rw [hlenB, IterRange.values_length rb]; omega
  · rw [hlenB, List.length_map (f := convW) (as := rw.values)]; exact hw
  · intro k hk
    rw [hlenB] at hk
    exact hinc k hk
  intro v hv
  obtain ⟨x, hx, hx'⟩ := List.mem_map.mp hv
  rw [← hx']; exact hnn x hx

/-- The `List R` model is the special case of iterators over lists. -/
theorem pconstOfIterRanges_listRange (b w : List R) :
    pconstOfIterRanges (listRange (0 : R) b) (listRange (0 : R) w) id id = pconstOfBounds b w := by
  unfold pconstOfIterRanges
  rw [listRange_values, listRange_values, List.map_id, List.map_id]

/-- The points at which the `UnaryOperation` of [rand.dist.samp.pconst]/7 is
invoked: the midpoints of consecutive boundaries, `k = 0, …, n - 1` with
`n = bl.length - 1`. -/
def pconstMidpointArgs (bl : List R) : List R :=
  (bl.zip bl.tail).map (fun p => (p.1 + p.2) / 2)

theorem pconstMidpointArgs_length (bl : List R) :
    (pconstMidpointArgs bl).length = bl.length - 1 := by
  unfold pconstMidpointArgs
  rw [List.length_map, List.length_zip, List.length_tail]
  exact Nat.min_eq_right (Nat.sub_le bl.length 1)

/-- [rand.dist.samp.pconst]/8 to /9: the weights are `fw` at the midpoints,
each invoked once (so at most `n` times). -/
theorem pconstOfMidpoints_args {bl : List R} (fw : R → R) (h : ¬ bl.length < 2) :
    (pconstOfMidpoints bl fw).weights = (pconstMidpointArgs bl).map fw := by
  unfold pconstOfMidpoints pconstMidpointArgs
  rw [if_neg h, List.map_map]
  rfl

/-- The points at which the `UnaryOperation` of [rand.dist.samp.pconst]/12 is
invoked: `b_k + δ / 2 = xmin + k · δ + δ / 2`, `k = 0, …, n - 1`. -/
def pconstUniformArgs (nw : Nat) (xmin xmax : R) : List R :=
  (List.range nw).map (fun k => xmin + natR k * pconstDelta xmin xmax nw
    + pconstDelta xmin xmax nw / 2)

theorem pconstUniformArgs_length (nw : Nat) (xmin xmax : R) :
    (pconstUniformArgs nw xmin xmax).length = nw := by
  unfold pconstUniformArgs
  rw [List.length_map, List.length_range]

/-- [rand.dist.samp.pconst]/12: the weights are `fw` at these points. -/
theorem pconstOfUniform_weights {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) :
    (pconstOfUniform nw xmin xmax fw).weights = (pconstUniformArgs nw xmin xmax).map fw := by
  unfold pconstOfUniform pconstUniformArgs
  rw [if_neg hn, List.map_map]
  rfl

/-- [rand.dist.samp.pconst]/7 to /9 and /10 to /13: the two `UnaryOperation`
constructors under the Mandate `is_invocable_r_v<double, UnaryOperation&, double>`. -/
noncomputable def pconstOfMidpointsOp (bl : List R) {OpT : Type} (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) : PiecewiseParam R :=
  pconstOfMidpoints bl (unaryInvoke op h)

noncomputable def pconstOfUnaryOp (nw : Nat) (xmin xmax : R) {OpT : Type} (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) : PiecewiseParam R :=
  pconstOfUniform nw xmin xmax (unaryInvoke op h)

/-- [rand.dist.samp.pconst]/9: the number of invocations of `fw` is `n`. -/
theorem pconstOfMidpointsOp_invocations {bl : List R} (OpT : Type) (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) (hbl : ¬ bl.length < 2) :
    (pconstOfMidpointsOp bl op h).weights = (pconstMidpointArgs bl).map (unaryInvoke op h)
      ∧ ((pconstMidpointArgs bl).map (unaryInvoke op h)).length = bl.length - 1 := by
  rw [pconstOfMidpointsOp, pconstOfMidpoints_args _ hbl]
  exact ⟨rfl, by rw [List.length_map, pconstMidpointArgs_length]⟩

/-- [rand.dist.samp.pconst]/13: the number of invocations of `fw` is `n` when
`nw ≠ 0`. -/
theorem pconstOfUnaryOp_invocations {nw : Nat} (xmin xmax : R) (OpT : Type) (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) (hn : nw ≠ 0) :
    (pconstOfUnaryOp nw xmin xmax op h).weights = (pconstUniformArgs nw xmin xmax).map (unaryInvoke op h)
      ∧ ((pconstUniformArgs nw xmin xmax).map (unaryInvoke op h)).length = nw := by
  rw [pconstOfUnaryOp, pconstOfUniform_weights _ _ _ hn]
  exact ⟨rfl, by rw [List.length_map, pconstUniformArgs_length]⟩

end Pconst

/-! ## [rand.dist.samp.plinear]: Mandates, iterators and the constructors -/

section Plinear

variable {I J VB VW : Type}

/-- [rand.dist.samp.plinear]/4 to /6: the iterator constructor under the
Mandates (both value types convertible to `double`). -/
def plinearOfIterRanges (rb : IterRange I VB) (rw : IterRange J VW) (convB : VB → R)
    (convW : VW → R) : LinearParam R :=
  plinearOfBounds (rb.values.map convB) (rw.values.map convW)

/-- The iterator constructor obtained from the Mandates paragraph /4. -/
noncomputable def plinearOfIterMandated (rb : IterRange I VB) (rw : IterRange J VW)
    (hb : (iterMandate (R := R) VB).holds)
    (hw : (iterMandate (R := R) VW).holds) : LinearParam R :=
  plinearOfIterRanges rb rw (convertOf hb) (convertOf hw)

/-- [rand.dist.samp.plinear]/5: fewer than two boundaries yields the default
object. -/
theorem plinearOfIterRanges_of_short {rb : IterRange I VB} (h : rb.dist rb.first < 2) (rw : IterRange J VW)
    (convB : VB → R) (convW : VW → R) :
    plinearOfIterRanges rb rw convB convW = LinearParam.default := by
  unfold plinearOfIterRanges
  apply plinearOfBounds_of_short
  rw [List.length_map, IterRange.values_length]; exact h

/-- [rand.dist.samp.plinear]/5 to /6: otherwise `[firstB, lastB)` forms `b` of
length `n + 1`; the weight sequence has length at least `n + 1` and the
weights `w_k` for `k ≥ n + 1` are ignored. -/
theorem plinearOfIterRanges_of_long {rb : IterRange I VB} (h : ¬ rb.dist rb.first < 2)
    (rw : IterRange J VW) (convB : VB → R) (convW : VW → R) :
    (plinearOfIterRanges rb rw convB convW).bounds = rb.values.map convB
      ∧ (plinearOfIterRanges rb rw convB convW).weights = (rw.values.map convW).take rb.values.length := by
  unfold plinearOfIterRanges
  have hb : ¬ (rb.values.map convB).length < 2 := by
    rw [List.length_map, IterRange.values_length]; exact h
  obtain ⟨h1, h2⟩ := plinearOfBounds_of_long hb
  rw [List.length_map] at h1
  exact ⟨h2, h1⟩

/-- [rand.dist.samp.plinear]/5 to /6: validity of the iterator constructor's
result when the converted boundaries strictly increase, the converted weights
are non-negative and `S` is positive. -/
theorem plinearOfIterRanges_valid {rb : IterRange I VB} (h : 2 ≤ rb.dist rb.first) {rw : IterRange J VW}
    (hw : rb.values.length ≤ rw.values.length)
    (convB : VB → R) (convW : VW → R)
    (hinc : ∀ k, k + 1 < rb.values.length → (rb.values.map convB).getD k 0 < (rb.values.map convB).getD (k + 1) 0)
    (hnn : ∀ v ∈ rw.values, (0 : R) ≤ convW v)
    (hS : 0 < (plinearOfIterRanges rb rw convB convW).S) :
    (plinearOfIterRanges rb rw convB convW).Valid := by
  unfold plinearOfIterRanges
  have hlenB : (rb.values.map convB).length = rb.values.length := by rw [List.length_map]
  refine plinearOfBounds_valid (b := rb.values.map convB) (w := rw.values.map convW)
    (hb := ?_) (hw := ?_) (hS := by exact hS) (hinc := ?_) ?_
  · rw [hlenB, IterRange.values_length rb]; omega
  · rw [hlenB, List.length_map (f := convW) (as := rw.values)]; exact hw
  · intro k hk
    rw [hlenB] at hk
    exact hinc k hk
  intro v hv
  obtain ⟨x, hx, hx'⟩ := List.mem_map.mp hv
  rw [← hx']; exact hnn x hx

/-- The `List R` model is the special case of iterators over lists. -/
theorem plinearOfIterRanges_listRange (b w : List R) :
    plinearOfIterRanges (listRange (0 : R) b) (listRange (0 : R) w) id id = plinearOfBounds b w := by
  unfold plinearOfIterRanges
  rw [listRange_values, listRange_values, List.map_id, List.map_id]

/-- The points at which the `UnaryOperation` of [rand.dist.samp.plinear]/8 is
invoked: the boundaries themselves, `k = 0, …, n` with `n + 1 = bl.length`. -/
theorem plinearOfList_args {bl : List R} (fw : R → R) (h : ¬ bl.length < 2) :
    (plinearOfList bl fw).weights = bl.map fw := by
  unfold plinearOfList
  rw [if_neg h]

/-- The points at which the `UnaryOperation` of [rand.dist.samp.plinear]/12 is
invoked: the boundaries `b_k = xmin + k · δ`, `k = 0, …, n`. -/
def plinearUniformArgs (nw : Nat) (xmin xmax : R) : List R :=
  (List.range (nw + 1)).map (fun k => xmin + natR k * plinearDelta xmin xmax nw)

theorem plinearUniformArgs_length (nw : Nat) (xmin xmax : R) :
    (plinearUniformArgs nw xmin xmax).length = nw + 1 := by
  unfold plinearUniformArgs
  rw [List.length_map, List.length_range]

/-- [rand.dist.samp.plinear]/12: the boundaries are these points and the
weights are `fw` at them. -/
theorem plinearOfUniform_args {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) :
    (plinearOfUniform nw xmin xmax fw).weights = (plinearUniformArgs nw xmin xmax).map fw
      ∧ (plinearOfUniform nw xmin xmax fw).bounds = plinearUniformArgs nw xmin xmax := by
  unfold plinearOfUniform plinearUniformArgs
  rw [if_neg hn, List.map_map]
  exact ⟨rfl, rfl⟩

/-- [rand.dist.samp.plinear]/7 to /9 and /10 to /13: the two `UnaryOperation`
constructors under the Mandate `is_invocable_r_v<double, UnaryOperation&, double>`. -/
noncomputable def plinearOfListOp (bl : List R) {OpT : Type} (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) : LinearParam R :=
  plinearOfList bl (unaryInvoke op h)

noncomputable def plinearOfUnaryOp (nw : Nat) (xmin xmax : R) {OpT : Type} (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) : LinearParam R :=
  plinearOfUniform nw xmin xmax (unaryInvoke op h)

/-- [rand.dist.samp.plinear]/9: the number of invocations of `fw` is `n + 1`
(so it does not exceed `n + 1`). -/
theorem plinearOfListOp_invocations {bl : List R} (OpT : Type) (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) (hbl : ¬ bl.length < 2) :
    (plinearOfListOp bl op h).weights = bl.map (unaryInvoke op h)
      ∧ (bl.map (unaryInvoke op h)).length = bl.length := by
  rw [plinearOfListOp, plinearOfList_args _ hbl]
  exact ⟨rfl, List.length_map _⟩

/-- [rand.dist.samp.plinear]/13: the number of invocations of `fw` is `n + 1`
when `nw ≠ 0`. -/
theorem plinearOfUnaryOp_invocations {nw : Nat} (xmin xmax : R) (OpT : Type) (op : OpT)
    (h : (unaryOpMandate (R := R) OpT).holds) (hn : nw ≠ 0) :
    (plinearOfUnaryOp nw xmin xmax op h).weights = (plinearUniformArgs nw xmin xmax).map (unaryInvoke op h)
      ∧ ((plinearUniformArgs nw xmin xmax).map (unaryInvoke op h)).length = nw + 1 := by
  rw [plinearOfUnaryOp, (plinearOfUniform_args _ _ _ hn).1]
  exact ⟨rfl, by rw [List.length_map, plinearUniformArgs_length]⟩

end Plinear

/-! ## Normalization of `piecewise_constant_distribution` -/

section PconstNorm

/-- The boundaries increase: `b_i ≤ b_j` whenever `i ≤ j < n + 1`. -/
theorem PiecewiseParam.b_mono' {q : PiecewiseParam R} (h : q.Valid) :
    ∀ j i, i ≤ j → j < q.bounds.length → q.b i ≤ q.b j := by
  intro j
  induction j with
  | zero => intro i hi _; have : i = 0 := Nat.le_zero.mp hi; subst this; exact le_refl _
  | succ m ih =>
    intro i hi hj
    by_cases hie : i = m + 1
    · subst hie; exact le_refl _
    · have him : i ≤ m := by omega
      exact le_trans (ih i him (Nat.lt_of_succ_lt hj)) (Preorder.le_of_lt (h.2.2.2.2 m hj))

/-- The `k`-th interval `[b_k, b_{k+1})` contains no other interval's points:
for `x ∈ [b_k, b_{k+1})` and `j ≠ k`, `x ∉ [b_j, b_{j+1})`. -/
theorem PiecewiseParam.not_mem_of_ne {q : PiecewiseParam R} (h : q.Valid) {j k : Nat}
    (hj : j < q.n) (hk : k < q.n) (hne : j ≠ k) {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    ¬ (q.b j ≤ x ∧ x < q.b (j + 1)) := by
  intro hmem
  have hkb : k < q.bounds.length := by rw [h.2.2.2.1]; omega
  have hjb : j < q.bounds.length := by rw [h.2.2.2.1]; omega
  by_cases hjk : j < k
  · have hb := PiecewiseParam.b_mono' h k (j + 1) (by omega) hkb
    exact Preorder.lt_irrefl x (Preorder.lt_of_lt_of_le (Preorder.lt_of_lt_of_le hmem.2 hb) hx.1)
  · have hjk' : k < j := by omega
    have hb := PiecewiseParam.b_mono' h j (k + 1) (by omega) hjb
    exact Preorder.lt_irrefl x (Preorder.lt_of_lt_of_le (Preorder.lt_of_lt_of_le hx.2 hb) hmem.1)

/-- For `x ∈ [b_k, b_{k+1})` and `j ≠ k` (`j, k < n`) the `j`-th summand of
the density vanishes. -/
theorem piecewiseConstantTerm_eq_zero_of_ne {q : PiecewiseParam R} (h : q.Valid) {j k : Nat}
    (hj : j < q.n) (hk : k < q.n) (hne : j ≠ k) {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    piecewiseConstantTerm R q j x = 0 :=
  outside_eq_zero (R := R) (PiecewiseParam.not_mem_of_ne h hj hk hne hx)

/-- On the interval `[b_k, b_{k+1})` the density of
`piecewise_constant_distribution` ([rand.dist.samp.pconst]/1) is the constant
`ρ_k = p(x | b, ρ)`. -/
theorem piecewiseConstantDensity_eq_term {q : PiecewiseParam R} (h : q.Valid) {k : Nat} (hk : k < q.n)
    {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    piecewiseConstantDensity R q x = piecewiseConstantTerm R q k x := by
  unfold piecewiseConstantDensity
  rw [sumNat_congr_lt (f := fun j => piecewiseConstantTerm R q j x)
    (g := fun j => if j = k then piecewiseConstantTerm R q k x else 0)
    (h := fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [if_neg hjk]
        exact outside_eq_zero (R := R) (PiecewiseParam.not_mem_of_ne h hj hk hjk hx))]
  rw [sumNat_eq_of_tail_zero _ (k := k + 1) (fun j hj => if_neg (by omega)) q.n (by omega)]
  rw [sumNat_succ, sumNat_eq_zero_of_forall_lt _ (fun j hj => if_neg (by omega)),
    AddCommMonoid.zero_add]
  rw [if_pos rfl]

theorem piecewiseConstantTerm_eq_rho {q : PiecewiseParam R} {k : Nat} {x : R}
    (hx : q.b k ≤ x ∧ x < q.b (k + 1)) : piecewiseConstantTerm R q k x = q.rho k := by
  unfold piecewiseConstantTerm
  rw [outside_eq_self (R := R) hx, PiecewiseParam.rho]

/-- The density on the `k`-th interval equals `ρ_k`. -/
theorem piecewiseConstantDensity_eq_rho {q : PiecewiseParam R} (h : q.Valid) {k : Nat} (hk : k < q.n)
    {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) : piecewiseConstantDensity R q x = q.rho k :=
  (piecewiseConstantDensity_eq_term h hk hx).trans (piecewiseConstantTerm_eq_rho hx)

/-- The integral of the density of `piecewise_constant_distribution` over
`[b_0, b_n)`: the density is the constant `ρ_k` on `[b_k, b_{k+1})`
(`piecewiseConstantDensity_eq_rho`), so the integral is the sum of the areas
`ρ_k · (b_{k+1} - b_k)`. -/
def PiecewiseParam.integral (q : PiecewiseParam R) : R :=
  sumNat (fun k => q.rho k * q.width k) q.n

theorem sumNat_div (S : R) (f : Nat → R) (n : Nat) :
    sumNat (fun k => f k / S) n = sumNat f n / S := by
  induction n with
  | zero =>
    simp only [sumNat]
    rw [Field.div_eq_mul_inv, Semiring.zero_mul]
  | succ m ih =>
    rw [sumNat_succ, sumNat_succ, ih, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    grind

/-- Normalization: for a valid parameter set the density of
`piecewise_constant_distribution` integrates to `1`, since
`ρ_k (b_{k+1} - b_k) = w_k / S` and `Σ w_k = S`. -/
theorem PiecewiseParam.integral_of_valid {q : PiecewiseParam R} (h : q.Valid) : q.integral = 1 := by
  unfold PiecewiseParam.integral
  rw [sumNat_congr_lt (f := fun k => q.rho k * q.width k) (g := fun k => q.weights.getD k 0 / q.S)
    (h := fun k hk => ?_)]
  · change sumNat (fun k => q.weights.getD k 0 / q.S) q.weights.length = 1
    rw [sumNat_div_getD]
    show weightSum q.weights / q.S = 1
    rw [show q.S = weightSum q.weights from rfl, Field.div_eq_mul_inv]
    show weightSum q.weights * (weightSum q.weights)⁻¹ = 1
    exact Field.mul_inv_cancel (Preorder.ne_of_gt h.2.2.1)
  · have hw : q.width k ≠ 0 := Preorder.ne_of_gt (PiecewiseParam.width_pos h hk)
    unfold PiecewiseParam.rho
    rw [← Field.div_div_left, Field.div_mul_cancel hw]

end PconstNorm

/-! ## Normalization of `piecewise_linear_distribution` -/

section PlinearNorm

variable {G : Type}

/-- For `x ∈ [b_k, b_{k+1})` and `j ≠ k` (`j, k < n`) the `j`-th summand of
the density vanishes. -/
theorem piecewiseLinearTerm_eq_zero_of_ne' {q : LinearParam R} (h : q.Valid) {j k : Nat}
    (hj : j < q.n) (hk : k < q.n) (hne : j ≠ k) {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    piecewiseLinearTerm R q j x = 0 := by
  unfold piecewiseLinearTerm
  apply outside_eq_zero (R := R)
  intro hmem
  have hkb : k < q.bounds.length := by rw [LinearParam.bounds_length h]; omega
  have hjb : j < q.bounds.length := by rw [LinearParam.bounds_length h]; omega
  by_cases hjk : j < k
  · have hb := LinearParam.b_mono' h k (j + 1) (by omega) hkb
    exact Preorder.lt_irrefl x (Preorder.lt_of_lt_of_le (Preorder.lt_of_lt_of_le hmem.2 hb) hx.1)
  · have hjk' : k < j := by omega
    have hb := LinearParam.b_mono' h j (k + 1) (by omega) hjb
    exact Preorder.lt_irrefl x (Preorder.lt_of_lt_of_le (Preorder.lt_of_lt_of_le hx.2 hb) hmem.1)

/-- On the interval `[b_k, b_{k+1})` (`k < n`) the density of
`piecewise_linear_distribution` ([rand.dist.samp.plinear]/1) is the `k`-th
summand: the other intervals do not contain `x`. -/
theorem piecewiseLinearDensity_eq_term {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n)
    {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    piecewiseLinearDensity R q x = piecewiseLinearTerm R q k x := by
  unfold piecewiseLinearDensity
  rw [sumNat_congr_lt (f := fun j => piecewiseLinearTerm R q j x)
    (g := fun j => if j = k then piecewiseLinearTerm R q k x else 0)
    (h := fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [piecewiseLinearTerm_eq_zero_of_ne' h hj hk hjk hx, if_neg hjk])]
  rw [sumNat_eq_of_tail_zero _ (k := k + 1) (fun j hj => if_neg (by omega)) q.n (by omega)]
  rw [sumNat_succ, sumNat_eq_zero_of_forall_lt _ (fun j hj => if_neg (by omega)),
    AddCommMonoid.zero_add]
  rw [if_pos rfl]

/-- The density of `piecewise_linear_distribution` is affine on each
subinterval: on `[b_k, b_{k+1})` it is the interpolation between `ρ_k` at
`b_k` and `ρ_{k+1}` at `b_{k+1}`,
`ρ_k + (x - b_k)/(b_{k+1} - b_k) · (ρ_{k+1} - ρ_k)`. -/
theorem piecewiseLinearTerm_affine {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n)
    {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    piecewiseLinearTerm R q k x
      = q.rho k + (x - q.b k) / q.width k * (q.rho (k + 1) - q.rho k) := by
  have hw : q.width k ≠ 0 := Preorder.ne_of_gt (LinearParam.width_pos h hk)
  have hinv : (q.width k)⁻¹ * q.width k = 1 := Field.inv_mul_cancel hw
  have hwd : (q.b (k + 1) - x) + (x - q.b k) = q.width k := by
    unfold LinearParam.width
    grind
  unfold piecewiseLinearTerm
  rw [outside_eq_self (R := R) hx, show q.rho k = q.w k / q.S from rfl,
    show q.rho (k + 1) = q.w (k + 1) / q.S from rfl]
  simp only [Field.div_eq_mul_inv]
  grind

theorem piecewiseLinearTerm_right_limit {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n) :
    q.rho k + (q.b (k + 1) - q.b k) / q.width k * (q.rho (k + 1) - q.rho k) = q.rho (k + 1) := by
  have hw : q.width k ≠ 0 := Preorder.ne_of_gt (LinearParam.width_pos h hk)
  have e : (q.b (k + 1) - q.b k) / q.width k = 1 := by
    rw [show q.b (k + 1) - q.b k = q.width k from rfl, Field.div_eq_mul_inv]
    exact Field.mul_inv_cancel hw
  rw [e, Semiring.one_mul]
  grind

/-- The integral of the density of `piecewise_linear_distribution` over
`[b_0, b_n)`: the density is affine on each `[b_k, b_{k+1})` with the values
`ρ_k` and `ρ_{k+1}` at the ends (`piecewiseLinearTerm_affine`,
`piecewiseLinearTerm_right_limit`), so its integral is the sum of the
trapezoid areas `((ρ_k + ρ_{k+1}) / 2) · (b_{k+1} - b_k)`. -/
def LinearParam.integral (q : LinearParam R) : R :=
  sumNat (fun k => (q.rho k + q.rho (k + 1)) / (2 : R) * q.width k) q.n

/-- The integral is half the area `[rand.dist.samp.plinear]/2` divided by `S`. -/
theorem LinearParam.integral_eq {q : LinearParam R} :
    q.integral = ((1 : R) / 2) * (q.area / q.S) := by
  have hterm : ∀ k : Nat, (q.rho k + q.rho (k + 1)) / (2 : R) * q.width k
      = ((1 : R) / 2) * ((q.w k + q.w (k + 1)) * q.width k / q.S) := by
    intro k
    show (q.w k / q.S + q.w (k + 1) / q.S) / (2 : R) * q.width k = _
    simp only [Field.div_eq_mul_inv]
    grind
  unfold LinearParam.integral
  rw [sumNat_congr hterm, sumNat_mul_left]
  exact congrArg _ (sumNat_div q.S (fun k => (q.w k + q.w (k + 1)) * q.width k) q.n)

/-- Normalization: for a valid parameter set the density of
`piecewise_linear_distribution` integrates to `1`, since the integral is
`S / S`. -/
theorem LinearParam.integral_of_valid {q : LinearParam R} (h : q.Valid) : q.integral = 1 := by
  rw [LinearParam.integral_eq]
  have hS : q.S ≠ 0 := Preorder.ne_of_gt h.2.2.1
  have h1 : q.S * q.S⁻¹ = 1 := Field.mul_inv_cancel hS
  have h2 : (2 : R)⁻¹ * (2 : R) = 1 := Field.inv_mul_cancel (LinearParam.two_ne_zero (R := R))
  rw [show q.area = (2 : R) * q.S from (LinearParam.two_mul_S q).symm]
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind

end PlinearNorm

end CppStd.Numerics.Part03

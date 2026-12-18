import CppStd.Templates.Part05.Order
import CppStd.Templates.Part05.DeductGeneral

/-!
# Partial ordering: synthesized types, unused parameters, and packs

[temp.deduct.partial]/2 (the synthesized unique types of the transformed
template), /12 (parameters that may remain without a value) and /13 (the
ordering does not depend on the number of deduced arguments for packs).
-/

namespace CppStd.Templates.Part05

/-! ## Synthesized unique types [temp.func.order]/2, [temp.deduct.partial]/2 -/

/-- The accumulator is below the fold by `max`. -/
theorem List.le_foldl_max_acc : ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro acc; exact Nat.le_refl _
  | cons a l ih => intro acc; simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left acc a) (ih _)

theorem List.foldl_max_mono : ∀ (l : List Nat) (acc acc' : Nat), acc ≤ acc' → l.foldl max acc ≤ l.foldl max acc' := by
  intro l
  induction l with
  | nil => intro acc acc' h; exact h
  | cons a l ih =>
    intro acc acc' h
    simp only [List.foldl_cons]
    exact ih _ _ ((Nat.max_le).2 ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

/-- Every member of a list is at most its fold by `max`. -/
theorem List.le_foldl_max {l : List Nat} {i : Nat} (h : i ∈ l) : i ≤ l.foldl max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at h
    cases h with
    | inl h' =>
      rw [← h']
      exact Nat.le_trans (Nat.le_max_right _ _) (List.le_foldl_max_acc l _)
    | inr h' => exact Nat.le_trans (ih h') (List.foldl_max_mono l 0 (max 0 a) (Nat.zero_le _))

/-- The template parameters of a function type are below its parameter count. -/
theorem Ty.params_lt_paramCount {f : Ty} {i : Nat} (h : i ∈ f.params) : i < f.paramCount := by
  simp only [Ty.paramCount]
  exact (Nat.lt_succ_iff).2 (List.le_foldl_max h)

/-- The size of a member of a list of types is at most the sum of the sizes. -/
theorem Ty.sum_ge_of_mem : ∀ (ps : List Ty) {x : Ty}, x ∈ ps → Ty.size x ≤ (ps.map Ty.size).sum := by
  intro ps
  induction ps with
  | nil => intro x h; cases h
  | cons a ps ih =>
    intro x h
    rw [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    cases h with
    | inl h' => rw [← h']; omega
    | inr h' => have := ih h'; omega

/-- The parameters of a shifted expression. -/
theorem Expr.shift_mem_params (k : Nat) (e : Expr) (i : Nat) (h : i ∈ (Expr.shift k e).params) :
    k ≤ i := by
  cases e with
  | lit _ | other _ => simp [Expr.shift, Expr.params] at h
  | cparam j =>
    have : i = j + k := List.mem_singleton.1 h
    omega

/-- [temp.func.order]/2, [temp.deduct.partial]/2: the transformed function type
uses synthesized unique types in place of the template's types; modelled by
renumbering, the template parameters of the transformed type are all at
least `k`, so they are distinct from every parameter below `k`. (Proved by
strong induction on the size of the type, since `Ty` is a nested inductive
type.) -/
theorem Ty.shiftParamsGe (k : Nat) : ∀ (n : Nat) (t : Ty), t.size ≤ n → ∀ i ∈ (Ty.shift k t).params, k ≤ i := by
  intro n
  induction n with
  | zero => intro t hn; have := Ty.size_pos t; omega
  | succ n ih =>
    intro t hn i h
    revert h
    cases t with
    | fund _ | nonded _ | tmArg _ | valArg _ _ => intro h; simp only [Ty.shift, Ty.params] at h; cases h
    | tparam j => intro h; simp only [Ty.shift, Ty.params] at h; have : i = j + k := List.mem_singleton.1 h; omega
    | cv _ u | ptr u | ref _ u | initList u | pack u =>
      intro h
      simp only [Ty.shift, Ty.params] at h
      exact ih u (by simp only [Ty.size] at hn ⊢; omega) i h
    | arr u _ =>
      intro h
      simp only [Ty.shift, Ty.params] at h
      rcases List.mem_append.1 h with h' | h'
      · exact ih u (by simp only [Ty.size] at hn ⊢; omega) i h'
      · exact (Expr.shift_mem_params k _ i h')
    | memptr c m =>
      intro h
      simp only [Ty.shift, Ty.params] at h
      rcases List.mem_append.1 h with h' | h'
      · exact ih c (by simp only [Ty.size] at hn ⊢; omega) i h'
      · exact ih m (by simp only [Ty.size] at hn ⊢; omega) i h'
    | spec _ args =>
      intro h
      simp only [Ty.shift, Ty.params] at h
      obtain ⟨y, hy, hi⟩ := List.mem_flatMap.1 h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact ih z (by simp only [Ty.size] at hn ⊢; have := Ty.sum_ge_of_mem args hz; omega) i hi
    | fn r ps _ nx =>
      intro h
      simp only [Ty.shift, Ty.params] at h
      rcases List.mem_append.1 h with h' | h''
      · rcases List.mem_append.1 h' with h''' | h'''
        · exact ih r (by simp only [Ty.size] at hn ⊢; omega) i h'''
        · obtain ⟨y, hy, hi⟩ := List.mem_flatMap.1 h'''
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          exact ih z (by simp only [Ty.size] at hn ⊢; have := Ty.sum_ge_of_mem ps hz; omega) i hi
      · exact (Expr.shift_mem_params k nx i h'')

/-- The template parameters of the transformed argument template are disjoint
from those of the parameter template: the latter are all below `G.paramCount`. -/
theorem transformedFresh (F G : Ty) : ∀ i ∈ (Ty.shift G.paramCount F).params, ∀ j ∈ G.params, i ≠ j := by
  intro i hi j hj
  have h1 : G.paramCount ≤ i := Ty.shiftParamsGe G.paramCount F.size F (Nat.le_refl _) i hi
  have h2 : j < G.paramCount := Ty.params_lt_paramCount hj
  omega

/-! ## Parameters that may remain without a value [temp.deduct.partial]/12 -/

/-- The template parameters used by the types that determine the ordering of
`f` in context `c`: those occurring in the types, plus the parameters that
occur only inside non-deduced contexts (`hidden t` for a type `t`), which are
considered used. -/
def usedInOrdering (hidden : Ty → List Nat) (c : OrderContext) (f : Ty) : List Nat :=
  (typesForOrdering c f).flatMap fun t => t.params ++ hidden t

/-- [temp.deduct.partial]/12: for partial ordering, every template parameter
used in the types being used for partial ordering has a value. -/
def partialOrderingComplete (isPack : Nat → Bool) (hidden : Ty → List Nat) (c : OrderContext) (f : Ty)
    (b : Bindings) : Bool :=
  (usedInOrdering hidden c f).all fun i => (b.get isPack i) != []

/-- The types used for ordering mention only parameters of the function type
that are in the visible part of `usedInOrdering`. -/
theorem mem_usedInOrdering_of_mem_types {c : OrderContext} {f t : Ty} (ht : t ∈ typesForOrdering c f)
    {i : Nat} (hi : i ∈ t.params) : i ∈ usedInOrdering (fun _ => []) c f := by
  simp only [usedInOrdering]
  rw [List.mem_flatMap]
  exact ⟨t, ht, by simp [hi]⟩

/-- The types used for ordering only mention parameters of `f`. -/
theorem typesForOrdering_params {c : OrderContext} {f t : Ty} (ht : t ∈ typesForOrdering c f)
    {i : Nat} (hi : i ∈ t.params) : i ∈ f.params := by
  cases c with
  | call n =>
    cases f with
    | fn r ps v nx =>
      simp only [typesForOrdering] at ht
      have hps : t ∈ ps := List.mem_of_mem_take ht
      simp only [Ty.params, List.mem_append, List.mem_flatMap]
      first
        | exact Or.inr (Or.inl ⟨t, hps, hi⟩)
        | exact Or.inl (Or.inr ⟨t, hps, hi⟩)
    | _ => simp only [typesForOrdering, List.mem_singleton] at ht; subst ht; exact hi
  | conversion =>
    cases f with
    | fn r ps v nx =>
      simp only [typesForOrdering, List.mem_singleton] at ht
      subst ht
      simp only [Ty.params, List.mem_append]
      exact Or.inl (Or.inl hi)
    | _ => simp only [typesForOrdering, List.mem_singleton] at ht; subst ht; exact hi
  | other =>
    simp only [typesForOrdering, List.mem_singleton] at ht
    subst ht
    exact hi

/-- [temp.deduct.general]/1 implies [temp.deduct.partial]/12: if every
template parameter of `f` has a value, then every parameter used in the
ordering has a value. -/
theorem complete_implies_partialOrderingComplete (isPack : Nat → Bool) (c : OrderContext) (f : Ty)
    (b : Bindings) (h : complete isPack f b) : partialOrderingComplete isPack (fun _ => []) c f b := by
  simp only [partialOrderingComplete, complete] at *
  refine List.all_eq_true.2 fun i hi => ?_
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hi
  rcases List.mem_append.1 hp with hp | hp
  · exact List.all_eq_true.1 h i (typesForOrdering_params ht hp)
  · simp at hp

namespace PartialOrderingExamples

open MatchExamples Ty

/-- `template<class T> T f(int)` (1): in the context of a call, `T` is not
used, so it may remain without a value; in other contexts it is used. -/
def fInt : Ty := fn (tparam 0) [fund .int] false (Expr.lit 0)

#guard partialOrderingComplete (fun _ => false) (fun _ => []) (.call 1) fInt []
#guard !partialOrderingComplete (fun _ => false) (fun _ => []) .other fInt []
#guard partialOrderingComplete (fun _ => false) (fun _ => []) .other fInt [(0, [int])]

/-- `template<class T, class U> T f(U)` (2): `U` is used in a call context. -/
def fU : Ty := fn (tparam 0) [tparam 1] false (Expr.lit 0)
#guard !partialOrderingComplete (fun _ => false) (fun _ => []) (.call 1) fU []
#guard partialOrderingComplete (fun _ => false) (fun _ => []) (.call 1) fU [(1, [int])]

/-- The note of /12: a parameter used only in a non-deduced context is
considered used: `template<int i> void g(A<i+1>)` with `hidden` recording `i`. -/
def hiddenIdx : Ty → List Nat :=
  fun t =>
    match t with
    | Ty.spec _ [Ty.valArg (Expr.other _) _] => [0]
    | _ => []

#guard usedInOrdering hiddenIdx (.call 1) (fn (fund .void) [spec (.named 0) [valArg (Expr.other 1) int]] false (Expr.lit 0)) == [0]
#guard !partialOrderingComplete (fun _ => false) hiddenIdx (.call 1) (fn (fund .void) [spec (.named 0) [valArg (Expr.other 1) int]] false (Expr.lit 0)) []

end PartialOrderingExamples

/-! ## Independence of the number of deduced arguments [temp.deduct.partial]/13 -/

/-- Shifting preserves being a function type and the number of parameter types. -/
theorem Ty.shift_isFn (k : Nat) (F : Ty) : (Ty.shift k F).isFn = F.isFn ∧
    (Ty.shift k F).paramTypes.length = F.paramTypes.length := by
  cases F with
  | fn _ ps _ _ => simp [Ty.shift, Ty.paramTypes, List.length_map, Ty.isFn]
  | _ => simp [Ty.shift, Ty.paramTypes, Ty.isFn]

/-- The parameter types of a function type in call context: all of them once
the call has at least as many arguments as parameters. -/
theorem typesForOrdering_call_ge (n : Nat) {F : Ty} (hF : F.isFn = true)
    (hn : F.paramTypes.length ≤ n) : typesForOrdering (.call n) F = F.paramTypes := by
  cases F with
  | fn _ ps _ _ =>
    have hn' : ps.length ≤ n := hn
    rw [typesForOrdering, Ty.paramTypes, List.take_of_length_le hn']
  | _ => simp [Ty.isFn] at hF

/-- [temp.deduct.partial]/13: partial ordering of function templates containing
template parameter packs does not depend on the number of deduced arguments
for those packs: once a call provides an argument for every parameter type
of both templates (the trailing packs taking any number of further arguments),
the comparison uses the same types. -/
theorem atLeastAsSpecialized_call_indep (isPackF isPackG : Nat → Bool) {F G : Ty} {n m : Nat}
    (hF : F.isFn = true) (hG : G.isFn = true)
    (hnF : F.paramTypes.length ≤ n) (hnG : G.paramTypes.length ≤ n)
    (hmF : F.paramTypes.length ≤ m) (hmG : G.paramTypes.length ≤ m) :
    atLeastAsSpecialized isPackF isPackG (.call n) F G
      = atLeastAsSpecialized isPackF isPackG (.call m) F G := by
  simp only [atLeastAsSpecialized]
  rw [typesForOrdering_call_ge n hG hnG, typesForOrdering_call_ge m hG hmG]
  have hs := Ty.shift_isFn G.paramCount F
  rw [typesForOrdering_call_ge n (by rw [transformedFor, hs.1]; exact hF) (by rw [transformedFor, hs.2]; exact hnF),
    typesForOrdering_call_ge m (by rw [transformedFor, hs.1]; exact hF) (by rw [transformedFor, hs.2]; exact hmF)]

/-- Likewise for the strict ordering. -/
theorem moreSpecializedThan_call_indep (isPackF isPackG : Nat → Bool) {F G : Ty} {n m : Nat}
    (hF : F.isFn = true) (hG : G.isFn = true)
    (hnF : F.paramTypes.length ≤ n) (hnG : G.paramTypes.length ≤ n)
    (hmF : F.paramTypes.length ≤ m) (hmG : G.paramTypes.length ≤ m) :
    moreSpecializedThan isPackF isPackG (.call n) F G
      = moreSpecializedThan isPackF isPackG (.call m) F G := by
  simp only [moreSpecializedThan]
  rw [atLeastAsSpecialized_call_indep isPackF isPackG hF hG hnF hnG hmF hmG]
  rw [atLeastAsSpecialized_call_indep isPackG isPackF hG hF hnG hnF hmG hmF]

namespace PartialOrderingExamples

open MatchExamples Ty

/-- `template<class ... Types> void g(Tuple<Types ...>)` (1),
`template<class T1, class ... Types> void g(Tuple<T1, Types ...>)` (2) and
`template<class T1, class ... Types> void g(Tuple<T1, Types& ...>)` (3) of
the example of [temp.deduct.partial]/13. -/
def Tuple (args : List Ty) : Ty := spec (.named 0) args
def g1 : Ty := fn (fund .void) [Tuple [pack (tparam 0)]] false (Expr.lit 0)
def g2 : Ty := fn (fund .void) [Tuple [tparam 0, pack (tparam 1)]] false (Expr.lit 0)
def g3 : Ty := fn (fund .void) [Tuple [tparam 0, pack (ref .lvalue (tparam 1))]] false (Expr.lit 0)

/-- The packs of 1, 2 and 3. -/
def p1 : Nat → Bool := fun i => i == 0
def p2 : Nat → Bool := fun i => i == 1
def p3 : Nat → Bool := fun i => i == 1

/- `2` is more specialized than `1` and `3` more specialized than `2`, for
a call with one argument or more. -/
#guard moreSpecializedThan p2 p1 (.call 1) g2 g1
#guard moreSpecializedThan p2 p1 (.call 2) g2 g1
#guard !moreSpecializedThan p1 p2 (.call 1) g1 g2
#guard moreSpecializedThan p3 p2 (.call 1) g3 g2
#guard moreSpecializedThan p3 p2 (.call 3) g3 g2
#guard !moreSpecializedThan p2 p3 (.call 1) g2 g3

/-- By [temp.deduct.partial]/13, the orderings above are the same for any
number of arguments beyond the parameter types. -/
example : moreSpecializedThan p2 p1 (.call 5) g2 g1 = moreSpecializedThan p2 p1 (.call 7) g2 g1 :=
  moreSpecializedThan_call_indep p2 p1 (by simp [g2, Ty.isFn]) (by simp [g1, Ty.isFn])
    (by simp [g2, Ty.paramTypes]) (by simp [g1, Ty.paramTypes])
    (by simp [g2, Ty.paramTypes]) (by simp [g1, Ty.paramTypes])
example : moreSpecializedThan p3 p2 (.call 5) g3 g2 = moreSpecializedThan p3 p2 (.call 7) g3 g2 :=
  moreSpecializedThan_call_indep p3 p2 (by simp [g3, Ty.isFn]) (by simp [g2, Ty.isFn])
    (by simp [g3, Ty.paramTypes]) (by simp [g2, Ty.paramTypes])
    (by simp [g3, Ty.paramTypes]) (by simp [g2, Ty.paramTypes])

end PartialOrderingExamples

end CppStd.Templates.Part05

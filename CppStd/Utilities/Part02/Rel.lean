import CppStd.Utilities.Part02.Creation

/-!
# [tuple.rel], [tuple.common.ref], [tuple.traits]
-/

namespace CppStd.Utilities.Part02

open CppStd Ty

/-! ## [tuple.rel] Relational operators -/

/-- The right-hand operand forms of the comparison operators of [tuple.rel]:
a `tuple<UTypes...>` (first overloads) or any *tuple-like* `UTuple` (second
overloads). -/
inductive RelRhs where
  | tuple (us : List Ty)
  | tupleLike (u : Ty)
  deriving DecidableEq, Repr

namespace RelRhs

/-- [tuple.rel]/1: for the first overload let `UTuple` be
`tuple<UTypes...>`. -/
def uTuple : RelRhs → Ty
  | tuple us => tup us
  | tupleLike u => u

/-- [tuple.rel]/5: `UTypes` resp. the pack `Elems` of
`tuple_element_t<i, UTuple>` for `0 ≤ i < tuple_size_v<UTuple>`. -/
def elems (r : RelRhs) : List Ty := elementTypes r.uTuple

/-- [tuple.rel]/4, /7: the second overloads are to be found via
argument-dependent lookup ([basic.lookup.argdep]) only. -/
def adlOnly : RelRhs → Bool
  | tuple _ => false
  | tupleLike _ => true

/-- The template-head constraint of the second overloads ([tuple.syn]):
`UTuple` models *tuple-like*. -/
def headConstraint : RelRhs → Bool
  | tuple _ => true
  | tupleLike u => isTupleLike u

end RelRhs

/-- [tuple.rel]/2: *Constraints* of `operator==`: for all `i` with
`0 ≤ i < sizeof...(TTypes)`, `get<i>(t) == get<i>(u)` is a valid expression
whose type models *boolean-testable*, and `sizeof...(TTypes)` equals
`tuple_size_v<UTuple>`. -/
def eqConstraints (tr : Traits) (tts : List Ty) (rhs : RelRhs) : Bool :=
  rhs.headConstraint && tupleSize rhs.uTuple == some tts.length &&
    all2 tr.eqComparable tts rhs.elems

/-- [tuple.rel]/3: *Returns* of `operator==`: `true` if
`get<i>(t) == get<i>(u)` for all `i`, otherwise `false`. `eq` is the
elementary comparison; by /4 the comparisons are performed in order from the
zeroth index upwards. -/
def tupleEq {V W : Type} (eq : V → W → Bool) : List V → List W → Bool
  | a :: as, b :: bs => if eq a b then tupleEq eq as bs else false
  | _, _ => true

/-- [tuple.rel]/3 (note): if `sizeof...(TTypes)` equals zero, returns
`true`. -/
theorem tupleEq_nil {V W : Type} (eq : V → W → Bool) : tupleEq eq [] [] = true := rfl

/-- [tuple.rel]/3: the result is `true` exactly when every elementary
comparison is. -/
theorem tupleEq_eq_all {V W : Type} (eq : V → W → Bool) :
    ∀ (as : List V) (bs : List W), tupleEq eq as bs = (as.zip bs).all fun p => eq p.1 p.2
  | a :: as, b :: bs => by
    simp only [tupleEq, List.zip_cons_cons, List.all_cons]
    rw [tupleEq_eq_all eq as bs]
    cases eq a b <;> simp
  | [], _ => by simp [tupleEq]
  | _ :: _, [] => by simp [tupleEq]

/-- [tuple.rel]/3: with a reflexive elementary comparison a tuple equals
itself. -/
theorem tupleEq_refl {V : Type} (eq : V → V → Bool) (h : ∀ a, eq a a = true) :
    ∀ as : List V, tupleEq eq as as = true
  | [] => rfl
  | a :: as => by simp [tupleEq, h, tupleEq_refl eq h as]

/-- [tuple.rel]/3–4 with observable elementary comparisons (each may throw):
the comparisons are performed in order from the zeroth index upwards, and
none is performed after the first one that evaluates to `false`. -/
def tupleEqM {V W E : Type} (eq : V → W → Except E Bool) : List V → List W → Except E Bool
  | a :: as, b :: bs =>
    match eq a b with
    | .error e => .error e
    | .ok true => tupleEqM eq as bs
    | .ok false => .ok false
  | _, _ => .ok true

/-- [tuple.rel]/4: no comparisons or element accesses are performed after
the first equality comparison that evaluates to `false`: the result is then
`false` whatever the later comparisons would do (even throw). -/
theorem tupleEqM_short_circuit {V W E : Type} (eq : V → W → Except E Bool) (a : V) (b : W)
    (as : List V) (bs : List W) (h : eq a b = .ok false) :
    tupleEqM eq (a :: as) (b :: bs) = .ok false := by
  simp [tupleEqM, h]

/-- [tuple.rel]/4: the number of elementary comparisons `operator==`
performs. -/
def tupleEqComparisons {V W : Type} (eq : V → W → Bool) : List V → List W → Nat
  | a :: as, b :: bs => if eq a b then 1 + tupleEqComparisons eq as bs else 1
  | _, _ => 0

/-- [tuple.rel]/4: at most one comparison per element. -/
theorem tupleEqComparisons_le {V W : Type} (eq : V → W → Bool) :
    ∀ (as : List V) (bs : List W), tupleEqComparisons eq as bs ≤ as.length
  | a :: as, b :: bs => by
    have := tupleEqComparisons_le eq as bs
    simp only [tupleEqComparisons, List.length_cons]
    split <;> omega
  | [], _ => by simp [tupleEqComparisons]
  | _ :: _, [] => by simp [tupleEqComparisons]

/-- [tuple.rel]/4: when the result is `false`, the last comparison performed
is the first one that evaluated to `false`: every earlier pair compared
equal and the pair at the last compared index did not. -/
theorem tupleEq_false_stops {V W : Type} (eq : V → W → Bool) :
    ∀ (as : List V) (bs : List W), tupleEq eq as bs = false →
      ∃ k a b, tupleEqComparisons eq as bs = k + 1 ∧ as[k]? = some a ∧ bs[k]? = some b ∧
        eq a b = false ∧ tupleEq eq (as.take k) (bs.take k) = true
  | a :: as, b :: bs, h => by
    simp only [tupleEq] at h
    by_cases hab : eq a b = true
    · simp only [hab, ite_true] at h
      obtain ⟨k, a', b', h1, h2, h3, h4, h5⟩ := tupleEq_false_stops eq as bs h
      refine ⟨k + 1, a', b', ?_, by simpa using h2, by simpa using h3, h4, ?_⟩
      · simp [tupleEqComparisons, hab, h1]; omega
      · simp [tupleEq, hab, h5]
    · simp only [Bool.not_eq_true] at hab
      exact ⟨0, a, b, by simp [tupleEqComparisons, hab], rfl, rfl, hab, by simp [tupleEq]⟩
  | [], _, h => by simp [tupleEq] at h
  | _ :: _, [], h => by simp [tupleEq] at h

/-- The comparison results of [cmp.categories]: `less`, `equivalent`
(`equal` for `strong_ordering`), `greater`, and `unordered` (only for
`partial_ordering`). -/
inductive CmpResult where
  | less | equivalent | greater | unordered
  deriving DecidableEq, Repr

namespace CmpCat

/-- Strength of a comparison category ([cmp.common]). -/
def rank : CmpCat → Nat
  | partialOrdering => 0
  | weakOrdering => 1
  | strongOrdering => 2

/-- The weaker of two comparison categories. -/
def weaker (a b : CmpCat) : CmpCat := if a.rank ≤ b.rank then a else b

end CmpCat

/-- `common_comparison_category_t<Ts...>` for comparison category types
([cmp.common]/2): the weakest of them; `strong_ordering` for an empty pack. -/
def commonComparisonCategory (cs : List CmpCat) : CmpCat :=
  cs.foldl CmpCat.weaker .strongOrdering

/-- All elements of a list of optional values, if every one is present. -/
def sequenceOpt {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: rest => (sequenceOpt rest).map (a :: ·)

/-- [tuple.rel] declarations before /5: the return type of `operator<=>`:
`common_comparison_category_t<synth-three-way-result<TTypes, UTypes>...>`
(resp. `Elems`); `none` if the type is not valid, in which case the operator
is not viable. -/
def threeWayResultType (tr : Traits) (tts : List Ty) (rhs : RelRhs) : Option CmpCat :=
  if rhs.headConstraint && tts.length == rhs.elems.length then
    (sequenceOpt (List.zipWith tr.synthThreeWayResult tts rhs.elems)).map
      commonComparisonCategory
  else none

/-- [tuple.rel]/6: *Effects* of `operator<=>`: performs a lexicographical
comparison between `t` and `u`. If `sizeof...(TTypes)` equals zero, returns
`strong_ordering::equal`. Otherwise equivalent to
`if (auto c = synth-three-way(get<0>(t), get<0>(u)); c != 0) return c;
return t_tail <=> u_tail;`. `synth` is *synth-three-way*
([expos.only.entity]) on element values. -/
def threeWay {V W : Type} (synth : V → W → CmpResult) : List V → List W → CmpResult
  | a :: as, b :: bs =>
    let c := synth a b
    if c ≠ .equivalent then c else threeWay synth as bs
  | _, _ => .equivalent

/-- [tuple.rel]/6: if `sizeof...(TTypes)` equals zero, returns
`strong_ordering::equal` — the value, and its type. -/
theorem threeWay_nil {V W : Type} (synth : V → W → CmpResult) :
    threeWay synth [] [] = .equivalent := rfl

theorem threeWayResultType_nil (tr : Traits) :
    threeWayResultType tr [] (.tuple []) = some .strongOrdering := by
  simp [threeWayResultType, RelRhs.headConstraint, RelRhs.elems, RelRhs.uTuple, sequenceOpt,
    commonComparisonCategory]

/-- [tuple.rel]/6: lexicographical comparison — the result is `equivalent`
exactly when every element pair is. -/
theorem threeWay_eq_equivalent_iff {V W : Type} (synth : V → W → CmpResult) :
    ∀ (as : List V) (bs : List W),
      threeWay synth as bs = .equivalent ↔ ∀ p ∈ as.zip bs, synth p.1 p.2 = .equivalent
  | a :: as, b :: bs => by
    have ih := threeWay_eq_equivalent_iff synth as bs
    simp only [threeWay, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : synth a b = .equivalent
    · simp [h, ih]
    · simp [h]
  | [], _ => by simp [threeWay]
  | _ :: _, [] => by simp [threeWay]

/-- [tuple.rel]/6: lexicographical comparison — the first non-equivalent
element pair decides the result. -/
theorem threeWay_first_difference {V W : Type} (synth : V → W → CmpResult) (pre : List V)
    (pre' : List W) (a : V) (b : W) (as : List V) (bs : List W)
    (hlen : pre.length = pre'.length)
    (hpre : ∀ p ∈ pre.zip pre', synth p.1 p.2 = .equivalent) (hab : synth a b ≠ .equivalent) :
    threeWay synth (pre ++ a :: as) (pre' ++ b :: bs) = synth a b := by
  induction pre generalizing pre' with
  | nil =>
    cases pre' with
    | nil => simp [threeWay, hab]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases pre' with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hpre
      simp only [List.cons_append, threeWay, hpre.1, ne_eq, not_true_eq_false, ite_false]
      exact ih ys (by simpa using hlen) hpre.2

/-- [tuple.rel]/6, /8 with observable elementary comparisons: comparisons
are made in order and stop at the first result that is not `equivalent`. -/
def threeWayM {V W E : Type} (synth : V → W → Except E CmpResult) :
    List V → List W → Except E CmpResult
  | a :: as, b :: bs =>
    match synth a b with
    | .error e => .error e
    | .ok c => if c ≠ .equivalent then .ok c else threeWayM synth as bs
  | _, _ => .ok .equivalent

/-- [tuple.rel]/8 (note): the comparison operator functions are short
circuited; they do not perform element accesses beyond what is needed to
determine the result. Once a comparison is not `equivalent`, the result is
fixed whatever later comparisons would do. -/
theorem threeWayM_short_circuit {V W E : Type} (synth : V → W → Except E CmpResult) (a : V)
    (b : W) (as : List V) (bs : List W) (c : CmpResult) (h : synth a b = .ok c)
    (hc : c ≠ .equivalent) : threeWayM synth (a :: as) (b :: bs) = .ok c := by
  simp [threeWayM, h, hc]

/-- *synth-three-way* for `Nat` elements (via `<=>` on integers,
[expr.spaceship]) — used by the checks below. -/
def natThreeWay (a b : Nat) : CmpResult :=
  if a < b then .less else if a = b then .equivalent else .greater

#guard tupleEq (· == ·) [1, 2, 3] [1, 2, 3]
#guard !tupleEq (· == ·) [1, 2, 3] [1, 5, 3]
#guard tupleEq (· == ·) ([] : List Nat) ([] : List Nat)
-- Comparisons stop at the first inequality.
#guard tupleEqComparisons (· == ·) [1, 2, 3, 4] [1, 5, 3, 4] = 2
#guard tupleEqComparisons (· == ·) [1, 2, 3] [1, 2, 3] = 3
#guard tupleEqM (fun a b => if a = 99 then Except.error "accessed" else .ok (a == b))
    [1, 2, 99] [1, 5, 99] matches .ok false
#guard tupleEqM (fun a b => if a = 99 then Except.error "accessed" else .ok (a == b))
    [1, 2, 99] [1, 2, 99] matches .error "accessed"
-- Lexicographical three-way comparison.
#guard threeWay natThreeWay [1, 2, 3] [1, 2, 3] = .equivalent
#guard threeWay natThreeWay [1, 2, 3] [1, 3, 0] = .less
#guard threeWay natThreeWay [2, 0, 0] [1, 9, 9] = .greater
#guard threeWay natThreeWay ([] : List Nat) [] = .equivalent
#guard threeWayM (fun a b => if a = 99 then Except.error "accessed" else .ok (natThreeWay a b))
    [1, 2, 99] [1, 5, 99] matches .ok .less
#guard commonComparisonCategory [] = .strongOrdering
#guard commonComparisonCategory [.strongOrdering, .weakOrdering, .strongOrdering] = .weakOrdering
#guard commonComparisonCategory [.weakOrdering, .partialOrdering] = .partialOrdering

/-! ## [tuple.common.ref] `common_reference` related specializations -/

/-- [tuple.common.ref]/1: `TTypes` (resp. `UTypes`) is the pack formed by
`tuple_element_t<i, TTuple>` for every `0 ≤ i < tuple_size_v<TTuple>`. -/
def commonRefPack (tuple : Ty) : List Ty := elementTypes tuple

/-- The leading *Constraints* shared by [tuple.common.ref]/2 and /4 (with
the *tuple-like* requirements of the template heads): `TTuple` or `UTuple`
is a specialization of `tuple`; `is_same_v<TTuple, decay_t<TTuple>>`;
`is_same_v<UTuple, decay_t<UTuple>>`; `tuple_size_v<TTuple>` equals
`tuple_size_v<UTuple>`. -/
def commonGuard (tTuple uTuple : Ty) : Bool :=
  isTupleLike tTuple && isTupleLike uTuple &&
    (tTuple.isTupleSpec || uTuple.isTupleSpec) &&
    tTuple == tTuple.decay && uTuple == uTuple.decay &&
    tupleSize tTuple == tupleSize uTuple

/-- [tuple.common.ref]/2–3: the partial specialization
`basic_common_reference<TTuple, UTuple, TQual, UQual>`: when the
*Constraints* hold — in particular
`tuple<common_reference_t<TQual<TTypes>, UQual<UTypes>>...>` denotes a type —
the member `type` denotes that type; otherwise the specialization is not
used (`none`). `tQual` and `uQual` are the alias templates `TQual`, `UQual`
([meta.trans.other]). -/
def basicCommonReference (tr : Traits) (tTuple uTuple : Ty) (tQual uQual : Ty → Ty) :
    Option Ty :=
  if commonGuard tTuple uTuple then
    (sequenceOpt (List.zipWith (fun t u => tr.commonReference (tQual t) (uQual u))
      (commonRefPack tTuple) (commonRefPack uTuple))).map tup
  else none

/-- [tuple.common.ref]/4–5: the partial specialization
`common_type<TTuple, UTuple>`: when the *Constraints* hold — in particular
`tuple<common_type_t<TTypes, UTypes>...>` denotes a type — the member `type`
denotes that type. -/
def commonTypeSpec (tr : Traits) (tTuple uTuple : Ty) : Option Ty :=
  if commonGuard tTuple uTuple then
    (sequenceOpt (List.zipWith tr.commonType (commonRefPack tTuple)
      (commonRefPack uTuple))).map tup
  else none

/-- `sequenceOpt` preserves length. -/
theorem sequenceOpt_length {α : Type} :
    ∀ (l : List (Option α)) (r : List α), sequenceOpt l = some r → r.length = l.length
  | [], r, h => by simp [sequenceOpt] at h; simp [← h]
  | none :: _, r, h => by simp [sequenceOpt] at h
  | some a :: rest, r, h => by
    simp only [sequenceOpt, Option.map_eq_some_iff] at h
    obtain ⟨r', hr', rfl⟩ := h
    simp [sequenceOpt_length rest r' hr']

/-- [tuple.common.ref]/3, /5: the result is always a specialization of
`tuple`. -/
theorem basicCommonReference_isTuple (tr : Traits) (tTuple uTuple : Ty) (tQual uQual : Ty → Ty)
    (r : Ty) (h : basicCommonReference tr tTuple uTuple tQual uQual = some r) :
    r.isTupleSpec = true := by
  unfold basicCommonReference at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, _, rfl⟩ := h
    rfl
  · cases h

theorem commonTypeSpec_isTuple (tr : Traits) (tTuple uTuple : Ty) (r : Ty)
    (h : commonTypeSpec tr tTuple uTuple = some r) : r.isTupleSpec = true := by
  unfold commonTypeSpec at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, _, rfl⟩ := h
    rfl
  · cases h

/-- [tuple.common.ref]/5 for two `tuple`s of equal size: the common type has
`common_type_t<Tᵢ, Uᵢ>` as its `i`th element type. -/
theorem commonTypeSpec_elements (tr : Traits) (ts us cs : List Ty)
    (h : commonTypeSpec tr (tup ts) (tup us) = some (tup cs)) :
    sequenceOpt (List.zipWith tr.commonType ts us) = some cs := by
  unfold commonTypeSpec at h
  split at h
  · simp only [commonRefPack, elementTypes_tup, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, hc⟩ := h
    have : l = cs := by
      have := congrArg elementTypes hc
      simpa using this
    rw [← this]; exact hl
  · cases h

/-! ## [tuple.traits] Tuple traits -/

/-- [tuple.traits] declaration:
`template<class... Types, class Alloc> struct uses_allocator<tuple<Types...>,
Alloc> : true_type { };` — the trait `uses_allocator` ([allocator.uses.trait])
extended by this partial specialization; `base` is the trait's value for
every other type. -/
def usesAllocator (base : Ty → Ty → Bool) (t alloc : Ty) : Bool :=
  match t with
  | .tuple _ => true
  | _ => base t alloc

/-- [tuple.traits]/1: *Preconditions*: `Alloc` meets the *Cpp17Allocator*
requirements ([allocator.requirements.general]); otherwise the behavior is
undefined. -/
def usesAllocatorPrecondition (tr : Traits) (alloc : Ty) : BehaviorClass :=
  if tr.meetsAllocator alloc then .defined else .undefined

/-- [tuple.traits]/2 (note): the specialization informs other library
components that `tuple` can be constructed with an allocator, whatever the
primary template (which looks for a nested `allocator_type`) says. -/
theorem usesAllocator_tuple (base : Ty → Ty → Bool) (ts : List Ty) (alloc : Ty) :
    usesAllocator base (tup ts) alloc = true := rfl

end CppStd.Utilities.Part02

import CppStd.Ranges.Part01.Notes

/-!
# The notes of [range.access] and [range.req.general]/1

Each customization point object of [range.access] ends with a note stating a
property that the type of a valid call enjoys. The member/ADL bullets build
their requirement into the candidate filters; for the array and
`make_reverse_iterator` bullets the properties are derived here from the
facts about iterators that `Env.Lawful` records from [iterator.concepts],
[reverse.iterator] and [const.iterators].
-/

namespace CppStd.Ranges.Part01

variable (env : Env)

/-! ## Shapes of the shared bullets -/

/-- Past the rvalue bullet, the result of a customization point object is the
result of its remaining bullets. -/
theorem rvalueGuard_type (E : Subexpr) (k : Outcome) (C : CppType)
    (h : (rvalueGuard env E k).type? = some C) : k.type? = some C := by
  unfold rvalueGuard at h
  split at h
  · cases h
  · exact h

/-- A valid call through *possibly-const-range* comes from a (unique) range
`R` that *possibly-const-range*`(t)` yields, an inner expression of type `U`
on `R`, and a wrapper expression of the call's type. -/
theorem viaPossiblyConst_type (inner : QualType → Outcome) (wrap : QualType → CppType → Outcome)
    (T : QualType) (C : CppType) (h : (viaPossiblyConst env inner wrap T).type? = some C) :
    ∃ R U, possiblyConstRange env T = some R ∧ (inner R).type? = some U ∧ (wrap R U).type? = some C := by
  unfold viaPossiblyConst at h
  split at h
  · cases h
  · rename_i R hR
    split at h
    · rename_i e U he
      exact ⟨R, U, hR, by rw [he]; rfl, h⟩
    · rename_i hno
      have hnone : (inner R).type? = none := by
        cases hh : inner R with
        | ok e U => exact absurd hh (hno e U)
        | illFormed => rfl
        | illFormedNDR => rfl
      rw [hnone] at h
      cases h

/-- [ranges.syn] *possibly-const-range*: it yields either `r` itself or
`const R&`. -/
theorem possiblyConstRange_some (T R : QualType) (h : possiblyConstRange env T = some R) :
    R = T ∨ R = T.addCV .c := by
  unfold possiblyConstRange at h
  by_cases h1 : inputRangeObj env T = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : inputRangeObj env (T.addCV .c) = true
    · rw [ite_eq_left h2, Option.some.injEq] at h; exact Or.inr h.symm
    · rw [ite_eq_right h2, Option.some.injEq] at h; exact Or.inl h.symm
  · rw [ite_eq_right h1] at h; cases h

/-- [basic.type.qualifier]/3: adding qualifiers to an array qualifies its
element type; the element type of `const T` has the same unqualified type as
that of `T`. -/
theorem arrayElement_addCV_ty (T : QualType) (c : CV) (e' : QualType)
    (h : arrayElement (T.addCV c) = some e') : ∃ e, arrayElement T = some e ∧ e.ty = e'.ty := by
  obtain ⟨cv, ty⟩ := T
  cases ty with
  | array e n =>
      have h1 : arrayElement (QualType.mk cv (CppType.array e n)) = some (e.addCV cv) := rfl
      have h2 : arrayElement ((QualType.mk cv (CppType.array e n)).addCV c) = some (e.addCV (cv.union c)) := rfl
      rw [h2] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, h1, by rfl⟩
  | fundamental f =>
      have h2 : arrayElement ((QualType.mk cv (CppType.fundamental f)).addCV c) = none := rfl
      rw [h2] at h
      cases h
  | pointer q =>
      have h2 : arrayElement ((QualType.mk cv (CppType.pointer q)).addCV c) = none := rfl
      rw [h2] at h
      cases h
  | reference k q =>
      have h2 : arrayElement ((QualType.mk cv (CppType.reference k q)).addCV c) = none := rfl
      rw [h2] at h
      cases h
  | function r p v c' q n =>
      have h2 : arrayElement ((QualType.mk cv (CppType.function r p v c' q n)).addCV c) = none := rfl
      rw [h2] at h
      cases h
  | class_ i =>
      have h2 : arrayElement ((QualType.mk cv (CppType.class_ i)).addCV c) = none := rfl
      rw [h2] at h
      cases h
  | enum i =>
      have h2 : arrayElement ((QualType.mk cv (CppType.enum i)).addCV c) = none := rfl
      rw [h2] at h
      cases h
  | memberPointer m q =>
      have h2 : arrayElement ((QualType.mk cv (CppType.memberPointer m q)).addCV c) = none := rfl
      rw [h2] at h
      cases h

/-- The element type of an array is an object type ([dcl.array]/1: arrays of
references and of functions are ill-formed); this is preserved by
*possibly-const-range*'s `const` qualification. -/
theorem arrayElement_object_addCV {T : QualType}
    (hobj : ∀ e, arrayElement T = some e → e.ty.isObjectType = true) (R : QualType)
    (hR : R = T ∨ R = T.addCV .c) : ∀ e, arrayElement R = some e → e.ty.isObjectType = true := by
  intro e he
  rcases hR with h | h
  · subst h; exact hobj e he
  · subst h
    obtain ⟨e0, he0, hty⟩ := arrayElement_addCV_ty T CV.c e he
    rw [← hty]; exact hobj e0 he0

/-- A non-array type takes the `iterator_t`-based bullets of
`ranges::end(t)`. -/
theorem endCore_nonarray (T : QualType) (h : T.ty.isArray = false) :
    endCore env T = (match (beginCore env T).type? with
      | some I => memberThenAdl env .end_ T (fun S => env.sentinelFor S I) .illFormed
      | none => .illFormed) := by
  obtain ⟨cv, ty⟩ := T
  cases ty <;> simp only [endCore, QualType.ty, CppType.isArray] at * <;> first | rfl | simp at h

/-- [range.access.rbegin]/2.5: when the common bidirectional bullet applies,
the common type models `bidirectional_iterator`. -/
theorem commonBidirectional_bidir (T : QualType) (I : CppType)
    (h : commonBidirectional env T = some I) : env.bidirectionalIterator I = true := by
  unfold commonBidirectional at h
  split at h
  · rename_i I' S' hI' hS' h
    split at h
    · rename_i hcond
      have hsi : S' = I := Option.some.inj h
      subst hsi
      exact hcond.2
    · cases h
  · cases h

/-- [iterator.concepts], [reverse.iterator]: a type that models
`bidirectional_iterator` is an `input_or_output_iterator`, and so is
`reverse_iterator` of it. -/
theorem inputOrOutput_of_bidirectional (hl : env.Lawful) (I : CppType)
    (h : env.bidirectionalIterator I = true) : env.inputOrOutputIterator I = true :=
  hl.input_io _ (hl.forward_input _ (hl.bidir_forward _ h))

/-- [iterator.concepts], [reverse.iterator]: `reverse_iterator<I>` of a
bidirectional iterator type is a sentinel for itself. -/
theorem reverseIterator_self_sentinel (hl : env.Lawful) (I : CppType)
    (h : env.bidirectionalIterator I = true) :
    env.sentinelFor (env.reverseIterator I) (env.reverseIterator I) = true :=
  hl.forward_self_sentinel _ (hl.bidir_forward _ (hl.reverse_bidir _ h))

/-- [const.iterators.alias]: `const_sentinel<S>` is `const_iterator<S>` when
`S` models `input_iterator`, and `S` otherwise. -/
theorem constSentinelType_eq (S : CppType) :
    constSentinelType env S =
      if env.inputIterator S then (if env.constantIterator S then S else env.basicConstIterator S) else S := by
  by_cases hi : env.inputIterator S = true
  · by_cases hc : env.constantIterator S = true
    · simp [constSentinelType, constIteratorType, hi, hc]
    · simp [constSentinelType, constIteratorType, hi, hc]
  · simp [constSentinelType, constIteratorType, hi]

/-- [const.iterators.alias]: when `const_iterator<U>` exists, `U` models
`input_iterator` and the result models `input_iterator` and
*constant-iterator*. -/
theorem constIteratorType_spec (hl : env.Lawful) (U C : CppType)
    (h : constIteratorType env U = some C) :
    env.inputIterator U = true ∧ env.constantIterator C = true ∧ env.inputIterator C = true := by
  unfold constIteratorType at h
  split at h
  · rename_i hi
    simp only [Option.some.injEq] at h
    subst h
    by_cases hconst : env.constantIterator U = true
    · rw [ite_eq_left hconst]; exact ⟨hi, hconst, hi⟩
    · rw [ite_eq_right hconst]
      exact ⟨hi, (hl.basicConst_input _ hi).2, (hl.basicConst_input _ hi).1⟩
  · cases h

/-- [const.iterators.alias], [const.iterators]: if `const_sentinel<S>`
models `input_iterator`, then it models *constant-iterator* (it is
`const_iterator<S>`). -/
theorem constSentinelType_input_const (hl : env.Lawful) (S : CppType)
    (h : env.inputIterator (constSentinelType env S) = true) :
    env.constantIterator (constSentinelType env S) = true := by
  rw [constSentinelType_eq] at h ⊢
  by_cases hi : env.inputIterator S = true
  · rw [ite_eq_left hi] at h ⊢
    by_cases hc : env.constantIterator S = true
    · rw [ite_eq_left hc]; exact hc
    · rw [ite_eq_right hc]; exact (hl.basicConst_input _ hi).2
  · rw [ite_eq_right hi] at h; exact absurd h hi

/-- [const.iterators.iterator] and [iterator.concept.sentinel]: if `S` is a
sentinel for `I`, then `const_sentinel<S>` is a sentinel for
`const_iterator<I>` (given that the latter exists, i.e. `I` models
`input_iterator`). -/
theorem const_pair_sentinel (hl : env.Lawful) (S I C : CppType)
    (hi : env.inputIterator I = true) (hC : constIteratorType env I = some C)
    (hs : env.sentinelFor S I = true) :
    env.sentinelFor (constSentinelType env S) C = true := by
  have hC' : C = if env.constantIterator I then I else env.basicConstIterator I := by
    unfold constIteratorType at hC
    rw [ite_eq_left hi, Option.some.injEq] at hC
    exact hC.symm
  rw [hC', constSentinelType_eq]
  obtain ⟨h1, h2⟩ := hl.const_sentinel S I hs
  by_cases hinput : env.inputIterator S = true
  · rw [ite_eq_left hinput]; exact h1 hinput
  · rw [ite_eq_right hinput]
    simp only [Bool.not_eq_true] at hinput
    exact h2 hinput


/-! ## [range.access.end]/4 -/

/-- [range.access.begin]/2.3: for an array whose `remove_all_extents_t` is
complete, `ranges::begin(t)` is `t + 0`, a pointer to the element type. -/
theorem beginCore_array_ok (cv : CV) (e : QualType) (n : Option Nat)
    (hc : incompleteArray env (QualType.mk cv (CppType.array e n)) = false) :
    beginCore env (QualType.mk cv (CppType.array e n)) =
      .ok (.arrayPlus 0) (.pointer (e.addCV cv)) := by
  simp only [beginCore, arrayElement, hc]
  rfl

/-- [range.access.end]/4 (note): "Whenever `ranges::end(E)` is a valid
expression, the types `S` and `I` of `ranges::end(E)` and `ranges::begin(E)`
model `sentinel_for<S, I>`." For arrays both types are a pointer to the
(complete) element type, which models `contiguous_iterator` and hence
`forward_iterator` (`Env.Lawful.array_pointer`), hence is a sentinel for
itself; for other types the bullets filter the candidates by
`sentinel_for<S, iterator_t<T>>`. `hobj` is [dcl.array]/1 (an array's element
type is an object type). -/
theorem end_sentinelFor_begin (hl : env.Lawful) (T : QualType) (S : CppType)
    (hobj : ∀ e, arrayElement T = some e → e.ty.isObjectType = true)
    (he : (endCore env T).type? = some S) :
    ∃ I, (beginCore env T).type? = some I ∧ env.sentinelFor S I = true := by
  have hptr : ∀ e, arrayElement T = some e → env.isComplete (removeAllExtents T).ty = true →
      env.sentinelFor (.pointer e) (.pointer e) = true := by
    intro e he hcomp
    have hcont := hl.array_pointer T e he (hobj e he) hcomp
    have hrand := hl.contiguous_random _ hcont
    have hbid := hl.random_bidir _ hrand
    have hfwd := hl.bidir_forward _ hbid
    exact hl.forward_self_sentinel _ hfwd
  obtain ⟨cv, ty⟩ := T
  cases ty with
  | array e n =>
      have hae : arrayElement (QualType.mk cv (CppType.array e n)) = some (e.addCV cv) := rfl
      cases n with
      | none =>
          simp only [endCore] at he
          split at he <;> cases he
      | some m =>
          simp only [endCore, arrayElement] at he
          split at he
          all_goals first
            | (rename_i hc
               simp only [Bool.not_eq_true] at hc
               simp only [Outcome.type?, Option.some.injEq] at he
               subst he
               have hcomp : env.isComplete
                   (removeAllExtents (QualType.mk cv (CppType.array e (some m)))).ty = true := by
                 simp only [incompleteArray, isArrayType, QualType.ty, CppType.isArray] at hc
                 simp at hc
                 exact hc
               exact ⟨.pointer (e.addCV cv),
                 by rw [beginCore_array_ok env cv e (some m) hc]; rfl,
                 hptr _ hae hcomp⟩)
            | cases he
  | _ =>
      rw [endCore_nonarray env _ rfl] at he
      split at he
      · rename_i I' hI'
        exact ⟨I', hI', memberThenAdl_type env _ _ _ _ _ S (fun _ hx => hx)
          (by intro h'; cases h') he⟩
      · cases he

/-- [range.access.begin]/2: for the lvalue `t` of an lvalue-reference type
`T`, `ranges::begin(t)` is given by the bullets after the rvalue bullet. -/
theorem begin_lvalueOf (T : QualType) :
    begin env (lvalueOf T) = beginCore env (removeReference T) := by
  simp [begin, rvalueGuard, rvalueNotBorrowed, lvalueOf, ValueCategory.isRvalue]

/-- [range.access.end]/2: likewise for `ranges::end(t)`. -/
theorem end_lvalueOf (T : QualType) :
    end_ env (lvalueOf T) = endCore env (removeReference T) := by
  simp [end_, rvalueGuard, rvalueNotBorrowed, lvalueOf, ValueCategory.isRvalue]

/-- [range.access.end]/4 (note) as stated for the subexpression `E`: a valid
`ranges::end(E)` has a type `S` for which `ranges::begin(E)` is valid with a
type `I` modelling `sentinel_for<S, I>`. -/
theorem end_sentinelFor_begin' (hl : env.Lawful) (E : Subexpr) (S : CppType)
    (hobj : ∀ e, arrayElement E.type = some e → e.ty.isObjectType = true)
    (he : (end_ env E).type? = some S) :
    ∃ I, (begin env E).type? = some I ∧ env.sentinelFor S I = true := by
  by_cases hE : rvalueNotBorrowed env E = true
  · unfold end_ at he
    unfold rvalueGuard at he
    rw [ite_eq_left hE] at he
    cases he
  · obtain ⟨I, hI, hs⟩ :=
      end_sentinelFor_begin env hl E.type S hobj (rvalueGuard_type env E _ S he)
    refine ⟨I, ?_, hs⟩
    unfold begin
    unfold rvalueGuard
    rw [ite_eq_right hE]
    exact hI

/-! ## [range.access.cbegin]/2, [range.access.cend]/2 -/

/-- [range.access.cbegin]/2 (note): "Whenever `ranges::cbegin(E)` is a valid
expression, its type models `input_or_output_iterator` and
*constant-iterator*" (indeed it models `input_iterator`). -/
theorem cbegin_type_spec (hl : env.Lawful) (E : Subexpr) (C : CppType)
    (h : (cbegin env E).type? = some C) :
    env.inputIterator C = true ∧ env.constantIterator C = true ∧ env.inputOrOutputIterator C = true := by
  unfold cbegin at h
  obtain ⟨R, U, hR, hU, hw⟩ :=
    viaPossiblyConst_type env (beginCore env) _ _ C (rvalueGuard_type env E _ C h)
  split at hw
  · rename_i C' hC'
    simp only [Outcome.type?, Option.some.injEq] at hw
    subst hw
    obtain ⟨hi, hc, hii⟩ := constIteratorType_spec env hl _ _ hC'
    exact ⟨hii, hc, hl.input_io _ hii⟩
  · cases hw

/-- [range.access.cend]/2 (note): "Whenever `ranges::cend(E)` is a valid
expression, the types `S` and `I` of the expressions `ranges::cend(E)` and
`ranges::cbegin(E)` model `sentinel_for<S, I>`. If `S` models `input_iterator`,
then `S` also models *constant-iterator*." Both calls go through the same
*possibly-const-range*`(t)`; the underlying sentinel/iterator pair models
`sentinel_for` by [range.access.end]/4, and `const_sentinel`/`const_iterator`
preserve it (`Env.Lawful.const_sentinel`). -/
theorem cend_sentinelFor_cbegin (hl : env.Lawful) (E : Subexpr) (S I : CppType)
    (hobj : ∀ e, arrayElement E.type = some e → e.ty.isObjectType = true)
    (hs : (cend env E).type? = some S) (hi : (cbegin env E).type? = some I) :
    env.sentinelFor S I = true ∧ (env.inputIterator S = true → env.constantIterator S = true) := by
  unfold cend at hs
  unfold cbegin at hi
  obtain ⟨R, U', hR, hU', hw⟩ :=
    viaPossiblyConst_type env (endCore env) _ _ S (rvalueGuard_type env E _ S hs)
  obtain ⟨R2, U, hR2, hU, hw2⟩ :=
    viaPossiblyConst_type env (beginCore env) _ _ I (rvalueGuard_type env E _ I hi)
  have hRR : R = R2 := Option.some.inj (by rw [← hR, ← hR2])
  subst hRR
  have hUeq : S = constSentinelType env U' := by
    simp only [Outcome.type?, Option.some.injEq] at hw
    exact hw.symm
  have hIeq : constIteratorType env U = some I := by
    split at hw2
    · rename_i C' hC'
      simp only [Outcome.type?, Option.some.injEq] at hw2
      exact hw2 ▸ hC'
    · cases hw2
  have hiU := (constIteratorType_spec env hl _ _ hIeq).1
  have hobjR := arrayElement_object_addCV hobj R (possiblyConstRange_some env E.type R hR)
  obtain ⟨I', hI', hsent⟩ := end_sentinelFor_begin env hl R U' hobjR hU'
  have hIU : I' = U := Option.some.inj (hI'.symm.trans hU)
  rw [hIU] at hsent
  rw [hUeq]
  refine ⟨const_pair_sentinel env hl U' U I hiU hIeq hsent, ?_⟩
  intro hin
  exact constSentinelType_input_const env hl U' hin

/-! ## [range.access.rbegin]/4, [range.access.rend]/4 -/

/-- [range.access.rbegin]/4 (note): "Whenever `ranges::rbegin(E)` is a valid
expression, its type models `input_or_output_iterator`." -/
theorem rbegin_type_spec (hl : env.Lawful) (T : QualType) (R : CppType)
    (h : (rbeginCore env T).type? = some R) : env.inputOrOutputIterator R = true := by
  simp only [rbeginCore] at h
  split at h
  · cases h
  · refine memberThenAdl_type env _ _ _ env.inputOrOutputIterator _ R (fun _ hx => hx) ?_ h
    intro h'
    split at h'
    · rename_i I hI
      simp only [Outcome.type?, Option.some.injEq] at h'
      subst h'
      exact inputOrOutput_of_bidirectional env hl _
        (hl.reverse_bidir _ (commonBidirectional_bidir env T I hI))
    · cases h'

/-- [range.access.rbegin]/2: `ranges::rbegin(E)` for the lvalue `t`. -/
theorem rbegin_lvalue (E : Subexpr) : rbegin env E.t = rbeginCore env E.type := by
  simp [rbegin, rvalueGuard, rvalueNotBorrowed, Subexpr.t, ValueCategory.isRvalue]

/-- [range.access.rend]/2: `ranges::rend(E)` for the lvalue `t`. -/
theorem rend_lvalue (E : Subexpr) : rend env E.t = rendCore env E.type := by
  simp [rend, rvalueGuard, rvalueNotBorrowed, Subexpr.t, ValueCategory.isRvalue]

/-- If `ranges::rbegin(t)` is ill-formed, the common bidirectional bullet
does not apply. -/
theorem rbeginCore_none_common (T : QualType) (hc : incompleteArray env T = false)
    (hnone : (rbeginCore env T).type? = none) : commonBidirectional env T = none := by
  cases hcb : commonBidirectional env T with
  | none => rfl
  | some I =>
      exfalso
      simp only [rbeginCore] at hnone
      split at hnone
      · rename_i hcond
        rw [hc] at hcond
        cases hcond
      · simp only [memberThenAdl] at hnone
        split at hnone
        · rename_i R' hm
          cases hnone
        · split at hnone
          · rename_i R' ha
            cases hnone
          · rename_i ha
            rw [hcb] at hnone
            cases hnone

/-- [range.access.rend]/4 (note): "Whenever `ranges::rend(E)` is a valid
expression, the types `S` and `I` of the expressions `ranges::rend(E)` and
`ranges::rbegin(E)` model `sentinel_for<S, I>`." This holds when `ranges::rend`
is resolved by a member or ADL candidate (the candidates are filtered by
`sentinel_for<S, decltype(ranges::rbegin(E))>`), and when `ranges::rbegin` was
not resolved by such a candidate (then both types are `reverse_iterator<I>` for
the common bidirectional type `I`, a sentinel for itself; see
`rend_sentinelFor_rbegin_of_noCandidate`). The second disjunct is the one
case the draft's bullets leave uncovered: `ranges::rbegin(t)` was found as a
member or by ADL with some type `I`, while `ranges::rend(E)` fell back to
`make_reverse_iterator(ranges::begin(t))`, of type `reverse_iterator<I'>` for
the common bidirectional type `I'`; nothing then relates `I` and
`reverse_iterator<I'>`. -/
theorem rend_sentinelFor_rbegin (hl : env.Lawful) (T : QualType) (S : CppType)
    (hs : (rendCore env T).type? = some S) :
    ∃ I, (rbeginCore env T).type? = some I ∧
      (env.sentinelFor S I = true ∨
        (∃ I', commonBidirectional env T = some I' ∧ S = env.reverseIterator I' ∧
          I ≠ env.reverseIterator I')) := by
  simp only [rendCore] at hs
  split at hs
  · cases hs
  · rename_i hc
    split at hs
    · rename_i RI hRI
      refine ⟨RI, hRI, ?_⟩
      simp only [memberThenAdl] at hs
      split at hs
      · rename_i R' hm
        simp only [Outcome.type?, Option.some.injEq] at hs
        subst hs
        exact Or.inl (memberCandidate_spec env .rend T (fun S => env.sentinelFor S RI) R' hm)
      · split at hs
        · rename_i R' ha
          simp only [Outcome.type?, Option.some.injEq] at hs
          subst hs
          exact Or.inl (adlCandidate_spec env .rend T (fun S => env.sentinelFor S RI) R' ha)
        · split at hs
          · rename_i I hI
            simp only [Outcome.type?, Option.some.injEq] at hs
            subst hs
            by_cases hRI : RI = env.reverseIterator I
            · subst hRI
              exact Or.inl (reverseIterator_self_sentinel env hl _
                (commonBidirectional_bidir env T _ hI))
            · exact Or.inr ⟨I, hI, rfl, hRI⟩
          · cases hs
    · rename_i hnone
      simp only [Bool.not_eq_true] at hc
      have hcb : commonBidirectional env T = none :=
        rbeginCore_none_common env T hc hnone
      simp only [hcb] at hs
      cases hs

/-- `ranges::rbegin(t)` is resolved by neither a member nor an
argument-dependent-lookup candidate, for both of the lvalues that
*possibly-const-range*`(t)` may yield. -/
def RbeginNoCandidate (env : Env) (T : QualType) : Prop :=
  ∀ R, R = T ∨ R = T.addCV .c →
    memberCandidate env .rbegin R env.inputOrOutputIterator = none ∧
    adlCandidate env .rbegin R env.inputOrOutputIterator = none

/-- [basic.type.qualifier]: `const const T` is `const T`. -/
theorem addCV_const_const (T : QualType) : (T.addCV .c).addCV CV.c = T.addCV CV.c := by
  obtain ⟨cv, ty⟩ := T
  obtain ⟨a, b⟩ := cv
  cases a <;> cases b <;> rfl

/-- `RbeginNoCandidate` is a property of the environment alone once it holds
for the type `T` of `t`: it holds for the lvalue that *possibly-const-range*`(t)`
yields as well. -/
theorem RbeginNoCandidate_possiblyConst {T R : QualType} (hno : RbeginNoCandidate env T)
    (hR : R = T ∨ R = T.addCV .c) : RbeginNoCandidate env R := by
  intro R' hR'
  rcases hR' with h | h
  · rcases hR with h2 | h2
    · exact hno R' (Or.inl (h.trans h2))
    · exact hno R' (Or.inr (h.trans h2))
  · rcases hR with h2 | h2
    · exact hno R' (Or.inr (by rw [h, h2]))
    · exact hno R' (Or.inr (by rw [h, h2, addCV_const_const]))

/-- With no member or ADL `rbegin` candidate, `ranges::rbegin(t)` is
`make_reverse_iterator(ranges::end(t))` whenever the common bidirectional
bullet applies. -/
theorem rbeginCore_of_noCandidate (T : QualType)
    (hm : memberCandidate env .rbegin T env.inputOrOutputIterator = none)
    (ha : adlCandidate env .rbegin T env.inputOrOutputIterator = none)
    (hc : incompleteArray env T = false) (I : CppType)
    (hI : commonBidirectional env T = some I) :
    rbeginCore env T = .ok (.makeReverseIterator (.call .end_ T)) (env.reverseIterator I) := by
  simp only [rbeginCore, hc, memberThenAdl, hm, ha, hI]
  rfl

/-- [range.access.rend]/4 (note) when `ranges::rbegin(t)` is not a member or
ADL candidate: then the types `S` and `I` of `ranges::rend(E)` and
`ranges::rbegin(E)` model `sentinel_for<S, I>`. -/
theorem rend_sentinelFor_rbegin_of_noCandidate (hl : env.Lawful) (T : QualType)
    (h : RbeginNoCandidate env T) (S I : CppType)
    (hs : (rendCore env T).type? = some S) (hi : (rbeginCore env T).type? = some I) :
    env.sentinelFor S I = true := by
  obtain ⟨I', hi', hdisj⟩ := rend_sentinelFor_rbegin env hl T S hs
  have hII' : I = I' := Option.some.inj (hi.symm.trans hi')
  rw [← hII'] at hdisj
  rcases hdisj with hsent | ⟨I'', hcb, hS, hne⟩
  · exact hsent
  · exfalso
    have hc : incompleteArray env T = false := by
      simp only [rendCore] at hs
      split at hs
      · cases hs
      · rename_i hc'
        simp only [Bool.not_eq_true] at hc'
        exact hc'
    obtain ⟨hm, ha⟩ := h T (Or.inl rfl)
    rw [rbeginCore_of_noCandidate env T hm ha hc I'' hcb] at hi
    simp only [Outcome.type?, Option.some.injEq] at hi
    exact hne hi.symm

/-! ## [range.access.crbegin]/2, [range.access.crend]/2 -/

/-- [range.access.crbegin]/2 (note): "Whenever `ranges::crbegin(E)` is a valid
expression, its type models `input_or_output_iterator` and
*constant-iterator*." -/
theorem crbegin_type_spec (hl : env.Lawful) (E : Subexpr) (C : CppType)
    (h : (crbegin env E).type? = some C) :
    env.inputIterator C = true ∧ env.constantIterator C = true ∧ env.inputOrOutputIterator C = true := by
  unfold crbegin at h
  obtain ⟨R, U, hR, hU, hw⟩ :=
    viaPossiblyConst_type env (rbeginCore env) _ _ C (rvalueGuard_type env E _ C h)
  split at hw
  · rename_i C' hC'
    simp only [Outcome.type?, Option.some.injEq] at hw
    subst hw
    obtain ⟨hi, hc, hii⟩ := constIteratorType_spec env hl _ _ hC'
    exact ⟨hii, hc, hl.input_io _ hii⟩
  · cases hw

/-- [range.access.crend]/2 (note): "Whenever `ranges::crend(E)` is a valid
expression, the types `S` and `I` of the expressions `ranges::crend(E)` and
`ranges::crbegin(E)` model `sentinel_for<S, I>`. If `S` models `input_iterator`,
then `S` also models *constant-iterator*." The hypothesis `hno` excludes the
case left open by the bullets of [range.access.rend]/2 (see
`rend_sentinelFor_rbegin`). -/
theorem crend_sentinelFor_crbegin (hl : env.Lawful) (E : Subexpr) (S I : CppType)
    (hno : RbeginNoCandidate env E.type)
    (hs : (crend env E).type? = some S) (hi : (crbegin env E).type? = some I) :
    env.sentinelFor S I = true ∧ (env.inputIterator S = true → env.constantIterator S = true) := by
  unfold crend at hs
  unfold crbegin at hi
  obtain ⟨R, U', hR, hU', hw⟩ :=
    viaPossiblyConst_type env (rendCore env) _ _ S (rvalueGuard_type env E _ S hs)
  obtain ⟨R2, U, hR2, hU, hw2⟩ :=
    viaPossiblyConst_type env (rbeginCore env) _ _ I (rvalueGuard_type env E _ I hi)
  have hRR : R = R2 := Option.some.inj (by rw [← hR, ← hR2])
  subst hRR
  have hUeq : S = constSentinelType env U' := by
    simp only [Outcome.type?, Option.some.injEq] at hw
    exact hw.symm
  have hIeq : constIteratorType env U = some I := by
    split at hw2
    · rename_i C' hC'
      simp only [Outcome.type?, Option.some.injEq] at hw2
      exact hw2 ▸ hC'
    · cases hw2
  have hiU := (constIteratorType_spec env hl _ _ hIeq).1
  have hsent := rend_sentinelFor_rbegin_of_noCandidate env hl R
    (RbeginNoCandidate_possiblyConst env hno (possiblyConstRange_some env E.type R hR)) U' U hU' hU
  rw [hUeq]
  refine ⟨const_pair_sentinel env hl U' U I hiU hIeq hsent, ?_⟩
  intro hin
  exact constSentinelType_input_const env hl U' hin

/-! ## [range.req.general]/1 -/

/-- [range.req.general]/1: "Calling `ranges::begin` on a range returns an
object whose type models `input_or_output_iterator`. Calling `ranges::end` on
a range returns an object whose type `S`, together with the type `I` of the
object returned by `ranges::begin`, models `sentinel_for<S, I>`." `T` is the
type of the lvalue `t` ([range.range]/2); `hobj` is [dcl.array]/1. -/
theorem range_access_types (hl : env.Lawful) (T : QualType)
    (hobj : ∀ e, arrayElement (removeReference T) = some e → e.ty.isObjectType = true)
    (hr : range env T = true) :
    ∃ I S, (begin env (lvalueOf T)).type? = some I ∧ (end_ env (lvalueOf T)).type? = some S ∧
      env.inputOrOutputIterator I = true ∧ env.sentinelFor S I = true := by
  obtain ⟨hb, he⟩ := (range_iff env T).mp hr
  rw [begin_lvalueOf env T] at hb
  rw [end_lvalueOf env T] at he
  obtain ⟨I, hI⟩ : ∃ I, (beginCore env (removeReference T)).type? = some I := by
    cases hI' : (beginCore env (removeReference T)).type? with
    | none =>
        have h := Outcome.type?_isSome (beginCore env (removeReference T))
        rw [hI'] at h
        simp only [Option.isSome_none] at h
        rw [← h] at hb
        cases hb
    | some I => exact ⟨I, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, (endCore env (removeReference T)).type? = some S := by
    cases hS' : (endCore env (removeReference T)).type? with
    | none =>
        have h := Outcome.type?_isSome (endCore env (removeReference T))
        rw [hS'] at h
        simp only [Option.isSome_none] at h
        rw [← h] at he
        cases he
    | some S => exact ⟨S, rfl⟩
  refine ⟨I, S, hI, hS, ?_, ?_⟩
  · exact begin_models_iterator env hl _ I hobj hI
  · obtain ⟨I', hI', hs⟩ := end_sentinelFor_begin env hl _ S hobj hS
    have : I' = I := Option.some.inj (hI'.symm.trans hI)
    rw [← this]
    exact hs

end CppStd.Ranges.Part01

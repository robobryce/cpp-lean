import CppStd.Ranges.Part01.Req

/-!
# Consequences stated by the notes and examples of [range.access] and [ranges.syn]
-/

namespace CppStd.Ranges.Part01

variable (env : Env)

/-! ## Results of the candidate bullets -/

/-- A member candidate's type satisfies the bullet's type requirement. -/
theorem memberCandidate_spec (name : Name) (T : QualType) (p : CppType → Bool) (R : CppType)
    (h : memberCandidate env name T p = some R) : p R = true := by
  unfold memberCandidate at h
  split at h
  · exact (Option.filter_eq_some_iff.mp h).2
  · cases h

/-- An ADL candidate's type satisfies the bullet's type requirement. -/
theorem adlCandidate_spec (name : Name) (T : QualType) (p : CppType → Bool) (R : CppType)
    (h : adlCandidate env name T p = some R) : p R = true := by
  unfold adlCandidate at h
  split at h
  · exact (Option.filter_eq_some_iff.mp h).2
  · cases h

/-- The type produced by "member, otherwise ADL, otherwise `k`" has every
property `q` implied by the bullets' requirement `p` and enjoyed by `k`'s
type. -/
theorem memberThenAdl_type (name : Name) (T : QualType) (p q : CppType → Bool) (k : Outcome)
    (R : CppType) (hpq : ∀ X, p X = true → q X = true) (hk : k.type? = some R → q R = true)
    (h : (memberThenAdl env name T p k).type? = some R) : q R = true := by
  unfold memberThenAdl at h
  split at h
  · rename_i R' hm
    simp only [Outcome.type?, Option.some.injEq] at h
    exact h ▸ hpq _ (memberCandidate_spec env _ _ _ _ hm)
  · split at h
    · rename_i R' ha
      simp only [Outcome.type?, Option.some.injEq] at h
      exact h ▸ hpq _ (adlCandidate_spec env _ _ _ _ ha)
    · exact hk h

/-! ## [range.access.begin]/3 -/

/-- [range.access.begin]/3 (note): "Whenever `ranges::begin(E)` is a valid
expression, its type models `input_or_output_iterator`." For arrays this
rests on pointers to object types being contiguous iterators
(`Env.Lawful.array_pointer`). -/
theorem begin_models_iterator (hl : env.Lawful) (T : QualType) (I : CppType)
    (hobj : ∀ e, arrayElement T = some e → e.ty.isObjectType = true)
    (h : (beginCore env T).type? = some I) : env.inputOrOutputIterator I = true := by
  unfold beginCore at h
  split at h
  · rename_i e he
    split at h
    · cases h
    · rename_i hc
      simp only [Outcome.type?, Option.some.injEq] at h
      subst h
      have hcomp : env.isComplete (removeAllExtents T).ty = true := by
        have : isArrayType T = true := by
          obtain ⟨cv, ty⟩ := T
          cases ty <;> first | rfl | simp [arrayElement] at he
        simpa [incompleteArray, this] using hc
      exact hl.input_io _ (hl.forward_input _ (hl.bidir_forward _ (hl.random_bidir _
        (hl.contiguous_random _ (hl.array_pointer T e he (hobj e he) hcomp)))))
  · exact memberThenAdl_type env _ _ _ _ _ _ (fun _ hx => hx) (by intro h'; cases h') h

/-- [range.access.begin]/2.3: for an array of complete element type,
`ranges::begin(E)` on an lvalue is `t + 0`, a pointer to the element type. -/
theorem begin_array (cv : CV) (e : QualType) (n : Option Nat)
    (hc : env.isComplete (removeAllExtents (.mk cv (.array e n))).ty = true) :
    ∃ e', beginCore env (.mk cv (.array e n)) = .ok (.arrayPlus 0) (.pointer e') := by
  simp [beginCore, arrayElement, incompleteArray, hc]

/-- [range.access.begin]/2.2: an array whose `remove_all_extents_t` is
incomplete makes every range access expression ill-formed, no diagnostic
required. -/
theorem incompleteArray_ifndr (T : QualType) (h : incompleteArray env T = true) :
    beginCore env T = .illFormedNDR ∧ endCore env T = .illFormedNDR ∧
    rbeginCore env T = .illFormedNDR ∧ rendCore env T = .illFormedNDR ∧
    dataCore env T = .illFormedNDR := by
  have ha : isArrayType T = true := by
    simp only [incompleteArray, Bool.and_eq_true] at h; exact h.1
  obtain ⟨cv, ty⟩ := T
  cases ty <;> simp [isArrayType, CppType.isArray, QualType.ty] at ha
  simp [beginCore, endCore, rbeginCore, rendCore, dataCore, arrayElement, h]

/-! ## [range.prim.size]/4, [range.prim.empty] -/

/-- `size_t` is an (unsigned) integer-like type. -/
theorem sizeT_integerLike : env.ints.isIntegerLike (.fundamental env.ints.sizeT) = true := by
  have := env.ints.unsigned_facts _ env.ints.size_unsigned
  simp [IntegerModel.isIntegerLike, this]

/-- [range.prim.size]/4 (note): "Whenever `ranges::size(E)` is a valid
expression, its type is integer-like." -/
theorem size_integerLike (T : QualType) (U : CppType) (h : (sizeCore env T).type? = some U) :
    env.ints.isIntegerLike U = true := by
  have hun : ∀ D, env.ints.isIntegerLike D = true →
      env.ints.isIntegerLike (env.ints.makeUnsignedLike D) = true := by
    intro D hD
    have := (env.ints.makeUnsignedLike_spec D hD).1
    generalize env.ints.makeUnsignedLike D = X at this
    cases X <;> simp_all [IntegerModel.isIntegerLike, IntegerModel.isUnsignedIntegerLike]
  unfold sizeCore at h
  split at h
  · cases h
  · simp only [Outcome.type?, Option.some.injEq] at h
    exact h ▸ sizeT_integerLike env
  · refine memberThenAdl_type env _ _ _ env.ints.isIntegerLike _ U ?_ ?_ h
    · intro X hX
      simp only [Bool.and_eq_true] at hX
      exact hX.2
    · intro hk
      split at hk
      · split at hk
        · split at hk
          · rename_i hcond
            simp only [Outcome.type?, Option.some.injEq] at hk
            simp only [Bool.and_eq_true] at hcond
            exact hk ▸ hun _ hcond.2
          · cases hk
        · cases hk
      · cases hk

/-- [range.prim.empty]/2.3: whenever `ranges::size(t)` is valid (and `T` is
not an array of unknown bound, for which it never is), `ranges::empty(E)`
is valid and of type `bool`. -/
theorem empty_of_size (E : Subexpr) (h : (size env E).isValid = true) :
    (empty env E).type? = some boolType := by
  have hu : isArrayOfUnknownBound E.type = false := by
    obtain ⟨T, c⟩ := E
    obtain ⟨cv, ty⟩ := T
    cases ty with
    | array e n => cases n <;> simp_all [size, sizeCore, isArrayOfUnknownBound, Outcome.isValid]
    | _ => rfl
  unfold size at h
  unfold empty
  simp only [hu, h]
  cases memberCandidate env Name.empty E.type env.boolConvertible <;> simp [Outcome.type?]

/-- [range.prim.empty]: whenever valid, `ranges::empty(E)` has type `bool`. -/
theorem empty_type (E : Subexpr) (U : CppType) (h : (empty env E).type? = some U) :
    U = boolType := by
  unfold empty at h
  simp only at h
  repeat' split at h
  all_goals simp_all [Outcome.type?]

/-! ## [range.prim.data]/3 -/

/-- [range.prim.data]/3 (note): "Whenever `ranges::data(E)` is a valid
expression, it has pointer to object type." -/
theorem data_pointerToObject (hl : env.Lawful) (T : QualType) (P : CppType)
    (h : (dataCore env T).type? = some P) : isPointerToObject P = true := by
  unfold dataCore at h
  split at h
  · cases h
  · split at h
    · rename_i P' hm
      simp only [Outcome.type?, Option.some.injEq] at h
      exact h ▸ memberCandidate_spec env _ _ _ _ hm
    · split at h
      · split at h
        · rename_i hc
          obtain ⟨p, hp, hobj⟩ := hl.contiguous_toAddress _ hc
          simp only [hp, Outcome.type?, Option.some.injEq] at h
          exact h ▸ hobj
        · cases h
      · cases h

/-! ## [range.prim.cdata]/2 -/

/-- [range.prim.cdata]/2 (note): "Whenever `ranges::cdata(E)` is a valid
expression, it has pointer to constant object type" — *as-const-pointer*
yields a pointer to const. -/
theorem asConstPointer_const (P C : CppType) (h : asConstPointerType P = some C) :
    ∃ q, C = .pointer q ∧ q.cv.const = true := by
  cases P <;> simp [asConstPointerType] at h
  rename_i q
  exact ⟨_, h.symm, by simp [QualType.addCV, QualType.cv, CV.union, CV.c]⟩

/-! ## [range.prim.ssize] -/

/-- [range.prim.ssize]/2: the type `D` of `ranges::ssize(E)` is at least as
wide as `ptrdiff_t`. -/
theorem ssizeType_width (U : CppType) :
    env.ints.impl.width env.ints.ptrdiffT ≤ env.ints.widthOf (ssizeType env U) := by
  unfold ssizeType
  simp only
  split
  · simp [IntegerModel.widthOf]
  · omega

/-- [range.prim.ssize]/2: `ranges::ssize(E)` is valid exactly when
`ranges::size(t)` is. -/
theorem ssize_valid_iff (E : Subexpr) : (ssize env E).isValid = (size env E).isValid := by
  unfold ssize size
  cases sizeCore env E.type <;> rfl

/-! ## [ranges.syn]: `enable_borrowed_range` specializations declared in the synopsis -/

/-- How a specialization of `enable_borrowed_range` declared in the
`<ranges>` synopsis computes its value from the view's template arguments. -/
inductive BorrowedRule where
  /-- `= true`. -/
  | always
  /-- `= enable_borrowed_range<V>` for the underlying view parameter. -/
  | inherits
  /-- `= (enable_borrowed_range<Views> && ...)`. -/
  | allOf
  /-- `= forward_range<V> && enable_borrowed_range<V>` (`chunk_view`). -/
  | forwardAndInherits
  deriving Repr, DecidableEq

/-- [ranges.syn]: the partial specializations of `enable_borrowed_range`
declared in the synopsis, by class template name. -/
def borrowedSpecializations : List (String × BorrowedRule) :=
  [("subrange", .always), ("empty_view", .always), ("iota_view", .always),
   ("ref_view", .always), ("owning_view", .inherits), ("as_rvalue_view", .inherits),
   ("take_view", .inherits), ("drop_view", .inherits), ("drop_while_view", .inherits),
   ("common_view", .inherits), ("reverse_view", .inherits), ("as_const_view", .inherits),
   ("elements_view", .inherits), ("enumerate_view", .inherits), ("zip_view", .allOf),
   ("adjacent_view", .inherits), ("chunk_view", .forwardAndInherits),
   ("slide_view", .inherits), ("stride_view", .inherits), ("as_input_view", .inherits)]

/-- [ranges.syn]: value of a synopsis specialization of
`enable_borrowed_range`, given `enable_borrowed_range` and `forward_range`
of the underlying views. -/
def BorrowedRule.value (r : BorrowedRule) (underlying : List (Bool × Bool)) : Bool :=
  match r with
  | .always => true
  | .inherits | .allOf => underlying.all (·.1)
  | .forwardAndInherits => underlying.all (fun u => u.2 && u.1)

#guard borrowedSpecializations.length = 20
#guard (borrowedSpecializations.map (·.1)).eraseDups.length = 20
#guard BorrowedRule.value .always [] = true
#guard BorrowedRule.value .allOf [(true, false), (false, true)] = false
#guard BorrowedRule.value .forwardAndInherits [(true, false)] = false

end CppStd.Ranges.Part01

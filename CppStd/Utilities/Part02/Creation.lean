import CppStd.Utilities.Part02.Assign

/-!
# [tuple.creation], [tuple.apply]
-/

namespace CppStd.Utilities.Part02

open CppStd Ty

/-! ## [tuple.creation] Tuple creation functions -/

/-- The signature of a function template specialization of [tuple.syn]:
parameter types, return type, and whether it is declared `noexcept`. -/
structure Signature where
  params : List Ty
  ret : Ty
  isNoexcept : Bool
  deriving DecidableEq, Repr

/-- [tuple.creation]/1: the element types of the result of `make_tuple`:
`unwrap_ref_decay_t<TTypes>...`. -/
def makeTupleTypes (tts : List Ty) : List Ty := tts.map unwrapRefDecay

/-- [tuple.syn], [tuple.creation]:
`template<class... TTypes> constexpr tuple<unwrap_ref_decay_t<TTypes>...>
make_tuple(TTypes&&... t);` for deduced `TTypes`. -/
def makeTupleSig (tts : List Ty) : Signature :=
  ⟨tts.map addRRef, tup (makeTupleTypes tts), false⟩

/-- [tuple.syn], [tuple.creation]:
`template<class... TTypes> constexpr tuple<TTypes&&...>
forward_as_tuple(TTypes&&... t) noexcept;` -/
def forwardAsTupleSig (tts : List Ty) : Signature :=
  ⟨tts.map addRRef, tup (tts.map addRRef), true⟩

/-- [tuple.syn], [tuple.creation]:
`template<class... TTypes> constexpr tuple<TTypes&...> tie(TTypes&... t)
noexcept;` -/
def tieSig (tts : List Ty) : Signature :=
  ⟨tts.map addLRef, tup (tts.map addLRef), true⟩

/-- [tuple.creation]/3: because the result of `forward_as_tuple` may contain
references to temporary objects, a program shall ensure that the return
value does not outlive any of its arguments. Stated on points in time: the
end of the result's lifetime and the ends of the arguments' lifetimes. -/
def ForwardAsTupleLifetimeRequirement (resultEnd : Nat) (argumentEnds : List Nat) : Prop :=
  ∀ e ∈ argumentEnds, resultEnd ≤ e

instance (r : Nat) (as : List Nat) : Decidable (ForwardAsTupleLifetimeRequirement r as) := by
  unfold ForwardAsTupleLifetimeRequirement; infer_instance

/-- [tuple.creation]/7: `CTypes`, the ordered sequence of the
expanded packs `Elems₀..., Elems₁..., …, Elemsₙ₋₁...` where `Elemsᵢ` is
`tuple_element_t<k, Uᵢ>` for `0 ≤ k < Sᵢ`, `Uᵢ = remove_cvref_t<Tᵢ>` and
`Sᵢ = tuple_size_v<Uᵢ>`. -/
def tupleCatTypes (tuples : List Ty) : List Ty :=
  tuples.flatMap fun T => elementTypes T.removeCVRef

/-- [tuple.creation]/7: `decltype(celems)...`, the types of the ordered
sequence of the expanded packs `elems₀..., …, elemsₙ₋₁...` where `elemsᵢ` is
`get<k>(std::forward<Tᵢ>(tpᵢ))` for `0 ≤ k < Sᵢ`. -/
def tupleCatElemTypes (tuples : List Ty) : List Ty :=
  tuples.flatMap fun T => getTypes (addRRef T)

/-- [tuple.syn], [tuple.creation]:
`template<tuple-like... Tuples> constexpr tuple<CTypes...>
tuple_cat(Tuples&&... tpls);` -/
def tupleCatSig (tuples : List Ty) : Signature :=
  ⟨tuples.map addRRef, tup (tupleCatTypes tuples), false⟩

/-- The template-head constraint of `tuple_cat` ([tuple.syn]): every type in
`Tuples` models *tuple-like*. -/
def tupleCatConstraints (tuples : List Ty) : Bool := tuples.all isTupleLike

/-- [tuple.creation]/8: *Mandates*:
`(is_constructible_v<CTypes, decltype(celems)> && ...)` is `true`. -/
def tupleCatMandates (tr : Traits) (tuples : List Ty) : Conformance :=
  if all2 (fun c e => tr.isConstructible c [e]) (tupleCatTypes tuples)
      (tupleCatElemTypes tuples)
  then .wellFormed else .illFormed

/-- [tuple.creation]/7: `tuple_cat()` yields `tuple<>`. -/
theorem tupleCatTypes_nil : tupleCatTypes [] = [] := rfl

/-- [tuple.creation]/7: `CTypes` is the concatenation, in order, of the
per-argument element packs. -/
theorem tupleCatTypes_append (as bs : List Ty) :
    tupleCatTypes (as ++ bs) = tupleCatTypes as ++ tupleCatTypes bs := by
  simp [tupleCatTypes]

/-- [tuple.creation]/7: concatenating `tuple`s concatenates their type
lists. -/
theorem tupleCatTypes_tuples (tss : List (List Ty)) :
    tupleCatTypes (tss.map tup) = tss.flatten := by
  induction tss with
  | nil => rfl
  | cons ts tss ih =>
    have h : tupleCatTypes (tss.map tup) = tss.flatten := ih
    simp only [tupleCatTypes, List.map_cons, List.flatMap_cons, List.flatten_cons] at *
    rw [h]
    simp [removeCVRef, removeRef, removeCV, tup, elementTypes]

/-- [tuple.creation]/7: the number of elements of the result is the sum of
the `Sᵢ`. -/
theorem tupleCatTypes_length (tuples : List Ty) :
    (tupleCatTypes tuples).length =
      (tuples.map fun T => (elementTypes T.removeCVRef).length).sum := by
  simp [tupleCatTypes, List.length_flatMap]

namespace Sem

variable {V E : Type} (sem : Sem V E)

/-- [tuple.creation]/1: *Returns*:
`tuple<unwrap_ref_decay_t<TTypes>...>(std::forward<TTypes>(t)...)`.
`args` are the values of `t...`. -/
def makeTuple (tts : List Ty) (args : List V) : Option (Except E (List V)) :=
  sem.construct (makeTupleTypes tts) { kind := .convElems tts } none args

/-- [tuple.creation]/3–4: *Effects*/*Returns* of `forward_as_tuple`:
`tuple<TTypes&&...>(std::forward<TTypes>(t)...)`, a tuple of references to
the arguments. -/
def forwardAsTuple (tts : List Ty) (args : List V) : Option (Except E (List V)) :=
  sem.construct (tts.map addRRef) { kind := .convElems tts } none args

/-- [tuple.creation]/5: *Returns*: `tuple<TTypes&...>(t...)`; the
arguments are lvalues, so the constructor's `UTypes` deduce to
`TTypes&...`. -/
def tie (tts : List Ty) (args : List V) : Option (Except E (List V)) :=
  sem.construct (tts.map addLRef) { kind := .convElems (tts.map addLRef) } none args

/-- [tuple.creation]/9: *Returns*: `tuple<CTypes...>(celems...)`. `tpls` are
the element values of each argument, so `celems` are their concatenation;
each element of the result is initialized from the corresponding `celem`. -/
def tupleCat (tuples : List Ty) (tpls : List (List V)) : Option (Except E (List V)) :=
  sem.construct (tupleCatTypes tuples)
    { kind := .convElems ((tupleCatElemTypes tuples).map deduceForwarding) } none tpls.flatten

end Sem

-- [tuple.creation]/2 (example): `int i; float j; make_tuple(1, ref(i), cref(j));`
-- creates a tuple of type `tuple<int, int&, const float&>`.
#guard makeTupleTypes [int, refWrapper int, refWrapper (addConst float)]
    = [int, lref int, lref (qual CV.c float)]
#guard (makeTupleSig [int, refWrapper int, refWrapper (addConst float)]).ret
    = tup [int, lref int, lref (addConst float)]
-- `make_tuple` decays: lvalue arguments, cv-qualifiers, arrays and functions.
#guard makeTupleTypes [lref (addConst int), lref (cArray (addConst char) (some 4)),
      lref (function int .nil)]
    = [int, pointer (addConst char), pointer (function int .nil)]
-- `forward_as_tuple(i, 1)` with `int i`: `tuple<int&, int&&>`.
#guard (forwardAsTupleSig [lref int, int]).ret = tup [lref int, rref int]
-- `tie(i, d)`: `tuple<int&, double&>`.
#guard (tieSig [int, double]).ret = tup [lref int, lref double]
-- `tuple_cat` of an lvalue `tuple<int, double&>`, an rvalue `pair<char, int>`
-- and a const lvalue `array<long, 2>`.
#guard tupleCatTypes [lref (tup [int, lref double]), pair char int, lref (addConst (array long 2))]
    = [int, lref double, char, int, long, long]
#guard tupleCatElemTypes [lref (tup [int, lref double]), pair char int,
      lref (addConst (array long 2))]
    = [lref int, lref double, rref char, rref int, lref (addConst long), lref (addConst long)]
#guard ForwardAsTupleLifetimeRequirement 3 [5, 4, 3]
#guard ¬ ForwardAsTupleLifetimeRequirement 5 [7, 4]

/-- [tuple.creation]/6 (example): `tie(i, ignore, s) = make_tuple(42, 3.14, "C++");`
assigns 42 to `i` and `"C++"` to `s`. Element assignment that stores the
right-hand value, except into `ignore`, which is unchanged
(*ignore-type*`::operator=`, [tuple.syn]). -/
def tieExampleAssign (lhs _rhs : Ty) (old v : String) : Except Unit String :=
  if lhs.removeCVRef = ignoreT then .ok old else .ok v

#guard (assignAll tieExampleAssign ((tieSig [int, addConst ignoreT, class_ ⟨0⟩]).params)
    (makeTupleTypes [int, double, pointer (addConst char)] |>.map addRRef)
    ["i", "ignore", "s"] ["42", "3.14", "C++"]).1 = ["42", "ignore", "C++"]

/-! ## [tuple.apply] Calling a function with a tuple of arguments -/

/-- `index_sequence<0, 1, …, N-1>` as produced by `make_index_sequence<N>`
([intseq.make]). -/
def indexSequence (n : Nat) : List Nat := List.range n

/-- `decltype(get<I>(std::forward<Tuple>(t)))...` for the full index
sequence: the argument types passed on by `apply` and `make_from_tuple`. -/
def applyArgTypes (tuple : Ty) : List Ty := getTypes (addRRef tuple)

/-- The `i`th components of two packs expanded together, if `i` is in
range for both. -/
def pairAt {α β : Type} (as : List α) (bs : List β) (i : Nat) : Option (α × β) :=
  match as[i]?, bs[i]? with
  | some a, some b => some (a, b)
  | _, _ => none

/-- The pack expansion `get<I>(std::forward<Tuple>(t))...` of the
exposition-only templates of [tuple.apply]/1 and /3: for each index in `I`,
in order, the element's `decltype` and value. -/
def getPack {V : Type} (tuple : Ty) (t : List V) (indices : List Nat) : List (Ty × V) :=
  indices.filterMap (pairAt (applyArgTypes tuple) t)

/-- [tuple.apply]/1: the exposition-only *apply-impl*:
`return INVOKE(std::forward<F>(f), get<I>(std::forward<Tuple>(t))...);`.
`invoke` is `INVOKE` of [func.require] applied to `f` and typed argument
values. -/
def applyImpl {F V R : Type} (invoke : F → List (Ty × V) → R) (f : F) (tuple : Ty)
    (t : List V) (indices : List Nat) : R :=
  invoke f (getPack tuple t indices)

/-- [tuple.apply]/1: *Effects* of `apply(f, t)`: equivalent to
`return apply-impl(std::forward<F>(f), std::forward<Tuple>(t),
make_index_sequence<tuple_size_v<remove_reference_t<Tuple>>>{});`. -/
def apply {F V R : Type} (invoke : F → List (Ty × V) → R) (f : F) (tuple : Ty) (t : List V) : R :=
  applyImpl invoke f tuple t (indexSequence (tupleSizeV tuple.removeRef))

/-- [tuple.syn], [tuple.apply]: the return type `apply_result_t<F, Tuple>`
of `apply` ([meta.trans.other]): the type of the `INVOKE` expression, if
well-formed. -/
def applyResultType (tr : Traits) (f tuple : Ty) : Option Ty :=
  tr.invokeResult f (applyArgTypes tuple)

/-- [tuple.syn], [tuple.apply]: `apply` is declared
`noexcept(is_nothrow_applicable_v<F, Tuple>)` ([meta.rel]). -/
def applyNoexcept (tr : Traits) (f tuple : Ty) : Bool :=
  tr.isNothrowInvocable f (applyArgTypes tuple)

/-- Expanding a pack over the full index sequence pairs every element with
its type, in order. -/
theorem filterMap_range_zip {α β : Type} (as : List α) (bs : List β) :
    (List.range as.length).filterMap (pairAt as bs) = as.zip bs := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => simp [pairAt]
    | cons b bs =>
      have := ih bs
      simp only [List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
        List.filterMap_map, List.zip_cons_cons]
      simp only [pairAt, List.getElem?_cons_zero]
      congr 1

/-- [tuple.apply]/1: applied to an lvalue `tuple<Types...>`, `apply` invokes
`f` with every element, in order, as an lvalue of the element's type. -/
theorem apply_tuple_lvalue {F V R : Type} (invoke : F → List (Ty × V) → R) (f : F)
    (types : List Ty) (t : List V) :
    apply invoke f (lref (tup types)) t = invoke f ((types.map addLRef).zip t) := by
  have h : applyArgTypes (lref (tup types)) = types.map addLRef := by
    simp [applyArgTypes, addRRef, getTypes_tup_lref]
  simp only [apply, applyImpl, getPack, indexSequence, h, tupleSizeV, removeRef, tupleSize_tup,
    Option.getD_some]
  have := filterMap_range_zip (types.map addLRef) t
  simp only [List.length_map] at this
  rw [this]

/-- [tuple.apply]/2: *Mandates* of `make_from_tuple<T>(t)`: if
`tuple_size_v<remove_reference_t<Tuple>>` is 1, then
`reference_constructs_from_temporary_v<T, decltype(get<0>(declval<Tuple>()))>`
is `false`. -/
def makeFromTupleMandates (tr : Traits) (T tuple : Ty) : Conformance :=
  match tupleSize tuple.removeRef, (applyArgTypes tuple)[0]? with
  | some 1, some s => if tr.refConstructsFromTemporary T s then .illFormed else .wellFormed
  | _, _ => .wellFormed

/-- [tuple.apply]/3: the *requires-clause* of the exposition-only
*make-from-tuple-impl*:
`is_constructible_v<T, decltype(get<I>(declval<Tuple>()))...>`. When it is
not satisfied the "equivalent to" call is ill-formed. -/
def makeFromTupleImplConstraint (tr : Traits) (T tuple : Ty) : Bool :=
  tr.isConstructible T (applyArgTypes tuple)

/-- [tuple.apply]/2–3: whether a call `make_from_tuple<T>(t)` is
well-formed. -/
def makeFromTupleConformance (tr : Traits) (T tuple : Ty) : Conformance :=
  if makeFromTupleImplConstraint tr T tuple then makeFromTupleMandates tr T tuple
  else .illFormed

/-- [tuple.apply]/3: the exposition-only *make-from-tuple-impl*:
`return T(get<I>(std::forward<Tuple>(t))...);`. -/
def Sem.makeFromTupleImpl {V E : Type} (sem : Sem V E) (T tuple : Ty) (t : List V)
    (indices : List Nat) : Except E V :=
  sem.constructFrom T (getPack tuple t indices)

/-- [tuple.apply]/3: *Effects* of `make_from_tuple<T>(t)`: equivalent to
`return make-from-tuple-impl<T>(std::forward<Tuple>(t),
make_index_sequence<tuple_size_v<remove_reference_t<Tuple>>>{});`. -/
def Sem.makeFromTuple {V E : Type} (sem : Sem V E) (T tuple : Ty) (t : List V) : Except E V :=
  sem.makeFromTupleImpl T tuple t (indexSequence (tupleSizeV tuple.removeRef))

/-- [tuple.syn], [tuple.apply]:
`template<class T, tuple-like Tuple> constexpr T make_from_tuple(Tuple&& t);` -/
def makeFromTupleSig (T tuple : Ty) : Signature := ⟨[addRRef tuple], T, false⟩

/-- [tuple.syn]: both `apply` and `make_from_tuple` constrain `Tuple` with
*tuple-like*. -/
def applyConstraints (tuple : Ty) : Bool := isTupleLike tuple

/-- [tuple.apply]/3: `make_from_tuple` on an lvalue `tuple<Types...>`
constructs `T` from every element, in order. -/
theorem Sem.makeFromTuple_tuple_lvalue {V E : Type} (sem : Sem V E) (T : Ty)
    (types : List Ty) (t : List V) :
    sem.makeFromTuple T (lref (tup types)) t =
      sem.constructFrom T ((types.map addLRef).zip t) :=
  apply_tuple_lvalue (fun T args => sem.constructFrom T args) T types t

-- `apply` on a `tuple<int, int, int>` with `f = sum` invokes `f(1, 2, 3)`.
#guard apply (fun (_ : Unit) (args : List (Ty × Nat)) => (args.map (·.2)).sum) ()
    (lref (tup [int, int, int])) [1, 2, 3] = 6
-- The arguments are passed in order, with the value category of the tuple.
#guard apply (fun (_ : Unit) (args : List (Ty × Nat)) => args) () (tup [int, lref char]) [7, 8]
    = [(rref int, 7), (lref char, 8)]
-- `apply` on a `pair` and an `array`.
#guard apply (fun (_ : Unit) (args : List (Ty × Nat)) => args.map (·.2)) () (lref (pair int char))
    [4, 5] = [4, 5]
#guard applyArgTypes (lref (addConst (array int 2))) = [lref (addConst int), lref (addConst int)]

end CppStd.Utilities.Part02

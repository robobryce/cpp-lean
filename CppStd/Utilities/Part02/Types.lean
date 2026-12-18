import CppStd.Core

/-!
# [tuple] Tuples — type-level vocabulary

A local model of the types the tuple library talks about, the type
transformations it uses, the exposition-only concept *tuple-like*
([tuple.like]), the tuple helper classes ([tuple.helper]) and the result
types of `get` ([tuple.elem]).
-/

namespace CppStd.Utilities.Part02

open CppStd

/-! ## Types -/

mutual
/-- The types the tuple library ([tuple]) distinguishes. The non-library
part ([basic.types], [basic.compound]) is kept minimal: fundamental types,
classes, pointers, built-in arrays and function types (the latter two are
needed by `decay_t`, [meta.trans.other]). The library part names the class
templates mentioned by [tuple.like]/1 (`array` [array], `complex`
[complex], `pair` [pairs], `tuple` [tuple.tuple], `ranges::subrange`
[range.subrange]), `reference_wrapper` ([refwrap]), `allocator_arg_t`
([allocator.tag]) and the exposition-only *ignore-type* ([tuple.syn]). -/
inductive Ty where
  | fundamental (f : Fundamental)
  /-- Any class type that is none of the library templates below. -/
  | class_ (id : EntityId)
  | pointer (t : Ty)
  /-- Built-in array `T[n]` / `T[]` ([dcl.array]). -/
  | cArray (t : Ty) (n : Option Nat)
  /-- Function type ([dcl.fct]). -/
  | function (ret : Ty) (params : TyList)
  /-- cv-qualified type ([basic.type.qualifier]). -/
  | qual (cv : CV) (t : Ty)
  /-- Lvalue reference `T&` ([dcl.ref]). -/
  | lref (t : Ty)
  /-- Rvalue reference `T&&` ([dcl.ref]). -/
  | rref (t : Ty)
  /-- `tuple<Types...>` ([tuple.tuple]). -/
  | tuple (ts : TyList)
  /-- `pair<T1, T2>` ([pairs.pair]). -/
  | pair (a b : Ty)
  /-- `array<T, N>` ([array]). -/
  | array (t : Ty) (n : Nat)
  /-- `complex<T>` ([complex]). -/
  | complex (t : Ty)
  /-- `ranges::subrange<I, S, K>` ([range.subrange]); `sized` is
  `K == subrange_kind::sized`. -/
  | subrange (i s : Ty) (sized : Bool)
  /-- `reference_wrapper<T>` ([refwrap]). -/
  | refWrapper (t : Ty)
  /-- `allocator_arg_t` ([allocator.tag]). -/
  | allocatorArgT
  /-- The exposition-only *ignore-type* of [tuple.syn]. -/
  | ignoreT
  deriving DecidableEq, Repr
/-- A template argument pack of types (`Types...`), [temp.variadic]. -/
inductive TyList where
  | nil
  | cons (h : Ty) (t : TyList)
  deriving DecidableEq, Repr
end

instance : Inhabited Ty := ⟨.fundamental .void⟩

namespace TyList

/-- The pack as a list. -/
def toList : TyList → List Ty
  | nil => []
  | cons h t => h :: t.toList

/-- A list as a pack. -/
def ofList : List Ty → TyList
  | [] => nil
  | h :: t => cons h (ofList t)

@[simp] theorem toList_ofList (l : List Ty) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [ofList, toList, ih]

@[simp] theorem ofList_toList : ∀ l : TyList, ofList l.toList = l
  | nil => rfl
  | cons h t => by simp [ofList, toList, ofList_toList t]

end TyList

namespace Ty

/-- `tuple<Types...>` for a pack given as a list ([tuple.tuple]). -/
def tup (ts : List Ty) : Ty := .tuple (.ofList ts)

/-- Common abbreviations used in the checks. -/
def int : Ty := .fundamental .int
def float : Ty := .fundamental .float
def double : Ty := .fundamental .double
def char : Ty := .fundamental .char
def long : Ty := .fundamental .long

/-- Is this a reference type ([dcl.ref])? -/
def isRef : Ty → Bool
  | lref _ | rref _ => true
  | _ => false

/-- Is this an lvalue reference type? -/
def isLRef : Ty → Bool
  | lref _ => true
  | _ => false

/-- Add cv-qualifiers ([basic.type.qualifier]/1, [dcl.ref]/1: cv-qualifiers
applied to a reference type are ignored; qualifiers combine). -/
def addCV (c : CV) : Ty → Ty
  | lref t => lref t
  | rref t => rref t
  | qual c' t => qual (c'.union c) t
  | t => if c = CV.none then t else qual c t

/-- `add_const_t<T>` / `const T` ([meta.trans.cv]). -/
def addConst (t : Ty) : Ty := addCV CV.c t

/-- Is this a cv-qualified type? -/
def isQual : Ty → Bool
  | qual .. => true
  | _ => false

/-- The top-level cv-qualification of a type. -/
def cvOf : Ty → CV
  | qual c _ => c
  | _ => CV.none

/-- `remove_cv_t<T>` ([meta.trans.cv]). -/
def removeCV : Ty → Ty
  | qual _ t => t
  | t => t

/-- `remove_reference_t<T>` ([meta.trans.ref]). -/
def removeRef : Ty → Ty
  | lref t => t
  | rref t => t
  | t => t

/-- `remove_cvref_t<T>` ([meta.trans.other]). -/
def removeCVRef (t : Ty) : Ty := t.removeRef.removeCV

/-- `T&` with reference collapsing ([dcl.ref]/6); also
`add_lvalue_reference_t<T>` ([meta.trans.ref]) for referenceable types. -/
def addLRef : Ty → Ty
  | lref t => lref t
  | rref t => lref t
  | t => lref t

/-- `T&&` with reference collapsing ([dcl.ref]/6). -/
def addRRef : Ty → Ty
  | lref t => lref t
  | rref t => rref t
  | t => rref t

/-- `decay_t<T>` ([meta.trans.other]): with `U = remove_reference_t<T>`,
arrays of `X` become `X*`, functions become pointers to themselves,
otherwise `remove_cv_t<U>`. -/
def decay (t : Ty) : Ty :=
  match t.removeRef with
  | cArray e _ => pointer e
  | function r ps => pointer (function r ps)
  | u => u.removeCV

/-- `unwrap_ref_decay_t<T>` ([meta.trans.other], via `unwrap_reference`):
`X&` if `decay_t<T>` is `reference_wrapper<X>`, otherwise `decay_t<T>`. -/
def unwrapRefDecay (t : Ty) : Ty :=
  match t.decay with
  | refWrapper x => lref x
  | d => d

/-- The type a forwarding reference parameter `P&&` deduces for `P` from an
argument expression whose `decltype((e))` is `e` ([temp.deduct.call]/3):
`X&` for an lvalue, `X` for an rvalue. -/
def deduceForwarding : Ty → Ty
  | rref t => t
  | t => t

theorem addRRef_deduceForwarding_lref (t : Ty) :
    addRRef (deduceForwarding (lref t)) = lref t := rfl

theorem addRRef_deduceForwarding_rref (t : Ty) (h : t.isRef = false) :
    addRRef (deduceForwarding (rref t)) = rref t := by
  cases t <;> simp_all [deduceForwarding, addRRef, isRef]

/-- Reference collapsing: `addLRef` always yields an lvalue reference. -/
theorem isLRef_addLRef (t : Ty) : (addLRef t).isLRef = true := by
  cases t <;> rfl

theorem isRef_addRRef (t : Ty) : (addRRef t).isRef = true := by
  cases t <;> rfl

/-- cv-qualifying a reference type has no effect ([dcl.ref]/1). -/
theorem addCV_of_isRef (c : CV) (t : Ty) (h : t.isRef = true) : addCV c t = t := by
  cases t <;> simp_all [isRef, addCV]

theorem removeCVRef_addLRef_addConst_tup (ts : List Ty) :
    removeCVRef (addLRef (addConst (tup ts))) = tup ts := by
  simp [tup, addConst, addCV, addLRef, removeCVRef, removeRef, removeCV, CV.c, CV.none]

/-! ## [tuple.like] Concept *tuple-like* -/

/-- Is the type a specialization of `tuple`? -/
def isTupleSpec : Ty → Bool
  | tuple _ => true
  | _ => false

/-- Is the type a specialization of `ranges::subrange`? -/
def isSubrangeSpec : Ty → Bool
  | subrange .. => true
  | _ => false

/-- [tuple.like]/1: a type `T` models and satisfies *tuple-like* if
`remove_cvref_t<T>` is a specialization of `array`, `complex`, `pair`,
`tuple`, or `ranges::subrange`. -/
def isTupleLike (t : Ty) : Bool :=
  match t.removeCVRef with
  | array .. | complex _ | pair .. | tuple _ | subrange .. => true
  | _ => false

/-! ## [tuple.helper] Tuple helper classes -/

/-- The element types of a tuple-like type: the sequence
`tuple_element_t<i, T>` for `0 ≤ i < tuple_size_v<T>`.

* `tuple<Types...>`: `Types` ([tuple.helper]/3);
* `pair<T1, T2>`: `T1, T2` ([pair.astuple]);
* `array<T, N>`: `N` copies of `T` ([array.tuple]);
* `complex<T>`: `T, T` ([complex.tuple]);
* `subrange<I, S, K>`: `I, S` ([range.subrange.general]);
* `const T`: `const TE` for each element type `TE` of `T`
  ([tuple.helper]/7). There is no specialization for volatile-qualified
  types, so those (and every other type) have no elements. -/
def elementTypes : Ty → List Ty
  | tuple ts => ts.toList
  | pair a b => [a, b]
  | array t n => List.replicate n t
  | complex t => [t, t]
  | subrange i s _ => [i, s]
  | qual c t => if c.volatile then [] else (elementTypes t).map addConst
  | _ => []

/-- `tuple_size<T>::value`, or `none` if `tuple_size<T>` has no member
`value` (or is incomplete).

[tuple.helper]/1: a specialization has base characteristic
`integral_constant<size_t, N>` for some `N`; for `tuple<Types...>` it is
`sizeof...(Types)` (itemdecl after /1); [tuple.helper]/4: for `const T`,
`value` is `tuple_size<T>::value` if that is well-formed, otherwise there is
no member `value`. -/
def tupleSize : Ty → Option Nat
  | tuple ts => some ts.toList.length
  | pair .. => some 2
  | array _ n => some n
  | complex _ => some 2
  | subrange .. => some 2
  | qual c t => if c.volatile then none else tupleSize t
  | _ => none

/-- `tuple_size_v<T>` when it is used as a number (0 where ill-formed; guard
with `tupleSize` where well-formedness matters). -/
def tupleSizeV (t : Ty) : Nat := (tupleSize t).getD 0

/-- `tuple_element<I, T>::type`, or `none` where the specialization is
ill-formed or not defined.

[tuple.helper]/2 (*Mandates*: `I < sizeof...(Types)`), /3 (`TI` is the type
of the `I`th element of `Types`, zero-based), /7 (for `const T`: `const TE`
where `TE` is `tuple_element_t<I, T>`). -/
def tupleElement (i : Nat) (t : Ty) : Option Ty := (elementTypes t)[i]?

/-- [tuple.helper]/2: violating the *Mandates* `I < sizeof...(Types)` of
`tuple_element<I, tuple<Types...>>` makes the program ill-formed. -/
def tupleElementConformance (i : Nat) (types : List Ty) : Conformance :=
  if i < types.length then .wellFormed else .illFormed

/-- [tuple.helper]/1, /4: when `tuple_size<T>::value` exists it is the number
of element types. -/
theorem tupleSize_eq_length : ∀ (t : Ty) (n : Nat), tupleSize t = some n →
    (elementTypes t).length = n
  | qual c t, n, h => by
    simp only [tupleSize, elementTypes] at *
    split at h
    · cases h
    · have := tupleSize_eq_length t n h
      simp_all
  | tuple ts, n, h => by simp_all [tupleSize, elementTypes]
  | pair a b, n, h => by simp_all [tupleSize, elementTypes]
  | array t n', n, h => by simp_all [tupleSize, elementTypes]
  | complex t, n, h => by simp_all [tupleSize, elementTypes]
  | subrange i s k, n, h => by simp_all [tupleSize, elementTypes]
  | fundamental _, n, h | class_ _, n, h | pointer _, n, h | cArray .., n, h
  | function .., n, h | lref _, n, h | rref _, n, h | refWrapper _, n, h
  | allocatorArgT, n, h | ignoreT, n, h => by simp [tupleSize] at h

/-- Itemdecl of [tuple.helper]: `tuple_size<tuple<Types...>>` is
`integral_constant<size_t, sizeof...(Types)>`. -/
@[simp] theorem tupleSize_tup (ts : List Ty) : tupleSize (tup ts) = some ts.length := by
  simp [tup, tupleSize]

@[simp] theorem elementTypes_tup (ts : List Ty) : elementTypes (tup ts) = ts := by
  simp [tup, elementTypes]

/-- [tuple.helper]/2–3: `tuple_element<I, tuple<Types...>>::type` is the
`I`th type of `Types`; it exists exactly when the *Mandates* holds. -/
theorem tupleElement_tup (i : Nat) (ts : List Ty) : tupleElement i (tup ts) = ts[i]? := by
  simp [tupleElement]

theorem tupleElement_tup_isSome (i : Nat) (ts : List Ty) :
    (tupleElement i (tup ts)).isSome = true ↔ tupleElementConformance i ts = .wellFormed := by
  simp [tupleElement_tup, tupleElementConformance]

/-- [tuple.helper]/4: `tuple_size<const T>` has the same `value` as
`tuple_size<T>`, and has none exactly when `tuple_size<T>` has none. -/
theorem tupleSize_const (t : Ty) : tupleSize (qual CV.c t) = tupleSize t := by
  simp [tupleSize, CV.c]

/-- [tuple.helper]/7: `tuple_element_t<I, const T>` is `const TE` where `TE`
is `tuple_element_t<I, T>`. -/
theorem tupleElement_const (i : Nat) (t : Ty) :
    tupleElement i (qual CV.c t) = (tupleElement i t).map addConst := by
  simp [tupleElement, elementTypes, CV.c]

/-- The exposition-only concept *pair-like* of [tuple.syn]:
`tuple-like<T> && tuple_size_v<remove_cvref_t<T>> == 2`. -/
def isPairLike (t : Ty) : Bool :=
  isTupleLike t && tupleSize t.removeCVRef == some 2

/-- Every *tuple-like* type has a `tuple_size` ([tuple.like]/1 with the
specializations of [tuple.helper], [pair.astuple], [array.tuple],
[complex.tuple], [range.subrange.general]). -/
theorem tupleSize_isSome_of_isTupleLike (t : Ty) (h : isTupleLike t = true) :
    (tupleSize t.removeCVRef).isSome = true := by
  unfold isTupleLike at h
  split at h <;> simp_all [tupleSize]

/-! ## [tuple.elem] Element access: result types -/

/-- `decltype(get<i>(e))` for every valid `i`, for an expression `e` whose
`decltype((e))` is `e` (an lvalue reference type for an lvalue, an rvalue
reference type for an xvalue, a non-reference type for a prvalue) of
tuple-like type.

For `tuple` this is the declaration of [tuple.elem] before /1: with
`TE = tuple_element_t<I, tuple<Types...>>`, the four overloads return `TE&`,
`TE&&`, `const TE&`, `const TE&&` for `tuple&`, `tuple&&`, `const tuple&`,
`const tuple&&` (with reference collapsing, which is the content of the notes
[tuple.elem]/3 and /4). `pair` ([pair.astuple]), `array` ([array.tuple]) and
`complex` ([complex.tuple]) follow the same scheme. `get` on a `subrange`
([range.subrange.access]) returns the iterator or sentinel by value. There is
no overload for volatile-qualified objects. -/
def getTypes (e : Ty) : List Ty :=
  let obj := e.removeRef
  let c := obj.cvOf
  let u := obj.removeCV
  if c.volatile then []
  else match u with
    | subrange i s _ => [i, s]
    | _ =>
      (elementTypes u).map fun te =>
        let q := if c.const then addConst te else te
        if e.isLRef then addLRef q else addRRef q

/-- `decltype(get<I>(e))`; `none` when the call is ill-formed, which for
`tuple` is the violation of the *Mandates* `I < sizeof...(Types)` of
[tuple.elem]/1. -/
def getType (i : Nat) (e : Ty) : Option Ty := (getTypes e)[i]?

/-- [tuple.elem]/1: *Mandates* `I < sizeof...(Types)` for `get<I>` on a
`tuple<Types...>`. -/
def getIndexConformance (i : Nat) (types : List Ty) : Conformance :=
  if i < types.length then .wellFormed else .illFormed

/-- The declarations of [tuple.elem] before /1: return types of the four
index-based `get` overloads. -/
theorem getTypes_tup_lref (ts : List Ty) :
    getTypes (lref (tup ts)) = ts.map addLRef := by
  simp [getTypes, removeRef, cvOf, removeCV, tup, CV.none, isLRef, elementTypes]

theorem getTypes_tup_rref (ts : List Ty) :
    getTypes (rref (tup ts)) = ts.map addRRef := by
  simp [getTypes, removeRef, cvOf, removeCV, tup, CV.none, isLRef, elementTypes]

theorem getTypes_tup_constLref (ts : List Ty) :
    getTypes (lref (qual CV.c (tup ts))) = ts.map fun t => addLRef (addConst t) := by
  simp [getTypes, removeRef, cvOf, removeCV, tup, CV.c, isLRef, elementTypes]

theorem getTypes_tup_constRref (ts : List Ty) :
    getTypes (rref (qual CV.c (tup ts))) = ts.map fun t => addRRef (addConst t) := by
  simp [getTypes, removeRef, cvOf, removeCV, tup, CV.c, isLRef, elementTypes]

/-- [tuple.elem]/1: `get<I>` on a tuple is well-formed exactly when the
*Mandates* holds (shown for the `tuple&` overload). -/
theorem getType_tup_isSome (i : Nat) (ts : List Ty) :
    (getType i (lref (tup ts))).isSome = true ↔ getIndexConformance i ts = .wellFormed := by
  simp [getType, getTypes_tup_lref, getIndexConformance]

/-- [tuple.elem]/3 (note): for the overload marked #1 (`tuple&&`), if the
element type is a reference type `X&`, the return type is `X&`, not `X&&`. -/
theorem get_rvalue_of_lref_element (x : Ty) : addRRef (lref x) = lref x := rfl

/-- [tuple.elem]/3 (note): if the element type is a non-reference type `T`,
the return type of #1 is `T&&`. -/
theorem get_rvalue_of_nonref_element (t : Ty) (h : t.isRef = false) :
    addRRef t = rref t := by
  cases t <;> simp_all [addRRef, isRef]

/-- [tuple.elem]/4 (note): constness is shallow. For the overload marked #2
(`const tuple&`), if the element type is `X&` the return type is `X&`, not
`const X&`. -/
theorem get_const_of_lref_element (x : Ty) : addLRef (addConst (lref x)) = lref x := rfl

/-- [tuple.elem]/4 (note): for a non-reference, non-const element type `T`
the return type of #2 is `const T&`. -/
theorem get_const_of_plain_element (t : Ty) (h : t.isRef = false) (h' : t.isQual = false) :
    addLRef (addConst t) = lref (qual CV.c t) := by
  cases t <;> simp_all [addLRef, addConst, addCV, isRef, isQual, CV.c, CV.none]

/-- [tuple.elem]/5: *Mandates* of the type-based `get<T>`: the type `T`
occurs exactly once in `Types`. -/
def getByTypeConformance (t : Ty) (types : List Ty) : Conformance :=
  if types.count t = 1 then .wellFormed else .illFormed

/-- [tuple.elem]/6: the index of the element of `t` corresponding to the type
`T` in `Types`; `none` when the *Mandates* of /5 is violated. -/
def getByTypeIndex (t : Ty) (types : List Ty) : Option Nat :=
  if types.count t = 1 then some (types.idxOf t) else none

/-- The declarations of [tuple.elem] before /5: the return types `T&`,
`T&&`, `const T&`, `const T&&` of the type-based `get<T>`, by the form of
the argument expression (`e` as for `getTypes`). -/
def getByTypeResult (t : Ty) (e : Ty) : Option Ty :=
  (getByTypeIndex t (elementTypes e.removeCVRef)).bind fun _ =>
    let q := if e.removeRef.cvOf.const then addConst t else t
    some (if e.isLRef then addLRef q else addRRef q)

/-- [tuple.elem]/6: the element selected by type really has type `T`. -/
theorem getByTypeIndex_spec (t : Ty) (types : List Ty) (i : Nat)
    (h : getByTypeIndex t types = some i) : types[i]? = some t := by
  unfold getByTypeIndex at h
  split at h
  · rename_i hc
    cases h
    have hm : t ∈ types := by
      apply List.count_pos_iff.mp
      omega
    have hlt : types.idxOf t < types.length := List.idxOf_lt_length_of_mem hm
    rw [List.getElem?_eq_getElem hlt]
    simp
  · cases h

/-- [tuple.elem]/7 (example):
`const tuple<int, const int, double, double> t(1, 2, 3.4, 5.6);` -/
def exampleGetTypes : List Ty := [int, addConst int, double, double]

-- `get<int>(t)` is OK and selects element 0 (value `1`).
#guard getByTypeIndex int exampleGetTypes = some 0
-- `get<const int>(t)` is OK and selects element 1 (value `2`).
#guard getByTypeIndex (addConst int) exampleGetTypes = some 1
-- `get<double>(t)`: error, `double` is not unique within `t`.
#guard getByTypeConformance double exampleGetTypes = .illFormed
#guard getByTypeIndex double exampleGetTypes = none
-- `const int& i1 = get<int>(t)`: the `const tuple&` overload returns `const int&`.
#guard getByTypeResult int (lref (addConst (tup exampleGetTypes))) = some (lref (qual CV.c int))

-- [tuple.elem]/3, /4 on a concrete tuple `tuple<int&, int>`.
#guard getTypes (rref (tup [lref int, int])) = [lref int, rref int]
#guard getTypes (lref (addConst (tup [lref int, int]))) = [lref int, lref (qual CV.c int)]
-- `get` on a `pair`, `array`, `complex` and `subrange` ([pair.astuple], ...).
#guard getTypes (lref (pair int double)) = [lref int, lref double]
#guard getTypes (rref (array int 3)) = [rref int, rref int, rref int]
#guard getTypes (lref (subrange (pointer int) (pointer int) true)) = [pointer int, pointer int]
#guard getType 2 (lref (tup [int, double])) = none

-- [tuple.like]/1.
#guard isTupleLike (lref (addConst (tup [int])))
#guard isTupleLike (rref (array int 4))
#guard isTupleLike (complex double)
#guard !isTupleLike int
#guard !isTupleLike (refWrapper (tup []))
#guard isPairLike (pair int int) && isPairLike (tup [int, char]) && !isPairLike (tup [int])
#guard isPairLike (array int 2) && isPairLike (subrange (pointer int) (pointer int) false)

-- [tuple.helper]: sizes and elements; no specialization for `volatile`.
#guard tupleSize (tup [int, double, char]) = some 3
#guard tupleSize (addConst (tup [int, double])) = some 2
#guard tupleSize (qual CV.v (tup [int])) = none
#guard tupleSize (qual CV.cv (tup [int])) = none
#guard tupleSize int = none
#guard tupleElement 1 (tup [int, double]) = some double
#guard tupleElement 1 (addConst (tup [int, double])) = some (qual CV.c double)
#guard tupleElement 0 (addConst (tup [lref int])) = some (lref int)
#guard tupleElement 2 (tup [int, double]) = none
#guard tupleElementConformance 2 [int, double] = .illFormed

end Ty

/-! ## [tuple.general]/2, [tuple.helper]/5, /8: headers -/

/-- The headers that [tuple] says make its entities available. -/
inductive Header where
  | tuple | utility | array | complex | ranges
  deriving DecidableEq, Repr

/-- The entities declared by the `<tuple>` synopsis ([tuple.syn]). -/
inductive SynopsisEntity where
  | tuple | tupleLike | pairLike | basicCommonReferenceSpec | commonTypeSpec
  | ignoreType | ignore
  | makeTuple | forwardAsTuple | tie | tupleCat
  | apply | makeFromTuple
  | tupleSize | tupleSizeConst | tupleSizeTuple
  | tupleElement | tupleElementConst | tupleElementTuple | tupleElementT
  | getByIndex | getByType
  | operatorEq | operatorEqTupleLike | operatorSpaceship | operatorSpaceshipTupleLike
  | usesAllocatorSpec
  | swap | swapConst
  | tupleSizeV
  deriving DecidableEq, Repr

/-- The headers whose inclusion makes an entity of [tuple.syn] available:
`<tuple>` for all of them; additionally `<utility>` for `ignore`
([tuple.general]/2), and `<array>`, `<complex>`, `<ranges>`, `<utility>` for
`tuple_size<const T>` ([tuple.helper]/6) and `tuple_element<I, const T>`
([tuple.helper]/8). -/
def SynopsisEntity.availableIn : SynopsisEntity → List Header
  | .ignore | .ignoreType => [.tuple, .utility]
  | .tupleSizeConst | .tupleElementConst => [.tuple, .array, .complex, .ranges, .utility]
  | _ => [.tuple]

/-- [tuple.syn]: every entity of the synopsis is available from `<tuple>`. -/
theorem SynopsisEntity.tuple_mem_availableIn (e : SynopsisEntity) :
    Header.tuple ∈ e.availableIn := by
  cases e <;> simp [SynopsisEntity.availableIn]

/-- [tuple.syn] exposition-only entities (marked `// expos`). -/
def SynopsisEntity.expositionOnly : SynopsisEntity → Bool
  | .tupleLike | .pairLike | .ignoreType => true
  | _ => false

/-- [tuple.syn] entities declared but not defined in the primary template
(marked `// not defined`). -/
def SynopsisEntity.notDefined : SynopsisEntity → Bool
  | .tupleSize | .tupleElement => true
  | _ => false

end CppStd.Utilities.Part02

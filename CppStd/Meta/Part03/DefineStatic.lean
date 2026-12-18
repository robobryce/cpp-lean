import CppStd.Meta.Part03.Exception

/-!
# [meta.define.static] Promoting to static storage

"The functions in this subclause promote compile-time storage into static
storage." Each function is specified by its effects on the values of a
range, so each is modelled as a function computing the template parameter
object whose reflection (or pointer) it returns.
-/

namespace CppStd.Meta.Part03

/-! ## Pointers and spans -/

/-- A pointer value in this model: the null pointer, or a pointer to the
`offset`-th element of the object `o`. -/
inductive Pointer where
  | null
  | object (o : Object) (offset : Nat)
  deriving Repr, BEq, Inhabited

/-- A `std::span<const T, E>`: its data pointer, its size, and its static
extent (`none` is `dynamic_extent`). -/
structure Span where
  data : Pointer
  size : Nat
  extent : Option Nat
  deriving Repr, BEq, Inhabited

/-- `ranges::range_reference_t<R>` for a range whose value type is `U`: an
lvalue reference to `U`. -/
def rangeReference (U : QualType) : QualType :=
  QualType.mk {} (.reference .lvalue U)

/-- Type properties defined elsewhere in the draft that the `Mandates` of
this subclause refer to: structural type ([temp.param]) and the
`copy_constructible` and `is_constructible` traits ([concept.constructible],
[meta.rel]). -/
structure TypeProperties where
  /-- Whether the type is a structural type. -/
  isStructural : QualType → Bool
  /-- Whether the type satisfies `copy_constructible`. -/
  copyConstructible : QualType → Bool
  /-- `is_constructible_v<T, From>`. -/
  isConstructible : QualType → QualType → Bool
  deriving Inhabited

/-- `remove_all_extents_t<U>` ([meta.trans.arr]) for the array types of
[CppStd.Core]: strips nested array types. -/
def removeAllExtents : QualType → QualType
  | .mk _ (.array e _) => removeAllExtents e
  | q => q

theorem removeAllExtents_array (e : QualType) (n : Option Nat) :
    removeAllExtents (.mk c (.array e n)) = removeAllExtents e := rfl

/-! ## `reflect_constant_string` -/

/-- `ranges::range_value_t<R>` for `reflect_constant_string`. -/
abbrev RangeChar := Fundamental

/-- The input range `r` of `reflect_constant_string`: its elements, and
whether `r` is a reference to a string literal object. -/
structure StaticStringInput where
  /-- The elements of the range, in order. -/
  elements : List Char
  /-- Whether `r` is a reference to a string literal object ([lex.string]). -/
  isStringLiteral : Bool
  deriving Repr, BEq, Inhabited

/-- [meta.define.static]/3, `Mandates`: `CharT` is a character type
([basic.fundamental]); otherwise the program is ill-formed. -/
def reflectConstantStringMandates (CharT : RangeChar) : Requirement :=
  ⟨CharT.isCharacter = true, .illFormed⟩

/-- [meta.define.static]/4: $V$ is the pack of values of type `CharT` whose
elements are the corresponding elements of `r`, except that if `r` is a
reference to a string literal object, $V$ does not include the terminating
null character of `r`. -/
def staticStringPack (r : StaticStringInput) : List Char :=
  if r.isStringLiteral then r.elements.dropLast else r.elements

/-- [meta.define.static]/5: $P$, the template parameter object ([temp.param])
of type `const CharT[sizeof...(V) + 1]` initialized with `{V..., CharT()}`.
`CharT()` is value-initialized, i.e. 0. -/
def reflectConstantStringObject (CharT : RangeChar) (r : StaticStringInput) : Object where
  id := (staticStringPack r).foldl (fun acc c => acc * 256 + c.toNat) 0
  ty := QualType.mk CV.c (CppType.array (QualType.unqual (CppType.fundamental CharT))
      (some ((staticStringPack r).length + 1)))
  storage := .static
  usableInConstExpr := true
  value := some (Value.array (ValueList.ofList ((staticStringPack r).map Value.char ++ [Value.char '\x00'])))
  isTemplateParameterObject := true
  potentiallyNonUnique := true

/-- The elements of the object `P`, in order. -/
def reflectConstantStringElements (r : StaticStringInput) : List Value :=
  (staticStringPack r).map Value.char ++ [Value.char '\x00']

theorem reflectConstantStringObject_value (CharT : RangeChar) (r : StaticStringInput) :
    (reflectConstantStringObject CharT r).value = some (Value.array (ValueList.ofList
      (reflectConstantStringElements r))) := rfl

/-- [meta.define.static]/5: the type of $P$ is `const CharT[sizeof...(V) + 1]`. -/
theorem reflectConstantStringObject_type (CharT : RangeChar) (r : StaticStringInput) :
    (reflectConstantStringObject CharT r).ty.cv = CV.c ∧
      (reflectConstantStringObject CharT r).ty.ty =
        CppType.array (QualType.unqual (CppType.fundamental CharT))
          (some ((staticStringPack r).length + 1)) := ⟨rfl, rfl⟩

/-- The number of elements of $P$ is `sizeof...(V) + 1`. -/
theorem reflectConstantStringElements_length (r : StaticStringInput) :
    (reflectConstantStringElements r).length = (staticStringPack r).length + 1 := by
  simp only [reflectConstantStringElements, List.length_append, List.length_map, List.length_cons,
    List.length_nil]

/-- [meta.define.static]/6: `returns ^^P`. -/
def reflectConstantString (CharT : RangeChar) (r : StaticStringInput) : Reflection :=
  .object (reflectConstantStringObject CharT r)

/-- [meta.define.static]/7 (note): $P$ is a potentially non-unique object
([intro.object]) with static storage duration. -/
theorem reflectConstantStringObject_nonUnique (CharT : RangeChar) (r : StaticStringInput) :
    (reflectConstantStringObject CharT r).potentiallyNonUnique = true ∧
      (reflectConstantStringObject CharT r).isTemplateParameterObject = true ∧
      (reflectConstantStringObject CharT r).storage = .static := ⟨rfl, rfl, rfl⟩

/-- The pack of a string literal excludes its terminating null; the same
characters as a non-literal range give the same reflection. -/
theorem staticStringPack_literal (cs : List Char) :
    staticStringPack ⟨cs ++ ['\x00'], true⟩ = cs := by
  simp only [staticStringPack, ite_true, List.dropLast_append_cons, List.dropLast_singleton,
    List.append_nil]

theorem reflectConstantString_literal_eq_range (CharT : RangeChar) (cs : List Char) :
    reflectConstantString CharT ⟨cs ++ ['\x00'], true⟩ = reflectConstantString CharT ⟨cs, false⟩ := by
  simp only [reflectConstantString, reflectConstantStringObject, staticStringPack_literal]
  simp [staticStringPack]


/-! ## `define_static_string` -/

/-- [meta.define.static]/8: `returns ^^P`. -/
theorem reflectConstantString_eq (CharT : RangeChar) (r : StaticStringInput) :
    reflectConstantString CharT r = .object (reflectConstantStringObject CharT r) := rfl

/-- [meta.define.static]/11: `define_static_string(r)` is equivalent to
`meta::extract<const ranges::range_value_t<R>*>(meta::reflect_constant_string(r))`,
a pointer to the first element of $P$. -/
def defineStaticString (CharT : RangeChar) (r : StaticStringInput) : Pointer :=
  .object (reflectConstantStringObject CharT r) 0

/-- The pointer is never null and designates the template parameter object. -/
theorem defineStaticString_object (CharT : RangeChar) (r : StaticStringInput) :
    ∃ o, defineStaticString CharT r = .object o 0 ∧ o.isTemplateParameterObject = true ∧
      o.storage = .static ∧ o.ty = QualType.mk CV.c
        (CppType.array (QualType.unqual (CppType.fundamental CharT)) (some ((staticStringPack r).length + 1))) :=
  ⟨reflectConstantStringObject CharT r, rfl, rfl, rfl, rfl⟩

/-- Example: `define_static_string("ab")` yields an object of three elements
`'a'`, `'b'`, `'\0'`, whether or not the range is a string literal. -/
example : (match defineStaticString .char ⟨"ab".toList, false⟩ with
    | .object o _ => o.value | _ => none) =
    some (Value.array (ValueList.ofList [Value.char 'a', Value.char 'b', Value.char '\x00'])) := by
  rfl

/-! ## `reflect_constant_array` -/

/-- [meta.define.static]/13: the elements of the range `r` of
`reflect_constant_array`. If `U` is an array type, each element is itself a
range (recursively reflected with `reflect_constant_array`); otherwise its
value converted to `T` is reflected with `reflect_constant`. -/
inductive ArrayElem where
  /-- `reflect_constant_array(*it_i)`: an element of array type. -/
  | nested (elems : List ArrayElem)
  /-- `reflect_constant(static_cast<T>(*it_i))`: the argument evaluated to
  `some v`; `none` when `reflect_constant` would exit via an exception. -/
  | scalar (v : Option Value)
  deriving Repr, BEq, Inhabited

/-- [meta.define.static]/10, `Mandates`: `T` is a structural type, `T`
satisfies `copy_constructible`, and if `U` is not an array type then
`is_constructible_v<T, ranges::range_reference_t<R>>` is `true`. -/
def reflectConstantArrayMandates (tp : TypeProperties) (U T : QualType) : Requirement :=
  ⟨tp.isStructural T && tp.copyConstructible T &&
      (U.ty.isArray || tp.isConstructible T (rangeReference U)), .illFormed⟩

/-- The exception thrown when an invocation of `reflect_constant` would exit
via an exception ([meta.define.static]/17). -/
def constantEvaluationException : Exception :=
  { what_ := some "reflect_constant", u8what_ := "reflect_constant" }

/-- [meta.define.static]/14: the value represented by $V_i$, the $i$-th
element of the pack $V$: the array value of the nested template parameter
object, or the reflected constant. An element for which `reflect_constant`
would throw yields `constantEvaluationException`. -/
def arrayElementValue : ArrayElem → Except Exception Value
  | .nested es =>
      match es.mapM arrayElementValue with
      | .error e => .error e
      | .ok vs => .ok (Value.array (ValueList.ofList vs))
  | .scalar (some v) => .ok v
  | .scalar none => .error constantEvaluationException

/-- The values of all elements of `r`, or the first exception thrown. -/
def arrayElementsValue (r : List ArrayElem) : Except Exception (List Value) :=
  r.mapM arrayElementValue

/-- Reduction of `Except` by `do`-notation ([Except] has no such simp lemmas
in the core library). -/
theorem Except.bind_ok' {ε α β : Type} (f : α → Except ε β) (a : α) :
    (Except.ok a >>= f) = f a := rfl

/-- An error propagates through a bind. -/
theorem Except.bind_err' {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- `pure` on `Except` is `Except.ok`. -/
theorem Except.pure_ok' {ε α : Type} (a : α) : (pure a : Except ε α) = Except.ok a := rfl

/-- Mapping a function over `Except.ok`. -/
theorem Except.map_ok' {ε α β : Type} (f : α → β) (a : α) :
    (Except.ok a : Except ε α).map f = Except.ok (f a) := rfl

/-- Mapping a function over `Except.error`. -/
theorem Except.map_err' {ε α β : Type} (f : α → β) (e : ε) :
    (Except.error e : Except ε α).map f = Except.error e := rfl

/-- [meta.define.static]/15: $P$, the template parameter object of type
`const T[sizeof...(V)]` such that `P[I]` is template-argument-equivalent to
the object represented by `V...[I]` for all `I`; when `V` is empty, the
template parameter object of type `const array<T, 0>` initialized with `{}`,
whose class type is `stdArrayT0`. [meta.define.static]/18 (note): when `r`
is not empty, $P$ is a potentially non-unique object ([intro.object]). -/
def reflectConstantArrayObject (stdArrayT0 : EntityId) (T : QualType) (r : List ArrayElem)
    (vals : List Value) : Object where
  id := vals.foldl (fun acc v => acc * 256 + v.hash) 0
  ty := if r.isEmpty then QualType.mk CV.c (CppType.class_ stdArrayT0)
        else QualType.mk CV.c (CppType.array T (some r.length))
  storage := .static
  usableInConstExpr := true
  value := some (if r.isEmpty then Value.aggregate stdArrayT0 ValueList.nil
                 else Value.array (ValueList.ofList vals))
  isTemplateParameterObject := true
  potentiallyNonUnique := !r.isEmpty

/-- [meta.define.static]/16, `returns ^^P`; `Throws` ([meta.define.static]/17)
an exception thrown by the evaluation of an element's argument, or
`meta::exception` when an invocation of `reflect_constant` would exit via an
exception. -/
def reflectConstantArray (stdArrayT0 : EntityId) (T : QualType) (r : List ArrayElem) :
    Except Exception Reflection :=
  match arrayElementsValue r with
  | .error e => .error e
  | .ok vals => .ok (.object (reflectConstantArrayObject stdArrayT0 T r vals))

/-- A non-throwing result of `reflect_constant_array` is the reflection of a
template parameter object with static storage duration. -/
theorem reflectConstantArray_object (stdArrayT0 : EntityId) (T : QualType) (r : List ArrayElem) :
    ∀ x, reflectConstantArray stdArrayT0 T r = .ok x → ∃ o, x = .object o ∧
      o.isTemplateParameterObject = true ∧ o.storage = .static := by
  intro x h
  simp only [reflectConstantArray] at h
  cases hv : arrayElementsValue r with
  | error e => rw [hv] at h; cases h
  | ok vals => rw [hv] at h; cases h; exact ⟨_, rfl, rfl, rfl⟩

/-- For a nonempty range, $P$ has type `const T[sizeof...(V)]` with one
element per element of `r`, and is potentially non-unique. -/
theorem reflectConstantArray_nonempty (stdArrayT0 : EntityId) (T : QualType) (r : List ArrayElem)
    (vals : List Value) (h : ¬ r.isEmpty) :
    (reflectConstantArrayObject stdArrayT0 T r vals).ty = QualType.mk CV.c (CppType.array T (some r.length)) ∧
      (reflectConstantArrayObject stdArrayT0 T r vals).value = some (Value.array (ValueList.ofList vals)) ∧
      (reflectConstantArrayObject stdArrayT0 T r vals).potentiallyNonUnique = true ∧
      (reflectConstantArrayObject stdArrayT0 T r vals).isTemplateParameterObject = true := by
  have hi : r.isEmpty = false := Bool.eq_false_iff.2 h
  simp only [reflectConstantArrayObject, hi, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | simp

/-- [meta.define.static]/15: for an empty range, $P$ is the template
parameter object of type `const array<T, 0>` initialized with `{}`; it is
not potentially non-unique. -/
theorem reflectConstantArray_empty (stdArrayT0 : EntityId) (T : QualType) :
    reflectConstantArray stdArrayT0 T [] = .ok (.object (reflectConstantArrayObject stdArrayT0 T [] [])) ∧
      (reflectConstantArrayObject stdArrayT0 T [] []).ty = QualType.mk CV.c (CppType.class_ stdArrayT0) ∧
      (reflectConstantArrayObject stdArrayT0 T [] []).value = some (Value.aggregate stdArrayT0 ValueList.nil) ∧
      (reflectConstantArrayObject stdArrayT0 T [] []).potentiallyNonUnique = false := by
  simp only [reflectConstantArray, arrayElementsValue,  List.mapM_nil,
    reflectConstantArrayObject,  List.isEmpty_nil, ite_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | simp

/-- [meta.define.static]/17, third bullet: if an invocation of
`reflect_constant` would exit via an exception, `meta::exception` is thrown. -/
theorem reflectConstantArray_invalid (stdArrayT0 : EntityId) (T : QualType) :
    reflectConstantArray stdArrayT0 T [ArrayElem.scalar none] = .error constantEvaluationException := by
  simp only [reflectConstantArray, arrayElementsValue, arrayElementValue, List.mapM_cons, List.mapM_nil,
    Except.bind_err', Except.bind_ok', Except.pure_ok']

/-- A scalar element is reflected with `reflect_constant`. -/
theorem reflectConstantArray_scalar (stdArrayT0 : EntityId) (T : QualType) (v : Value) :
    reflectConstantArray stdArrayT0 T [ArrayElem.scalar (some v)] =
      .ok (.object (reflectConstantArrayObject stdArrayT0 T [ArrayElem.scalar (some v)] [v])) := by
  simp only [reflectConstantArray, arrayElementsValue, arrayElementValue, List.mapM_cons, List.mapM_nil,
     Except.bind_ok', Except.pure_ok']

/-- An element of array type is reflected with `reflect_constant_array`
recursively. -/
theorem arrayElementValue_nested (v : Value) :
    arrayElementValue (ArrayElem.nested [ArrayElem.scalar (some v)]) =
      .ok (Value.array (ValueList.ofList [v])) := by
  simp only [arrayElementValue, List.mapM_cons, List.mapM_nil,  Except.bind_ok',
    Except.pure_ok']

/-- The pack $V$ has the same size as `r`. -/
theorem arrayElementsValue_length (r : List ArrayElem) : ∀ vals, arrayElementsValue r = .ok vals →
    vals.length = r.length := by
  induction r with
  | nil => intro vals h; simp only [arrayElementsValue, List.mapM_nil, Except.pure_ok'] at h; cases h; rfl
  | cons a l ih =>
      intro vals h
      simp only [arrayElementsValue, List.mapM_cons,  Except.pure_ok'] at h
      cases ha : arrayElementValue a with
      | error e =>
          rw [ha] at h
          have h' : (Except.error e : Except Exception (List Value)) = Except.ok vals := h
          cases h'
      | ok v =>
          rw [ha] at h
          cases hl : List.mapM arrayElementValue l with
          | error e =>
              rw [hl] at h
              have h' : (Except.error e : Except Exception (List Value)) = Except.ok vals := h
              cases h'
          | ok vs =>
              rw [hl] at h
              have hl' : arrayElementsValue l = .ok vs := hl
              have hv := ih vs hl'
              cases h
              simp only [List.length_cons, hv]

/-! ## `define_static_array` -/

/-- The extent of an array type, `meta::extent`. -/
def arrayExtent : CppType → Option Nat
  | .array _ b => b
  | _ => none

/-- [meta.define.static]/20, `Remarks`: the second template argument of the
returned `span` type is `static_cast<size_t>(ranges::size(r))` if
`ranges::size(r)` is a constant expression, otherwise `dynamic_extent`. -/
def defineStaticArrayExtent (sizeIsConstant : Bool) (size : Nat) : Option Nat :=
  if sizeIsConstant then some size else none

theorem defineStaticArrayExtent_constant (n : Nat) : defineStaticArrayExtent true n = some n := by
  simp only [defineStaticArrayExtent, ite_true]

theorem defineStaticArrayExtent_dynamic (n : Nat) : defineStaticArrayExtent false n = none := by
  simp only [defineStaticArrayExtent, ite_false, Bool.false_eq_true]

/-- [meta.define.static]/19, `Effects`: equivalent to
```
meta::info array = meta::reflect_constant_array(r);
if (meta::is_array_type(meta::type_of(array)))
  return span<const T, E>(meta::extract<const T*>(array), meta::extent(meta::type_of(array)));
else
  return span<const T, dynamic_extent>(static_cast<const T*>(nullptr), 0);
```
-/
def defineStaticArray (stdArrayT0 : EntityId) (T : QualType) (r : List ArrayElem) :
    Except Exception Span :=
  match reflectConstantArray stdArrayT0 T r with
  | .error e => .error e
  | .ok (.object o) =>
      if o.ty.ty.isArray then
        .ok (Span.mk (.object o 0) ((arrayExtent o.ty.ty).getD 0) (arrayExtent o.ty.ty))
      else .ok (Span.mk .null 0 none)
  | .ok _ => .error constantEvaluationException

/-- For a nonempty range the result is a span over the elements of $P$ of
size `sizeof...(V) = ranges::size(r)`; this is the second template argument
of the `Remarks` when the size is a constant expression. -/
theorem defineStaticArray_nonempty (stdArrayT0 : EntityId) (T : QualType) (v : Value) :
    defineStaticArray stdArrayT0 T [ArrayElem.scalar (some v)] =
      .ok (Span.mk (.object (reflectConstantArrayObject stdArrayT0 T [ArrayElem.scalar (some v)] [v]) 0) 1 (some 1)) ∧
      defineStaticArrayExtent true 1 = some 1 := by
  simp only [defineStaticArray, reflectConstantArray_scalar, CppType.isArray, arrayExtent,
     QualType.ty]
  refine ⟨?_, ?_⟩ <;> first | rfl | simp

/-- For an empty range, $P$ has class type `const array<T, 0>`, so the result
is the empty span with `dynamic_extent`. -/
theorem defineStaticArray_empty (stdArrayT0 : EntityId) (T : QualType) :
    defineStaticArray stdArrayT0 T [] = .ok (Span.mk .null 0 none) := by
  simp only [defineStaticArray, reflectConstantArray_empty, CppType.isArray, QualType.ty, ite_false,
    Bool.false_eq_true]

/-- [meta.define.static]/20: when the size is not a constant expression the
static extent is `dynamic_extent`, so the `Effects` and the `Remarks` agree
whenever `ranges::size(r)` is a constant expression, and the `Remarks`
describe the type of the span otherwise. -/
theorem defineStaticArray_remarks (sizeIsConstant : Bool) (r : List ArrayElem) :
    defineStaticArrayExtent sizeIsConstant r.length = some r.length ∨ sizeIsConstant = false := by
  simp only [defineStaticArrayExtent]
  split <;> simp_all

/-! ## `define_static_object` -/

/-- The argument `t` of `define_static_object`, by the kind of
`U = remove_cvref_t<T>`: a class or union value, an array, or another value. -/
inductive StaticObjectInput where
  /-- `U` is a class or union type; the argument's value. -/
  | classValue (v : Value)
  /-- `U` is an array type; the argument's elements. -/
  | array (elems : List ArrayElem)
  /-- Any other `U`; the argument's value. -/
  | scalar (v : Value)
  deriving Repr, BEq, Inhabited

/-- [meta.reflection.result] `reflect_constant(t)` for a class type: the
template parameter object ([temp.param]) that is template-argument-equivalent
to `t`. -/
def reflectConstantObject (U : QualType) (v : Value) : Object where
  id := v.hash + 17
  ty := ⟨{ const := true, volatile := U.cv.volatile }, U.ty⟩
  storage := .static
  usableInConstExpr := true
  value := some v
  isTemplateParameterObject := true

/-- [meta.define.static]/22, `Effects`: equivalent to
```
using U = remove_cvref_t<T>;
if constexpr (meta::is_class_type(^^U) || meta::is_union_type(^^U)) {
  return addressof(meta::extract<const U&>(meta::reflect_constant(std::forward<T>(t))));
} else if constexpr (meta::is_array_type(^^U)) {
  return addressof(meta::extract<const U&>(meta::reflect_constant_array(std::forward<T>(t))));
} else {
  return define_static_array(span(addressof(t), 1)).data();
}
```
-/
def defineStaticObject (stdArrayT0 : EntityId) (U : QualType) (t : StaticObjectInput) :
    Except Exception Pointer :=
  match t with
  | .classValue v => .ok (.object (reflectConstantObject U v) 0)
  | .array es =>
      match reflectConstantArray stdArrayT0 (removeAllExtents U) es with
      | .error e => .error e
      | .ok (.object o) => .ok (.object o 0)
      | .ok _ => .error constantEvaluationException
  | .scalar v =>
      match defineStaticArray stdArrayT0 U [ArrayElem.scalar (some v)] with
      | .error e => .error e
      | .ok s => .ok s.data

/-- [meta.define.static]/23 (note): for class types, `define_static_object`
provides the address of the template parameter object that is
template-argument-equivalent to `t`. -/
theorem defineStaticObject_class (U : QualType) (v : Value) :
    defineStaticObject default U (.classValue v) = .ok (.object (reflectConstantObject U v) 0) ∧
      (reflectConstantObject U v).value = some v ∧ (reflectConstantObject U v).isTemplateParameterObject = true ∧
      (reflectConstantObject U v).ty = ⟨{ const := true, volatile := U.cv.volatile }, U.ty⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- For an array, the result is the address of the template parameter object
of `reflect_constant_array`. -/
theorem defineStaticObject_array (stdArrayT0 : EntityId) (U : QualType) (v : Value) :
    defineStaticObject stdArrayT0 U (.array [ArrayElem.scalar (some v)]) =
      .ok (.object (reflectConstantArrayObject stdArrayT0 (removeAllExtents U)
        [ArrayElem.scalar (some v)] [v]) 0) := by
  simp only [defineStaticObject, reflectConstantArray_scalar]

/-- For any other type, the result is `define_static_array(span(addressof(t), 1)).data()`:
the address of the single element of a template parameter object of array
type holding `t`'s value. -/
theorem defineStaticObject_scalar (stdArrayT0 : EntityId) (U : QualType) (v : Value) :
    defineStaticObject stdArrayT0 U (.scalar v) =
      .ok (.object (reflectConstantArrayObject stdArrayT0 U [ArrayElem.scalar (some v)] [v]) 0) := by
  simp only [defineStaticObject, defineStaticArray_nonempty]

/-- Every non-throwing result is a non-null pointer to a template parameter
object with static storage duration. -/
theorem defineStaticObject_object (stdArrayT0 : EntityId) (U : QualType) (t : StaticObjectInput) :
    ∀ p, defineStaticObject stdArrayT0 U t = .ok p → ∃ o, p = .object o 0 ∧
      o.isTemplateParameterObject = true ∧ o.storage = .static := by
  intro p hp
  cases t with
  | classValue v =>
      simp only [defineStaticObject] at hp; cases hp; exact ⟨_, rfl, rfl, rfl⟩
  | array es =>
      cases hr : reflectConstantArray stdArrayT0 (removeAllExtents U) es with
      | error e =>
          simp only [defineStaticObject, hr] at hp
          have hp' : (Except.error e : Except Exception Pointer) = Except.ok p := hp
          cases hp'
      | ok a =>
          obtain ⟨o, rfl, h1, h2⟩ := reflectConstantArray_object _ _ _ _ hr
          simp only [defineStaticObject, hr] at hp; cases hp; exact ⟨_, rfl, h1, h2⟩
  | scalar v =>
      simp only [defineStaticObject, defineStaticArray_nonempty] at hp
      cases hp; exact ⟨_, rfl, rfl, rfl⟩

end CppStd.Meta.Part03

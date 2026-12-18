import CppStd.Threads.Part02.LockFree

/-!
# [atomics.general], [atomics.syn], [atomics.alias]

The `COPYCV` alias, the `<atomic>` synopsis as data, and the type aliases
together with the rules that govern them.
-/

namespace CppStd.Threads.Part02

/-! ## [atomics.general]/1: `COPYCV` -/

/-- `void`. -/
def voidType : CppType := .fundamental .void

/-- [atomics.general]/1: `COPYCV(FROM, TO)` is an alias for type `TO` with the
addition of `FROM`'s top-level cv-qualifiers. -/
def copyCV (src : QualType) (to : CppType) : QualType :=
  .mk src.cv to

/-- `COPYCV(FROM, TO)` has the qualifiers of `FROM`. -/
theorem copyCV_cv (src : QualType) (to : CppType) : (copyCV src to).cv = src.cv := rfl
/-- `COPYCV(FROM, TO)` is the type `TO`. -/
theorem copyCV_ty (src : QualType) (to : CppType) : (copyCV src to).ty = to := rfl
/-- Copying the qualifiers of an unqualified type yields the unqualified type. -/
theorem copyCV_unqual (to : CppType) : copyCV (.unqual to) to = .unqual to := rfl
/-- `COPYCV(const volatile T, U)` yields a `const volatile` `U`. -/
theorem copyCV_cv_qualifiers (src : QualType) (to : CppType) :
    (copyCV src to).cv.const = src.cv.const ∧ (copyCV src to).cv.volatile = src.cv.volatile :=
  ⟨rfl, rfl⟩

/-- The exposed `address-return-type` of [atomics.ref.generic.general]:
`COPYCV(T, void)*`. -/
def addressReturnType (T : QualType) : CppType :=
  .pointer (copyCV T voidType)

/-- It is a pointer. -/
theorem addressReturnType_isPointer (T : QualType) : (addressReturnType T).isPointer = true := rfl

/-- Its pointee is `void` carrying exactly `T`'s top-level qualifiers. -/
theorem addressReturnType_pointee (T : QualType) :
    ∃ q : QualType, addressReturnType T = .pointer q ∧ q.ty = voidType ∧ q.cv = T.cv :=
  ⟨copyCV T voidType, rfl, rfl, rfl⟩

/-! ## [atomics.syn]: the synopsis -/

/-- Parameter shapes occurring in the `<atomic>` synopsis. -/
inductive Param where
  /-- `(volatile) atomic<T>*`. -/
  | atomic (volatile : Bool)
  /-- `(volatile) atomic_flag*`. -/
  | flag (volatile : Bool)
  /-- `typename atomic<T>::value_type*`. -/
  | valueTypePtr
  /-- `typename atomic<T>::value_type` (or `bool` for `atomic_flag`). -/
  | valueType
  /-- `typename atomic<T>::difference_type`. -/
  | diffType
  /-- `memory_order`. -/
  | memoryOrder
  deriving Repr, DecidableEq, Inhabited

/-- Whether a parameter is an atomic-object parameter, and whether it is
`volatile`-qualified. -/
def Param.volatile? : Param → Option Bool
  | .atomic v | .flag v => some v
  | _ => none

/-- The same parameter with the atomic object made `volatile`. -/
def Param.makeVolatile : Param → Param
  | .atomic _ => .atomic true
  | .flag _ => .flag true
  | p => p

/-- Making an atomic-object parameter `volatile` makes it volatile; other
parameters are unchanged. -/
theorem Param.makeVolatile_volatile (p : Param) (h : p.volatile?.isSome) :
    (Param.makeVolatile p).volatile? = some true := by
  cases p with
  | atomic _ | flag _ => rfl
  | valueTypePtr | valueType | diffType | memoryOrder => exact Bool.noConfusion h

/-- Return types occurring in the `<atomic>` synopsis. -/
inductive Ret where
  | void
  | bool
  /-- `T` / `typename atomic<T>::value_type`. -/
  | valueType
  deriving Repr, DecidableEq, Inhabited

/-- One function declaration of the synopsis. Every function is `noexcept`. -/
structure Signature where
  /-- The function's name (not qualified with `std::`). -/
  name : String
  params : List Param
  ret : Ret
  constexpr : Bool
  /-- `extern "C"`. -/
  externC : Bool
  noexcept : Bool := true
  deriving Repr, DecidableEq

/-- A family of non-member functions of the synopsis: the plain overloads, and
if `explicitOrders > 0`, an `_explicit` form taking that many extra trailing
`memory_order` arguments. -/
structure Family where
  /-- Base name, without `_explicit`. -/
  name : String
  params : List Param
  ret : Ret
  explicitOrders : Nat
  deriving Repr, DecidableEq

/-- The (name, parameters) forms of a family: plain and `_explicit`. -/
def Family.forms (f : Family) : List (String × List Param) :=
  (f.name, f.params) :: (if f.explicitOrders > 0 then
    [(f.name ++ "_explicit", f.params ++ List.replicate f.explicitOrders .memoryOrder)] else [])

/-- A family has the plain form (its own name and parameters) and, when it has
`_explicit` overloads, exactly one further form: the `_explicit` name with
`explicitOrders` `memory_order` parameters appended. -/
theorem Family.forms_spec (f : Family) :
    (f.name, f.params) ∈ f.forms ∧ ∀ v ∈ f.forms,
      v = (f.name, f.params) ∨
        (f.explicitOrders > 0 ∧ v.1 = f.name ++ "_explicit" ∧
          v.2 = f.params ++ List.replicate f.explicitOrders .memoryOrder) := by
  constructor
  · simp [Family.forms]
  · intro v hv
    by_cases h : f.explicitOrders > 0
    · simp only [Family.forms, if_pos h, List.mem_cons, List.mem_singleton] at hv
      rcases hv with rfl | rfl | h'
      · exact Or.inl rfl
      · exact Or.inr ⟨h, rfl, rfl⟩
      · exact absurd h' (by simp)
    · simp only [Family.forms, if_neg h, List.mem_cons] at hv
      rcases hv with rfl | h'
      · exact Or.inl rfl
      · exact absurd h' (by simp)

/-- The overload of a form (name, parameters): the `volatile` one is not
`constexpr`, the unqualified one is `constexpr`. -/
def Family.overload (f : Family) (n : String) (ps : List Param) (volatile : Bool) : Signature :=
  { name := n, params := if volatile then ps.map Param.makeVolatile else ps, ret := f.ret,
    constexpr := !volatile, externC := false }

/-- The overloads the synopsis lists for a family: for each of the plain and the
`_explicit` form, a `volatile`-qualified overload that is not `constexpr` and
an unqualified overload that is `constexpr`. -/
def Family.overloads (f : Family) : List Signature :=
  f.forms.flatMap (fun v => [f.overload v.1 v.2 true, f.overload v.1 v.2 false])

theorem Family.overloads_mem (f : Family) (s : Signature) :
    s ∈ f.overloads ↔ ∃ v ∈ f.forms, ∃ b, s = f.overload v.1 v.2 b := by
  constructor
  · intro hs
    rw [Family.overloads, List.mem_flatMap] at hs
    rcases hs with ⟨v, hv, hm⟩
    rw [List.mem_cons, List.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨v, hv, true, rfl⟩
    · exact ⟨v, hv, false, rfl⟩
  · rintro ⟨v, hv, b, rfl⟩
    rw [Family.overloads, List.mem_flatMap]
    refine ⟨v, hv, ?_⟩
    cases b
    · rw [List.mem_cons, List.mem_singleton]
      exact Or.inr rfl
    · rw [List.mem_cons, List.mem_singleton]
      exact Or.inl rfl

theorem Family.overloads_length_aux (f : Family) (l : List (String × List Param)) :
    (l.flatMap (fun v => [f.overload v.1 v.2 true, f.overload v.1 v.2 false])).length =
      2 * l.length := by
  induction l with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, ih]; omega

/-- Each form gives exactly two overloads. -/
theorem Family.overloads_length (f : Family) : f.overloads.length = 2 * f.forms.length :=
  Family.overloads_length_aux f f.forms

/-- Every overload is `noexcept`, returns the family's return type, is not
`extern "C"`, and is `constexpr` exactly when it is the unqualified form. -/
theorem Family.overload_spec (f : Family) (v : String × List Param) :
    (∀ b, (f.overload v.1 v.2 b).noexcept = true ∧ (f.overload v.1 v.2 b).ret = f.ret ∧
      (f.overload v.1 v.2 b).externC = false) ∧
      (f.overload v.1 v.2 true).constexpr = false ∧ (f.overload v.1 v.2 false).constexpr = true ∧
      (f.overload v.1 v.2 false).params = v.2 ∧
      (f.overload v.1 v.2 true).params = v.2.map Param.makeVolatile :=
  ⟨fun b => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Every overload of a family is one of its forms' two overloads. -/
theorem Family.overloads_spec (f : Family) (s : Signature) (hs : s ∈ f.overloads) :
    ∃ v ∈ f.forms, ∃ b, s = f.overload v.1 v.2 b ∧ s.constexpr = !b ∧
      s.params = if b then v.2.map Param.makeVolatile else v.2 := by
  rw [Family.overloads_mem] at hs
  rcases hs with ⟨v, hv, b, rfl⟩
  exact ⟨v, hv, b, rfl, rfl, rfl⟩

/-- The `atomic<T>`-family functions of the synopsis, in order. -/
def atomicFamilies : List Family :=
  [ ⟨"atomic_is_lock_free", [.atomic false], .bool, 0⟩,
    ⟨"atomic_store", [.atomic false, .valueType], .void, 1⟩,
    ⟨"atomic_load", [.atomic false], .valueType, 1⟩,
    ⟨"atomic_exchange", [.atomic false, .valueType], .valueType, 1⟩,
    ⟨"atomic_compare_exchange_weak", [.atomic false, .valueTypePtr, .valueType], .bool, 2⟩,
    ⟨"atomic_compare_exchange_strong", [.atomic false, .valueTypePtr, .valueType], .bool, 2⟩,
    ⟨"atomic_fetch_add", [.atomic false, .diffType], .valueType, 1⟩,
    ⟨"atomic_fetch_sub", [.atomic false, .diffType], .valueType, 1⟩,
    ⟨"atomic_fetch_and", [.atomic false, .valueType], .valueType, 1⟩,
    ⟨"atomic_fetch_or", [.atomic false, .valueType], .valueType, 1⟩,
    ⟨"atomic_fetch_xor", [.atomic false, .valueType], .valueType, 1⟩,
    ⟨"atomic_fetch_max", [.atomic false, .valueType], .valueType, 1⟩,
    ⟨"atomic_fetch_min", [.atomic false, .valueType], .valueType, 1⟩,
    ⟨"atomic_store_add", [.atomic false, .diffType], .void, 1⟩,
    ⟨"atomic_store_sub", [.atomic false, .diffType], .void, 1⟩,
    ⟨"atomic_store_and", [.atomic false, .valueType], .void, 1⟩,
    ⟨"atomic_store_or", [.atomic false, .valueType], .void, 1⟩,
    ⟨"atomic_store_xor", [.atomic false, .valueType], .void, 1⟩,
    ⟨"atomic_store_max", [.atomic false, .valueType], .void, 1⟩,
    ⟨"atomic_store_min", [.atomic false, .valueType], .void, 1⟩,
    ⟨"atomic_wait", [.atomic false, .valueType], .void, 1⟩,
    ⟨"atomic_notify_one", [.atomic false], .void, 0⟩,
    ⟨"atomic_notify_all", [.atomic false], .void, 0⟩ ]

/-- The `atomic_flag` functions of the synopsis, in order. -/
def flagFamilies : List Family :=
  [ ⟨"atomic_flag_test", [.flag false], .bool, 1⟩,
    ⟨"atomic_flag_test_and_set", [.flag false], .bool, 1⟩,
    ⟨"atomic_flag_clear", [.flag false], .void, 1⟩,
    ⟨"atomic_flag_wait", [.flag false, .valueType], .void, 1⟩,
    ⟨"atomic_flag_notify_one", [.flag false], .void, 0⟩,
    ⟨"atomic_flag_notify_all", [.flag false], .void, 0⟩ ]

/-- The fences: `extern "C" constexpr`, a single signature each. -/
def fenceSignatures : List Signature :=
  [ { name := "atomic_thread_fence", params := [.memoryOrder], ret := .void, constexpr := true,
      externC := true },
    { name := "atomic_signal_fence", params := [.memoryOrder], ret := .void, constexpr := true,
      externC := true } ]

/-- The function families of the synopsis. -/
def synopsisFamilies : List Family := atomicFamilies ++ flagFamilies

/-- [atomics.syn]: all function declarations of the synopsis, in order. -/
def synopsisSignatures : List Signature :=
  synopsisFamilies.flatMap Family.overloads ++ fenceSignatures

/-- The `ATOMIC_..._LOCK_FREE` macros as declared in the synopsis (values
unspecified there; see [atomics.lockfree]). -/
def synopsisMacros : List String := lockFreeMacros.map LockFreeMacro.name

#guard atomicFamilies.length = 23
#guard flagFamilies.length = 6
#guard synopsisSignatures.length = 108
#guard synopsisMacros.length = 11

/-- Every synopsis function is `noexcept`. -/
theorem synopsisSignatures_noexcept : ∀ s ∈ synopsisSignatures, s.noexcept = true := by
  intro s hs
  rw [synopsisSignatures, List.mem_append] at hs
  rcases hs with hm | hm
  · rw [List.mem_flatMap] at hm
    rcases hm with ⟨f, _, hm⟩
    rw [Family.overloads_mem] at hm
    rcases hm with ⟨v, _, b, rfl⟩
    exact ((Family.overload_spec f v).1 b).1
  · rw [fenceSignatures, List.mem_cons, List.mem_singleton] at hm
    rcases hm with rfl | rfl <;> rfl

/-- No function of the synopsis is `extern "C"` except the fences. -/
theorem synopsisSignatures_externC (s : Signature) (hs : s ∈ synopsisSignatures) :
    s.externC = true → s ∈ fenceSignatures := by
  rw [synopsisSignatures, List.mem_append] at hs
  rcases hs with hm | hm
  · rw [List.mem_flatMap] at hm
    rcases hm with ⟨f, _, hm⟩
    rw [Family.overloads_mem] at hm
    rcases hm with ⟨v, _, b, rfl⟩
    simp [(Family.overload_spec f v).1 b |>.2.2]
  · exact fun _ => hm

/-- Every family of the synopsis takes an atomic object as its first parameter. -/
example : synopsisFamilies.all (fun f => match f.params with
  | .atomic _ :: _ | .flag _ :: _ => true | _ => false) := by decide

/-- The signatures declared for a given function name. -/
def synopsisOf (name : String) : List Signature :=
  synopsisSignatures.filter (·.name == name)

/- Every non-fence function of the synopsis has exactly two overloads. -/
#guard synopsisFamilies.all (fun f => f.forms.all (fun v => (synopsisOf v.1).length = 2))

/- Exactly one of the two overloads of every non-fence function is `constexpr`. -/
#guard synopsisFamilies.all (fun f =>
  f.forms.all (fun v => ((synopsisOf v.1).filter (fun s => s.constexpr)).length = 1))

/- The fences have one signature each, `extern "C"` and `constexpr`. -/
#guard (synopsisOf "atomic_thread_fence").length = 1
#guard (synopsisOf "atomic_signal_fence").length = 1
#guard synopsisOf "atomic_thread_fence" |>.all (fun s => s.externC && s.constexpr)

/- A name that is not in the synopsis declares nothing. -/
#guard (synopsisOf "atomic_fetch_mul").length = 0

/- The `_explicit` overloads of `atomic_compare_exchange_weak` take two
`memory_order` arguments; `atomic_fetch_add` takes a `difference_type`. -/
#guard (synopsisOf "atomic_compare_exchange_weak_explicit").all
  (fun s => s.params = [.atomic (!s.constexpr), .valueTypePtr, .valueType, .memoryOrder, .memoryOrder])
#guard (synopsisOf "atomic_fetch_add").all (fun s => s.params = [.atomic (!s.constexpr), .diffType]
  ∧ s.ret = .valueType)

/-! ## [atomics.alias]: type aliases -/

/-- [atomics.syn]: aliases of the form `atomic_X = atomic<T>` for standard
integral types, in synopsis order. -/
def fundamentalAliases : List (String × Fundamental) :=
  [ ("atomic_bool", .bool), ("atomic_char", .char), ("atomic_schar", .signedChar),
    ("atomic_uchar", .unsignedChar), ("atomic_short", .short), ("atomic_ushort", .unsignedShort),
    ("atomic_int", .int), ("atomic_uint", .unsignedInt), ("atomic_long", .long),
    ("atomic_ulong", .unsignedLong), ("atomic_llong", .longLong),
    ("atomic_ullong", .unsignedLongLong), ("atomic_char8_t", .char8T),
    ("atomic_char16_t", .char16T), ("atomic_char32_t", .char32T),
    ("atomic_wchar_t", .wcharT) ]

/-- Every alias in the list is spelled `atomic_` plus a name of its type. -/
example : fundamentalAliases.all (fun p => p.1 = "atomic_" ++ (match p.2 with
  | .bool => "bool" | .char => "char" | .signedChar => "schar" | .unsignedChar => "uchar"
  | .short => "short" | .unsignedShort => "ushort" | .int => "int" | .unsignedInt => "uint"
  | .long => "long" | .unsignedLong => "ulong" | .longLong => "llong"
  | .unsignedLongLong => "ullong" | .char8T => "char8_t" | .char16T => "char16_t"
  | .char32T => "char32_t" | .wcharT => "wchar_t" | _ => "")) := by decide

/-- The widths of the fixed-width integer types of [cstdint.syn] named in the
synopsis. -/
inductive FixedWidth where
  | w8 | w16 | w32 | w64
  deriving Repr, DecidableEq, Inhabited

/-- A fixed-width integer type of [cstdint.syn], by signedness and width. -/
structure FixedInt where
  signed : Bool
  width : FixedWidth
  deriving Repr, DecidableEq, Inhabited

/-- `intN_t` / `uintN_t`. -/
def FixedInt.name (t : FixedInt) : String :=
  (if t.signed then "int" else "uint") ++ (match t.width with
    | .w8 => "8" | .w16 => "16" | .w32 => "32" | .w64 => "64") ++ "_t"

/-- The corresponding alias `atomic_intN_t` / `atomic_uintN_t`. -/
def FixedInt.atomicName (t : FixedInt) : String := "atomic_" ++ t.name

#guard FixedInt.name ⟨true, .w8⟩ = "int8_t"
#guard FixedInt.atomicName ⟨false, .w64⟩ = "atomic_uint64_t"
#guard FixedInt.atomicName ⟨true, .w16⟩ = "atomic_int16_t"

/-- Which type names a translation environment declares ([cstdint.syn]
declares `intN_t` conditionally on the implementation). -/
def DeclEnv := String → Bool

/-- [atomics.alias]/1: `atomic_intN_t` and `atomic_uintN_t` are declared if and
only if `intN_t` and `uintN_t` are declared, respectively. -/
def intNAliasesConsistent (env : DeclEnv) : Prop :=
  ∀ t : FixedInt, env (FixedInt.atomicName t) ↔ env (FixedInt.name t)

/-- The fixed-width integer types named by the aliases. -/
def fixedInts : List FixedInt :=
  [ ⟨true, .w8⟩, ⟨true, .w16⟩, ⟨true, .w32⟩, ⟨true, .w64⟩,
    ⟨false, .w8⟩, ⟨false, .w16⟩, ⟨false, .w32⟩, ⟨false, .w64⟩ ]

/-- Decidable form of the rule, for checks. -/
def intNAliasesConsistentBool (env : DeclEnv) : Bool :=
  fixedInts.all (fun t => decide (env (FixedInt.atomicName t) ↔ env (FixedInt.name t)))

/-- Every fixed-width integer type is in the list. -/
theorem mem_fixedInts (t : FixedInt) : t ∈ fixedInts := by
  cases t with
  | mk s w => cases s <;> cases w <;> decide

/-- The decidable form implies the rule. -/
theorem intNAliasesConsistent_of_bool {env : DeclEnv} (h : intNAliasesConsistentBool env = true) :
    intNAliasesConsistent env := by
  intro t
  exact of_decide_eq_true (List.all_eq_true.mp h t (mem_fixedInts t))

/-- The rule implies the decidable form. -/
theorem intNAliasesConsistent_to_bool {env : DeclEnv} (h : intNAliasesConsistent env) :
    intNAliasesConsistentBool env = true := by
  rw [intNAliasesConsistentBool, List.all_eq_true]
  intro t _
  exact decide_eq_true (h t)

/-- If no fixed-width type is declared, no alias is. -/
theorem intNAliasesConsistent_of_none {env : DeclEnv} (h : ∀ t : FixedInt, env (FixedInt.name t) = false)
    (hc : intNAliasesConsistent env) (t : FixedInt) : env (FixedInt.atomicName t) = false := by
  have hc' := hc t
  cases h' : env (FixedInt.atomicName t) with
  | false => rfl
  | true =>
    rw [hc'] at h'
    rw [h t] at h'
    exact Bool.noConfusion h'

/-- Every declared alias has a declared underlying type, and conversely. -/
theorem intNAliasesConsistent_iff {env : DeclEnv} (hc : intNAliasesConsistent env)
    (t : FixedInt) : env (FixedInt.atomicName t) = true ↔ env (FixedInt.name t) = true :=
  ⟨fun h => (hc t).mp h, fun h => (hc t).mpr h⟩

/-- An environment that declares `int8_t`, `uint8_t` and `int32_t` only
satisfies the rule. -/
def exampleEnv : DeclEnv := fun n =>
  n ∈ ["int8_t", "uint8_t", "int32_t", "atomic_int8_t", "atomic_uint8_t", "atomic_int32_t"]

#guard intNAliasesConsistentBool exampleEnv
#guard exampleEnv "atomic_int8_t" && !exampleEnv "atomic_uint32_t"
example : exampleEnv "int32_t" = true :=
  (intNAliasesConsistent_iff (env := exampleEnv) (intNAliasesConsistent_of_bool (by decide)) ⟨true, .w32⟩).mp
    (by decide)

/-- An environment violating the rule: it declares `atomic_int8_t` but not
`int8_t`. -/
def badEnv : DeclEnv := fun n => n == "atomic_int8_t"

#guard !intNAliasesConsistentBool badEnv

/-- The remaining aliases of [atomics.syn]: the target types are declared in
[cstdint.syn] and [support.c.headers] (`ptrdiff_t`, `size_t`, ...). -/
def otherAliases : List (String × String) :=
  [ ("atomic_intptr_t", "intptr_t"), ("atomic_uintptr_t", "uintptr_t"),
    ("atomic_size_t", "size_t"), ("atomic_ptrdiff_t", "ptrdiff_t"),
    ("atomic_intmax_t", "intmax_t"), ("atomic_uintmax_t", "uintmax_t") ]

/-- The aliases whose targets are the least/fast integer types of [cstdint.syn]. -/
def leastFastAliases : List (String × String) :=
  (["8", "16", "32", "64"].flatMap (fun n =>
    [("atomic_int_least" ++ n ++ "_t", "int_least" ++ n ++ "_t"),
     ("atomic_uint_least" ++ n ++ "_t", "uint_least" ++ n ++ "_t")])) ++
  (["8", "16", "32", "64"].flatMap (fun n =>
    [("atomic_int_fast" ++ n ++ "_t", "int_fast" ++ n ++ "_t"),
     ("atomic_uint_fast" ++ n ++ "_t", "uint_fast" ++ n ++ "_t")]))

/-- Every alias is of the form `atomic_X` naming `atomic<X>`. -/
example : (otherAliases ++ leastFastAliases).all (fun p => p.1 = "atomic_" ++ p.2) := by decide

#guard fundamentalAliases.length = 16
#guard leastFastAliases.length = 16
#guard otherAliases.length = 6

/-- [atomics.alias]/2: `atomic_signed_lock_free` and `atomic_unsigned_lock_free`
name specializations of `atomic` whose template arguments are integral types,
respectively signed and unsigned, and whose `is_always_lock_free` property is
`true`. -/
structure LockFreeAliases (I : AtomicImpl) where
  /-- Template argument of `atomic_signed_lock_free`. -/
  signed : Fundamental
  /-- Template argument of `atomic_unsigned_lock_free`. -/
  unsigned : Fundamental
  signed_integral : signed.isIntegral = true
  unsigned_integral : unsigned.isIntegral = true
  signed_isSigned : signed.isSignedInteger = true
  unsigned_isUnsigned : unsigned.isUnsignedInteger = true
  /-- `atomic<signed>::is_always_lock_free` is `true`. -/
  signed_lockFree : I.atomicAlwaysLockFree signed = true
  /-- `atomic<unsigned>::is_always_lock_free` is `true`. -/
  unsigned_lockFree : I.atomicAlwaysLockFree unsigned = true
  /-- [atomics.alias]/2 (recommended): the implementation chooses the
  specializations for which atomic waiting and notifying ([atomics.wait]) are
  most efficient: a measure of that efficiency under which the chosen
  specializations are maximal among the always-lock-free integral ones. -/
  waitEfficiency : Fundamental → Nat
  mostEfficient : ∀ t, t.isIntegral = true → I.atomicAlwaysLockFree t = true →
    waitEfficiency t ≤ waitEfficiency signed ∧ waitEfficiency t ≤ waitEfficiency unsigned

/-- The chosen signed type is signed and integral. -/
theorem LockFreeAliases.signed_ok (I : AtomicImpl) (L : LockFreeAliases I) :
    L.signed.isIntegral = true ∧ L.signed.isSignedInteger = true := ⟨L.signed_integral, L.signed_isSigned⟩

/-- [atomics.lockfree]/1 and /4: the chosen signed specialization is always
lock-free (its macro, if it names a standard type, is 2), so operations on it
do not potentially block. -/
theorem LockFreeAliases.signed_lockFreeOf (I : AtomicImpl) (L : LockFreeAliases I)
    (h : (lockFreeMacroOf? L.signed).isSome) : I.lockFreeOf L.signed = .always := by
  have h' := (I.alwaysLockFree_iff_macro L.signed h).mp L.signed_lockFree
  unfold AtomicImpl.lockFreeOf
  rw [h']
  rfl

/-- Operations on the type of `atomic_signed_lock_free` do not potentially
block. -/
theorem LockFreeAliases.not_potentiallyBlocks (I : AtomicImpl) (L : LockFreeAliases I)
    (h : (lockFreeMacroOf? L.signed).isSome) : ¬ potentiallyBlocks (I.lockFreeOf L.signed) := by
  rw [L.signed_lockFreeOf I h]
  exact not_potentiallyBlocks_always

/-- If a macro has value 2, the corresponding `atomic` specialization is always
lock-free. -/
theorem AtomicImpl.alwaysLockFree_of_macro (I : AtomicImpl) (t : Fundamental)
    (h : (lockFreeMacroOf? t).map I.lockFree = some .always) : I.atomicAlwaysLockFree t = true :=
  (I.alwaysLockFree_iff_macro t (by rw [← Option.isSome_map, h]; rfl)).mpr h

/-- If a macro does not have value 2, the corresponding `atomic` specialization
is not always lock-free. -/
theorem AtomicImpl.not_alwaysLockFree_of_macro_ne (I : AtomicImpl) (t : Fundamental)
    (h : (lockFreeMacroOf? t).isSome) (hne : ((lockFreeMacroOf? t).map I.lockFree) ≠ some .always) :
    I.atomicAlwaysLockFree t = false := by
  cases h' : I.atomicAlwaysLockFree t with
  | false => rfl
  | true => exact absurd ((I.alwaysLockFree_iff_macro t h).mp h') hne

end CppStd.Threads.Part02

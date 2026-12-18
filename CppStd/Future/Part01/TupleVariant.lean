import CppStd.Future.Part01.Deprecation
import CppStd.Lex.Charset

/-!
# [depr.tuple], [depr.variant], [depr.vector.bool.swap]
-/

namespace CppStd.Future.Part01

/-! ## [depr.tuple] Tuple -/

/- The headers in which the deprecated tuple templates are available
([depr.tuple]/3, /6): in addition to `<tuple>`, the headers `<array>`,
`<ranges>` and `<utility>`. -/
def tupleDeprecatedHeaders : List String := ["tuple", "array", "ranges", "utility"]
#guard tupleDeprecatedHeaders.length = 4

/-- [depr.tuple]/1: the additions to `<tuple>`. -/
def tupleSynopsis : List String :=
  ["tuple_size<volatile T>", "tuple_size<const volatile T>",
   "tuple_element<I, volatile T>", "tuple_element<I, const volatile T>"]
#guard tupleSynopsis.length = 4

/-- Access contexts for the well-formedness of an expression ([depr.tuple]/3):
the check is performed as if in a context unrelated to `TS` and `T`, and
only the validity of the immediate context is considered. -/
inductive AccessContext where
  /-- A context related to `TS` and `T` (e.g. a friend or member). -/
  | related
  /-- A context unrelated to `TS` and `T`. -/
  | unrelated
  deriving Repr, DecidableEq, Inhabited

/-- Whether an expression is well-formed, depending on the access context
and on whether non-immediate context is considered. -/
def WellFormedness (α : Type) := AccessContext → Bool → Option α

/-- `TS::value` of the cv-unqualified `T`: `some n` when `TS::value` is
well-formed in that context, `none` otherwise. -/
structure TupleSizeFacts where
  /-- Value of `TS::value`, in a context and with `considerImmediateOnly`. -/
  value? : WellFormedness Nat

variable (TS : TupleSizeFacts)

/-- The result of a trait as [depr.tuple]/3 describes it: a base
characteristic `integral_constant<size_t, n>`, or no member `value`. -/
inductive TraitValue where
  /-- Base characteristic `integral_constant<size_t, n>`. -/
  | integralConstant (n : Nat)
  /-- No member `value`. -/
  | noMember
  deriving Repr, DecidableEq, Inhabited

/-- [depr.tuple]/2–3: specializations of `tuple_size<volatile T>` and
`tuple_size<const volatile T>` for `T` with cv-unqualified type `T`: if
`TS::value` is well-formed when treated as an unevaluated operand (access
checked as if in an unrelated context, immediate context only), they meet the
TransformationTrait requirements with base characteristic
`integral_constant<size_t, TS::value>`; otherwise they have no member
`value`. -/
def tupleSizeVolatileResult (TS : TupleSizeFacts) : TraitValue :=
  match TS.value? .unrelated true with
  | some n => .integralConstant n
  | none => .noMember

/-- `tuple_size<const volatile T>` is specified in the same sentence and
has the same result. -/
def tupleSizeConstVolatileResult (TS : TupleSizeFacts) : TraitValue :=
  match TS.value? .unrelated true with
  | some n => .integralConstant n
  | none => .noMember

/-- Both specializations agree. -/
theorem tupleSizeVolatileResult_both (TS : TupleSizeFacts) :
    tupleSizeVolatileResult TS = tupleSizeConstVolatileResult TS := by
  cases h : TS.value? .unrelated true <;> rfl

/-- If the expression is well-formed in the unrelated, immediate-only
context, the result is the base characteristic with that value. -/
theorem tupleSizeVolatileResult_wellFormed (TS : TupleSizeFacts) (n : Nat)
    (h : TS.value? .unrelated true = some n) :
    tupleSizeVolatileResult TS = .integralConstant n := by
  simp only [tupleSizeVolatileResult, h]

/-- If it is not, there is no member `value`. -/
theorem tupleSizeVolatileResult_illFormed (TS : TupleSizeFacts)
    (h : TS.value? .unrelated true = none) :
    tupleSizeVolatileResult TS = .noMember := by
  simp only [tupleSizeVolatileResult, h]

/-- Only the unrelated context and the immediate context matter: two
`TupleSizeFacts` that agree there give the same result. -/
theorem tupleSizeVolatileResult_congr (TS TS' : TupleSizeFacts)
    (h : TS.value? .unrelated true = TS'.value? .unrelated true) :
    tupleSizeVolatileResult TS = tupleSizeVolatileResult TS' := by
  simp only [tupleSizeVolatileResult, h]

/-- [depr.tuple]/5: specializations of `tuple_element<I, volatile T>` and
`tuple_element<I, const volatile T>` name `volatile TE` and
`const volatile TE`, where `TE` is `tuple_element_t<I, T>` of the
cv-unqualified type `T`. -/
def tupleElementVolatile (te : QualType) : QualType := te.addCV .v

/-- The second specialization. -/
def tupleElementConstVolatile (te : QualType) : QualType := te.addCV .cv

/-- Example: `tuple_element_t<0, volatile tuple<int>>` is `volatile int`. -/
example : tupleElementVolatile (.mk .none (.fundamental .int)) = .mk .v (.fundamental .int) := rfl
/- `tuple_element_t<1, const volatile tuple<int, char>>` is `const volatile char`. -/
example : tupleElementConstVolatile (.mk .none (.fundamental .char)) = .mk .cv (.fundamental .char) := rfl
/- A cv-qualified `TE` keeps its qualifiers: `volatile const int` is `const volatile int`. -/
example : tupleElementVolatile (.mk .c (.fundamental .int)) = .mk .cv (.fundamental .int) := rfl
/- Adding `const volatile` twice changes nothing. -/
example : tupleElementConstVolatile (.mk .cv (.fundamental .int)) = .mk .cv (.fundamental .int) := rfl

/-- `volatile TE` is `cv(TE) ∪ {volatile}`. -/
theorem tupleElementVolatile_cv (te : QualType) : (tupleElementVolatile te).cv = CV.union te.cv .v := rfl

theorem tupleElementConstVolatile_cv (te : QualType) : (tupleElementConstVolatile te).cv = .cv := by
  simp only [tupleElementConstVolatile, QualType.addCV]
  cases te.cv with
  | mk c v => cases c <;> cases v <;> rfl

/-! ## [depr.variant] Variant -/

/-- [depr.variant]/1: the additions to `<variant>`. -/
def variantSynopsis : List String :=
  ["variant_size<volatile T>", "variant_size<const volatile T>",
   "variant_alternative<I, volatile T>", "variant_alternative<I, const volatile T>"]
#guard variantSynopsis.length = 4

/-- [depr.variant]/2: specializations of `variant_size<volatile T>` and
`variant_size<const volatile T>` meet the UnaryTypeTrait requirements with a
base characteristic of `integral_constant<size_t, VS::value>`, where `VS` is
`variant_size<T>` of the cv-unqualified type `T`. -/
def variantSizeVolatileResult (vs : Nat) : TraitValue := .integralConstant vs

#guard variantSizeVolatileResult 3 = .integralConstant 3

/-- `variant_size<const volatile T>` has the same base characteristic. -/
theorem variantSizeVolatileResult_both (vs : Nat) :
    variantSizeVolatileResult vs = .integralConstant vs := rfl

/-- [depr.variant]/3: specializations of `variant_alternative<I, volatile T>`
and `variant_alternative<I, const volatile T>` name `volatile VA::type` and
`const volatile VA::type`. -/
def variantAlternativeVolatile (va : QualType) : QualType := va.addCV .v
def variantAlternativeConstVolatile (va : QualType) : QualType := va.addCV .cv

example : variantAlternativeVolatile (.mk .none (.fundamental .double)) = .mk .v (.fundamental .double) := rfl
example : variantAlternativeConstVolatile (.mk .v (.fundamental .double)) = .mk .cv (.fundamental .double) := rfl

/-- The variant templates behave exactly like the tuple ones on the same
underlying type. -/
theorem variantAlternative_eq_tupleElement (te : QualType) :
    variantAlternativeVolatile te = tupleElementVolatile te ∧
    variantAlternativeConstVolatile te = tupleElementConstVolatile te := ⟨rfl, rfl⟩

/-! ## [depr.vector.bool.swap] Deprecated `vector<bool, Allocator>` swap -/

/-- [depr.vector.bool.swap]/1: the static member declared in addition to the
members of [vector.bool]. -/
def vectorBoolSwapSig : String := "static constexpr void swap(reference x, reference y) noexcept"
#guard vectorBoolSwapSig = "static constexpr void swap(reference x, reference y) noexcept"

/-- The abstract state of a `vector<bool>`: a length and a bit per index. -/
structure VectorBool where
  /-- Number of elements. -/
  length : Nat
  /-- The value of each element. -/
  bits : Nat → Bool

/-- The value denoted by a `reference` into the vector. -/
def VectorBool.get (v : VectorBool) (i : Nat) : Bool := v.bits i

/-- [depr.vector.bool.swap]/2 Effects: exchanges the values denoted by `x`
and `y` as if by `bool b = x; x = y; y = b;`. -/
def VectorBool.swap (v : VectorBool) (x y : Nat) : VectorBool :=
  { length := v.length,
    bits := fun k => if k = x then v.bits y else if k = y then v.bits x else v.bits k }

/-- The three-step sequence of the Effects clause on the abstract state. -/
def VectorBool.swapBySequence (v : VectorBool) (x y : Nat) : VectorBool :=
  let b := v.bits x
  let v1 := { v with bits := fun k => if k = x then v.bits y else v.bits k }
  let v2 := { v1 with bits := fun k => if k = y then b else v1.bits k }
  v2

/-- The exchange is as specified: `x` denotes the old `y`, `y` the old `x`. -/
theorem VectorBool.swap_get (v : VectorBool) (x y : Nat) :
    (v.swap x y).get x = v.get y ∧ (v.swap x y).get y = v.get x := by
  simp only [VectorBool.swap, VectorBool.get]
  constructor
  · by_cases h : x = y
    · subst h; simp
    · simp
  · by_cases h : y = x
    · subst h; simp
    · split
      · next h' => exact absurd h' h
      · simp

/-- Other elements are unchanged. -/
theorem VectorBool.swap_other (v : VectorBool) (x y k : Nat) (hkx : k ≠ x) (hky : k ≠ y) :
    (v.swap x y).get k = v.get k := by
  simp only [VectorBool.swap, VectorBool.get, hkx, hky, ite_false]

/-- The length is unchanged. -/
theorem VectorBool.swap_length (v : VectorBool) (x y : Nat) : (v.swap x y).length = v.length := rfl

/-- Two vectors with the same length and the same elements are equal. -/
theorem VectorBool.ext (a b : VectorBool) (hl : a.length = b.length) (hf : ∀ k, a.bits k = b.bits k) :
    a = b := by
  cases a; cases b
  simp only [VectorBool.mk.injEq]
  exact ⟨hl, funext hf⟩

/-- The member is equivalent to the statement `bool b = x; x = y; y = b;`. -/
theorem VectorBool.swap_eq_sequence (v : VectorBool) (x y : Nat) :
    v.swap x y = v.swapBySequence x y := by
  cases v with
  | mk n bits =>
      simp only [VectorBool.swap, VectorBool.swapBySequence]
      congr 1
      funext k
      split <;> split <;> rename_i h1 h2 <;> (try subst h1) <;> (try subst h2) <;> simp

/-- Swapping is an involution. -/
theorem VectorBool.swap_swap (v : VectorBool) (x y : Nat) : (v.swap x y).swap x y = v := by
  refine VectorBool.ext _ _ rfl ?_
  intro k
  show ((v.swap x y).swap x y).get k = v.get k
  by_cases hkx : k = x
  · rw [hkx, (swap_get (v.swap x y) x y).1]; exact (swap_get v x y).2
  · by_cases hky : k = y
    · rw [hky, (swap_get (v.swap x y) x y).2]; exact (swap_get v x y).1
    · rw [swap_other _ _ _ _ hkx hky, swap_other _ _ _ _ hkx hky]

/-- Swapping an element with itself changes nothing. -/
theorem VectorBool.swap_self (v : VectorBool) (x : Nat) : v.swap x x = v := by
  refine VectorBool.ext _ _ rfl ?_
  intro k
  show (v.swap x x).get k = v.get k
  by_cases hkx : k = x
  · rw [hkx, (swap_get v x x).1]
  · rw [swap_other _ _ _ _ hkx hkx]

/-- Example: swapping two elements of `[true, false, true]`. -/
def exampleVec : VectorBool := ⟨3, fun k => k != 1⟩
#guard (exampleVec.swap 0 1).get 0 = false
#guard (exampleVec.swap 0 1).get 1 = true
#guard (exampleVec.swap 0 1).get 2 = true

end CppStd.Future.Part01

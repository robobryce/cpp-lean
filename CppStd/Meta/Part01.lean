import CppStd.Core

/-!
# [meta] Metaprogramming library — [meta.general] and [intseq]

Draft `source/meta.tex`, lines 1–112: the library summary table of the
clause and compile-time integer sequences (`integer_sequence`,
`make_integer_sequence`, and the structured binding support for
`integer_sequence`).

A specialization `integer_sequence<T, I...>` is modelled by its template
arguments: the type `T` and the list of values `I...`. Everything the draft
states about it is a compile-time property, so the specifications below are
total functions on that model together with the *Mandates* requirements whose
violation makes the program ill-formed.
-/

namespace CppStd.Meta.Part01

/-! ## [meta.general] -/

/-- [meta.general]/1, Table [tab:meta.summary]: the headers named in the
third column of the summary table. -/
inductive Header where
  | utility | typeTraits | meta_ | ratio
  deriving Repr, DecidableEq, Inhabited

/-- [meta.general]/1, Table [tab:meta.summary]: the header name as written
between angle brackets. -/
def Header.name : Header → String
  | .utility => "utility" | .typeTraits => "type_traits"
  | .meta_ => "meta" | .ratio => "ratio"

/-- [meta.general]/1: one row of Table [tab:meta.summary] (subclause label,
its title, the header that provides the facilities). -/
structure SummaryRow where
  subclause : String
  title : String
  header : Header
  deriving Repr, DecidableEq, Inhabited

/-- [meta.general]/1, Table [tab:meta.summary] "Metaprogramming library
summary": the facilities this Clause describes, row for row. -/
def summary : List SummaryRow :=
  [ ⟨"intseq", "Integer sequences", .utility⟩,
    ⟨"type.traits", "Type traits", .typeTraits⟩,
    ⟨"meta.reflection", "Reflection", .meta_⟩,
    ⟨"ratio", "Rational arithmetic", .ratio⟩ ]

/-- [meta.general]/1, Table [tab:meta.summary]: the header that provides the
facilities of a subclause of this Clause, if the table lists it. -/
def headerOf (label : String) : Option Header :=
  (summary.find? (·.subclause == label)).map (·.header)

#guard summary.length == 4
#guard headerOf "intseq" == some .utility
#guard headerOf "type.traits" == some .typeTraits
#guard headerOf "meta.reflection" == some .meta_
#guard headerOf "ratio" == some .ratio
#guard (summary.map (·.header.name)) == ["utility", "type_traits", "meta", "ratio"]

/-- [meta.general]/1, Table [tab:meta.summary]: no subclause is listed
twice, so `headerOf` is determined by the table. -/
theorem summary_subclauses_nodup : (summary.map (·.subclause)).Nodup := by decide

/-- [meta.general]/1, Table [tab:meta.summary]: each row names a different
header. -/
theorem summary_headers_nodup : (summary.map (·.header)).Nodup := by decide

/-! ## Vocabulary owned by other subclauses -/

/-- [support.types.layout]/3: `size_t` is an implementation-defined unsigned
integer type. The choice is a parameter of everything below that mentions
`size_t`. -/
structure LibImpl where
  /-- The type `size_t` denotes. -/
  sizeT : Fundamental
  /-- [support.types.layout]/3: it is an unsigned integer type. -/
  sizeT_unsigned : sizeT.isUnsignedInteger = true

/-- [basic.fundamental]/11: "integer type" is a synonym for "integral type":
`bool`, the character types, the signed and unsigned integer types, and
cv-qualified versions thereof. Returns the underlying fundamental type of an
integer type, ignoring cv-qualification. -/
def integerTypeOf? : QualType → Option Fundamental
  | .mk _ (.fundamental f) => if f.isIntegral then some f else none
  | .mk _ _ => none

/-- [basic.fundamental]/11: whether a (possibly cv-qualified) type is an
integer type. -/
def isIntegerType (T : QualType) : Bool := (integerTypeOf? T).isSome

/-- [basic.fundamental]/11: `isIntegerType` agrees with the shared
`CppType.isIntegral` on the unqualified type. -/
theorem isIntegerType_eq (T : QualType) : isIntegerType T = T.ty.isIntegral := by
  cases T with
  | mk c t =>
    cases t <;> simp [isIntegerType, integerTypeOf?, QualType.ty, CppType.isIntegral]
    split <;> simp_all

/-- [basic.fundamental]/11: cv-qualification does not affect being an integer
type. -/
theorem integerTypeOf?_addCV (T : QualType) (c : CV) :
    integerTypeOf? (T.addCV c) = integerTypeOf? T := by
  cases T with
  | mk c' t => cases t <;> rfl

/-- [meta.help]: a specialization `integral_constant<T, v>`, given by its
`value_type` and its `value`. -/
structure IntegralConstant where
  type : QualType
  value : Int

/-- [structure.specifications]/3 and [dcl.constexpr], [except.spec]: the
parts of a function declaration that the synopses of this unit state. -/
structure FunctionSig where
  /-- Declared return type. -/
  returnType : QualType
  /-- Declared `static` (a static member function). -/
  isStatic : Bool
  /-- Declared `constexpr`. -/
  isConstexpr : Bool
  /-- Declared `noexcept`: the function does not exit via an exception. -/
  isNoexcept : Bool

/-! ## [intseq.intseq] Class template `integer_sequence` -/

/-- [intseq.intseq] synopsis: a specialization `integer_sequence<T, I...>`,
identified by its template arguments — the type `T` and the constant template
argument pack `I...` ([intseq.general]/1: "a class template that can represent
an integer sequence"). -/
structure IntegerSequence where
  /-- The template argument for `class T`. -/
  T : QualType
  /-- The template arguments for the pack `T... I`, in order. -/
  I : List Int

namespace IntegerSequence

/-- Two specializations are the same type exactly when their template
arguments are the same ([temp.type]); here that is structure equality. -/
theorem ext_iff' (s t : IntegerSequence) : s = t ↔ s.T = t.T ∧ s.I = t.I := by
  cases s; cases t; simp

/-- [intseq.intseq] synopsis: `using value_type = T;`. -/
def valueType (s : IntegerSequence) : QualType := s.T

/-- [intseq.intseq] synopsis: `size()` returns `sizeof...(I)`, the number of
elements of the pack ([expr.sizeof]). -/
def size (s : IntegerSequence) : Nat := s.I.length

/-- [intseq.intseq] synopsis: the declaration
`static constexpr size_t size() noexcept`. -/
def sizeSig (L : LibImpl) : FunctionSig :=
  { returnType := QualType.unqual L.sizeT
    isStatic := true, isConstexpr := true, isNoexcept := true }

/-- [intseq.intseq]/1 *Mandates*: `T` is an integer type. If not met the
program is ill-formed ([structure.specifications]/3). -/
def mandates (s : IntegerSequence) : Requirement :=
  { holds := isIntegerType s.T = true, onViolation := .illFormed }

instance (s : IntegerSequence) : Decidable s.mandates.holds :=
  inferInstanceAs (Decidable (_ = _))

/-- [intseq.intseq]/1: status of a program that names the specialization. -/
def conformance (s : IntegerSequence) : Conformance :=
  if s.mandates.holds then .wellFormed else s.mandates.onViolation

/-- [intseq.intseq]/1: the specialization is well-formed exactly when `T` is
an integral type. -/
theorem conformance_wellFormed_iff (s : IntegerSequence) :
    s.conformance = .wellFormed ↔ s.T.ty.isIntegral = true := by
  have e := isIntegerType_eq s.T
  by_cases h : isIntegerType s.T = true <;> simp_all [conformance, mandates]

/-- [intseq.intseq]/1 with [temp.arg.nontype]: a valid specialization. `T` is
an integer type, and each template argument for `T... I` is a converted
constant expression of type `T`, hence a value representable in `T` (a
narrowing conversion is not permitted). -/
def Valid (Impl : Implementation) (s : IntegerSequence) : Prop :=
  ∃ f, integerTypeOf? s.T = some f ∧ ∀ v ∈ s.I, Impl.representable f v

/-- [intseq.intseq]/1: a valid specialization satisfies the *Mandates*. -/
theorem Valid.mandates {Impl : Implementation} {s : IntegerSequence}
    (h : s.Valid Impl) : s.mandates.holds := by
  obtain ⟨f, hf, _⟩ := h
  simp [IntegerSequence.mandates, isIntegerType, hf]

end IntegerSequence

/-! ## [intseq.general] -/

/-- [intseq.general]/1, first sentence: every finite sequence of values of an
integer type is represented by a (valid) specialization of
`integer_sequence`, and by exactly one for a given `T`. -/
theorem represents (Impl : Implementation) (T : QualType) (f : Fundamental)
    (hT : integerTypeOf? T = some f) (vs : List Int)
    (hvs : ∀ v ∈ vs, Impl.representable f v) :
    ∃ s : IntegerSequence, s.Valid Impl ∧ s.T = T ∧ s.I = vs ∧
      ∀ s' : IntegerSequence, s'.T = T → s'.I = vs → s' = s :=
  ⟨⟨T, vs⟩, ⟨f, hT, hvs⟩, rfl, rfl, fun s' h₁ h₂ => by cases s'; simp_all⟩

/-- [intseq.general]/1, second sentence: the type of a function argument, as
far as deduction against a parameter of type `integer_sequence<T, I...>` is
concerned ([temp.deduct.type]): either a specialization of
`integer_sequence` or some other type. -/
inductive ArgType where
  | integerSequence (s : IntegerSequence)
  | other (t : QualType)

/-- [intseq.general]/1: deduction of `T` and of the template parameter pack
`I...` from a function argument whose parameter type is
`integer_sequence<T, I...>` ([temp.deduct.type]: the form
`TT<T, i...>`). Deduction succeeds exactly for specializations of
`integer_sequence`. -/
def deduce : ArgType → Option (QualType × List Int)
  | .integerSequence s => some (s.T, s.I)
  | .other _ => none

/-- [intseq.general]/1: the pack "defining the sequence can be deduced" — the
deduced arguments are the ones the specialization was formed from. -/
theorem deduce_integerSequence (T : QualType) (I : List Int) :
    deduce (.integerSequence ⟨T, I⟩) = some (T, I) := rfl

/-- [intseq.general]/1: deduction loses nothing: the deduced arguments
determine the argument type. -/
theorem deduce_injective {a b : ArgType} {r : QualType × List Int}
    (ha : deduce a = some r) (hb : deduce b = some r) : a = b := by
  cases a <;> cases b <;> simp [deduce] at ha hb
  rename_i s t
  cases s; cases t; cases r; simp_all

/-- [intseq.general]/1: the deduced pack "used in a pack expansion"
([temp.variadic]): the pattern `f(I)...` instantiated once per element, in
order. -/
def expand {β : Type} (f : Int → β) (s : IntegerSequence) : List β := s.I.map f

/-- [intseq.general]/1 with [temp.variadic]: a pack expansion produces one
element per element of the pack, i.e. `size()` of them. -/
theorem length_expand {β : Type} (f : Int → β) (s : IntegerSequence) :
    (expand f s).length = s.size := by
  simp [expand, IntegerSequence.size]

/-! ## [intseq.make] Alias template `make_integer_sequence` -/

/-- [intseq.make]/2: the list `0, 1, …, n - 1`. -/
def iota (n : Nat) : List Int := (List.range n).map Int.ofNat

/-- [intseq.make]/1 *Mandates*: `N ≥ 0`. -/
def makeMandates (N : Int) : Requirement :=
  { holds := 0 ≤ N, onViolation := .illFormed }

instance (N : Int) : Decidable (makeMandates N).holds :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- [intseq.make]/2: the type `make_integer_sequence<T, N>` is an alias for
`integer_sequence<T, 0, 1, …, N - 1>`. (Meaningful when the *Mandates* of
/1 hold; see `makeConformance`.) -/
def makeIntegerSequence (T : QualType) (N : Int) : IntegerSequence :=
  ⟨T, iota N.toNat⟩

/-- [intseq.make]/1 and [intseq.intseq]/1: status of a program that names
`make_integer_sequence<T, N>`: ill-formed if `N < 0`, and otherwise that of
the specialization of `integer_sequence` it denotes. -/
def makeConformance (T : QualType) (N : Int) : Conformance :=
  if (makeMandates N).holds then (makeIntegerSequence T N).conformance
  else (makeMandates N).onViolation

/-- [intseq.make]/1: a negative `N` makes the program ill-formed. -/
theorem makeConformance_neg (T : QualType) {N : Int} (h : N < 0) :
    makeConformance T N = .illFormed := by
  have : ¬ (0 ≤ N) := by omega
  simp [makeConformance, makeMandates, this]

/-- [intseq.make]/1, [intseq.intseq]/1: `make_integer_sequence<T, N>` is
well-formed exactly when `N ≥ 0` and `T` is an integral type. -/
theorem makeConformance_wellFormed_iff (T : QualType) (N : Int) :
    makeConformance T N = .wellFormed ↔ 0 ≤ N ∧ T.ty.isIntegral = true := by
  unfold makeConformance
  by_cases h : 0 ≤ N
  · simp [makeMandates, h, IntegerSequence.conformance_wellFormed_iff, makeIntegerSequence]
  · simp [makeMandates, h]

/-- [intseq.make]/2: the alias denotes a specialization of
`integer_sequence` whose first template argument is `T`. -/
theorem makeIntegerSequence_T (T : QualType) (N : Int) :
    (makeIntegerSequence T N).T = T := rfl

/-- [intseq.make]/2: "a specialization of `integer_sequence` with `N`
constant template arguments". -/
theorem makeIntegerSequence_size (T : QualType) {N : Int} (h : 0 ≤ N) :
    ((makeIntegerSequence T N).size : Int) = N := by
  simp [makeIntegerSequence, IntegerSequence.size, iota]
  omega

/-- [intseq.make]/2: the `i`-th template argument of
`integer_sequence<T, 0, 1, …, N - 1>` is `i`. -/
theorem makeIntegerSequence_getElem? (T : QualType) (N : Int) (i : Nat)
    (h : (i : Int) < N) : (makeIntegerSequence T N).I[i]? = some (i : Int) := by
  have : i < N.toNat := by omega
  simp [makeIntegerSequence, iota, this]

/-- [intseq.make]/2: `integer_sequence<T, 0, 1, …, N - 1>` is the only
specialization for `T` with `N` arguments whose `i`-th argument is `i`. -/
theorem makeIntegerSequence_unique (s : IntegerSequence) (N : Int)
    (hsize : s.size = N.toNat)
    (helem : ∀ i : Nat, i < s.size → s.I[i]? = some (i : Int)) :
    s = makeIntegerSequence s.T N := by
  cases s with
  | mk T I =>
    simp only [makeIntegerSequence, IntegerSequence.mk.injEq, true_and]
    simp only [IntegerSequence.size] at hsize helem
    apply List.ext_getElem?
    intro i
    by_cases hi : i < I.length
    · rw [helem i hi]
      have : i < N.toNat := by omega
      simp [iota, this]
    · have h2 : ¬ i < N.toNat := by omega
      simp [iota, hi, h2]

/-- [intseq.make]/2 note: `make_integer_sequence<int, 0>` is an alias for the
type `integer_sequence<int>` (for any `T`: the empty sequence). -/
theorem makeIntegerSequence_zero (T : QualType) :
    makeIntegerSequence T 0 = ⟨T, []⟩ := rfl

/-- [basic.fundamental]/1–2: the values representable in an integral type
form an interval containing 0, so every value in `[0, N)` is representable
when `N` is. -/
theorem representable_of_lt (Impl : Implementation) (f : Fundamental) {N v : Int}
    (hN : Impl.representable f N) (h0 : 0 ≤ v) (hv : v < N) :
    Impl.representable f v := by
  unfold Implementation.representable at *
  by_cases hb : f = .bool
  · rw [if_pos hb] at hN ⊢; omega
  · rw [if_neg hb] at hN ⊢
    by_cases hs : Impl.isSigned f = true
    · rw [if_pos hs] at hN ⊢
      generalize (2 : Int) ^ (Impl.width f - 1) = p at hN ⊢
      omega
    · rw [if_neg hs] at hN ⊢
      generalize (2 : Int) ^ (Impl.width f) = p at hN ⊢
      omega

/-- [intseq.make]/2 with [temp.arg.nontype]: when `T` is an integer type and
`N` (a constant template argument of type `T`) is a non-negative value of
`T`, the arguments `0, 1, …, N - 1` are all values of `T`, so the alias
denotes a valid specialization. -/
theorem makeIntegerSequence_valid (Impl : Implementation) (T : QualType)
    (f : Fundamental) (hT : integerTypeOf? T = some f) {N : Int}
    (hN : Impl.representable f N) :
    (makeIntegerSequence T N).Valid Impl := by
  refine ⟨f, hT, ?_⟩
  intro v hv
  simp only [makeIntegerSequence, iota, List.mem_map, List.mem_range] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  exact representable_of_lt Impl f hN (by simp) (by simp; omega)

/-- [intseq.general]/1 note: `index_sequence<I...>` is
`integer_sequence<size_t, I...>`, the common case of an integer sequence of
type `size_t` ([utility.syn]). -/
def indexSequence (L : LibImpl) (I : List Nat) : IntegerSequence :=
  ⟨QualType.unqual L.sizeT, I.map Int.ofNat⟩

/-- [intseq.general]/1 note, [intseq.intseq]/1: every `index_sequence`
satisfies the *Mandates* of `integer_sequence`, because `size_t` is an
unsigned integer type. -/
theorem indexSequence_mandates (L : LibImpl) (I : List Nat) :
    (indexSequence L I).mandates.holds := by
  have h := L.sizeT_unsigned
  simp [IntegerSequence.mandates, indexSequence, isIntegerType, integerTypeOf?,
    QualType.unqual, Fundamental.isIntegral, h]

/-! ## [intseq.binding] Structured binding support -/

/-- [intseq.binding] synopsis:
`tuple_size<integer_sequence<T, Values...>>` is derived from
`integral_constant<size_t, sizeof...(Values)>`. -/
def tupleSize (L : LibImpl) (s : IntegerSequence) : IntegralConstant :=
  ⟨QualType.unqual L.sizeT, s.I.length⟩

/-- [intseq.binding] synopsis: `tuple_size<…>::value` equals `size()` of the
specialization. -/
theorem tupleSize_value (L : LibImpl) (s : IntegerSequence) :
    (tupleSize L s).value = s.size := rfl

/-- [intseq.binding] synopsis: the type of `tuple_size<…>::value` is the
return type of `size()`, namely `size_t`. -/
theorem tupleSize_type (L : LibImpl) (s : IntegerSequence) :
    (tupleSize L s).type = (IntegerSequence.sizeSig L).returnType := rfl

/-- [intseq.binding]/1 and /2 *Mandates* (stated identically for
`tuple_element` and for `get`): `I < sizeof...(Values)`. -/
def indexMandates (I : Nat) (s : IntegerSequence) : Requirement :=
  { holds := I < s.size, onViolation := .illFormed }

instance (I : Nat) (s : IntegerSequence) : Decidable (indexMandates I s).holds :=
  inferInstanceAs (Decidable (_ < _))

/-- [intseq.binding] synopsis and /1: the member `type` of
`tuple_element<I, integer_sequence<T, Values...>>` (`isConst = false`) and of
`tuple_element<I, const integer_sequence<T, Values...>>` (`isConst = true`).
Both are `T`; `Except.error` carries the consequence of violating the
*Mandates* `I < sizeof...(Values)`. -/
def tupleElement (I : Nat) (isConst : Bool) (s : IntegerSequence) :
    Except Conformance QualType :=
  match isConst with
  | false => if (indexMandates I s).holds then .ok s.T else .error (indexMandates I s).onViolation
  | true => if (indexMandates I s).holds then .ok s.T else .error (indexMandates I s).onViolation

/-- [intseq.binding] synopsis: within bounds, `tuple_element<I, S>::type` is
`T`, for `S` const-qualified or not — in particular the const partial
specialization does *not* yield `const T`. -/
theorem tupleElement_eq (I : Nat) (c : Bool) (s : IntegerSequence) (h : I < s.size) :
    tupleElement I c s = .ok s.T := by
  cases c <;> simp [tupleElement, indexMandates, h]

/-- [intseq.binding]/1: out of bounds, the program is ill-formed. -/
theorem tupleElement_out_of_range (I : Nat) (c : Bool) (s : IntegerSequence)
    (h : s.size ≤ I) : tupleElement I c s = .error .illFormed := by
  have : ¬ I < s.size := by omega
  cases c <;> simp [tupleElement, indexMandates, this]

/-- [intseq.binding] synopsis: the two partial specializations agree. -/
theorem tupleElement_const (I : Nat) (s : IntegerSequence) :
    tupleElement I true s = tupleElement I false s := rfl

/-- [intseq.binding] synopsis: the element type does not depend on the
index, and is the `value_type` of the specialization. -/
theorem tupleElement_valueType (I : Nat) (c : Bool) (s : IntegerSequence) (T : QualType)
    (h : tupleElement I c s = .ok T) : T = s.valueType := by
  cases c <;> simp only [tupleElement] at h <;> split at h <;> simp_all [IntegerSequence.valueType]

/-- [intseq.binding] synopsis: the declaration
`template<size_t I, class T, T... Values>
 constexpr T get(integer_sequence<T, Values...>) noexcept;`. -/
def getSig (s : IntegerSequence) : FunctionSig :=
  { returnType := s.T, isStatic := false, isConstexpr := true, isNoexcept := true }

/-- [intseq.binding]/2 *Mandates* and /3 *Returns*: `get<I>(s)` returns
`Values...[I]`, the `I`-th element of the pack ([expr.prim.pack.index]);
`Except.error` carries the consequence of violating
`I < sizeof...(Values)`. -/
def get (I : Nat) (s : IntegerSequence) : Except Conformance Int :=
  match s.I[I]? with
  | some v => .ok v
  | none => .error (indexMandates I s).onViolation

/-- [intseq.binding]/2: `get<I>` is well-formed exactly when the *Mandates*
hold. -/
theorem get_ok_iff (I : Nat) (s : IntegerSequence) :
    (∃ v, get I s = .ok v) ↔ (indexMandates I s).holds := by
  simp only [get, indexMandates, IntegerSequence.size]
  by_cases h : I < s.I.length
  · simp [h]
  · simp [h]

/-- [intseq.binding]/2: out of bounds, the program is ill-formed. -/
theorem get_out_of_range (I : Nat) (s : IntegerSequence) (h : s.size ≤ I) :
    get I s = .error .illFormed := by
  have : s.I.length ≤ I := h
  simp [get, indexMandates, this]

/-- [intseq.binding]/3 *Returns*: within bounds the result is the `I`-th
element of the pack. -/
theorem get_eq (I : Nat) (s : IntegerSequence) (h : I < s.I.length) :
    get I s = .ok s.I[I] := by
  simp [get, h]

/-- [intseq.binding]/3 with [temp.arg.nontype]: the value returned by `get`
on a valid specialization is a value of the declared return type `T`. -/
theorem get_representable (Impl : Implementation) (I : Nat) (s : IntegerSequence)
    (f : Fundamental) (hf : integerTypeOf? s.T = some f) (hs : s.Valid Impl)
    (v : Int) (h : get I s = .ok v) : Impl.representable f v := by
  obtain ⟨f', hf', hall⟩ := hs
  have : f' = f := by rw [hf] at hf'; exact (Option.some.inj hf').symm
  subst this
  apply hall
  unfold get at h
  split at h
  · rename_i w hw
    cases h
    exact List.mem_of_getElem? hw
  · cases h

/-- [intseq.binding] synopsis: the declared return type of `get<I>` is
`tuple_element<I, integer_sequence<T, Values...>>::type`, as the
tuple-like protocol of [dcl.struct.bind] requires. -/
theorem getSig_returnType (I : Nat) (c : Bool) (s : IntegerSequence) (h : I < s.size) :
    tupleElement I c s = .ok (getSig s).returnType :=
  tupleElement_eq I c s h

/-- [intseq.binding]/3 and [intseq.make]/2: `get<I>` of
`make_integer_sequence<T, N>` is `I`. -/
theorem get_makeIntegerSequence (T : QualType) (N : Int) (I : Nat) (h : (I : Int) < N) :
    get I (makeIntegerSequence T N) = .ok (I : Int) := by
  simp [get, makeIntegerSequence_getElem? T N I h]

/-- [intseq.binding] with [dcl.struct.bind]: the structured bindings
introduced by `auto [x...] = s;` for `s` of type
`integer_sequence<T, Values...>` — one per element, each with its type
(`tuple_element<i, E>::type`) and value (`get<i>(s)`). -/
def structuredBindings (s : IntegerSequence) : List (QualType × Int) :=
  s.I.map fun v => (s.T, v)

/-- [intseq.binding] with [dcl.struct.bind]: the number of structured
bindings is `tuple_size<E>::value`. -/
theorem length_structuredBindings (L : LibImpl) (s : IntegerSequence) :
    ((structuredBindings s).length : Int) = (tupleSize L s).value := by
  simp [structuredBindings, tupleSize]

/-- [intseq.binding] with [dcl.struct.bind]: the `i`-th structured binding
has type `tuple_element<i, E>::type` and value `get<i>(s)`. -/
theorem structuredBindings_getElem? (s : IntegerSequence) (i : Nat) (c : Bool)
    (h : i < s.size) :
    ∃ T v, (structuredBindings s)[i]? = some (T, v) ∧
      tupleElement i c s = .ok T ∧ get i s = .ok v := by
  have h' : i < s.I.length := h
  refine ⟨s.T, s.I[i], ?_, tupleElement_eq i c s h, get_eq i s h'⟩
  simp [structuredBindings, h']

/-! ## Checks -/

section Examples

/-- `int`. -/
private def int : QualType := QualType.unqual (.fundamental .int)

/-- An implementation with a 64-bit `size_t` (`unsigned long`). -/
private def lp64 : LibImpl := ⟨.unsignedLong, rfl⟩

private def isOk {α : Type} [BEq α] (e : Except Conformance α) (v : α) : Bool :=
  match e with | .ok w => w == v | .error _ => false

private def isIllFormed {α : Type} (e : Except Conformance α) : Bool :=
  match e with | .error .illFormed => true | _ => false

-- [intseq.intseq]: `integer_sequence<int, 3, 1, 4>::size() == 3`.
#guard (IntegerSequence.mk int [3, 1, 4]).size == 3
-- [intseq.intseq]/1: `integer_sequence<int, …>` is well-formed;
-- `integer_sequence<double, …>` and `integer_sequence<int*, …>` are not.
#guard (IntegerSequence.mk int [3, 1, 4]).conformance == .wellFormed
#guard (IntegerSequence.mk (.mk .c (.fundamental .unsignedChar)) [7]).conformance == .wellFormed
#guard (IntegerSequence.mk (.mk {} (.fundamental .bool)) [1, 0]).conformance == .wellFormed
#guard (IntegerSequence.mk (.mk {} (.fundamental .double)) []).conformance == .illFormed
#guard (IntegerSequence.mk (.mk {} (.pointer int)) []).conformance == .illFormed
-- [intseq.make]/2: `make_integer_sequence<int, 5>` is
-- `integer_sequence<int, 0, 1, 2, 3, 4>`.
#guard (makeIntegerSequence int 5).I == [0, 1, 2, 3, 4]
-- [intseq.make]/2 note: `make_integer_sequence<int, 0>` is `integer_sequence<int>`.
#guard (makeIntegerSequence int 0).I == []
#guard makeConformance int 0 == .wellFormed
-- [intseq.make]/1: `make_integer_sequence<int, -1>` is ill-formed.
#guard makeConformance int (-1) == .illFormed
#guard makeConformance (.mk {} (.fundamental .float)) 3 == .illFormed
-- [intseq.binding]: tuple_size, tuple_element, get.
#guard (tupleSize lp64 (IntegerSequence.mk int [3, 1, 4])).value == 3
#guard isOk (get 0 (IntegerSequence.mk int [3, 1, 4])) 3
#guard isOk (get 2 (IntegerSequence.mk int [3, 1, 4])) 4
#guard isIllFormed (get 3 (IntegerSequence.mk int [3, 1, 4]))
#guard isIllFormed (tupleElement 3 true (IntegerSequence.mk int [3, 1, 4]))
#guard isIllFormed (get 0 (makeIntegerSequence int 0))
#guard isOk (get 4 (makeIntegerSequence int 5)) 4
#guard (structuredBindings (makeIntegerSequence int 3)).map (·.2) == [0, 1, 2]
-- [intseq.general]/1: a pack expansion over the deduced pack.
#guard expand (· * 2) (makeIntegerSequence int 4) == [0, 2, 4, 6]

end Examples

end CppStd.Meta.Part01

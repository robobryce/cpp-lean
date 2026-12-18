/-
The `constexpr`, `noexcept` and `explicit` properties of the constructors of
`std::span` ([span.cons]), as data and as theorems over the constructor
functions of `Containers.Part10.Span`.

- `Throws` paragraphs and `noexcept` declarations: a table `Span.ctorThrows`
  and `Span.ctorNoexcept`, with the theorem that every `noexcept` constructor
  throws nothing.
- `constexpr`: `Span.CtorConstexpr`, the property that the constructed abstract
  state is determined by the values of the arguments alone (it does not depend on
  the memory in which the constructed range is valid, nor on the proofs of the
  preconditions, nor on the identity of the iterator or range type); every
  constructor of `span` has it.
- `explicit`: a table `Span.ctorExplicit` whose converting-constructor entry
  is exactly the see-below expression of [span.cons]/7.
-/
import CppStd.Containers.Part10.Span

namespace CppStd.Containers.Part10

/-! ## Qualification conversions ([span.cons] notes) -/

/-- The notes of [span.cons]/2, /3, /4, /5 and /7 ("the intent is to allow only
qualification conversions"): the constraint `is_convertible_v<U(*)[], T(*)[]>`
is reflexive. -/
theorem qualArrayConvertible_refl (U : QualType) : QualArrayConvertible U U :=
  ⟨rfl, CV.le_refl U.cv⟩

/-- ... and transitive. -/
theorem qualArrayConvertible_trans {U T V : QualType} (h₁ : QualArrayConvertible U T)
    (h₂ : QualArrayConvertible T V) : QualArrayConvertible U V :=
  ⟨h₁.1.trans h₂.1, CV.le_trans h₁.2 h₂.2⟩

/-- ... and it only changes cv-qualification: the array element type is
preserved and cv can only be added. -/
theorem qualArrayConvertible_cv {U T : QualType} (h : QualArrayConvertible U T) :
    U.ty = T.ty ∧ U.cv ≤ T.cv := h

/-- Adding cv-qualification to a convertible array type keeps it convertible. -/
theorem qualArrayConvertible_addCV {U T : QualType} (h : QualArrayConvertible U T) :
    QualArrayConvertible U (T.addCV CV.c) := by
  refine ⟨h.1, ⟨fun hc => ?_, fun hv => ?_⟩⟩
  · have h' := h.2.1 hc
    simp [QualType.addCV, CV.union, h'] <;> rfl
  · have h' := h.2.2 hv
    simp [QualType.addCV, CV.union, h'] <;> rfl

/-! ## The constructors of `span` as a table -/

/-- The eight constructors (and the copy assignment) of [span.cons]. -/
inductive Span.Ctor where
  /-- [span.cons]/1: `span()`. -/
  | default
  /-- [span.cons]/2: `span(It first, size_type count)`. -/
  | itCount
  /-- [span.cons]/3: `span(It first, End last)`. -/
  | itEnd
  /-- [span.cons]/4: the three array constructors. -/
  | array
  /-- [span.cons]/5: `span(R&& r)`. -/
  | range
  /-- [span.cons]/6: the copy constructor. -/
  | copy
  /-- [span.cons]/7: the converting constructor. -/
  | other
  /-- [span.cons]/8: copy assignment (not a constructor, listed for its
  `constexpr`/`noexcept` and Ensures clause). -/
  | assign
  deriving Repr, DecidableEq, Inhabited

/-- The `Throws` paragraph of each constructor ([span.cons]/1 "Nothing", /2
"Nothing", /3 "When and what `last - first` throws", /5: what
`ranges::data(r)` and `ranges::size(r)` throw, see `Span.ctorThrowsRange` for
both sources; /6, /7: declared `noexcept`, hence nothing). -/
def Span.ctorThrows : Span.Ctor → Throws
  | .default => .nothing
  | .itCount => .nothing
  | .itEnd => .propagates .lastMinusFirst
  | .array => .nothing
  | .range => .propagates .rangesData
  | .copy => .nothing
  | .other => .nothing
  | .assign => .nothing

/-- [span.cons]/5: the range constructor propagates what and when both
`ranges::data(r)` and `ranges::size(r)` throw; the two sources are recorded
separately. -/
def Span.ctorThrowsRange : Throws × Throws :=
  (.propagates .rangesData, .propagates .rangesSize)

/-- The `noexcept` declarations of [span.cons]: every constructor but the
`(It, End)` and `(R&&)` constructors is `noexcept`. -/
def Span.ctorNoexcept : Span.Ctor → Bool
  | .itEnd => false
  | .range => false
  | _ => true

/-- The `constexpr` declarations of [span.cons]: every constructor (and the
copy assignment) is `constexpr`. -/
def Span.ctorIsConstexpr (_c : Span.Ctor) : Bool := true

/-- The `explicit` specifier of each constructor. The `(It, count)`, `(It, End)`
and `(R&&)` constructors are `explicit(extent != dynamic_extent)`; the default,
array and copy constructors are not `explicit`; the converting constructor is
`explicit(seebelow)` with the expression of [span.cons]/7's Remarks. -/
def Span.ctorExplicit (extent otherExtent : Nat) : Span.Ctor → Bool
  | .itCount => extent != dynamicExtent
  | .itEnd => extent != dynamicExtent
  | .range => extent != dynamicExtent
  | .other => extent != dynamicExtent && otherExtent = dynamicExtent
  | _ => false

theorem Span.ctorExplicit_other (extent otherExtent : Nat) :
    Span.ctorExplicit extent otherExtent .other = Span.consOtherExplicit extent otherExtent := rfl

theorem Span.ctorExplicit_fixed (extent otherExtent : Nat) (hd : extent ≠ dynamicExtent) :
    Span.ctorExplicit extent otherExtent .itCount = true ∧
      Span.ctorExplicit extent otherExtent .itEnd = true ∧
      Span.ctorExplicit extent otherExtent .range = true := by
  simp [Span.ctorExplicit, hd]

/-- A fixed-extent span is constructed explicitly from a span of dynamic
extent ([span.cons]/7 Remarks). -/
theorem Span.ctorExplicit_fixed_dynamic (extent otherExtent : Nat) (hd : extent ≠ dynamicExtent)
    (ho : otherExtent = dynamicExtent) : Span.ctorExplicit extent otherExtent .other = true := by
  simp [Span.ctorExplicit, hd, ho]

theorem Span.ctorExplicit_dynamic (extent otherExtent : Nat) (hd : extent = dynamicExtent) :
    Span.ctorExplicit extent otherExtent .itCount = false ∧
      Span.ctorExplicit extent otherExtent .itEnd = false ∧
      Span.ctorExplicit extent otherExtent .range = false ∧
      Span.ctorExplicit extent otherExtent .other = false := by
  simp [Span.ctorExplicit, hd]

/-- The converting constructor is `explicit` only if the extent is fixed and the
other extent is dynamic: a fixed-extent span cannot be obtained from a
fixed-extent span of a different element type by an implicit conversion. -/
theorem Span.ctorExplicit_other_true {extent otherExtent : Nat}
    (h : Span.ctorExplicit extent otherExtent .other = true) :
    extent ≠ dynamicExtent ∧ otherExtent = dynamicExtent := by
  simp only [Span.ctorExplicit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, decide_eq_true_eq] at h
  exact h

/-- If the converting constructor is not `explicit`, either the extent is
`dynamic_extent` or the other extent is not. -/
theorem Span.ctorExplicit_other_false {extent otherExtent : Nat}
    (h : Span.ctorExplicit extent otherExtent .other = false) :
    extent = dynamicExtent ∨ otherExtent ≠ dynamicExtent := by
  revert h
  cases Span.ctorExplicit extent otherExtent .itCount <;>
    cases Span.ctorExplicit extent otherExtent .itEnd <;>
    cases Span.ctorExplicit extent otherExtent .range <;>
    cases hb : extent != dynamicExtent <;> cases hd : decide (otherExtent = dynamicExtent) <;>
    simp_all [Span.ctorExplicit]

/-- A constructor declared `noexcept` throws nothing ([except.spec]): the only
constructors that can propagate an exception are the ones not declared
`noexcept`. -/
theorem Span.ctorNoexcept_iff_nothing (c : Span.Ctor) :
    Span.ctorNoexcept c = true ↔ Span.ctorThrows c = .nothing := by
  cases c <;> decide

/-- The `(It, End)` constructor's `Throws` entry is the one of
`Span.consItEndThrows`. -/
theorem Span.ctorThrows_itEnd : Span.ctorThrows .itEnd = Span.consItEndThrows := rfl

/-- `Span.consRangeThrows` propagates exactly the sources recorded for the
range constructor. -/
theorem Span.consRangeThrows_sources (t : Throws) :
    Span.consRangeThrows t = t := by
  cases t with
  | nothing => rfl
  | propagates s => cases s <;> rfl

/-! ## `constexpr`: the result depends on the argument values only -/

/-- A constructor of `span` is `constexpr` ([expr.const]) if the constructed
abstract state is a function of the values of its arguments: it does not depend
on the memory in which the constructed range is valid, on the proofs of the
preconditions, or on the identity of the iterator, sentinel or range type. -/
def Span.CtorConstexpr : Span.Ctor → Prop
  | .default => ∀ (ET : QualType) (extent : Nat) (h₁ h₂ : extent = dynamicExtent ∨ extent = 0),
      Span.default ET extent h₁ = Span.default ET extent h₂
  | .itCount => ∀ {α : Type} (Ty : Type) (L : Lang Ty) (ET : QualType) (extent : Nat) (m₁ m₂ : Mem α) (It : Ty)
      (first : Addr) (count : Nat) (hc₁ : L.satisfiesContiguousIterator It = true)
      (hc₂ : L.satisfiesContiguousIterator It = true)
      (hv₁ : m₁.ValidRange first count) (hv₂ : m₂.ValidRange first count)
      (hm : L.modelsContiguousIterator It = true)
      (he₁ : extent ≠ dynamicExtent → count = extent) (he₂ : extent ≠ dynamicExtent → count = extent),
      Span.consItCount L ET extent m₁ It first count hc₁ hv₁ hm he₁ =
        Span.consItCount L ET extent m₂ It first count hc₂ hv₂ hm he₂
  | .itEnd => ∀ {α : Type} (Ty : Type) (L : Lang Ty) (ET : QualType) (extent : Nat) (m₁ m₂ : Mem α) (It End : Ty)
      (first last : Addr) (hc₁ hc₂ : L.satisfiesContiguousIterator It = true)
      (hs₁ hs₂ : L.satisfiesSizedSentinelFor End It = true)
      (hv₁ : m₁.ValidRange first (last.sub first)) (hv₂ : m₂.ValidRange first (last.sub first))
      (hm : L.modelsContiguousIterator It = true) (hms : L.modelsSizedSentinelFor End It = true)
      (he₁ : extent ≠ dynamicExtent → last.sub first = extent)
      (he₂ : extent ≠ dynamicExtent → last.sub first = extent),
      Span.consItEnd L ET extent m₁ It End first last hc₁ hs₁ hv₁ hm hms he₁ =
        Span.consItEnd L ET extent m₂ It End first last hc₂ hs₂ hv₂ hm hms he₂
  | .array => ∀ (ET : QualType) (extent N : Nat) (arr : Addr) (h₁ h₂ : extent = dynamicExtent ∨ N = extent),
      Span.consArray ET extent arr N h₁ = Span.consArray ET extent arr N h₂
  | .range => ∀ (Ty : Type) (L : Lang Ty) (ET : QualType) (extent : Nat) (r : Ty) (data : Addr) (size : Nat)
      (hm₁ hm₂ : L.modelsContiguousRange r = true) (hms₁ hms₂ : L.modelsSizedRange r = true)
      (hb₁ hb₂ : ET.cv.const = true ∨ L.modelsBorrowedRange r = true)
      (he₁ he₂ : extent ≠ dynamicExtent → size = extent),
      Span.consRange L ET extent r data size hm₁ hms₁ hb₁ he₁ =
        Span.consRange L ET extent r data size hm₂ hms₂ hb₂ he₂
  | .copy => ∀ (ET : QualType) (extent : Nat) (s₁ s₂ : Span ET extent) (h : s₁.rep = s₂.rep),
      Span.copy s₁ = Span.copy s₂
  | .other => ∀ (ET : QualType) (extent : Nat) (otherET : QualType) (otherExtent : Nat)
      (s₁ s₂ : Span otherET otherExtent) (h : s₁.rep = s₂.rep)
      (he₁ : extent ≠ dynamicExtent → s₁.size = extent) (he₂ : extent ≠ dynamicExtent → s₂.size = extent),
      Span.consOther ET extent s₁ he₁ = Span.consOther ET extent s₂ he₂
  | .assign => ∀ (ET : QualType) (extent : Nat) (s₁ s₂ other₁ other₂ : Span ET extent)
      (hs : s₁.rep = s₂.rep) (ho : other₁.rep = other₂.rep),
      Span.assign s₁ other₁ = Span.assign s₂ other₂

/-- Every constructor of `span` is `constexpr`: the functions of this model
compute the abstract state from the argument values alone. -/
theorem Span.ctor_constexpr (c : Span.Ctor) : Span.CtorConstexpr c := by
  cases c with
  | default => intro ET extent h₁ h₂; exact Span.eq_of_rep_eq rfl
  | itCount => exact fun _ L ET extent m₁ m₂ It first count hc₁ hc₂ hv₁ hv₂ hm he₁ he₂ =>
    Span.eq_of_rep_eq rfl
  | itEnd => exact fun _ L ET extent m₁ m₂ It End first last hc₁ hc₂ hs₁ hs₂ hv₁ hv₂ hm hms he₁ he₂ =>
    Span.eq_of_rep_eq rfl
  | array => intro ET extent N arr h₁ h₂; exact Span.eq_of_rep_eq rfl
  | range => exact fun _ L ET extent r data size hm₁ hm₂ hms₁ hms₂ hb₁ hb₂ he₁ he₂ =>
    Span.eq_of_rep_eq rfl
  | copy => intro ET extent s₁ s₂ h; exact Span.eq_of_rep_eq h
  | other =>
    intro ET extent otherET otherExtent s₁ s₂ h he₁ he₂
    have h' : (Span.consOther ET extent s₁ he₁).rep = (Span.consOther ET extent s₂ he₂).rep := by
      show SpanRep.mk s₁.data s₁.size = SpanRep.mk s₂.data s₂.size
      exact h
    exact Span.eq_of_rep_eq h'
  | assign => intro ET extent s₁ s₂ other₁ other₂ hs ho; exact Span.eq_of_rep_eq ho

/-- The constructed state of the `(It, count)` constructor is a function of the
pointer and the count: it does not depend on the memory. -/
theorem Span.consItCount_rep (L : Lang Ty) (ET : QualType) (extent : Nat) (m : Mem α) (It : Ty)
    (first : Addr) (count : Nat) (hc : L.satisfiesContiguousIterator It = true)
    (hv : m.ValidRange first count) (hm : L.modelsContiguousIterator It = true)
    (he : extent ≠ dynamicExtent → count = extent) :
    (Span.consItCount L ET extent m It first count hc hv hm he).rep = SpanRep.make first count := rfl

/-- The constructed state of the `(It, End)` constructor is a function of the
two pointers. -/
theorem Span.consItEnd_rep (L : Lang Ty) (ET : QualType) (extent : Nat) (m : Mem α) (It End : Ty)
    (first last : Addr) (hc : L.satisfiesContiguousIterator It = true)
    (hs : L.satisfiesSizedSentinelFor End It = true) (hv : m.ValidRange first (last.sub first))
    (hm : L.modelsContiguousIterator It = true) (hms : L.modelsSizedSentinelFor End It = true)
    (he : extent ≠ dynamicExtent → last.sub first = extent) :
    (Span.consItEnd L ET extent m It End first last hc hs hv hm hms he).rep =
      SpanRep.make first (last.sub first) := rfl

/-- The `(It, End)` constructor agrees with the `(It, count)` constructor when
`count == last - first`: both produce the same abstract state. -/
theorem Span.consItEnd_eq_consItCount (L : Lang Ty) (ET : QualType) (extent : Nat) (m : Mem α)
    (It End : Ty) (first last : Addr) (count : Nat) (hc : L.satisfiesContiguousIterator It = true)
    (hs : L.satisfiesSizedSentinelFor End It = true) (hcount : count = last.sub first)
    (hm : L.modelsContiguousIterator It = true) (hms : L.modelsSizedSentinelFor End It = true)
    (hv : m.ValidRange first count) (he : extent ≠ dynamicExtent → last.sub first = extent) :
    Span.consItEnd L ET extent m It End first last hc hs (hcount ▸ hv : m.ValidRange first (last.sub first)) hm hms he =
      Span.consItCount L ET extent m It first count hc hv hm (fun h => hcount.trans (he h)) := by
  apply Span.eq_of_rep_eq
  rw [Span.consItEnd_rep, Span.consItCount_rep, hcount]

/-! ## Validity of the constructed spans -/

/-- A valid range stays valid in any memory that reads the same elements. -/
theorem Mem.ValidRange_mono {m m' : Mem α} {p : Addr} {n : Nat} (h : m.ValidRange p n)
    (hext : ∀ a, (m.read a).isSome → m'.read a = m.read a) : m'.ValidRange p n := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : (m.derefAdd p k).isSome := h.2 k hk
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h.1
  rw [ha] at hk'
  simp only [Mem.derefAdd, Mem.deref, Addr.add, Option.map_some, Option.bind_some] at hk'
  rw [ha]
  simp only [Mem.derefAdd, Mem.deref, Addr.add, Option.map_some, Option.bind_some]
  rw [hext (a + k) hk']
  exact hk'

end CppStd.Containers.Part10

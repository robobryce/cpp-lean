import CppStd.Strings.Part01.BasicString

/-!
# Scope paragraphs: [strings.general]/1, [char.traits.general]/2 and /3, [string.view.cons]/11

Draft: `source/strings.tex`, lines 6–12, 46–71, 885–887.
-/

namespace CppStd.Strings.Part01

/-! ## [strings.general]/1: components manipulating sequences of char-like types -/

/-- [strings.general]/1: a *sequence* of objects of a type `T`: the thing that
the components of this Clause manipulate. -/
abbrev Sequence (T : Type) := List T

/-- [strings.general]/1: a component of this Clause (a class or class template
of the Strings library) together with the element type whose sequences it
manipulates. -/
structure ClauseComponent (L : Lang) where
  /-- Name of the component, e.g. `basic_string_view`. -/
  name : String
  /-- The element type `T`, as a C++ type. -/
  elem : CppType
  /-- Lean type modelling objects of type `T`. -/
  rep : Type
  /-- `T` is a char-like type ([strings.general]/1): non-array, trivially
  copyable, standard-layout and trivially default constructible. -/
  charLike : CharLike L elem
  /-- Lean type modelling objects of the component. -/
  obj : Type
  /-- The sequence of `T` objects that an object of the component
  manipulates, given the memory `m` holding the elements. -/
  denotes : Mem rep → obj → Sequence rep

/-- [strings.general]/1: the element type of a component is not an array. -/
theorem ClauseComponent.elem_not_array {L : Lang} (c : ClauseComponent L) : ¬ c.elem.isArray := by
  intro h
  exact c.charLike.1 h

/-- [strings.general]/1: the element type of a component is trivially copyable,
standard-layout and trivially default constructible. -/
theorem ClauseComponent.elem_properties {L : Lang} (c : ClauseComponent L) :
    L.triviallyCopyable c.elem ∧ L.standardLayout c.elem ∧ L.triviallyDefaultConstructible c.elem :=
  ⟨c.charLike.2.1, c.charLike.2.2.1, c.charLike.2.2.2⟩

/-- [strings.general]/1: for every char-like type `T` the Clause provides a
string view component manipulating sequences of `T`: an object of
`basic_string_view<charT>` denotes the sequence of `charT` objects it refers
to ([string.view.template.general]/1). -/
def stringViewComponent (L : Lang) (T : CppType) (C : Type) (h : CharLike L T) :
    ClauseComponent L where
  name := "basic_string_view"
  elem := T
  rep := C
  charLike := h
  obj := StringView C
  denotes m v := v.elements m

/-- [strings.general]/1: the string view component is generic in the element
type: its element type is the char-like type it was built for. -/
theorem stringViewComponent_charLike {L : Lang} {T : CppType} {C : Type} (h : CharLike L T) :
    CharLike L (stringViewComponent L T C h).elem := h

theorem stringViewComponent_denotes {L : Lang} {T : CppType} {C : Type} (h : CharLike L T)
    (m : Mem C) (v : StringView C) :
    (stringViewComponent L T C h).denotes m v = (List.range v.size).map fun i => m (v.data + i) := rfl

/-- [strings.general]/1: `remove_prefix` manipulates the sequence a view
denotes: element `i` of the sequence denoted by the shortened view is element
`n + i` of the original sequence ([string.view.modifiers]/1). -/
theorem stringViewComponent_removePrefix {L : Lang} {T : CppType} {C : Type}
    (h : CharLike L T) (m : Mem C) (v : StringView C) (n : Nat) (hn : n ≤ v.size)
    (i : Nat) (hi : i < v.size - n) :
    ((stringViewComponent L T C h).denotes m (v.removePrefix n))[i]'(by
        simp [stringViewComponent, StringView.elements]; exact hi) = v.get m (n + i) :=
  StringView.removePrefix_elements m v n hn i hi

/-- [strings.general]/1: the sequence a view denotes is a list of length `size()`
whose `i`th element is `data_[i]`. -/
theorem stringViewComponent_denotes_get {L : Lang} {T : CppType} {C : Type} (h : CharLike L T)
    (m : Mem C) (v : StringView C) (i : Nat) (hi : i < v.size) :
    ((stringViewComponent L T C h).denotes m v)[i]'(by
        simp [stringViewComponent, StringView.elements]; exact hi) = v.get m i :=
  StringView.elements_get m v i hi

/-- [strings.general]/1: `basic_string` is a component manipulating varying-length
sequences of char-like objects ([string.classes.general]/1): a `basic_string` object
denotes the sequence of its elements. -/
def basicStringComponent (L : Lang) (T : CppType) (C : Type) (h : CharLike L T) :
    ClauseComponent L where
  name := "basic_string"
  elem := T
  rep := C
  charLike := h
  obj := BasicString C
  denotes m s := s.elements m

/-- [strings.general]/1: the string view and string components built for a
char-like type `T` have the same element type and agree on the model of `T`. -/
theorem stringViewComponent_elem_stringComponent {L : Lang} {T : CppType} {C : Type}
    (h : CharLike L T) :
    (stringViewComponent L T C h).elem = (basicStringComponent L T C h).elem ∧
      (stringViewComponent L T C h).rep = (basicStringComponent L T C h).rep := ⟨rfl, rfl⟩

/-- The C++ type `char`. -/
def charType : CppType := .fundamental .char

/-- `char` is not an array type. -/
theorem char_isArray : charType.isArray = false := rfl

/-- [strings.general]/1: `char` (trivially copyable, standard-layout and
trivially default constructible, [basic.fundamental]) gives string view and
string components whose element type is `char`. -/
def charComponent (L : Lang) (C : Type)
    (h : L.triviallyCopyable charType ∧ L.standardLayout charType ∧
      L.triviallyDefaultConstructible charType) : ClauseComponent L :=
  stringViewComponent L charType C ⟨fun ha => by rw [char_isArray] at ha; contradiction, h.1, h.2.1, h.2.2⟩

theorem charComponent_elem {L : Lang} {C : Type} (h : L.triviallyCopyable charType ∧
    L.standardLayout charType ∧ L.triviallyDefaultConstructible charType) :
    (charComponent L C h).elem = charType := rfl

theorem charComponent_charLike {L : Lang} {C : Type} (h : L.triviallyCopyable charType ∧
    L.standardLayout charType ∧ L.triviallyDefaultConstructible charType) :
    CharLike L charType := (charComponent L C h).charLike

/-! ## [char.traits.general]/2: the members provided by `traits` -/

/-- The class templates whose semantics is completed by a `traits` parameter
([string.classes], [string.view], [input.output]). -/
inductive TraitsConsumer where
  /-- The string class templates of [string.classes] (`basic_string`). -/
  | stringClass
  /-- The string view class template of [string.view] (`basic_string_view`). -/
  | stringView
  /-- The iostream class templates of [input.output]. -/
  | ioStream
  deriving Repr, DecidableEq, Inhabited

/-- [char.traits.general]/2: the three subclauses whose classes take a `traits`
parameter. -/
def TraitsConsumer.all : List TraitsConsumer := [.stringClass, .stringView, .ioStream]

theorem TraitsConsumer.all_length : TraitsConsumer.all.length = 3 := rfl

/-- [char.traits.general]/2: a class template that uses a `traits` parameter to
complete the definition of its semantics. -/
structure TraitsConsumerTemplate where
  /-- Which template. -/
  which : TraitsConsumer
  /-- The `traits` template parameter. -/
  traits : Traits

/-- [char.traits.general]/2: the set of member typedef-names provided by the
`traits` parameter, the same for every consuming template. -/
def TraitsConsumerTemplate.typedefNames (_t : TraitsConsumerTemplate) : List String :=
  traitsTypedefNames

/-- [char.traits.general]/2: the set of member functions provided by the
`traits` parameter, the same for every consuming template. -/
def TraitsConsumerTemplate.memberFunctions (_t : TraitsConsumerTemplate) : List String :=
  traitsMemberFunctions

/-- [char.traits.general]/2: "Subclause [char.traits] defines the semantics of
these members": the semantics of the `traits` members of a consuming template is
the set of requirements of Table [char.traits.req]. -/
def TraitsConsumerTemplate.semanticsComplete (t : TraitsConsumerTemplate)
    (exits : TraitsExpr t.traits → Prop) : Prop := TraitsReq t.traits exits

/-- The name of a traits member expression, as written in Table [char.traits.req]. -/
def TraitsExpr.name : TraitsExpr X → String
  | .eq _ _ => "eq"
  | .lt _ _ => "lt"
  | .compare _ _ _ _ => "compare"
  | .length _ _ => "length"
  | .find _ _ _ _ => "find"
  | .move _ _ _ _ => "move"
  | .copy _ _ _ _ => "copy"
  | .assign _ _ => "assign"
  | .assignN _ _ _ _ => "assign_n"
  | .not_eof _ => "not_eof"
  | .to_char_type _ => "to_char_type"
  | .to_int_type _ => "to_int_type"
  | .eq_int_type _ _ => "eq_int_type"
  | .eof => "eof"

/-- One representative traits expression for each member function of `traits`. -/
def traitsExprShapes (X : Traits) : List (TraitsExpr X) :=
  [.assign X.charDefault X.charDefault, .eq X.charDefault X.charDefault,
   .lt X.charDefault X.charDefault, .compare (fun _ => X.charDefault) 0 0 0,
   .length (fun _ => X.charDefault) 0, .find (fun _ => X.charDefault) 0 0 X.charDefault,
   .move (fun _ => X.charDefault) 0 0 0, .copy (fun _ => X.charDefault) 0 0 0,
   .assignN (fun _ => X.charDefault) 0 0 X.charDefault, .not_eof X.eof, .to_char_type X.eof,
   .to_int_type X.charDefault, .eq_int_type X.eof X.eof, .eof]

/-- [char.traits.general]/2: the member functions that `traits` provides are
exactly the names of the traits expressions whose semantics [char.traits]
defines; there are fourteen. -/
theorem traitsExprShapes_names (X : Traits) :
    (traitsExprShapes X).map TraitsExpr.name = traitsMemberFunctions := rfl

theorem traitsExprShapes_length (X : Traits) : (traitsExprShapes X).length = traitsMemberFunctions.length :=
  traitsMemberFunctions_length

/-- [char.traits.general]/2: every traits expression has the name of one of the
provided member functions. -/
theorem TraitsExpr.name_mem (X : Traits) (e : TraitsExpr X) : e.name ∈ traitsMemberFunctions := by
  have hmap := traitsExprShapes_names X
  rw [← hmap]
  cases e <;> simp only [TraitsExpr.name, hmap] <;> decide

/-- [char.traits.general]/2: the provided names are pairwise distinct, so a
member function is identified by its name. -/
theorem traitsMemberFunctions_nodup : traitsMemberFunctions.Nodup := by
  decide

/-- [char.traits.general]/2: the member functions and typedef-names are disjoint
sets of names. -/
theorem traitsTypedefNames_disjoint : ∀ n ∈ traitsTypedefNames, n ∉ traitsMemberFunctions := by
  decide

/-- [char.traits.general]/2: the string view specialization of this unit is a
consumer of `traits` whose semantics is complete. -/
def ViewSpecialization.consumer (v : ViewSpecialization) : TraitsConsumerTemplate :=
  ⟨.stringView, v.traits⟩

theorem ViewSpecialization.consumer_semanticsComplete (v : ViewSpecialization) :
    v.consumer.semanticsComplete v.exits := v.req

/-- [char.traits.general]/2: the string specialization of this unit is a consumer
of `traits` whose semantics is complete. -/
def BasicStringSpecialization.consumer (L : Lang) (b : BasicStringSpecialization L) :
    TraitsConsumerTemplate :=
  ⟨.stringClass, b.traits⟩

theorem BasicStringSpecialization.consumer_semanticsComplete (L : Lang)
    (b : BasicStringSpecialization L) : b.consumer.semanticsComplete b.exits := b.traitsReq

/-- [char.traits.general]/2: every consumer of `traits` provides the same
typedef-names and member functions. -/
theorem TraitsConsumerTemplate_names (t u : TraitsConsumerTemplate) :
    t.typedefNames = u.typedefNames ∧ t.memberFunctions = u.memberFunctions := ⟨rfl, rfl⟩

/-! ## [char.traits.general]/3: the `(charT, traits)` pair and ill-formedness -/

theorem TraitsPair.requirement_holds (P : TraitsPair) : P.requirement.holds = P.wellFormed := rfl

theorem TraitsPair.requirement_illFormed (P : TraitsPair) : P.requirement.onViolation = .illFormed := rfl

/-- [char.traits.general]/3: a well-formed specialization of the string view
template for the pair `(C, X)`, given the traits requirements. -/
def TraitsPair.viewSpecialization (P : TraitsPair) (h : P.wellFormed)
    (exits : TraitsExpr P.traits → Prop) (req : TraitsReq P.traits exits) : ViewSpecialization :=
  ⟨P.charT, P.traits, h, exits, req⟩

/-- [char.traits.general]/3: every `basic_string_view` specialization determines
the pair of parameters it was generated from. -/
def ViewSpecialization.pair (v : ViewSpecialization) : TraitsPair :=
  ⟨v.charT, v.traits⟩

/-- [char.traits.general]/3: the pair of a `basic_string_view` specialization is
well-formed: `traits::char_type` is the same type as `charT`. -/
theorem ViewSpecialization.pair_wellFormed (v : ViewSpecialization) : v.pair.wellFormed := v.char_type

/-- [char.traits.general]/3: every `basic_string_view` specialization is obtained
from its pair, so a pair `(C, X)` with `X::char_type = C` generates exactly one
string view specialization per choice of traits requirements. -/
theorem ViewSpecialization.pair_viewSpecialization (v : ViewSpecialization) :
    v.pair.viewSpecialization v.pair_wellFormed v.exits v.req = v := rfl

/-- [char.traits.general]/3: a pair generates a `basic_string_view` specialization
if and only if `X::char_type` is the same type as `C`; otherwise the program is
ill-formed (`TraitsPair.requirement`). -/
theorem TraitsPair.viewSpecialization_exists (P : TraitsPair)
    (exits : TraitsExpr P.traits → Prop) (req : TraitsReq P.traits exits) :
    (∃ v : ViewSpecialization, v.pair = P) ↔ P.wellFormed := by
  constructor
  · rintro ⟨v, rfl⟩
    exact v.pair_wellFormed
  · intro h
    exact ⟨P.viewSpecialization h exits req, rfl⟩

/-- [char.traits.general]/3: every `basic_string` specialization determines the
pair of parameters it was generated from, and that pair is well-formed. -/
def BasicStringSpecialization.pair (L : Lang) (b : BasicStringSpecialization L) : TraitsPair :=
  ⟨b.charT, b.traits⟩

theorem BasicStringSpecialization.pair_wellFormed (L : Lang) (b : BasicStringSpecialization L) :
    b.pair.wellFormed := b.char_type

/-- [char.traits.general]/3: the `basic_string_view` specialization generated
from the pair of a `basic_string` specialization, with its traits requirements. -/
def BasicStringSpecialization.viewSpecialization (L : Lang) (b : BasicStringSpecialization L) :
    ViewSpecialization :=
  b.pair.viewSpecialization b.pair_wellFormed b.exits b.traitsReq

theorem BasicStringSpecialization.viewSpecialization_charT (L : Lang) (b : BasicStringSpecialization L) :
    b.viewSpecialization.charT = b.charT := rfl

/-! ## [string.view.cons]/11: the lvalue `d` -/

/-- [string.view.cons]/11: `remove_cvref_t<R>` ([meta.trans.cv], [dcl.ref]): for a
reference type the referenced type without cv-qualifiers, otherwise `R` itself
(a `CppType` carries no cv-qualifiers). -/
def removeCvref (R : CppType) : CppType :=
  match R with
  | .reference _ (QualType.mk _ t) => t
  | t => t

theorem removeCvref_reference (k : RefKind) (cv : CV) (t : CppType) :
    removeCvref (.reference k (.mk cv t)) = t := rfl

theorem removeCvref_nonreference (t : CppType) (h : ¬ t.isReference) : removeCvref t = t := by
  cases t with
  | reference k q => simp [CppType.isReference] at h
  | _ => rfl

/-- [string.view.cons]/11: the lvalue `d` of type `remove_cvref_t<R>`: the
object of the range type that the constraints of /12 mention. The object of
type `R` is modelled by the abstract `RangeSource`; `d` is that object, and
`d` is an lvalue ([basic.lval]). -/
def RangeSource.d {C : Type} (r : RangeSource C) : RangeSource C := r

/-- [string.view.cons]/12: the constraints of `basic_string_view(R&& r)` evaluated
on the C++ types through the `Lang` oracles. `view` is
`basic_string_view<charT, traits>`. -/
structure RangeConstraints (L : Lang) (view charT : CppType) (R : CppType) : Prop where
  /-- `remove_cvref_t<R>` is not the same type as `basic_string_view`. -/
  notView : ¬ L.sameAs (removeCvref R) view
  /-- `R` models `ranges::contiguous_range` and `ranges::sized_range`. -/
  models : L.modelsContiguousRange R ∧ L.modelsSizedRange R
  /-- `is_same_v<ranges::range_value_t<R>, charT>` is `true`. -/
  sameValue : L.sameAs (L.rangeValue R) charT
  /-- `is_convertible_v<R, const charT*>` is `false`. -/
  notConvertible : ¬ L.convertible (QualType.unqual R) (.mk CV.c (.pointer (QualType.unqual charT)))
  /-- `d.operator ::std::basic_string_view<charT, traits>()` is not a valid
  expression, where `d` is an lvalue of type `remove_cvref_t<R>`. -/
  noConversionOperator : ¬ L.hasConversionToView (removeCvref R)

/-- [string.view.cons]/11, /12: the abstract constraint record `RangeSource` of
the `(R&&)` constructor, obtained from the constraints evaluated on the C++
types; `data` and `size` are the evaluations of `ranges::data(r)` and
`ranges::size(r)` on `d`. -/
def rangeSourceOf {C : Type} (L : Lang) (view charT : CppType) (R : CppType)
    (_h : RangeConstraints L view charT R) (data : Outcome Addr) (size : Outcome Nat) :
    RangeSource C where
  data := data
  size := size
  notView := ¬ L.sameAs (removeCvref R) view
  models := L.modelsContiguousRange R ∧ L.modelsSizedRange R
  sameValue := L.sameAs (L.rangeValue R) charT
  notConvertible := ¬ L.convertible (QualType.unqual R) (.mk CV.c (.pointer (QualType.unqual charT)))
  noConversionOperator := ¬ L.hasConversionToView (removeCvref R)

/-- [string.view.cons]/11, /12: the record `rangeSourceOf` carries exactly the
constraints of the C++ types, and `h` witnesses that they hold. -/
theorem rangeSourceOf_constraints {L : Lang} {view charT R : CppType} {C : Type}
    (h : RangeConstraints L view charT R) (data : Outcome Addr) (size : Outcome Nat) :
    ((rangeSourceOf (C := C) L view charT R h data size).notView ↔ ¬ L.sameAs (removeCvref R) view) ∧
      ((rangeSourceOf (C := C) L view charT R h data size).models ↔
        (L.modelsContiguousRange R ∧ L.modelsSizedRange R)) ∧
      ((rangeSourceOf (C := C) L view charT R h data size).noConversionOperator ↔
        ¬ L.hasConversionToView (removeCvref R)) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- [string.view.cons]/12: the constraints recorded by `rangeSourceOf` hold. -/
theorem rangeSourceOf_holds {L : Lang} {view charT R : CppType} {C : Type}
    (h : RangeConstraints L view charT R) (data : Outcome Addr) (size : Outcome Nat) :
    (rangeSourceOf (C := C) L view charT R h data size).notView ∧
      (rangeSourceOf (C := C) L view charT R h data size).models ∧
      (rangeSourceOf (C := C) L view charT R h data size).sameValue ∧
      (rangeSourceOf (C := C) L view charT R h data size).notConvertible ∧
      (rangeSourceOf (C := C) L view charT R h data size).noConversionOperator :=
  ⟨h.notView, h.models, h.sameValue, h.notConvertible, h.noConversionOperator⟩

/-- [string.view.cons]/13: the effects of the `(R&&)` constructor when the
constraints hold on the C++ types and `ranges::data(r)`, `ranges::size(r)`
evaluate to `d` and `n`. -/
theorem rangeSourceOf_effects {L : Lang} {view charT R : CppType} {C : Type}
    (h : RangeConstraints L view charT R) (d : Addr) (n : Nat) :
    StringView.ofRange (rangeSourceOf L view charT R h (.ok d) (.ok n)) = .ok (⟨d, n⟩ : StringView C) :=
  StringView.ofRange_ok _ _ _ rfl rfl

/-- [string.view.cons]/14: the `(R&&)` constructor throws any exception thrown
by `ranges::data(r)`. -/
theorem rangeSourceOf_throws_data {L : Lang} {view charT R : CppType} {C : Type}
    (h : RangeConstraints L view charT R) (e : String) (n : Nat) :
    StringView.ofRange (rangeSourceOf L view charT R h (.error e) (.ok n)) = (.error e : Outcome (StringView C)) :=
  StringView.ofRange_error_data _ _ rfl

/-- [string.view.cons]/14: the `(R&&)` constructor throws any exception thrown
by `ranges::size(r)`. -/
theorem rangeSourceOf_throws_size {L : Lang} {view charT R : CppType} {C : Type}
    (h : RangeConstraints L view charT R) (d : Addr) (e : String) :
    StringView.ofRange (rangeSourceOf L view charT R h (.ok d) (.error e)) = (.error e : Outcome (StringView C)) :=
  StringView.ofRange_error_size _ _ _ rfl rfl

/-- [string.view.cons]/11: for `R = cv T&` the constraints are about the
referenced type `T = remove_cvref_t<R>`: the conversion-operator constraint
holds of `T`. -/
theorem RangeConstraints.noConversionOperator_reference (L : Lang) (view charT : CppType)
    (k : RefKind) (cv : CV) (T : CppType)
    (h : RangeConstraints L view charT (.reference k (.mk cv T))) :
    ¬ L.hasConversionToView T := by
  simpa only [removeCvref_reference] using h.noConversionOperator

/-- [string.view.cons]/11: for `R = cv T&` the first constraint compares
`remove_cvref_t<R> = T`, not `R`, with `basic_string_view`. -/
theorem RangeConstraints.notView_reference (L : Lang) (view charT : CppType)
    (k : RefKind) (cv : CV) (T : CppType)
    (h : RangeConstraints L view charT (.reference k (.mk cv T))) :
    ¬ L.sameAs T view := by
  simpa only [removeCvref_reference] using h.notView

/-- [string.view.cons]/11: a check of `remove_cvref_t` on the character types:
`remove_cvref_t<const char&>` is `char`. -/
example : removeCvref (.reference .lvalue (.mk CV.c charType)) = charType := rfl

/-- [string.view.cons]/11: `remove_cvref_t<char>` is `char`. -/
example : removeCvref charType = charType := rfl

/-- [string.view.cons]/11: `remove_cvref_t<char (&)[]>` is `char[]` (references to arrays
are stripped too). -/
example : removeCvref (.reference .lvalue (.mk CV.none (.array (.unqual charType) (some 3)))) =
    .array (.unqual charType) (some 3) := rfl

end CppStd.Strings.Part01

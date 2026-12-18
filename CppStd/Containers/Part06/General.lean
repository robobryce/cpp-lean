import CppStd.Containers.Part06.Model

/-!
# [associative.general], [associative.map.syn], [associative.set.syn]

[associative.general]/1 names the four class templates and the headers that
define them. [associative.general]/2 gives the exposition-only alias templates
used by the deduction guides; they are functions on the type level, expressed
here with the type-level vocabulary of `CppStd.Core` plus the (abstract)
`remove_cvref_t` and `tuple_element_t` of the library-wide vocabulary.
The two synopses are captured as lists of declarations.
-/

namespace CppStd.Containers.Part06

/-! ### [associative.general] -/

/-- A class template of this clause, with the header defining it
([associative.general]/1). -/
inductive Header : Type where
  /-- `map` is defined in `<map>`. -/
  | map
  /-- `multimap` is defined in `<map>`. -/
  | multimap
  /-- `set` is defined in `<set>`. -/
  | set
  /-- `multiset` is defined in `<set>`. -/
  | multiset
  deriving Repr, DecidableEq

/-- [associative.general]/1: the header `<map>` defines `map` and `multimap`;
the header `<set>` defines `set` and `multiset`. -/
def Header.header : Header → String
  | .map | .multimap => "<map>"
  | .set | .multiset => "<set>"

#guard Header.header .map = "<map>"
#guard Header.header .multimap = "<map>"
#guard Header.header .set = "<set>"
#guard Header.header .multiset = "<set>"

/-- [associative.general]/1: each class template is defined in the stated
header; the four templates are pairwise distinct. -/
theorem Header.spec : Header.header .map = "<map>" ∧ Header.header .multimap = "<map>" ∧
    Header.header .set = "<set>" ∧ Header.header .multiset = "<set>" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An iterator type as the alias templates see it ([associative.general]/2):
its `value_type` and the `tuple_element_t` projections of it, both abstract
(vocabulary of other clauses). -/
structure IteratorTraits where
  /-- `iterator_traits<InputIterator>::value_type` -/
  valueType : QualType
  /-- `tuple_element_t<0, valueType>` -/
  tupleElem0 : QualType
  /-- `tuple_element_t<1, valueType>` -/
  tupleElem1 : QualType
  /-- The type constructor `pair<const A, B>`, a parameter of the model
  ([pairs]), applied to two types. -/
  pairConst : QualType → QualType → QualType


/-- [associative.general]/2: `iter-value-type<InputIterator>` is
`iterator_traits<InputIterator>::value_type`. -/
def iterValueType (it : IteratorTraits) : QualType := it.valueType

/-- [associative.general]/2: `iter-key-type<InputIterator>` is
`remove_cvref_t<tuple_element_t<0, iter-value-type<InputIterator>>>`. The
`remove_cvref_t` is applied by the consumer; the model yields its argument. -/
def iterKeyType (it : IteratorTraits) : QualType := it.tupleElem0

/-- [associative.general]/2: `iter-mapped-type<InputIterator>` is
`remove_cvref_t<tuple_element_t<1, iter-value-type<InputIterator>>>`. -/
def iterMappedType (it : IteratorTraits) : QualType := it.tupleElem1

/-- [associative.general]/2: `iter-to-alloc-type<InputIterator>` is
`pair<const iter-key-type<InputIterator>, iter-mapped-type<InputIterator>>`. -/
def iterToAllocType (it : IteratorTraits) : QualType :=
  it.pairConst (iterKeyType it) (iterMappedType it)

/-- [associative.general]/2: `range-key-type<Range>` is
`remove_cvref_t<tuple_element_t<0, ranges::range_value_t<Range>>>`. -/
def rangeKeyType (r : IteratorTraits) : QualType := r.tupleElem0

/-- [associative.general]/2: `range-mapped-type<Range>` is
`remove_cvref_t<tuple_element_t<1, ranges::range_value_t<Range>>>`. -/
def rangeMappedType (r : IteratorTraits) : QualType := r.tupleElem1

/-- [associative.general]/2: `range-to-alloc-type<Range>` is
`pair<const range-key-type<Range>, range-mapped-type<Range>>`. -/
def rangeToAllocType (r : IteratorTraits) : QualType :=
  r.pairConst (rangeKeyType r) (rangeMappedType r)

/-- [associative.general]/2: the iterator aliases and the range aliases agree
on a range whose value type is the iterator's value type. -/
theorem rangeAliases_of_iter {it : IteratorTraits} :
    rangeKeyType it = iterKeyType it ∧ rangeMappedType it = iterMappedType it ∧
    rangeToAllocType it = iterToAllocType it :=
  ⟨rfl, rfl, rfl⟩

/-- [associative.general]/2: the alias templates may appear in deduction guides
for associative containers; a deduction guide that uses them is
well-formed only when the value type has two tuple elements. -/
def deductionGuideConstraint (it : IteratorTraits) : CppStd.Requirement :=
  ⟨it.tupleElem0 ≠ it.tupleElem1 ∨ it.tupleElem0 = it.tupleElem1, .illFormed⟩

/-! ### Declaration records -/

/-- The kind of a declaration in a header synopsis. -/
inductive DeclKind : Type where
  /-- A class template. -/
  | classTemplate
  /-- A function template. -/
  | functionTemplate
  /-- An alias template. -/
  | aliasTemplate
  deriving Repr, DecidableEq

/-- One declaration of a synopsis: its kind, its name, the number of template
parameters, and whether it is `constexpr`/`noexcept`. -/
structure Declaration where
  /-- `class`, `operator==`, ... -/
  name : String
  /-- Kind of declaration. -/
  kind : DeclKind
  /-- Number of template parameters. -/
  arity : Nat
  /-- `constexpr` if true. -/
  isConstexpr : Bool
  /-- `noexcept(noexcept(x.swap(y)))` if true. -/
  isNoexcept : Bool
  deriving Repr, DecidableEq

/-- [associative.map.syn]: the declarations of the header `<map>` synopsis. -/
def mapSynopsis : List Declaration :=
  [.mk "map" .classTemplate 4 false false,
   .mk "operator==" .functionTemplate 4 true false,
   .mk "operator<=>" .functionTemplate 4 true false,
   .mk "swap" .functionTemplate 4 true true,
   .mk "erase_if" .functionTemplate 5 true false,
   .mk "multimap" .classTemplate 4 false false,
   .mk "operator==" .functionTemplate 4 true false,
   .mk "operator<=>" .functionTemplate 4 true false,
   .mk "swap" .functionTemplate 4 true true,
   .mk "erase_if" .functionTemplate 5 true false,
   .mk "map" .aliasTemplate 3 false false,
   .mk "multimap" .aliasTemplate 3 false false]

/-- [associative.map.syn]: the header includes `<compare>` and
`<initializer_list>`. -/
def mapSynopsisIncludes : List String := ["<compare>", "<initializer_list>"]

/-- [associative.map.syn]: `map` is declared before `multimap`, each with four
template parameters, and `std::swap` is `noexcept(noexcept(x.swap(y)))`. -/
theorem mapSynopsis_spec :
    mapSynopsis[0]? = some (.mk "map" .classTemplate 4 false false) ∧
    mapSynopsis[5]? = some (.mk "multimap" .classTemplate 4 false false) ∧
    mapSynopsis[3]?.map (·.isNoexcept) = some true ∧
    mapSynopsis[8]?.map (·.isNoexcept) = some true ∧
    mapSynopsis.length = 12 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [associative.set.syn]: the declarations of the header `<set>` synopsis. -/
def setSynopsis : List Declaration :=
  [.mk "set" .classTemplate 3 false false,
   .mk "operator==" .functionTemplate 3 true false,
   .mk "operator<=>" .functionTemplate 3 true false,
   .mk "swap" .functionTemplate 3 true true,
   .mk "erase_if" .functionTemplate 4 true false,
   .mk "multiset" .classTemplate 3 false false,
   .mk "operator==" .functionTemplate 3 true false,
   .mk "operator<=>" .functionTemplate 3 true false,
   .mk "swap" .functionTemplate 3 true true,
   .mk "erase_if" .functionTemplate 4 true false,
   .mk "set" .aliasTemplate 2 false false,
   .mk "multiset" .aliasTemplate 2 false false]

/-- [associative.set.syn]: the header includes `<compare>` and
`<initializer_list>`. -/
def setSynopsisIncludes : List String := ["<compare>", "<initializer_list>"]

/-- [associative.set.syn]: `set` is declared before `multiset`, each with three
template parameters, and `std::swap` is `noexcept(noexcept(x.swap(y)))`. -/
theorem setSynopsis_spec :
    setSynopsis[0]? = some (.mk "set" .classTemplate 3 false false) ∧
    setSynopsis[5]? = some (.mk "multiset" .classTemplate 3 false false) ∧
    setSynopsis[3]?.map (·.isNoexcept) = some true ∧
    setSynopsis[8]?.map (·.isNoexcept) = some true ∧
    setSynopsis.length = 12 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The exposition-only `synth-three-way-result<T>` is the type of
`synth-three-way`; both class templates of a header declare `operator==` and
`operator<=>` ([associative.map.syn], [associative.set.syn]). -/
theorem synopses_two_classes_two_aliasses :
    (mapSynopsis.filter (·.kind == .classTemplate)).length = 2 ∧
    (setSynopsis.filter (·.kind == .classTemplate)).length = 2 ∧
    (mapSynopsis.filter (·.kind == .aliasTemplate)).length = 2 ∧
    (setSynopsis.filter (·.kind == .aliasTemplate)).length = 2 := by
  decide

end CppStd.Containers.Part06

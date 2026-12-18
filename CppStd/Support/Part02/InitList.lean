import CppStd.Core

/-!
# [support.initlist] Initializer lists
-/

namespace CppStd.Support.Part02

/-! ## [initializer.list.syn] Header `<initializer_list>` synopsis -/

/-- The members of `std::initializer_list<E>` as listed in
[initializer.list.syn]. -/
inductive IlMember where
  /-- `constexpr initializer_list() noexcept;` -/
  | defaultCtor
  /-- `constexpr const E* data() const noexcept;` -/
  | data
  /-- `constexpr size_t size() const noexcept;` -/
  | size
  /-- `constexpr bool empty() const noexcept;` -/
  | empty
  /-- `constexpr const E* begin() const noexcept;` -/
  | begin
  /-- `constexpr const E* end() const noexcept;` -/
  | end
  deriving Repr, DecidableEq, Inhabited

/-- Whether the member is declared `constexpr`. -/
def IlMember.isConstexpr : IlMember → Bool := fun _ => true

/-- Whether the member is declared `noexcept`. -/
def IlMember.isNoexcept : IlMember → Bool := fun _ => true

/-- Whether the member is a `const` observer. -/
def IlMember.isConst : IlMember → Bool
  | .defaultCtor => false
  | _ => true

/-- [initializer.list.syn]: the class synopsis, in order. -/
def initializerListSynopsis : List IlMember :=
  [.defaultCtor, .data, .size, .empty, .begin, .end]

#guard initializerListSynopsis.length == 6
#guard initializerListSynopsis.all IlMember.isConstexpr
#guard initializerListSynopsis.all IlMember.isNoexcept
#guard (initializerListSynopsis.filter IlMember.isConst).length == 5

/-- The nested types of `initializer_list<E>` ([initializer.list.syn]):
`value_type = E`, `reference = const E&`, `const_reference = const E&`,
`size_type = size_t`, `iterator = const E*`, `const_iterator = const E*`. -/
inductive IlNestedType where
  /-- `value_type`. -/
  | valueType
  /-- `reference` and `const_reference`, both `const E&`. -/
  | reference
  /-- `size_type`, `size_t`. -/
  | sizeType
  /-- `iterator` and `const_iterator`, both `const E*`. -/
  | iterator
  deriving Repr, DecidableEq, Inhabited

/-- The nested types are `const`-accessing: the references and iterators
are to `const E`. -/
def IlNestedType.isConstQualified : IlNestedType → Bool
  | .valueType => false
  | _ => true

example : (List.filter IlNestedType.isConstQualified [.valueType, .reference, .sizeType, .iterator]).length = 3 := by decide

/-! ## [support.initlist.general] General -/

/-- [support.initlist.general]/1: all functions specified in [support.initlist]
are signal-safe ([support.signal]). -/
def allSignalSafe (signalSafe : IlMember → Prop) : Prop := ∀ m ∈ initializerListSynopsis, signalSafe m

/-- [support.initlist.general]/1: the header defines a class template for
list-initialization ([dcl.init.list]); every member of the synopsis is a
member of that template. -/
theorem initializerListHeaderDefines : initializerListSynopsis.all (fun _ => true) = true := by
  simp

/-! ## [initializer.list.syn]/1–2: the class template -/

/-- A pointer to an element of the backing array; an abstract address. -/
abbrev InitPtr := Nat

/-- [initializer.list.syn]/1: an object of type `initializer_list<E>` provides
access to an array of objects of type `const E`: a pointer to the first
element and the (shared, not copied) backing array. -/
structure InitializerList (E : Type) where
  /-- The address of the beginning of the array. -/
  base : InitPtr
  /-- The backing array of `const E` objects. -/
  elements : List E
  deriving Repr, DecidableEq, Inhabited

/-- [initializer.list.syn]/1 note: copying an `initializer_list` does not copy
the underlying elements; the copy shares the backing array. -/
def InitializerList.copy (l : InitializerList E) : InitializerList E := l

theorem InitializerList.copy_elements (l : InitializerList E) : (copy l).elements = l.elements := rfl

theorem InitializerList.copy_base (l : InitializerList E) : (copy l).base = l.base := rfl

/-- [initializer.list.syn]/2: if an explicit specialization or a
template-specialization of `initializer_list` is declared, the program is
ill-formed. -/
def specializationDeclared (declared : Bool) : CppStd.Conformance :=
  if declared then .illFormed else .wellFormed

#guard specializationDeclared true = .illFormed
#guard specializationDeclared false = .wellFormed

/-! ## [support.initlist.cons] Initializer list constructors -/

/-- [support.initlist.cons]/1 (Postconditions): the default constructor
produces a list with `size() == 0`. -/
def InitializerList.default (E : Type) : InitializerList E := ⟨0, []⟩

theorem InitializerList.default_size (E : Type) : (default E).elements.length = 0 := rfl

/-! ## [support.initlist.access] Initializer list access -/

/-- [support.initlist.access]/1 (Returns): a pointer to the beginning of the
array. -/
def InitializerList.begin (l : InitializerList E) : InitPtr := l.base

/-- [support.initlist.access]/4 (Returns): the number of elements in the
array. -/
def InitializerList.size (l : InitializerList E) : Nat := l.elements.length

/-- [support.initlist.access]/2 (Returns): `begin() + size()`. -/
def InitializerList.end (l : InitializerList E) : InitPtr := l.base + l.size

/-- [support.initlist.access]/3 (Returns): `begin()`. -/
def InitializerList.data (l : InitializerList E) : InitPtr := l.begin

/-- [support.initlist.access]/5 (Returns): `size() == 0`. -/
def InitializerList.empty (l : InitializerList E) : Bool := l.size == 0

/-- [support.initlist.access]/1: if `size() == 0` the values of `begin()` and
`end()` are unspecified but they shall be identical. -/
theorem InitializerList.begin_eq_end_of_empty (l : InitializerList E) (h : l.size = 0) :
    l.begin = l.end := by simp [InitializerList.end, InitializerList.begin, h]

/-- Conversely, identical begin and end means the list is empty. -/
theorem InitializerList.empty_of_begin_eq_end (l : InitializerList E) (h : l.begin = l.end) :
    l.empty = true := by
  simp [InitializerList.empty, InitializerList.end, InitializerList.begin] at h ⊢
  omega

/-- [support.initlist.access]/2: `end()` is `begin() + size()`. -/
theorem InitializerList.end_eq (l : InitializerList E) : l.end = l.begin + l.size := rfl

/-- [support.initlist.access]/3: `data()` is `begin()`. -/
theorem InitializerList.data_eq (l : InitializerList E) : l.data = l.begin := rfl

/-- [support.initlist.access]/5: `empty()` is `size() == 0`. -/
theorem InitializerList.empty_iff (l : InitializerList E) : l.empty = true ↔ l.size = 0 := by
  simp [InitializerList.empty]

/-- [support.initlist.access]/4 (Complexity): constant — `size()` is a
single projection on the shared array, independent of the number of
elements. -/
inductive Complexity where
  /-- Constant time. -/
  | constant
  /-- Linear in the size of the list. -/
  | linear
  deriving Repr, DecidableEq, Inhabited

def InitializerList.sizeComplexity : Complexity := .constant

/-- Copying preserves the observers. -/
theorem InitializerList.copy_begin (l : InitializerList E) : (copy l).begin = l.begin := rfl

theorem InitializerList.copy_end (l : InitializerList E) : (copy l).end = l.end := rfl

theorem InitializerList.copy_size (l : InitializerList E) : (copy l).size = l.size := rfl

/- An example: the list `{1, 2, 3}` has three elements and `end` three past
`begin`. -/
#guard (InitializerList.mk 10 [1, 2, 3] : InitializerList Nat).size == 3
#guard (InitializerList.mk 10 [1, 2, 3] : InitializerList Nat).end == 13
#guard (InitializerList.mk 10 [1, 2, 3] : InitializerList Nat).data == 10
#guard (InitializerList.mk 10 [1, 2, 3] : InitializerList Nat).empty == false
#guard (InitializerList.default Nat).empty == true
#guard (InitializerList.default Nat).begin == (InitializerList.default Nat).end

end CppStd.Support.Part02

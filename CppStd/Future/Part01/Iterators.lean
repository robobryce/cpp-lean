import CppStd.Future.Part01.TupleVariant

/-!
# [depr.iterator], [depr.move.iter.elem]
-/

namespace CppStd.Future.Part01

/-! ## [depr.iterator] Deprecated `iterator` class template -/

/-- [depr.iterator]/1: the header `<iterator>` additions: a class template
with five public type aliases. -/
inductive IteratorMember where
  | iterator_category | value_type | difference_type | pointer | reference
  deriving Repr, DecidableEq, Inhabited

/-- The five members, in declaration order. -/
def iteratorMembers : List IteratorMember :=
  [.iterator_category, .value_type, .difference_type, .pointer, .reference]
#guard iteratorMembers.length = 5

/-- Iterator category tags ([iterator.tags]). -/
inductive IteratorCategory where
  | input_iterator_tag | output_iterator_tag | forward_iterator_tag
  | bidirectional_iterator_tag | random_access_iterator_tag | contiguous_iterator_tag
  deriving Repr, DecidableEq, Inhabited

/-- The deprecated `std::iterator` template. -/
structure DeprecatedIterator where
  /-- `Category`. -/
  category : IteratorCategory
  /-- `T`. -/
  T : QualType
  /-- `Distance` (defaults to `ptrdiff_t`). -/
  distance : QualType
  /-- `Pointer` (defaults to `T*`). -/
  pointer : QualType
  /-- `Reference` (defaults to `T&`). -/
  reference : QualType

/-- `ptrdiff_t` ([support.ctnz]). -/
def ptrdiffT : QualType := .mk .none (.fundamental .long)

/-- `T*` -/
def pointerTo (T : QualType) : QualType := .mk .none (.pointer T)

/-- `T&` -/
def lrefTo (T : QualType) : QualType := .mk .none (.reference .lvalue T)

/-- The default template arguments: `Distance = ptrdiff_t`, `Pointer = T*`,
`Reference = T&`. -/
def DeprecatedIterator.default (category : IteratorCategory) (T : QualType) : DeprecatedIterator :=
  ⟨category, T, ptrdiffT, pointerTo T, lrefTo T⟩

/-- A member alias of the iterator template, named by the abstract member
(a category tag, or a type). -/
def DeprecatedIterator.alias (it : DeprecatedIterator) : IteratorMember → Sum IteratorCategory QualType
  | .iterator_category => .inl it.category
  | .value_type => .inr it.T
  | .difference_type => .inr it.distance
  | .pointer => .inr it.pointer
  | .reference => .inr it.reference

/-- [depr.iterator]/2: the template may be used as a base class to ease the
definition of the required types for a new iterator. -/
structure DerivesIterator where
  /-- The derived class (e.g. `MyIterator`). -/
  derived : EntityId
  /-- The `iterator` base class subobject it inherits from. -/
  base : DeprecatedIterator

/-- [depr.iterator]/3: within the definition of a class template derived
from `iterator`, the aliases are not visible; they are visible to callers of
the class (name lookup into the dependent base is deferred). -/
inductive LookupContext where
  /-- Inside the class template's own definition (dependent base). -/
  | insideTemplateDefinition
  /-- From a caller of the class, once instantiated. -/
  | caller
  deriving Repr, DecidableEq, Inhabited

/-- Whether an alias of the base is visible in the given context. -/
def DerivesIterator.aliasVisible (_d : DerivesIterator) (_m : IteratorMember) :
    LookupContext → Bool
  | .insideTemplateDefinition => false
  | .caller => true

/-- Inside the template definition, no base alias is visible. -/
theorem DerivesIterator.notVisibleInside (_d : DerivesIterator) (_m : IteratorMember) :
    _d.aliasVisible _m .insideTemplateDefinition = false := rfl

/-- To callers, every base alias is visible and denotes the base's alias. -/
theorem DerivesIterator.visibleToCallers (_d : DerivesIterator) (_m : IteratorMember) :
    _d.aliasVisible _m .caller = true := rfl

/-- To callers, the derived class has exactly the five required types, denoting
the base class's aliases. -/
theorem DerivesIterator.requiredTypes (_d : DerivesIterator) :
    iteratorMembers.map (fun m => _d.aliasVisible m .caller) = List.replicate 5 true := by
  simp [iteratorMembers, DerivesIterator.aliasVisible]

/-- [depr.iterator]/4 (example): a bidirectional iterator over `double` on a
large memory model. -/
def myIterator : DeprecatedIterator :=
  ⟨.bidirectional_iterator_tag, .mk .none (.fundamental .double), .mk .none (.fundamental .long),
    pointerTo (.mk .none (.fundamental .double)), lrefTo (.mk .none (.fundamental .double))⟩

example : myIterator.alias .iterator_category = Sum.inl IteratorCategory.bidirectional_iterator_tag := rfl
example : myIterator.alias .value_type = Sum.inr (QualType.mk .none (.fundamental .double)) := rfl
example : myIterator.alias .difference_type = Sum.inr (QualType.mk .none (.fundamental .long)) := rfl
example : myIterator.alias .pointer = Sum.inr (pointerTo (.mk .none (.fundamental .double))) := rfl
example : myIterator.alias .reference = Sum.inr (lrefTo (.mk .none (.fundamental .double))) := rfl

/-! ## [depr.move.iter.elem] Deprecated `move_iterator` access -/

/-- The deprecated `std::move_iterator`. -/
structure MoveIterator where
  /-- The underlying iterator `current`. -/
  current : QualType

/-- [depr.move.iter.elem]/1: the additional member of `move_iterator`. -/
def moveIteratorArrowSig : String := "constexpr pointer operator->() const"
example : moveIteratorArrowSig = "constexpr pointer operator->() const" := rfl

/-- [depr.move.iter.elem]/2 Returns: `current`. -/
def MoveIterator.operatorArrow (m : MoveIterator) : QualType := m.current

example : MoveIterator.operatorArrow ⟨.mk .none (.fundamental .int)⟩ = QualType.mk .none (.fundamental .int) := rfl

/-- `operator->` always denotes `current`. -/
theorem MoveIterator.operatorArrow_current (m : MoveIterator) : m.operatorArrow = m.current := rfl

end CppStd.Future.Part01

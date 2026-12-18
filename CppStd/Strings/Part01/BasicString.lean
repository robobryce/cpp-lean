import CppStd.Strings.Part01.StringView.NonMember
import CppStd.Strings.Part01.TraitsSpecializations

/-!
# [string.classes.general], [string.syn], [basic.string.general], [string.require]

Draft: `source/strings.tex`, lines 1772–1792, 1793–2011, 2012–2023, 2387–2447.
The class definition itself ([basic.string] members) belongs to the next unit;
this module covers the general clauses.
-/

namespace CppStd.Strings.Part01

/-! ## [string.classes.general] -/

/-- [string.classes.general]/1: `<string>` defines the `basic_string` class
template for manipulating varying-length sequences of char-like objects, and the
five typedef-names. -/
def stringTypedefNames : CharTraitsSpecialization → String
  | .char => "string"
  | .char8T => "u8string"
  | .char16T => "u16string"
  | .char32T => "u32string"
  | .wcharT => "wstring"

/-- The typedef-names name the specializations `basic_string<char>`, ... -/
def stringSpecialization : CharTraitsSpecialization → String
  | .char => "basic_string<char>"
  | .char8T => "basic_string<char8_t>"
  | .char16T => "basic_string<char16_t>"
  | .char32T => "basic_string<char32_t>"
  | .wcharT => "basic_string<wchar_t>"

theorem stringTypedefNames_all :
    CharTraitsSpecialization.all.map stringTypedefNames = ["string", "u8string", "u16string", "u32string", "wstring"] := by
  decide

theorem stringSpecialization_all :
    CharTraitsSpecialization.all.map stringSpecialization =
      ["basic_string<char>", "basic_string<char8_t>", "basic_string<char16_t>",
       "basic_string<char32_t>", "basic_string<wchar_t>"] := by
  decide

/-! ## [string.syn] Header `<string>` synopsis -/

/-- Kinds of declarations in the synopsis of `<string>`. -/
inductive StringSynopKind where
  /-- A class template or template specialization. -/
  | template
  /-- A typedef-name. -/
  | typedefName
  /-- A non-member function or function template. -/
  | function
  /-- A literal operator. -/
  | literalOperator
  /-- A class template specialization (`hash<...>`). -/
  | hashSpecialization
  /-- A deduction guide. -/
  | deductionGuide
  /-- An exposition-only declaration. -/
  | expositionOnly
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of the synopsis [string.syn]. -/
structure StringSynopEntry where
  /-- Kind of declaration. -/
  kind : StringSynopKind
  /-- Name. -/
  name : String
  /-- Subclause that specifies it. -/
  label : String
  /-- Freestanding (`// freestanding`). -/
  freestanding : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The includes of `<string>` ([string.syn]). -/
def stringIncludes : List String := ["<compare>", "<initializer_list>"]

/-- The synopsis of `<string>` ([string.syn]), by subclause. -/
def stringSynopsis : List StringSynopEntry :=
  [{ kind := .template, name := "char_traits<charT>", label := "char.traits", freestanding := true },
   { kind := .template, name := "char_traits<char>", label := "char.traits.specializations.char", freestanding := true },
   { kind := .template, name := "char_traits<char8_t>", label := "char.traits.specializations.char8.t", freestanding := true },
   { kind := .template, name := "char_traits<char16_t>", label := "char.traits.specializations.char16.t", freestanding := true },
   { kind := .template, name := "char_traits<char32_t>", label := "char.traits.specializations.char32.t", freestanding := true },
   { kind := .template, name := "char_traits<wchar_t>", label := "char.traits.specializations.wchar.t", freestanding := true },
   { kind := .template, name := "basic_string<charT, traits, Allocator>", label := "basic.string", freestanding := true },
   { kind := .template, name := "basic_string::iterator", label := "basic.string.iterators", freestanding := true },
   { kind := .typedefName, name := "string", label := "string.syn", freestanding := true },
   { kind := .typedefName, name := "u8string", label := "string.syn", freestanding := true },
   { kind := .typedefName, name := "u16string", label := "string.syn", freestanding := true },
   { kind := .typedefName, name := "u32string", label := "string.syn", freestanding := true },
   { kind := .typedefName, name := "wstring", label := "string.syn", freestanding := true },
   { kind := .function, name := "operator+", label := "string.op+", freestanding := true },
   { kind := .function, name := "operator==", label := "string.compare", freestanding := true },
   { kind := .function, name := "operator<=>", label := "string.compare", freestanding := true },
   { kind := .function, name := "operator<<", label := "string.io", freestanding := false },
   { kind := .function, name := "operator>>", label := "string.io", freestanding := false },
   { kind := .function, name := "getline", label := "string.io", freestanding := false },
   { kind := .function, name := "stoi, stol, stoul, stoll, stoull", label := "string.conversions", freestanding := true },
   { kind := .function, name := "stof, stod, stold", label := "string.conversions", freestanding := true },
   { kind := .function, name := "to_string", label := "string.conversions", freestanding := true },
   { kind := .function, name := "to_wstring", label := "string.conversions", freestanding := true },
   { kind := .function, name := "swap", label := "string.special", freestanding := true },
   { kind := .function, name := "erase, erase_if", label := "string.erasure", freestanding := false },
   { kind := .hashSpecialization, name := "hash<string>", label := "basic.string.hash", freestanding := false },
   { kind := .hashSpecialization, name := "hash<u8string>", label := "basic.string.hash", freestanding := false },
   { kind := .hashSpecialization, name := "hash<u16string>", label := "basic.string.hash", freestanding := false },
   { kind := .hashSpecialization, name := "hash<u32string>", label := "basic.string.hash", freestanding := false },
   { kind := .hashSpecialization, name := "hash<wstring>", label := "basic.string.hash", freestanding := false },
   { kind := .literalOperator, name := "operator\"\"s", label := "string.literals", freestanding := true },
   { kind := .deductionGuide, name := "basic_string(It, End) -> basic_string<iter_value_t<It>>", label := "string.deduct", freestanding := true },
   { kind := .expositionOnly, name := "StringViewLike", label := "string.syn", freestanding := true },
   { kind := .expositionOnly, name := "StringViewLike-P", label := "string.syn", freestanding := true }]

/-- The names of the synopsis, for reference. -/
theorem stringSynopsis_includes :
    (stringSynopsis.filter (fun e : StringSynopEntry => e.label == "basic.string.hash")).map
        StringSynopEntry.name =
      ["hash<string>", "hash<u8string>", "hash<u16string>", "hash<u32string>", "hash<wstring>"] := by
  decide

theorem stringSynopsis_count : stringSynopsis.length = 34 := by decide

/-! ## [basic.string.general] -/

/-- The exposition-only state of a `basic_string` that the general clauses
refer to: a pointer to its storage, the number of elements `size()`, the
`capacity()` and `max_size()`. -/
structure BasicString (C : Type) where
  /-- Pointer to the first element of the storage. -/
  data : Addr
  /-- `size()`. -/
  size : Nat
  /-- `capacity()`: at least `size()`. -/
  capacity : Nat
  /-- `max_size()`. -/
  maxSize : Nat
  /-- `size() ≤ capacity()`. -/
  size_le_capacity : size ≤ capacity
  /-- `size() ≤ max_size()`. -/
  size_le_max : size ≤ maxSize
  deriving Repr

/-- [basic.string.general]/1: a `basic_string` stores a sequence consisting of
a varying number of arbitrary char-like objects with the first element of the
sequence at position zero: element `i` is the object at `data + i`. -/
def BasicString.get (m : Mem C) (s : BasicString C) (i : Nat) : C := m (s.data + i)

/-- The elements of the string. -/
def BasicString.elements (m : Mem C) (s : BasicString C) : List C :=
  (List.range s.size).map fun i => m (s.data + i)

theorem BasicString.elements_length (m : Mem C) (s : BasicString C) :
    (s.elements m).length = s.size := by
  simp [BasicString.elements]

/-- [basic.string.general]/2: a specialization of `basic_string` is a contiguous
container: its elements are stored contiguously, so `&*(s.begin() + n) ==
&*s.begin() + n` for every `n` in `[0, s.size())`. -/
def BasicString.Iterator (_C : Type) := Addr

def BasicString.begin {C : Type} (s : BasicString C) : Addr := s.data

theorem BasicString.begin_add (C : Type) (s : BasicString C) (n : Nat) :
    ((s.begin : BasicString.Iterator C) : Addr) + n = s.data + n := rfl

/-- [basic.string.general]/2 through the `Lang` oracle: `basic_string<charT,
traits, Allocator>` is a contiguous container. -/
def BasicString.isContiguousContainer (L : Lang) (bs : CppType) : Prop :=
  L.modelsContiguousRange bs ∧ L.isContainer bs

/-! ## [string.require] General requirements -/

/-! ## [basic.string.general]/3–5: invariants, deduction guides, iterators -/

/-- [basic.string.general]/3: in all cases `[data(), data() + size())` is a valid
range, `data() + size()` points at an object with value `charT()` (the null
terminator), and `size() <= capacity()`. -/
structure StringInvariants (X : Traits) (m : Mem X.char_type) (s : BasicString X.char_type) : Prop where
  /-- `[data(), data() + size())` is a valid range. -/
  validRange : ValidRange m s.data s.size
  /-- `data() + size()` points at an object with value `charT()`. -/
  nullTerminator : m (s.data + s.size) = X.charDefault
  /-- `size() <= capacity()`. -/
  size_le_capacity : s.size ≤ s.capacity

theorem StringInvariants.ofStorage (X : Traits) (m : Mem X.char_type) (s : BasicString X.char_type)
    (h : m (s.data + s.size) = X.charDefault) : StringInvariants X m s :=
  ⟨validRange_all m s.data s.size, h, s.size_le_capacity⟩

/-- [basic.string.general]/3: the null terminator has been modified when the
memory state at `data() + size()` differs from `charT()`. -/
def NullTerminatorModified (X : Traits) (m' : Mem X.char_type) (s : BasicString X.char_type) : Prop :=
  m' (s.data + s.size) ≠ X.charDefault

/-- [basic.string.general]/3: the program has undefined behaviour if the null
terminator is modified to any value other than `charT()`. -/
theorem nullTerminatorModified_ub (L : Lang) (X : Traits) (m' : Mem X.char_type)
    (s : BasicString X.char_type) (h : NullTerminatorModified X m' s)
    (Lub : NullTerminatorModificationIsUb L) :
    L.undefinedBehaviour (NullTerminatorModified X m' s) :=
    Lub _ h

/-- [basic.string.general]/4: a deduction guide for `basic_string`. -/
structure StringDeductionGuide where
  /-- Deduced `basic_string` specialization. -/
  deduced : CppType
  /-- `allocator_traits<Allocator>::size_type` of the deduced specialization. -/
  allocator : CppType
  /-- The guide's constraints. -/
  constraints : Prop

/-- [basic.string.general]/4: a `size_type` parameter type of a `basic_string`
deduction guide refers to the `size_type` member type of the deduced type. -/
def StringDeductionGuide.sizeType (L : Lang) (g : StringDeductionGuide) : CppType :=
  L.allocatorSizeType g.allocator

/-- [basic.string.general]/4: every `size_type` parameter of a guide is
`allocator_traits<Allocator>::size_type` of the deduced type. -/
theorem stringDeductionGuide_sizeType (L : Lang) (g : StringDeductionGuide) :
    g.sizeType L = L.allocatorSizeType g.allocator := rfl

/-- [basic.string.general]/5: `iterator` and `const_iterator` of a `basic_string`
specialization meet the constexpr iterator requirements. -/
structure BasicStringIteratorTypes (L : Lang) where
  /-- `basic_string::iterator`. -/
  iterator : CppType
  /-- `basic_string::const_iterator`. -/
  constIterator : CppType
  /-- `iterator` meets the constexpr iterator requirements. -/
  iterator_constexpr : L.constexprIterator iterator
  /-- `const_iterator` meets the constexpr iterator requirements. -/
  constIterator_constexpr : L.constexprIterator constIterator

theorem BasicStringIteratorTypes.constexpr (L : Lang) (t : BasicStringIteratorTypes L) :
    L.constexprIterator t.iterator ∧ L.constexprIterator t.constIterator :=
  ⟨t.iterator_constexpr, t.constIterator_constexpr⟩

/-- [string.require]/1: an operation that would cause `size()` to exceed
`max_size()` throws `length_error`. -/
def ThrowsLengthError {α : Type} (op : Outcome α) : Prop := op = .error lengthError

/-- [string.require]/1: every growth operation that would exceed `max_size()`
throws. Modelled for an operation that appends `k` elements. -/
def GrowWithinMaxSize (C : Type)
    (grow : Mem C → BasicString C → Nat → Outcome (Nat × Mem C × BasicString C)) : Prop :=
  ∀ m s k, s.size + k > s.maxSize → ThrowsLengthError (grow m s k)

/-- The observable state after an operation: unchanged when it threw. -/
def StateAfter (m : Mem C) (s : BasicString C)
    (r : Outcome (α × Mem C × BasicString C)) : Mem C × BasicString C :=
  match r with
  | .ok (_, m', s') => (m', s')
  | .error _ => (m, s)

/-- [string.require]/2: if any member function or operator of `basic_string`
throws an exception, that function or operator has no other effect on the
`basic_string` object. -/
theorem StateAfter_error (m : Mem C) (s : BasicString C) (e : String)
    (r : Outcome (α × Mem C × BasicString C)) (h : r = .error e) :
    StateAfter m s r = (m, s) := by
  simp only [StateAfter, h]

/-- [string.require]/3: every `basic_string<charT, traits, Allocator>` uses an
object of type `Allocator` to allocate and free storage; `traits` meets the
character traits requirements; the program is ill-formed if
`Allocator::value_type` is not `charT` or if `traits::char_type` is not `charT`. -/
structure BasicStringSpecialization (L : Lang) where
  /-- `charT`. -/
  charT : Type
  /-- `charT` as a C++ type. -/
  charTCpp : CppType
  /-- `traits`. -/
  traits : Traits
  /-- `Allocator`. -/
  allocator : CppType
  /-- `basic_string<charT, traits, Allocator>`. -/
  stringType : CppType
  /-- `traits::char_type` is `charT`; otherwise the program is ill-formed. -/
  char_type : traits.char_type = charT
  /-- No traits expression exits via an exception. -/
  exits : TraitsExpr traits → Prop
  /-- `traits` meets the character traits requirements. -/
  traitsReq : TraitsReq traits exits
  /-- `Allocator::value_type` is `charT`; otherwise the program is ill-formed. -/
  allocatorValueType : L.allocatorValueType allocator = charTCpp
  /-- The allocator is obtained as described in [container.reqmts]. -/
  allocatorObtained : L.allocatorObtained allocator stringType

/-- [string.require]/3, note: every specialization is an allocator-aware
container that does not use the allocator's `construct` and `destroy`
member functions. -/
def AllocatorAwareNoConstructDestroy (L : Lang) (bs : BasicStringSpecialization L) : Prop :=
  L.allocatorAware bs.stringType ∧ ¬ L.usesConstructDestroy bs.stringType

/-- The member functions that are excepted from the invalidation rule
([string.require]/4). -/
def nonInvalidatingMembers : List String :=
  ["operator[]", "at", "data", "front", "back", "begin", "rbegin", "end", "rend"]

/-- [string.require]/4: references, pointers and iterators referring to the
elements may be invalidated by (a) passing the string as an argument to any
standard library function taking a reference to non-const `basic_string`, and
(b) calling non-const member functions other than the excepted ones. -/
def MayInvalidate (L : Lang) (callee : CppType) (member : String) (isConst : Bool) : Prop :=
  (L.takesNonConstStringRef callee) ∨ (¬ isConst ∧ member ∉ nonInvalidatingMembers)

/-- The excepted members never invalidate. -/
theorem nonInvalidatingMembers_no_invalidation (_L : Lang) (member : String)
    (h : member ∈ nonInvalidatingMembers) (isConst : Bool) :
    ¬ (¬ isConst ∧ member ∉ nonInvalidatingMembers) := by
  rintro ⟨_, hn⟩
  exact hn h

/-- Count of the excepted members. -/
theorem nonInvalidatingMembers_length : nonInvalidatingMembers.length = 9 := rfl

end CppStd.Strings.Part01

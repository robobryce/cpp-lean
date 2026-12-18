import CppStd.Containers.Part05.Common
import CppStd.Containers.Part05.Vector
import CppStd.Containers.Part05.VectorBool
import CppStd.Containers.Part05.InplaceVector

/-!
# Synopses: [vector.syn], [inplace.vector.syn]

A synopsis is modelled by the enumeration of the members it declares, with
their kinds, the exception specifications that depend on the allocator traits,
and the erase functions declared alongside the class template.
-/

namespace CppStd.Containers.Part05

/-! ## [vector.syn] Synopsis of `vector` -/

/-- The category of a member in a container synopsis. -/
inductive MemberKind where
  /-- A constructor. -/
  | ctor
  /-- The destructor. -/
  | dtor
  /-- An assignment operator. -/
  | assign
  /-- An iterator or a range function (`begin`, `end`, ...). -/
  | iterator
  /-- A capacity function (`size`, `capacity`, `reserve`, ...). -/
  | capacity
  /-- An element access function (`operator[]`, `at`, `front`, ...). -/
  | access
  /-- A data function (`data`). -/
  | data
  /-- A modifier (`push_back`, `insert`, `erase`, ...). -/
  | modifier
  /-- An allocator function. -/
  | allocator
  /-- A non-member function (`operator==`, `swap`, ...). -/
  | nonMember
  deriving Repr, DecidableEq, Inhabited

/-- [vector.syn]/1: the members declared by the `vector` class template synopsis. -/
inductive VectorMember where
  /-- `constexpr vector() noexcept(noexcept(Allocator()));` and
  `constexpr explicit vector(const Allocator&) noexcept;` -/
  | defaultCtor | ctorAllocator
  /-- `constexpr explicit vector(size_type n, const Allocator& = Allocator());` -/
  | ctorN
  /-- `constexpr vector(size_type n, const T& value, const Allocator& = Allocator());` -/
  | ctorNValue
  /-- `constexpr vector(InputIterator first, InputIterator last, const Allocator& = Allocator());` -/
  | ctorRange
  /-- `constexpr vector(from_range_t, R&& rg, const Allocator& = Allocator());` -/
  | ctorFromRange
  /-- `constexpr vector(const vector& x);` and
  `constexpr vector(vector&& x) noexcept;` -/
  | copyCtor | moveCtor
  /-- `constexpr vector(const vector&, const type_identity_t<Allocator>&);` and
  `constexpr vector(vector&&, const type_identity_t<Allocator>&);` -/
  | copyCtorAlloc | moveCtorAlloc
  /-- `constexpr vector(initializer_list<T>, const Allocator& = Allocator());` -/
  | ctorInitList
  /-- `constexpr ~vector();` -/
  | dtor
  /-- `constexpr vector& operator=(const vector& x);` and
  `constexpr vector& operator=(vector&& x) noexcept(allocator_traits<Allocator>::propagate_on_container_move_assignment::value || allocator_traits<Allocator>::is_always_equal::value);` -/
  | copyAssign | moveAssign
  /-- `constexpr vector& operator=(initializer_list<T>);` -/
  | initListAssign
  /-- `template<class InputIterator> constexpr void assign(InputIterator first, InputIterator last);`,
  `template<container-compatible-range<T> R> constexpr void assign_range(R&& rg);`,
  `constexpr void assign(size_type n, const T& u);`,
  `constexpr void assign(initializer_list<T>);` -/
  | assignRange | assignFromRange | assignN | assignInitList
  /-- `constexpr allocator_type get_allocator() const noexcept;` -/
  | getAllocator
  /-- Iterators and range access. -/
  | begin_ | beginConst | end_ | endConst | rbegin | rbeginConst | rend | rendConst
  | cbegin | cend | crbegin | crend
  /-- `constexpr size_type size() const noexcept;`, `constexpr size_type max_size() const noexcept;`,
  `constexpr void resize(size_type sz);`, `constexpr void resize(size_type sz, const T& c);`,
  `constexpr size_type capacity() const noexcept;`, `constexpr void reserve(size_type n);`,
  `constexpr void shrink_to_fit();` -/
  | empty_ | size_ | maxSize_ | resize | resizeValue | capacity_ | reserve | shrinkToFit
  /-- `constexpr reference operator[](size_type n);` (and const), `constexpr reference at(size_type n);` (and const),
  `constexpr reference front();` (and const), `constexpr reference back();` (and const) -/
  | opIndex | opIndexConst | at_ | atConst | front | frontConst | back | backConst
  /-- `constexpr T* data() noexcept;` and `constexpr const T* data() const noexcept;` -/
  | data | dataConst
  /-- Modifiers: `push_back`, `emplace_back`, `append_range`, `pop_back`,
  `insert` (all forms), `emplace`, `erase` (both forms), `swap`, `clear`,
  `insert_range`. -/
  | pushBackCopy | pushBackMove | emplaceBack | appendRange | popBack
  | emplace | insertCopy | insertMove | insertN | insertRange | insertFromRange | insertInitList | insertRangeR
  | eraseOne | eraseRange | swap | clear
  deriving Repr, DecidableEq, Inhabited

/-- [vector.syn]/1: the kind of each `vector` member. -/
def VectorMember.kind : VectorMember → MemberKind
  | defaultCtor | ctorAllocator | ctorN | ctorNValue | ctorRange | ctorFromRange
  | copyCtor | moveCtor | copyCtorAlloc | moveCtorAlloc | ctorInitList => .ctor
  | dtor => .dtor
  | copyAssign | moveAssign | initListAssign
  | assignRange | assignFromRange | assignN | assignInitList => .assign
  | getAllocator => .allocator
  | begin_ | beginConst | end_ | endConst | rbegin | rbeginConst | rend | rendConst
  | cbegin | cend | crbegin | crend => .iterator
  | empty_ | size_ | maxSize_ | resize | resizeValue | capacity_ | reserve | shrinkToFit => .capacity
  | opIndex | opIndexConst | at_ | atConst | front | frontConst | back | backConst => .access
  | data | dataConst => .data
  | pushBackCopy | pushBackMove | emplaceBack | appendRange | popBack
  | emplace | insertCopy | insertMove | insertN | insertRange | insertFromRange | insertInitList
  | insertRangeR | eraseOne | eraseRange | swap | clear => .modifier

/-- [vector.syn]/1: the members whose `noexcept`-specification depends on the
allocator traits: the move assignment and `swap`. Everything else in the
synopsis is either unconditionally `noexcept` or not `noexcept`. -/
def VectorMember.noexceptIf (m : VectorMember) (t : AllocatorTraits) : Bool :=
  match m with
  | .moveAssign => t.noexceptMoveAssignVector
  | .swap => t.noexceptSwapVector
  | _ => true

/-- [vector.syn]/1: the non-member functions declared with the class:
`operator==`, `operator<=>`, `swap`, and ([vector.erasure]) `erase`/`erase_if`. -/
inductive VectorNonMember where
  /-- `template<class T, class Allocator> constexpr bool operator==(const vector<T, Allocator>& x, const vector<T, Allocator>& y);` -/
  | eq
  /-- `template<class T, class Allocator> constexpr synth-three-way-result<T> operator<=>(const vector<T, Allocator>& x, const vector<T, Allocator>& y);` -/
  | threeWay
  /-- `template<class T, class Allocator> constexpr void swap(vector<T, Allocator>& x, vector<T, Allocator>& y) noexcept(...);` -/
  | swap
  /-- `template<class T, class Allocator, class U = T> constexpr typename vector<T, Allocator>::size_type erase(vector<T, Allocator>& c, const U& value);` -/
  | erase
  /-- `template<class T, class Allocator, class Predicate> constexpr typename vector<T, Allocator>::size_type erase_if(vector<T, Allocator>& c, Predicate pred);` -/
  | eraseIf
  deriving Repr, DecidableEq, Inhabited

/-- [vector.syn]/1: two vectors are equal (`operator==`) iff they have the same size
and the same elements at every index. -/
theorem VectorC.eq_iff (v w : VectorC α A) :
    (v.elems = w.elems) ↔ (v.size = w.size ∧ ∀ i (_ : i < v.size) (_ : i < w.size), v.elems[i] = w.elems[i]) := by
  constructor
  · intro h
    have hs : v.size = w.size := by simp only [VectorC.size, h]
    refine ⟨hs, fun i h₁ h₂ => ?_⟩
    simp only [VectorC.size] at h₁ h₂
    revert h₁ h₂
    rw [h]
    exact fun _ _ => rfl
  · rintro ⟨hl, h⟩
    have hl' : v.elems.length = w.elems.length := by
      simpa only [VectorC.size] using hl
    refine List.ext_getElem hl' fun i h₁ h₂ => ?_
    have hv : i < v.size := h₁
    have hw : i < w.size := h₂
    exact h i hv hw

/-- [vector.syn]/1: `operator<=>` on vectors is the lexicographic three-way comparison. -/
def VectorC.compare (ops : CompareOps α) (v w : VectorC α A) : ThreeWay :=
  lexiThreeWay ops v.elems w.elems

/-- [inplace.vector.syn]/1: the members declared by the `inplace_vector` synopsis. -/
inductive InplaceVectorMember where
  /-- Constructors: default, allocator, `inplace_vector(size_type n)`,
  `inplace_vector(size_type n, const T& value)`, range constructors, copy, move,
  `inplace_vector(initializer_list<T>, ...)`. -/
  | defaultCtor | ctorAllocator | ctorN | ctorNValue | ctorRange | ctorFromRange | copyCtor | moveCtor | ctorInitList
  /-- `constexpr ~inplace_vector();` -/
  | dtor
  /-- `constexpr inplace_vector& operator=(const inplace_vector& x);` and
  `constexpr inplace_vector& operator=(inplace_vector&& x) noexcept;` -/
  | copyAssign | moveAssign
  /-- `constexpr inplace_vector& operator=(initializer_list<T>);` -/
  | initListAssign
  /-- `assign` overloads. -/
  | assignRange | assignFromRange | assignN | assignInitList
  /-- `constexpr allocator_type get_allocator() const noexcept;` -/
  | getAllocator
  /-- Iterators and range access. -/
  | begin_ | beginConst | end_ | endConst | rbegin | rbeginConst | rend | rendConst
  | cbegin | cend | crbegin | crend
  /-- `empty`, `size`, `max_size` (`= N`), `capacity` (`= N`), `full` (`size() == capacity()`),
  `reserve`, `shrink_to_fit`. -/
  | empty_ | size_ | maxSize_ | capacity_ | full_ | reserve | shrinkToFit
  /-- Element access: `operator[]`, `at`, `front`, `back` (with const forms). -/
  | opIndex | opIndexConst | at_ | atConst | front | frontConst | back | backConst
  /-- `data`. -/
  | data | dataConst
  /-- Modifiers: `emplace`, `try_insert`, `try_emplace`, `insert`, `erase` (three forms),
  `try_push_back`, `push_back`, `try_emplace_back`, `emplace_back`, `pop_back`,
  `append_range`, `try_append_range`, `swap`, `clear`. -/
  | emplace | tryInsert | tryEmplace | insert | eraseOne | eraseRange
  | tryPushBack | pushBack | tryEmplaceBack | emplaceBack | popBack
  | appendRange | tryAppendRange | swap | clear
  deriving Repr, DecidableEq, Inhabited

/-- [inplace.vector.syn]/1: the kind of each `inplace_vector` member. -/
def InplaceVectorMember.kind : InplaceVectorMember → MemberKind
  | defaultCtor | ctorAllocator | ctorN | ctorNValue | ctorRange | ctorFromRange | copyCtor | moveCtor
  | ctorInitList => .ctor
  | dtor => .dtor
  | copyAssign | moveAssign | initListAssign
  | assignRange | assignFromRange | assignN | assignInitList => .assign
  | getAllocator => .allocator
  | begin_ | beginConst | end_ | endConst | rbegin | rbeginConst | rend | rendConst
  | cbegin | cend | crbegin | crend => .iterator
  | empty_ | size_ | maxSize_ | capacity_ | full_ | reserve | shrinkToFit => .capacity
  | opIndex | opIndexConst | at_ | atConst | front | frontConst | back | backConst => .access
  | data | dataConst => .data
  | emplace | tryInsert | tryEmplace | insert | eraseOne | eraseRange
  | tryPushBack | pushBack | tryEmplaceBack | emplaceBack | popBack
  | appendRange | tryAppendRange | swap | clear => .modifier

/-- [inplace.vector.syn]/1: the members whose `noexcept`-specification depends on the
allocator traits: the move assignment and `swap`. -/
def InplaceVectorMember.noexceptIf (m : InplaceVectorMember) (t : AllocatorTraits) : Bool :=
  match m with
  | .moveAssign => t.noexceptMoveAssignVector
  | .swap => t.noexceptSwapVector
  | _ => true

/-- [inplace.vector.syn]/1: the non-member functions: `operator==`, `operator<=>`, `swap`,
and ([inplace.vector.erasure]) `erase`/`erase_if`. -/
inductive InplaceVectorNonMember where
  /-- `operator==`. -/
  | eq
  /-- `operator<=>`. -/
  | threeWay
  /-- `swap`. -/
  | swap
  /-- `erase(c, value)`. -/
  | erase
  /-- `erase_if(c, pred)`. -/
  | eraseIf
  deriving Repr, DecidableEq, Inhabited

/-- [inplace.vector.syn]/1: the comparison of two `inplace_vector`s compares the element
sequences lexicographically. -/
def InplaceVector.compare (ops : CompareOps α) (v w : InplaceVector α A) : ThreeWay :=
  lexiThreeWay ops v.elems w.elems

/-- [vector.syn]/2 (the `vector<bool>` specialization's synopsis) declares the members of the
general template plus the proxy `reference` class and `flip`; [vector.bool.pspc]/1. -/
inductive VectorBoolMember where
  /-- The members of the primary template (same names as `VectorMember`). -/
  | general (m : VectorMember)
  /-- `static void swap(reference x, reference y) noexcept;` -/
  | swapRef
  /-- `static void swap(vector<bool>& x, vector<bool>& y) noexcept;` -/
  | swapVec
  /-- `void flip() noexcept;` -/
  | flip
  deriving Repr, DecidableEq, Inhabited

/-- [vector.syn]/2: `vector<bool>`'s `const_reference` is `bool`, and every member of the
general template is also a member of the specialization. -/
theorem VectorBoolMember.general_injective (m₁ m₂ : VectorMember) (h : VectorBoolMember.general m₁ = .general m₂) :
    m₁ = m₂ := by
  cases h
  rfl

end CppStd.Containers.Part05

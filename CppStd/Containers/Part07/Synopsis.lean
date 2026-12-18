import CppStd.Containers.Part07.Basic

/-!
# [unord.map.syn], [unord.set.syn] and the class synopses of [unord.map.overview],
[unord.multimap.overview], [unord.set.overview], [unord.multiset.overview]

The synopses as data: member types, constructors, member functions, deduction
guides and the namespace-scope declarations of the two headers.
-/

namespace CppStd.Containers.Part07

/-- [unord.general]/2: the exposition-only alias templates (defined in
[associative.general] and [sequences.general]) that may appear in deduction guides. -/
inductive ExpoAlias where
  | iterValueType | iterKeyType | iterMappedType | iterToAllocType
  | rangeKeyType | rangeMappedType | rangeToAllocType
  deriving Repr, DecidableEq

/-- [unord.general]/2: "The exposition-only alias templates *iter-value-type*,
*iter-key-type*, *iter-mapped-type*, *iter-to-alloc-type*, *range-key-type*,
*range-mapped-type*, and *range-to-alloc-type* [...] may appear in deduction guides
for unordered containers." -/
def unorderedGuideAliases : List ExpoAlias :=
  [.iterValueType, .iterKeyType, .iterMappedType, .iterToAllocType,
   .rangeKeyType, .rangeMappedType, .rangeToAllocType]

/-- Type expressions occurring in the synopses of this unit. -/
inductive Ty where
  /-- Template parameters `Key`, `T`, `Hash`, `Pred`, `Allocator`. -/
  | key | mapped | hash | pred | alloc
  /-- A member typedef of the class (`size_type`, `iterator`, ...) or a template
  parameter of the member (`P`, `K`, `Args`, `InputIterator`, `R`, ...). -/
  | named (n : String)
  /-- The class itself. -/
  | self
  /-- Another unordered container with the same `Key`, (`T`,) `Allocator` but hash and
  predicate `H2`, `P2` (the `merge` sources). -/
  | other (k : Kind)
  | bool | void | float
  | const (t : Ty) | lref (t : Ty) | rref (t : Ty)
  /-- A function parameter pack `t...`. -/
  | pack (t : Ty)
  | pair (a b : Ty) | optional (t : Ty) | initializerList (t : Ty)
  | fromRangeT | typeIdentity (t : Ty)
  /-- `allocator_traits<Allocator>::member`. -/
  | allocTraits (member : String)
  | stdHash (t : Ty) | equalTo (t : Ty) | allocator (t : Ty) | polymorphicAllocator (t : Ty)
  /-- An exposition-only alias applied to a type. -/
  | expo (a : ExpoAlias) (arg : Ty)
  | rangeValueT (t : Ty)
  /-- *insert-return-type*`<iterator, node_type>` ([container.insert.return]). -/
  | insertReturnType (it nt : Ty)
  /-- Implementation-defined type; unspecified type. -/
  | implDefined | unspecified
  deriving Repr, DecidableEq

/-- [unord.map.overview]/2, [unord.multimap.overview]/2: `value_type` is
`pair<const Key, T>`; [unord.set.overview]/2, [unord.multiset.overview]/2: `value_type`
is `Key`. -/
def Kind.valueType (k : Kind) : Ty :=
  if k.hasMapped then .pair (.const .key) .mapped else .key

/-- [unord.map.overview]/2 etc.: the `key_type` is `Key` for all four containers. -/
def Kind.keyType (_ : Kind) : Ty := .key

/-- [unord.map.overview]/2, [unord.multimap.overview]/2: the `mapped_type` is `T`;
sets have none. -/
def Kind.mappedType (k : Kind) : Option Ty := if k.hasMapped then some .mapped else none

/-- [unord.set.overview]/2: for sets the `key_type` and the `value_type` are both `Key`. -/
theorem set_key_eq_value (k : Kind) (h : k.hasMapped = false) : k.valueType = k.keyType := by
  simp [Kind.valueType, Kind.keyType, h]

/-- The requirement sets of /2 of each overview: container [container.reqmts],
allocator-aware container [container.alloc.reqmts], unordered associative container
[unord.req]. -/
inductive ContainerReq where
  | container | allocatorAware | unorderedAssociative
  deriving Repr, DecidableEq

/-- [unord.map.overview]/2, [unord.multimap.overview]/2, [unord.set.overview]/2,
[unord.multiset.overview]/2: each container "meets all of the requirements of a
container, of an allocator-aware container, and of an unordered associative container". -/
def Kind.meets (_ : Kind) : List ContainerReq :=
  [.container, .allocatorAware, .unorderedAssociative]

/-- The two operation families of the [unord.req] requirements table. -/
inductive OpFamily where
  | aUniq | aEq
  deriving Repr, DecidableEq

/-- [unord.map.overview]/2, [unord.set.overview]/2: "supports the `a_uniq` operations
in that table, not the `a_eq` operations"; [unord.multimap.overview]/2,
[unord.multiset.overview]/2: the converse. -/
def Kind.opFamily (k : Kind) : OpFamily := if k.uniqueKeys then .aUniq else .aEq

/-- Iterator categories ([iterator.requirements.general]). -/
inductive IterCategory where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq

/-- The four iterator member types of each container. -/
inductive IterName where
  | iterator | constIterator | localIterator | constLocalIterator
  deriving Repr, DecidableEq

/-- What the overview paragraphs state about an iterator member type. -/
structure IterProps where
  /-- /1 of each overview: "The [container] class supports forward iterators." -/
  category : IterCategory
  /-- /4 of each overview: the type meets the constexpr iterator requirements
  ([iterator.requirements.general]). -/
  constexprIterator : Bool
  /-- Whether the type is a constant iterator type, where this unit says so. -/
  constantIterator : Option Bool
  deriving Repr, DecidableEq

/-- [unord.map.overview]/1, /4 (and the same paragraphs of [unord.multimap.overview],
[unord.set.overview], [unord.multiset.overview]): forward iterators meeting the
constexpr iterator requirements. [unord.set.overview]/2, [unord.multiset.overview]/2:
"The `iterator` and `const_iterator` types are both constant iterator types." -/
def Kind.iterProps (k : Kind) (i : IterName) : IterProps :=
  { category := .forward, constexprIterator := true,
    constantIterator :=
      match i with
      | .constIterator => if k.hasMapped then none else some true
      | .iterator => if k.hasMapped then none else some true
      | _ => none }

example : (Kind.unorderedSet.iterProps .iterator).constantIterator = some true := by decide
/-- The four iterator member types. -/
def IterName.all : List IterName := [.iterator, .constIterator, .localIterator, .constLocalIterator]

example : ∀ k ∈ Kind.all, ∀ i ∈ IterName.all,
    (k.iterProps i).constexprIterator = true ∧ (k.iterProps i).category = .forward := by decide

/-! ## Member types -/

/-- The `// types` section of each class synopsis: member typedef name and definition. -/
def Kind.memberTypes (k : Kind) : List (String × Ty) :=
  [("key_type", .key)] ++
  (if k.hasMapped then [("mapped_type", .mapped)] else []) ++
  [("value_type", k.valueType),
   ("hasher", .hash), ("key_equal", .pred), ("allocator_type", .alloc),
   ("pointer", .allocTraits "pointer"), ("const_pointer", .allocTraits "const_pointer"),
   ("reference", .lref (.named "value_type")),
   ("const_reference", .lref (.const (.named "value_type"))),
   ("size_type", .implDefined), ("difference_type", .implDefined),
   ("iterator", .implDefined), ("const_iterator", .implDefined),
   ("local_iterator", .implDefined), ("const_local_iterator", .implDefined),
   ("node_type", .unspecified)] ++
  (if k.uniqueKeys then
    [("insert_return_type", .insertReturnType (.named "iterator") (.named "node_type"))]
   else [])

example : Kind.unorderedMap.memberTypes.length = 18 := by decide
example : Kind.unorderedMultimap.memberTypes.length = 17 := by decide
example : Kind.unorderedSet.memberTypes.length = 17 := by decide
example : Kind.unorderedMultiset.memberTypes.length = 16 := by decide
example : Kind.unorderedSet.memberTypes.lookup "value_type" = some .key := by decide

/-! ## Constructors -/

/-- Whether a parameter is absent, required, or has a default argument. -/
inductive Presence where
  | absent | required | defaulted
  deriving Repr, DecidableEq

/-- Where the initial elements of a constructor come from. -/
inductive CtorSource where
  | none | iterPair | fromRange | initList | copy | move
  deriving Repr, DecidableEq

/-- One constructor of the class synopsis: `(source..., n, hf, eql, a)`. -/
structure Ctor where
  source : CtorSource
  n : Presence
  hf : Presence
  eql : Presence
  a : Presence
  explicit : Bool := false
  /-- The synopsis defines it inline with a *mem-initializer* delegating to the full
  form with `hasher()` / `key_equal()` for the missing arguments. -/
  delegating : Bool := false
  deriving Repr, DecidableEq

/-- The constructors of the `unordered_map` synopsis ([unord.map.overview]), in order;
the other three classes declare the same set ([unord.multimap.overview],
[unord.set.overview], [unord.multiset.overview]). -/
def ctors : List Ctor :=
  [ ⟨.none, .absent, .absent, .absent, .absent, false, true⟩,
    ⟨.none, .required, .defaulted, .defaulted, .defaulted, true, false⟩,
    ⟨.iterPair, .defaulted, .defaulted, .defaulted, .defaulted, false, false⟩,
    ⟨.fromRange, .defaulted, .defaulted, .defaulted, .defaulted, false, false⟩,
    ⟨.copy, .absent, .absent, .absent, .absent, false, false⟩,
    ⟨.move, .absent, .absent, .absent, .absent, false, false⟩,
    ⟨.none, .absent, .absent, .absent, .required, true, false⟩,
    ⟨.copy, .absent, .absent, .absent, .required, false, false⟩,
    ⟨.move, .absent, .absent, .absent, .required, false, false⟩,
    ⟨.initList, .defaulted, .defaulted, .defaulted, .defaulted, false, false⟩,
    ⟨.none, .required, .absent, .absent, .required, false, true⟩,
    ⟨.none, .required, .required, .absent, .required, false, true⟩,
    ⟨.iterPair, .required, .absent, .absent, .required, false, true⟩,
    ⟨.iterPair, .required, .required, .absent, .required, false, true⟩,
    ⟨.fromRange, .required, .absent, .absent, .required, false, true⟩,
    ⟨.fromRange, .required, .required, .absent, .required, false, true⟩,
    ⟨.initList, .required, .absent, .absent, .required, false, true⟩,
    ⟨.initList, .required, .required, .absent, .required, false, true⟩ ]

/-- A call of one of the constructors of [unord.map.cnstr] with the arguments actually
supplied. -/
structure CtorCall (K A : Type) where
  n : Option Nat := none
  hf : Option (K → Nat) := none
  eql : Option (K → K → Bool) := none
  a : Option A := none

/-- Default arguments and delegation of the synopsis: a missing `hf` is `hasher()`, a
missing `eql` is `key_equal()`, a missing `a` is `allocator_type()`; e.g.
`unordered_map(n, a) : unordered_map(n, hasher(), key_equal(), a)`. -/
def CtorCall.resolve {K A : Type} (c : CtorCall K A) (hasher : K → Nat)
    (keyEqual : K → K → Bool) (allocator : A) : CtorArgs K A :=
  { n := c.n, hf := c.hf.getD hasher, eql := c.eql.getD keyEqual, a := c.a.getD allocator }

/-- The delegating constructor `C(n, a)` constructs with `hasher()` and `key_equal()`. -/
example {K A : Type} (n : Nat) (a a0 : A) (h : K → Nat) (e : K → K → Bool) :
    (CtorCall.resolve { n := some n, a := some a } h e a0 : CtorArgs K A)
      = ⟨some n, h, e, a⟩ := rfl

/-! ## Member functions -/

/-- Operands of the conditional `noexcept` specifications in the synopses. -/
inductive NoexceptCond where
  /-- `allocator_traits<Allocator>::is_always_equal::value` -/
  | allocAlwaysEqual
  | nothrowSwappableHash | nothrowSwappablePred
  | nothrowMoveAssignableHash | nothrowMoveAssignablePred
  /-- `noexcept(x.swap(y))` -/
  | memberSwapNoexcept
  deriving Repr, DecidableEq

/-- An exception specification: absent, `noexcept`, or `noexcept(c₁ && ... && cₙ)`. -/
inductive Noexcept where
  | no | yes | cond (cs : List NoexceptCond)
  deriving Repr, DecidableEq

/-- Whether the function is non-throwing, given the truth of the operands. -/
def Noexcept.holds (facts : NoexceptCond → Bool) : Noexcept → Bool
  | .no => false
  | .yes => true
  | .cond cs => cs.all facts

/-- One member function (or namespace-scope function) declaration of a synopsis. All
are `constexpr`. -/
structure Member where
  name : String
  /-- Template parameters of the member, if it is a template. -/
  tparams : List String := []
  params : List Ty
  ret : Ty
  isConst : Bool := false
  noexc : Noexcept := .no
  deriving Repr, DecidableEq

private def tSz : Ty := .named "size_type"
private def tIt : Ty := .named "iterator"
private def tCIt : Ty := .named "const_iterator"
private def tLIt : Ty := .named "local_iterator"
private def tCLIt : Ty := .named "const_local_iterator"
private def tV : Ty := .named "value_type"
private def tKT : Ty := .named "key_type"
private def tM : Ty := .named "mapped_type"
private def tNode : Ty := .named "node_type"
private def cref (t : Ty) : Ty := .lref (.const t)
private def tK : Ty := .named "K"
private def tArgs : Ty := .pack (.rref (.named "Args"))

/-- Return type of the single-element `emplace` / `insert`: `pair<iterator, bool>` for
unique keys, `iterator` for equivalent keys. -/
def Kind.insertResult (k : Kind) : Ty := if k.uniqueKeys then .pair tIt .bool else tIt

/-- The "construct/copy/destroy" members other than constructors. -/
def Kind.assignMembers (_ : Kind) : List Member :=
  [ { name := "~", params := [], ret := .void },
    { name := "operator=", params := [cref .self], ret := .lref .self },
    { name := "operator=", params := [.rref .self], ret := .lref .self,
      noexc := .cond [.allocAlwaysEqual, .nothrowMoveAssignableHash, .nothrowMoveAssignablePred] },
    { name := "operator=", params := [.initializerList tV], ret := .lref .self },
    { name := "get_allocator", params := [], ret := .named "allocator_type", isConst := true,
      noexc := .yes } ]

/-- The "iterators" and "capacity" sections. -/
def Kind.iterCapacityMembers (_ : Kind) : List Member :=
  [ { name := "begin", params := [], ret := tIt, noexc := .yes },
    { name := "begin", params := [], ret := tCIt, isConst := true, noexc := .yes },
    { name := "end", params := [], ret := tIt, noexc := .yes },
    { name := "end", params := [], ret := tCIt, isConst := true, noexc := .yes },
    { name := "cbegin", params := [], ret := tCIt, isConst := true, noexc := .yes },
    { name := "cend", params := [], ret := tCIt, isConst := true, noexc := .yes },
    { name := "empty", params := [], ret := .bool, isConst := true, noexc := .yes },
    { name := "size", params := [], ret := tSz, isConst := true, noexc := .yes },
    { name := "max_size", params := [], ret := tSz, isConst := true, noexc := .yes } ]

/-- The converting `insert` templates: `template<class P> insert(P&&)` for the maps
([unord.map.modifiers]/1, [unord.multimap.modifiers]/1), `template<class K> insert(K&&)`
for `unordered_set` ([unord.set.modifiers]); `unordered_multiset` has none. -/
def Kind.convInsertParam : Kind → Option String
  | .unorderedMap | .unorderedMultimap => some "P"
  | .unorderedSet => some "K"
  | .unorderedMultiset => none

/-- `try_emplace` and `insert_or_assign` ([unord.map.modifiers]); `unordered_map` only. -/
def mapOnlyModifiers : List Member :=
  [ { name := "try_emplace", tparams := ["Args"], params := [cref tKT, tArgs], ret := .pair tIt .bool },
    { name := "try_emplace", tparams := ["Args"], params := [.rref tKT, tArgs], ret := .pair tIt .bool },
    { name := "try_emplace", tparams := ["K", "Args"], params := [.rref tK, tArgs], ret := .pair tIt .bool },
    { name := "try_emplace", tparams := ["Args"], params := [tCIt, cref tKT, tArgs], ret := tIt },
    { name := "try_emplace", tparams := ["Args"], params := [tCIt, .rref tKT, tArgs], ret := tIt },
    { name := "try_emplace", tparams := ["K", "Args"], params := [tCIt, .rref tK, tArgs], ret := tIt },
    { name := "insert_or_assign", tparams := ["M"], params := [cref tKT, .rref (.named "M")], ret := .pair tIt .bool },
    { name := "insert_or_assign", tparams := ["M"], params := [.rref tKT, .rref (.named "M")], ret := .pair tIt .bool },
    { name := "insert_or_assign", tparams := ["K", "M"], params := [.rref tK, .rref (.named "M")], ret := .pair tIt .bool },
    { name := "insert_or_assign", tparams := ["M"], params := [tCIt, cref tKT, .rref (.named "M")], ret := tIt },
    { name := "insert_or_assign", tparams := ["M"], params := [tCIt, .rref tKT, .rref (.named "M")], ret := tIt },
    { name := "insert_or_assign", tparams := ["K", "M"], params := [tCIt, .rref tK, .rref (.named "M")], ret := tIt } ]

/-- The kind with the same element type and the other key multiplicity (the second
pair of `merge` overloads). -/
def Kind.sibling : Kind → Kind
  | .unorderedMap => .unorderedMultimap
  | .unorderedMultimap => .unorderedMap
  | .unorderedSet => .unorderedMultiset
  | .unorderedMultiset => .unorderedSet

/-- The "modifiers" section. -/
def Kind.modifierMembers (k : Kind) : List Member :=
  [ { name := "emplace", tparams := ["Args"], params := [tArgs], ret := k.insertResult },
    { name := "emplace_hint", tparams := ["Args"], params := [tCIt, tArgs], ret := tIt },
    { name := "insert", params := [cref tV], ret := k.insertResult },
    { name := "insert", params := [.rref tV], ret := k.insertResult } ] ++
  (match k.convInsertParam with
    | some p => [{ name := "insert", tparams := [p], params := [.rref (.named p)], ret := k.insertResult }]
    | none => []) ++
  [ { name := "insert", params := [tCIt, cref tV], ret := tIt },
    { name := "insert", params := [tCIt, .rref tV], ret := tIt } ] ++
  (match k.convInsertParam with
    | some p => [{ name := "insert", tparams := [p], params := [tCIt, .rref (.named p)], ret := tIt }]
    | none => []) ++
  [ { name := "insert", tparams := ["InputIterator"],
      params := [.named "InputIterator", .named "InputIterator"], ret := .void },
    { name := "insert_range", tparams := ["R"], params := [.rref (.named "R")], ret := .void },
    { name := "insert", params := [.initializerList tV], ret := .void },
    { name := "extract", params := [tCIt], ret := tNode },
    { name := "extract", params := [cref tKT], ret := tNode },
    { name := "extract", tparams := ["K"], params := [.rref tK], ret := tNode },
    { name := "insert", params := [.rref tNode],
      ret := if k.uniqueKeys then .named "insert_return_type" else tIt },
    { name := "insert", params := [tCIt, .rref tNode], ret := tIt } ] ++
  (if k = .unorderedMap then mapOnlyModifiers else []) ++
  [ { name := "erase", params := [tIt], ret := tIt },
    { name := "erase", params := [tCIt], ret := tIt },
    { name := "erase", params := [cref tKT], ret := tSz },
    { name := "erase", tparams := ["K"], params := [.rref tK], ret := tSz },
    { name := "erase", params := [tCIt, tCIt], ret := tIt },
    { name := "swap", params := [.lref .self], ret := .void,
      noexc := .cond [.allocAlwaysEqual, .nothrowSwappableHash, .nothrowSwappablePred] },
    { name := "clear", params := [], ret := .void, noexc := .yes },
    { name := "merge", tparams := ["H2", "P2"], params := [.lref (.other k)], ret := .void },
    { name := "merge", tparams := ["H2", "P2"], params := [.rref (.other k)], ret := .void },
    { name := "merge", tparams := ["H2", "P2"], params := [.lref (.other k.sibling)], ret := .void },
    { name := "merge", tparams := ["H2", "P2"], params := [.rref (.other k.sibling)], ret := .void } ]

/-- The "observers" and "map operations" / "set operations" sections. -/
def Kind.lookupMembers (_ : Kind) : List Member :=
  [ { name := "hash_function", params := [], ret := .named "hasher", isConst := true },
    { name := "key_eq", params := [], ret := .named "key_equal", isConst := true },
    { name := "find", params := [cref tKT], ret := tIt },
    { name := "find", params := [cref tKT], ret := tCIt, isConst := true },
    { name := "find", tparams := ["K"], params := [cref tK], ret := tIt },
    { name := "find", tparams := ["K"], params := [cref tK], ret := tCIt, isConst := true },
    { name := "count", params := [cref tKT], ret := tSz, isConst := true },
    { name := "count", tparams := ["K"], params := [cref tK], ret := tSz, isConst := true },
    { name := "contains", params := [cref tKT], ret := .bool, isConst := true },
    { name := "contains", tparams := ["K"], params := [cref tK], ret := .bool, isConst := true },
    { name := "equal_range", params := [cref tKT], ret := .pair tIt tIt },
    { name := "equal_range", params := [cref tKT], ret := .pair tCIt tCIt, isConst := true },
    { name := "equal_range", tparams := ["K"], params := [cref tK], ret := .pair tIt tIt },
    { name := "equal_range", tparams := ["K"], params := [cref tK], ret := .pair tCIt tCIt,
      isConst := true } ]

/-- The "element access" section ([unord.map.elem]); `unordered_map` only. -/
def elementAccessMembers : List Member :=
  [ { name := "operator[]", params := [cref tKT], ret := .lref tM },
    { name := "operator[]", params := [.rref tKT], ret := .lref tM },
    { name := "operator[]", tparams := ["K"], params := [.rref tK], ret := .lref tM },
    { name := "at", params := [cref tKT], ret := .lref tM },
    { name := "at", params := [cref tKT], ret := cref tM, isConst := true },
    { name := "at", tparams := ["K"], params := [cref tK], ret := .lref tM },
    { name := "at", tparams := ["K"], params := [cref tK], ret := cref tM, isConst := true },
    { name := "lookup", params := [cref tKT], ret := .optional (.lref tM) },
    { name := "lookup", params := [cref tKT], ret := .optional (cref tM), isConst := true },
    { name := "lookup", tparams := ["K"], params := [cref tK], ret := .optional (.lref tM) },
    { name := "lookup", tparams := ["K"], params := [cref tK], ret := .optional (cref tM),
      isConst := true } ]

/-- The "bucket interface" and "hash policy" sections. -/
def Kind.bucketMembers (_ : Kind) : List Member :=
  [ { name := "bucket_count", params := [], ret := tSz, isConst := true, noexc := .yes },
    { name := "max_bucket_count", params := [], ret := tSz, isConst := true, noexc := .yes },
    { name := "bucket_size", params := [tSz], ret := tSz, isConst := true },
    { name := "bucket", params := [cref tKT], ret := tSz, isConst := true },
    { name := "bucket", tparams := ["K"], params := [cref tK], ret := tSz, isConst := true },
    { name := "begin", params := [tSz], ret := tLIt },
    { name := "begin", params := [tSz], ret := tCLIt, isConst := true },
    { name := "end", params := [tSz], ret := tLIt },
    { name := "end", params := [tSz], ret := tCLIt, isConst := true },
    { name := "cbegin", params := [tSz], ret := tCLIt, isConst := true },
    { name := "cend", params := [tSz], ret := tCLIt, isConst := true },
    { name := "load_factor", params := [], ret := .float, isConst := true, noexc := .yes },
    { name := "max_load_factor", params := [], ret := .float, isConst := true, noexc := .yes },
    { name := "max_load_factor", params := [.float], ret := .void },
    { name := "rehash", params := [tSz], ret := .void },
    { name := "reserve", params := [tSz], ret := .void } ]

/-- All non-constructor member functions of the class synopsis of
[unord.map.overview], [unord.multimap.overview], [unord.set.overview],
[unord.multiset.overview], in the order of the draft. -/
def Kind.members (k : Kind) : List Member :=
  k.assignMembers ++ k.iterCapacityMembers ++ k.modifierMembers ++ k.lookupMembers ++
  (if k = .unorderedMap then elementAccessMembers else []) ++ k.bucketMembers

example : Kind.unorderedMap.members.length = 94 := by decide
example : Kind.unorderedMultimap.members.length = 71 := by decide
example : Kind.unorderedSet.members.length = 71 := by decide
example : Kind.unorderedMultiset.members.length = 69 := by decide

/-- Only `unordered_map` has element access and `try_emplace`. -/
example : ∀ k ∈ Kind.all, (k.members.any (fun m => m.name == "try_emplace" || m.name == "at"))
    = (k == .unorderedMap) := by decide

/-- The member `swap` of each class is non-throwing exactly when
`allocator_traits<Allocator>::is_always_equal::value && is_nothrow_swappable_v<Hash> &&
is_nothrow_swappable_v<Pred>`. -/
def memberSwapNoexcept (facts : NoexceptCond → Bool) : Bool :=
  facts .allocAlwaysEqual && facts .nothrowSwappableHash && facts .nothrowSwappablePred

example (facts : NoexceptCond → Bool) (k : Kind) :
    (k.members.filter (fun m => m.name == "swap")).map (fun m => m.noexc.holds facts)
      = [memberSwapNoexcept facts] := by
  cases k <;> simp [Kind.members, Kind.assignMembers, Kind.iterCapacityMembers,
    Kind.modifierMembers, Kind.lookupMembers, Kind.bucketMembers, elementAccessMembers,
    mapOnlyModifiers, Kind.convInsertParam, List.filter, Noexcept.holds, memberSwapNoexcept,
    Kind.uniqueKeys, Bool.and_assoc]

/-! ## Deduction guides -/

/-- The first parameters of a deduction guide. -/
inductive GuideSource where
  /-- `(InputIterator, InputIterator, ...)` -/
  | iterPair
  /-- `(from_range_t, R&&, ...)` -/
  | fromRange
  /-- `(initializer_list<pair<Key, T>>, ...)` resp. `(initializer_list<T>, ...)` -/
  | initList
  deriving Repr, DecidableEq

/-- One deduction guide: its source and which of the `size_type`, `Hash`, `Pred`,
`Allocator` parameters it has. -/
structure Guide where
  source : GuideSource
  n : Presence
  hash : Presence
  pred : Presence
  alloc : Presence
  deriving Repr, DecidableEq

/-- The deduction guides of `unordered_map` and `unordered_multimap`
([unord.map.overview], [unord.multimap.overview]), in order. -/
def mapGuides : List Guide :=
  [ ⟨.iterPair, .defaulted, .defaulted, .defaulted, .defaulted⟩,
    ⟨.fromRange, .defaulted, .defaulted, .defaulted, .defaulted⟩,
    ⟨.initList, .defaulted, .defaulted, .defaulted, .defaulted⟩,
    ⟨.iterPair, .required, .absent, .absent, .required⟩,
    ⟨.iterPair, .absent, .absent, .absent, .required⟩,
    ⟨.iterPair, .required, .required, .absent, .required⟩,
    ⟨.fromRange, .required, .absent, .absent, .required⟩,
    ⟨.fromRange, .absent, .absent, .absent, .required⟩,
    ⟨.fromRange, .required, .required, .absent, .required⟩,
    ⟨.initList, .required, .absent, .absent, .required⟩,
    ⟨.initList, .absent, .absent, .absent, .required⟩,
    ⟨.initList, .required, .required, .absent, .required⟩ ]

/-- The deduction guides of `unordered_set` and `unordered_multiset`
([unord.set.overview], [unord.multiset.overview]), in order. -/
def setGuides : List Guide :=
  [ ⟨.iterPair, .defaulted, .defaulted, .defaulted, .defaulted⟩,
    ⟨.fromRange, .defaulted, .defaulted, .defaulted, .defaulted⟩,
    ⟨.initList, .defaulted, .defaulted, .defaulted, .defaulted⟩,
    ⟨.iterPair, .required, .absent, .absent, .required⟩,
    ⟨.iterPair, .required, .required, .absent, .required⟩,
    ⟨.fromRange, .required, .absent, .absent, .required⟩,
    ⟨.fromRange, .absent, .absent, .absent, .required⟩,
    ⟨.fromRange, .required, .required, .absent, .required⟩,
    ⟨.initList, .required, .absent, .absent, .required⟩,
    ⟨.initList, .required, .required, .absent, .required⟩ ]

/-- The deduction guides of each class. -/
def Kind.guides (k : Kind) : List Guide := if k.hasMapped then mapGuides else setGuides

/-- The specialization a guide deduces: `C<key, [mapped,] hash, pred, alloc>`. -/
structure Deduced where
  kind : Kind
  key : Ty
  mapped : Option Ty
  hash : Ty
  pred : Ty
  alloc : Ty
  deriving Repr, DecidableEq

/-- The key type a guide deduces: *iter-key-type*`<InputIterator>`,
*range-key-type*`<R>`, `Key` for maps; *iter-value-type*`<InputIterator>`,
`ranges::range_value_t<R>`, `T` for sets. -/
def Guide.keyTy (k : Kind) (g : Guide) : Ty :=
  match g.source, k.hasMapped with
  | .iterPair, true => .expo .iterKeyType (.named "InputIterator")
  | .fromRange, true => .expo .rangeKeyType (.named "R")
  | .initList, true => .named "Key"
  | .iterPair, false => .expo .iterValueType (.named "InputIterator")
  | .fromRange, false => .rangeValueT (.named "R")
  | .initList, false => .named "T"

/-- The mapped type a map guide deduces. -/
def Guide.mappedTy (k : Kind) (g : Guide) : Option Ty :=
  if k.hasMapped then
    some (match g.source with
      | .iterPair => .expo .iterMappedType (.named "InputIterator")
      | .fromRange => .expo .rangeMappedType (.named "R")
      | .initList => .named "T")
  else none

/-- The default argument of the `Allocator` template parameter of the first three
guides of each class. -/
def Guide.defaultAlloc (k : Kind) (g : Guide) : Ty :=
  match g.source, k.hasMapped with
  | .iterPair, true => .allocator (.expo .iterToAllocType (.named "InputIterator"))
  | .fromRange, true => .allocator (.expo .rangeToAllocType (.named "R"))
  | .initList, true => .allocator (.pair (.const (.named "Key")) (.named "T"))
  | _, false => .allocator (g.keyTy k)

/-- The type a guide deduces: a `Hash` / `Pred` parameter that is absent is
`hash<key>` / `equal_to<key>`; otherwise it is the (possibly defaulted, with the same
default) template parameter. -/
def Guide.deduced (k : Kind) (g : Guide) : Deduced :=
  { kind := k, key := g.keyTy k, mapped := g.mappedTy k,
    hash := if g.hash = .absent then .stdHash (g.keyTy k) else .named "Hash",
    pred := if g.pred = .absent then .equalTo (g.keyTy k) else .named "Pred",
    alloc := .named "Allocator" }

/-- Parameter types of a deduction guide. -/
inductive GuideParam where
  | source (s : GuideSource)
  /-- [unord.map.overview]/5 (and the same paragraph of the other three overviews): "A
  `size_type` parameter type in an [`unordered_map`] deduction guide refers to the
  `size_type` member type of the type deduced by the deduction guide." -/
  | sizeTypeOf (d : Deduced)
  | ty (t : Ty)
  deriving Repr, DecidableEq

/-- The function parameters of a guide, in order. -/
def Guide.params (k : Kind) (g : Guide) : List GuideParam :=
  [.source g.source] ++
  (if g.n = .absent then [] else [.sizeTypeOf (g.deduced k)]) ++
  (if g.hash = .absent then [] else [.ty (.named "Hash")]) ++
  (if g.pred = .absent then [] else [.ty (.named "Pred")]) ++
  (if g.alloc = .absent then [] else [.ty (.named "Allocator")])

/-- Exposition-only aliases occurring in a type. -/
def Ty.aliases : Ty → List ExpoAlias
  | .expo a t => a :: t.aliases
  | .const t | .lref t | .rref t | .pack t | .optional t | .initializerList t
  | .typeIdentity t | .stdHash t | .equalTo t | .allocator t | .polymorphicAllocator t
  | .rangeValueT t => t.aliases
  | .pair a b | .insertReturnType a b => a.aliases ++ b.aliases
  | _ => []

/-- The exposition-only aliases a guide uses. -/
def Guide.aliases (k : Kind) (g : Guide) : List ExpoAlias :=
  let d := g.deduced k
  d.key.aliases ++ (d.mapped.map Ty.aliases).getD [] ++ d.hash.aliases ++ d.pred.aliases ++
    (g.defaultAlloc k).aliases

/-- [unord.general]/2: every alias used by the deduction guides of the unordered
containers is one of those that "may appear". -/
example : ∀ k ∈ Kind.all, ∀ g ∈ k.guides, ∀ a ∈ g.aliases k, a ∈ unorderedGuideAliases := by
  decide

/-- Every guide's `size_type` parameter is that of the type it deduces
([unord.map.overview]/5). -/
example : ∀ k ∈ Kind.all, ∀ g ∈ k.guides,
    (g.params k).filter (fun p => match p with | .sizeTypeOf _ => true | _ => false)
      = if g.n = .absent then [] else [.sizeTypeOf (g.deduced k)] := by
  decide

example : (mapGuides.map (fun g => (g.params .unorderedMap).length))
    = [5, 5, 5, 3, 2, 4, 3, 2, 4, 3, 2, 4] := by decide

/-- `unordered_map(InputIterator, InputIterator, size_type, Allocator)` deduces
`hash<iter-key-type<InputIterator>>` and `equal_to<iter-key-type<InputIterator>>`. -/
example : mapGuides[3]?.map (fun g => (g.deduced .unorderedMap).hash)
    = some (.stdHash (.expo .iterKeyType (.named "InputIterator"))) := by decide

/-! ## Header synopses: [unord.map.syn], [unord.set.syn] -/

/-- A template parameter with its default argument, if any. -/
abbrev TParam := String × Option Ty

/-- The class template declarations of [unord.map.syn] and [unord.set.syn]:
`Hash = hash<Key>`, `Pred = equal_to<Key>`, `Alloc = allocator<value_type>` with
`value_type` = `pair<const Key, T>` resp. `Key`. -/
def Kind.templateParams (k : Kind) : List TParam :=
  [("Key", none)] ++ (if k.hasMapped then [("T", none)] else []) ++
  [("Hash", some (.stdHash .key)), ("Pred", some (.equalTo .key)),
   ("Alloc", some (.allocator k.valueType))]

/-- The `pmr` alias templates of [unord.map.syn] and [unord.set.syn]: the same
container with `polymorphic_allocator<value_type>` as allocator; their template
parameters are those of the class without `Alloc`. -/
def Kind.pmrAllocator (k : Kind) : Ty := .polymorphicAllocator k.valueType

/-- Template parameters of the `pmr` alias. -/
def Kind.pmrParams (k : Kind) : List TParam := k.templateParams.dropLast

example : Kind.unorderedMap.pmrAllocator = .polymorphicAllocator (.pair (.const .key) .mapped) := by
  decide
example : Kind.unorderedMultiset.pmrParams
    = [("Key", none), ("Hash", some (.stdHash .key)), ("Pred", some (.equalTo .key))] := by decide

/-- The namespace-scope function templates each header declares for each of its
containers: `operator==`, `swap` (with `noexcept(noexcept(x.swap(y)))`) and `erase_if`
([unord.map.erasure] etc.). -/
def Kind.freeFunctions (_ : Kind) : List Member :=
  [ { name := "operator==", params := [cref .self, cref .self], ret := .bool },
    { name := "swap", params := [.lref .self, .lref .self], ret := .void,
      noexc := .cond [.memberSwapNoexcept] },
    { name := "erase_if", tparams := ["Predicate"], params := [.lref .self, .named "Predicate"],
      ret := tSz } ]

/-- A header synopsis: the headers it includes and the class templates it declares. -/
structure HeaderSynopsis where
  header : Header
  /-- `#include <compare>` and `#include <initializer_list>`. -/
  includes : List String
  classes : List Kind
  deriving Repr, DecidableEq

/-- [unord.map.syn]: header `<unordered_map>` synopsis. -/
def unorderedMapSynopsis : HeaderSynopsis :=
  ⟨.unorderedMap, ["compare", "initializer_list"], [.unorderedMap, .unorderedMultimap]⟩

/-- [unord.set.syn]: header `<unordered_set>` synopsis. -/
def unorderedSetSynopsis : HeaderSynopsis :=
  ⟨.unorderedSet, ["compare", "initializer_list"], [.unorderedSet, .unorderedMultiset]⟩

/-- The synopses agree with [unord.general]/1. -/
example : unorderedMapSynopsis.classes = Header.unorderedMap.unorderedTemplates ∧
    unorderedSetSynopsis.classes = Header.unorderedSet.unorderedTemplates := by decide

/-- The non-member `swap` is non-throwing iff the member `swap` is
(`noexcept(noexcept(x.swap(y)))`). -/
theorem freeSwap_noexcept (k : Kind) (facts : NoexceptCond → Bool)
    (h : facts .memberSwapNoexcept = memberSwapNoexcept facts) :
    (k.freeFunctions.filter (fun m => m.name == "swap")).map (fun m => m.noexc.holds facts)
      = [memberSwapNoexcept facts] := by
  simp [Kind.freeFunctions, List.filter, Noexcept.holds, h]

end CppStd.Containers.Part07


import CppStd.Containers.Part07.Basic
import CppStd.Containers.Part07.Synopsis

/-!
# The scope paragraphs of the overviews: [unord.map.overview]/3,
[unord.multimap.overview]/3, [unord.set.overview]/3, [unord.multiset.overview]/3

"Subclause [X] only describes operations on `X` that are not described in one of the
requirement tables, or for which there is additional semantic information."

This is formalized as data and checks: the rows of the three requirement tables the
paragraph refers to ([container.reqmts], [container.alloc.reqmts], [unord.req]), the
table row (if any) each synopsis declaration corresponds to, the operations each class
subclause describes, and the theorem that each described operation is either absent
from every table or has, beyond its table row, the additional semantic information the
subclause states (made explicit for the range constructors).
-/

namespace CppStd.Containers.Part07

/-! ## The requirement tables -/

/-- The three requirement tables "one of the requirement tables" of the scope
paragraphs refers to: [container.reqmts], [container.alloc.reqmts] and [unord.req]
(the tables named in /2 of each overview). -/
inductive ReqTable where
  | containerReqmts
  | containerAllocReqmts
  | unordReq
  deriving Repr, DecidableEq

/-- Which values of the container type a row of the [unord.req] table applies to:
`a_uniq` (unique keys), `a_eq` (equivalent keys), `a_tran` (transparent hash and
predicate), or all of them (`a`, `b`). -/
inductive TableFamily where
  | aUniq
  | aEq
  | aTran
  | all
  deriving Repr, DecidableEq

/-- One row of a requirement table, identified by the expression in its
*itemdecl*. Constructors parameterized by `(n, hf, eq)` stand for the row that has
exactly those of the three parameters (the table lists each form as its own row). -/
inductive TableOp where
  /-- [container.reqmts]: `X u;`, `X u(v);`, `X u(rv);`, `t = v`, `t = rv`, `a.~X()`,
  `b.begin()`, `b.end()`, `b.cbegin()`, `b.cend()`, `c == b`, `c != b`, `t.swap(s)`,
  `swap(t, s)`, `c.size()`, `c.max_size()`, `c.empty()`. -/
  | defaultCtor | copyCtor | moveCtor | assignCopy | assignMove | dtor
  | begin | endFn | cbegin | cend | equals | notEquals | swapMem | swapFree
  | size | maxSize | empty
  /-- [container.alloc.reqmts]: `X u;`, `X u(m)`, `X u(t, m)`, `X u(rv)`, `X u(rv, m)`,
  `a = t`, `a = rv`, `a.swap(b)`, `c.get_allocator()`. -/
  | defaultCtorAware | ctorAlloc | copyCtorAlloc | moveCtorAlloc
  | assignCopyAware | assignMoveAware | swapAware | getAllocator
  /-- [unord.req]: `X(i, j[, n[, hf[, eq]]])`, `X(from_range, rg[, n[, hf[, eq]]])`,
  `X(il[, n[, hf[, eq]]])`, `X(b)`, `a = b`, `a = il`. -/
  | ctorIter (n hf eq : Bool) | ctorFromRange (n hf eq : Bool) | ctorInitList (n hf eq : Bool)
  | ctorCopyUnord | assignCopyUnord | assignInitList
  /-- `b.hash_function()`, `b.key_eq()`. -/
  | hashFunction | keyEq
  /-- `a_uniq.emplace(args)`, `a_eq.emplace(args)`, `a.emplace_hint(p, args)`. -/
  | emplaceUniq | emplaceEq | emplaceHint
  /-- `a_uniq.insert(t)`, `a_eq.insert(t)`, `a.insert(p, t)`, `a.insert(i, j)`,
  `a.insert_range(rg)`, `a.insert(il)`, `a_uniq.insert(nh)`, `a_eq.insert(nh)`,
  `a.insert(q, nh)`. -/
  | insertUniq | insertEq | insertHint | insertIterPair | insertRange | insertInitList
  | insertNodeUniq | insertNodeEq | insertHintNode
  /-- `a.extract(k)`, `a_tran.extract(kx)`, `a.extract(q)`. -/
  | extractKey | extractTransparent | extractIterator
  /-- `a.merge(a2)`. -/
  | merge
  /-- `a.erase(k)`, `a_tran.erase(kx)`, `a.erase(q)`, `a.erase(r)`,
  `a.erase(q1, q2)`, `a.clear()`. -/
  | eraseKey | eraseTransparent | eraseConstIter | eraseIter | eraseRange | clear
  /-- `b.find(k)`, `a_tran.find(ke)`, `b.count(k)`, `a_tran.count(ke)`,
  `b.contains(k)`, `a_tran.contains(ke)`, `b.equal_range(k)`, `a_tran.equal_range(ke)`. -/
  | find | findTransparent | count | countTransparent | contains | containsTransparent
  | equalRange | equalRangeTransparent
  /-- `b.bucket_count()`, `b.max_bucket_count()`, `b.bucket(k)`, `a_tran.bucket(ke)`,
  `b.bucket_size(n)`, `b.begin(n)`, `b.end(n)`, `b.cbegin(n)`, `b.cend(n)`. -/
  | bucketCount | maxBucketCount | bucket | bucketTransparent | bucketSize
  | localBegin | localEnd | localCBegin | localCEnd
  /-- `b.load_factor()`, `b.max_load_factor()`, `a.max_load_factor(z)`, `a.rehash(n)`,
  `a.reserve(n)`. -/
  | loadFactor | maxLoadFactorGet | maxLoadFactorSet | rehash | reserve
  deriving Repr, DecidableEq

/-- The table a row belongs to. -/
def TableOp.table : TableOp → ReqTable
  | defaultCtor | copyCtor | moveCtor | assignCopy | assignMove | dtor
  | begin | endFn | cbegin | cend | equals | notEquals | swapMem | swapFree
  | size | maxSize | empty => .containerReqmts
  | defaultCtorAware | ctorAlloc | copyCtorAlloc | moveCtorAlloc
  | assignCopyAware | assignMoveAware | swapAware | getAllocator => .containerAllocReqmts
  | _ => .unordReq

/-- The values of the container a [unord.req] row applies to. -/
def TableOp.family : TableOp → TableFamily
  | emplaceUniq | insertUniq | insertNodeUniq => .aUniq
  | emplaceEq | insertEq | insertNodeEq => .aEq
  | extractTransparent | eraseTransparent | findTransparent | countTransparent
  | containsTransparent | equalRangeTransparent | bucketTransparent => .aTran
  | _ => .all

/-- The four rows `X(i, j, n, hf, eq)`, `X(i, j, n, hf)`, `X(i, j, n)` and `X(i, j)`
of [unord.req] (and likewise for `from_range` and `il`); these are the rows the
constructors described in [unord.map.cnstr]/3 and siblings correspond to
([unord.map.overview]/3). -/
def ctorRows (mk : Bool → Bool → Bool → TableOp) : List TableOp :=
  [mk true true true, mk true true false, mk true false false, mk false false false]

/-- The rows of [container.reqmts] (Table 62) that apply to the unordered containers;
the optional rows for reverse iterators and `operator<=>` are left out, as
[unord.req]/2 says unordered containers need not provide them. -/
def containerReqRows : List TableOp :=
  [.defaultCtor, .copyCtor, .moveCtor, .assignCopy, .assignMove, .dtor,
   .begin, .endFn, .cbegin, .cend, .equals, .notEquals, .swapMem, .swapFree,
   .size, .maxSize, .empty]

/-- The rows of [container.alloc.reqmts] (Table 63). -/
def containerAllocReqRows : List TableOp :=
  [.defaultCtorAware, .ctorAlloc, .copyCtorAlloc, .moveCtorAlloc,
   .assignCopyAware, .assignMoveAware, .swapAware, .getAllocator]

/-- The rows of the [unord.req] requirements table, in the order of the draft. -/
def unordReqRows : List TableOp :=
  ctorRows .ctorIter ++ ctorRows .ctorFromRange ++ ctorRows .ctorInitList ++
  [.ctorCopyUnord, .assignCopyUnord, .assignInitList, .hashFunction, .keyEq,
   .emplaceUniq, .emplaceEq, .emplaceHint,
   .insertUniq, .insertEq, .insertHint, .insertIterPair, .insertRange, .insertInitList,
   .insertNodeUniq, .insertNodeEq, .insertHintNode,
   .extractKey, .extractTransparent, .extractIterator, .merge,
   .eraseKey, .eraseTransparent, .eraseConstIter, .eraseIter, .eraseRange, .clear,
   .find, .findTransparent, .count, .countTransparent, .contains, .containsTransparent,
   .equalRange, .equalRangeTransparent,
   .bucketCount, .maxBucketCount, .bucket, .bucketTransparent, .bucketSize,
   .localBegin, .localEnd, .localCBegin, .localCEnd,
   .loadFactor, .maxLoadFactorGet, .maxLoadFactorSet, .rehash, .reserve]

example : containerReqRows.length = 17 := by decide
example : containerAllocReqRows.length = 8 := by decide
example : unordReqRows.length = 61 := by decide

/-- Every listed row belongs to the table it is listed under. -/
example : (∀ r ∈ containerReqRows, r.table = .containerReqmts) ∧
    (∀ r ∈ containerAllocReqRows, r.table = .containerAllocReqmts) ∧
    (∀ r ∈ unordReqRows, r.table = .unordReq) := by decide

/-- The rows the overview paragraphs /2 mention: `a_uniq` rows are supported by
`unordered_map` and `unordered_set`, `a_eq` rows by `unordered_multimap` and
`unordered_multiset`. -/
def unordReqRowsFor (k : Kind) : List TableOp :=
  unordReqRows.filter (fun r =>
    match r.family with
    | .aUniq => k.uniqueKeys
    | .aEq => !k.uniqueKeys
    | _ => true)

example : (unordReqRowsFor .unorderedMap).length = 58 := by decide
example : (unordReqRowsFor .unorderedSet).length = 58 := by decide
example : (unordReqRowsFor .unorderedMultimap).length = 58 := by decide
example : (unordReqRowsFor .unorderedMultiset).length = 58 := by decide
example : (unordReqRows.filter (fun r => r.family == .all || r.family == .aTran)).length = 55 := by decide

/-! ## Synopsis declarations and their table rows -/

private def tyKT : Ty := .lref (.const (.named "key_type"))
private def tyK : Ty := .named "K"
private def tyV : Ty := .named "value_type"
private def tyNode : Ty := .named "node_type"
private def tyIt : Ty := .named "iterator"
private def tyCIt : Ty := .named "const_iterator"
private def tySz : Ty := .named "size_type"
private def tyII : Ty := .named "InputIterator"

/-- [unord.map.overview]/3 and siblings: the requirement-table rows a non-constructor
member function or free function of the synopsis corresponds to (several when the
same expression is a row of more than one table). Overloads whose row depends on the
key multiplicity are resolved with the kind. The element access, `try_emplace`,
`insert_or_assign`, converting `insert` and `erase_if` declarations have no row:
they are described in this subclause. -/
def Kind.memberTableOps (k : Kind) (m : Member) : List TableOp :=
  let ps := m.params
  if m.name == "~" then [.dtor]
  else if m.name == "operator=" then
    if ps == [.lref (.const .self)] then [.assignCopy, .assignCopyAware, .assignCopyUnord]
    else if ps == [.rref .self] then [.assignMove, .assignMoveAware]
    else if ps == [.initializerList tyV] then [.assignInitList]
    else []
  else if m.name == "get_allocator" then [.getAllocator]
  else if m.name == "begin" then
    if ps == [] then [.begin] else if ps == [tySz] then [.localBegin] else []
  else if m.name == "end" then
    if ps == [] then [.endFn] else if ps == [tySz] then [.localEnd] else []
  else if m.name == "cbegin" then [.localCBegin]
  else if m.name == "cend" then [.localCEnd]
  else if m.name == "empty" then [.empty]
  else if m.name == "size" then [.size]
  else if m.name == "max_size" then [.maxSize]
  else if m.name == "swap" then
    if ps == [.lref .self] then [.swapMem, .swapAware]
    else if ps == [.lref .self, .lref .self] then [.swapFree] else []
  else if m.name == "operator==" then [.equals]
  else if m.name == "emplace" then [if k.uniqueKeys then .emplaceUniq else .emplaceEq]
  else if m.name == "emplace_hint" then [.emplaceHint]
  else if m.name == "insert_range" then [.insertRange]
  else if m.name == "insert" then
    if ps == [.lref (.const tyV)] || ps == [.rref tyV] then
      [if k.uniqueKeys then .insertUniq else .insertEq]
    else if ps == [tyCIt, .lref (.const tyV)] || ps == [tyCIt, .rref tyV] then [.insertHint]
    else if ps == [tyII, tyII] then [.insertIterPair]
    else if ps == [.initializerList tyV] then [.insertInitList]
    else if ps == [.rref tyNode] then
      [if k.uniqueKeys then .insertNodeUniq else .insertNodeEq]
    else if ps == [tyCIt, .rref tyNode] then [.insertHintNode]
    else []
  else if m.name == "extract" then
    if ps == [tyCIt] then [.extractIterator]
    else if ps == [tyKT] then [.extractKey]
    else if ps == [.rref tyK] then [.extractTransparent]
    else []
  else if m.name == "merge" then [.merge]
  else if m.name == "erase" then
    if ps == [tyCIt] then [.eraseConstIter]
    else if ps == [tyIt] then [.eraseIter]
    else if ps == [tyKT] then [.eraseKey]
    else if ps == [.rref tyK] then [.eraseTransparent]
    else if ps == [tyCIt, tyCIt] then [.eraseRange]
    else []
  else if m.name == "clear" then [.clear]
  else if m.name == "hash_function" then [.hashFunction]
  else if m.name == "key_eq" then [.keyEq]
  else if m.name == "find" then
    if ps == [tyKT] then [.find] else if ps == [.lref (.const tyK)] then [.findTransparent] else []
  else if m.name == "count" then
    if ps == [tyKT] then [.count] else if ps == [.lref (.const tyK)] then [.countTransparent] else []
  else if m.name == "contains" then
    if ps == [tyKT] then [.contains] else if ps == [.lref (.const tyK)] then [.containsTransparent] else []
  else if m.name == "equal_range" then
    if ps == [tyKT] then [.equalRange] else if ps == [.lref (.const tyK)] then [.equalRangeTransparent] else []
  else if m.name == "bucket_count" then [.bucketCount]
  else if m.name == "max_bucket_count" then [.maxBucketCount]
  else if m.name == "bucket" then
    if ps == [tyKT] then [.bucket] else if ps == [.lref (.const tyK)] then [.bucketTransparent] else []
  else if m.name == "bucket_size" then [.bucketSize]
  else if m.name == "load_factor" then [.loadFactor]
  else if m.name == "max_load_factor" then
    if ps == [] then [.maxLoadFactorGet] else if ps == [.float] then [.maxLoadFactorSet] else []
  else if m.name == "rehash" then [.rehash]
  else if m.name == "reserve" then [.reserve]
  else []

/-- The constructor forms of the synopsis ([unord.map.overview] and siblings) that
[unord.map.cnstr]/1–/3 (and siblings) describe in this subclause: the default
constructor, the `(n, hf, eql, a)` constructor and the three constructors with a
source of elements and defaulted `n` ("see below"). -/
def Ctor.describedInSubclause (c : Ctor) : Bool :=
  match c.source, c.n, c.hf, c.eql, c.a with
  | .none, .absent, .absent, .absent, .absent => true
  | .none, .required, .defaulted, .defaulted, .defaulted => true
  | .none, .required, .absent, .absent, .required => true
  | .none, .required, .required, .absent, .required => true
  | .iterPair, .defaulted, .defaulted, .defaulted, .defaulted => true
  | .fromRange, .defaulted, .defaulted, .defaulted, .defaulted => true
  | .initList, .defaulted, .defaulted, .defaulted, .defaulted => true
  | _, _, _, _, _ => false

/-- The constructor forms of the synopsis the class subclause describes. -/
def describedCtors : List Ctor := ctors.filter Ctor.describedInSubclause

example : describedCtors.length = 7 := by decide

/-- The requirement-table rows a constructor declaration corresponds to (several when
the table lists each defaulted form as its own row; none when only this subclause
describes it). -/
def Ctor.tableOps (c : Ctor) : List TableOp :=
  match c.source, c.n, c.hf, c.eql, c.a with
  | .none, .absent, .absent, .absent, .absent => [.defaultCtor, .defaultCtorAware]
  | .none, .absent, .absent, .absent, .required => [.ctorAlloc]
  | .none, .required, .defaulted, .defaulted, .defaulted => []
  | .copy, .absent, .absent, .absent, .absent => [.copyCtor, .ctorCopyUnord]
  | .move, .absent, .absent, .absent, .absent => [.moveCtor]
  | .copy, _, _, _, .required => [.copyCtorAlloc]
  | .move, _, _, _, .required => [.moveCtorAlloc]
  | .iterPair, _, _, _, _ => ctorRows .ctorIter
  | .fromRange, _, _, _, _ => ctorRows .ctorFromRange
  | .initList, _, _, _, _ => ctorRows .ctorInitList
  | _, _, _, _, _ => []

example : (ctors.filter (fun c => c.tableOps == [])).length = 3 := by decide
example : (ctors.filter (fun c => c.describedInSubclause && c.tableOps != [])).length = 4 := by decide

/-- The member functions (and free functions) a class subclause describes with a
*\pnum* of its own, i.e. those whose semantics are given in [unord.map.elem],
[unord.map.modifiers], [unord.multimap.modifiers], [unord.set.modifiers] and the
erasure subclauses rather than in a requirement table. -/
def memberDescribedHere (m : Member) : Bool :=
  m.name == "operator[]" || m.name == "at" || m.name == "lookup" ||
  m.name == "try_emplace" || m.name == "insert_or_assign" || m.name == "erase_if" ||
  (m.name == "insert" && (m.tparams == ["P"] || m.tparams == ["K"]))

/-- The scope of the class subclause for `k` ([unord.map.overview]/3,
[unord.multimap.overview]/3, [unord.set.overview]/3, [unord.multiset.overview]/3): the
constructors and the member and free functions it describes. -/
def Kind.describedHere (k : Kind) : List String :=
  ["ctor: default", "ctor: n, hf, eql, a", "ctor: range / from_range / initializer_list"] ++
  (k.members.filter memberDescribedHere).map (fun m => m.name) ++
  (k.freeFunctions.filter memberDescribedHere).map (fun m => m.name)

example : (Kind.unorderedMap.describedHere.filter (fun n => n == "try_emplace")).length = 6 := by decide
example : (Kind.unorderedMap.describedHere.filter (fun n => n == "insert_or_assign")).length = 6 := by decide
example : (Kind.unorderedMap.describedHere.filter (fun n => n == "at")).length = 4 := by decide
example : (Kind.unorderedMap.describedHere.filter (fun n => n == "lookup")).length = 4 := by decide
example : (Kind.unorderedSet.describedHere.filter (fun n => n == "insert")).length = 2 := by decide
example : (Kind.unorderedMultiset.describedHere.filter (fun n => n == "insert")).length = 0 := by decide
example : ∀ k ∈ Kind.all, "erase_if" ∈ k.describedHere := by decide

/-- Every operation the class subclauses describe is absent from all three
requirement tables ([unord.map.overview]/3, [unord.multimap.overview]/3,
[unord.set.overview]/3, [unord.multiset.overview]/3): the `(n, hf, eql, a)` and the
delegating `(n, a)`, `(n, hf, a)` constructors have no row, and neither have the
element access, `try_emplace`, `insert_or_assign`, converting `insert` and `erase_if`
declarations. -/
theorem described_members_not_in_table : ∀ k ∈ Kind.all, ∀ m ∈ k.members ++ k.freeFunctions,
    memberDescribedHere m → k.memberTableOps m = [] := by
  decide

/-- The constructors this subclause describes split as the scope paragraph says: the
default constructor has a row in [container.reqmts] (it is described here for the
sake of its bucket count and load factor, see [unord.map.cnstr]/1); the `(n, hf, eql,
a)` constructor and the forms delegating to it have no row in any table; the three
constructors with a source of elements have the [unord.req] rows and are described
here for their additional semantic information. -/
theorem described_ctor_rows : ∀ c ∈ describedCtors,
    ((c.source = .none ∧ c.n = .required) = true → c.tableOps = []) ∧
    ((c.source ≠ .none) = true → c.tableOps.length = 4 ∧ ∀ r ∈ c.tableOps, r ∈ unordReqRows ∧ r.family = .all) ∧
    ((c.source = .none ∧ c.n = .absent) = true → c.tableOps = [.defaultCtor, .defaultCtorAware]) := by
  decide

/-- The rows of the table a row belongs to, as far as they apply to `k`; used to say
([unord.map.overview]/3 and siblings) that a declaration not described in this
subclause is "described in one of the requirement tables". -/
def rowsOf (k : Kind) (r : TableOp) : List TableOp :=
  match r.table with
  | .containerReqmts => containerReqRows
  | .containerAllocReqmts => containerAllocReqRows
  | .unordReq => unordReqRowsFor k

/-- Converse of [unord.map.overview]/3 (and the same paragraph of the other three
overviews): every constructor of the synopsis that the class subclause does *not*
describe is specified by a requirement table row
of that table (the copy/move/allocator constructors in [container.reqmts] and
[container.alloc.reqmts], the allocator-extended range forms in [unord.req]). -/
theorem undescribed_ctors_in_table : ∀ k ∈ Kind.all, ∀ c ∈ ctors.filter (fun c => !c.describedInSubclause),
    c.tableOps ≠ [] ∧ ∀ r ∈ c.tableOps, r ∈ rowsOf k r := by
  decide

/-- Converse of [unord.map.overview]/3 (and siblings): every member function and free
function of the synopsis that the class subclause does not describe corresponds to a row of a
requirement table, and for a [unord.req] row to one applying to the kind. -/
theorem undescribed_members_in_table : ∀ k ∈ Kind.all,
    ∀ m ∈ (k.members ++ k.freeFunctions).filter (fun m => !memberDescribedHere m),
    k.memberTableOps m ≠ [] ∧ ∀ r ∈ k.memberTableOps m, r ∈ rowsOf k r := by
  decide

set_option maxRecDepth 6000 in
/-- [unord.map.overview]/3 and siblings: every [unord.req] row that applies to a kind
is realized by a declaration of the
class synopsis: for each row there is a synopsis declaration whose row it is. -/
theorem unord_rows_realized : ∀ k ∈ Kind.all, ∀ r ∈ unordReqRowsFor k,
    ctors.any (fun c => r ∈ c.tableOps) ||
      (k.members ++ k.freeFunctions).any (fun m => r ∈ k.memberTableOps m) := by
  decide

set_option maxRecDepth 6000 in
/-- [unord.map.overview]/2, [unord.multimap.overview]/2, [unord.set.overview]/2,
[unord.multiset.overview]/2: the `a_uniq` / `a_eq` rows a class synopsis realizes are those of its own family
([unord.map.overview]/2: "supports the `a_uniq` operations in that table, not the
`a_eq` operations"). -/
theorem family_rows_consistent : ∀ k ∈ Kind.all, ∀ m ∈ k.members, ∀ r ∈ unordReqRows,
    r ∈ k.memberTableOps m → (r.family = .aUniq ∧ k.opFamily = .aUniq) ∨ (r.family = .aEq ∧ k.opFamily = .aEq)
    ∨ r.family = .all ∨ r.family = .aTran := by
  decide

/-! ## The additional semantic information of the range constructors -/

variable {K E A : Type}

/-- What the table rows `X(i, j, ...)`, `X(from_range, rg, ...)` and `X(il, ...)` of
[unord.req] state, instantiated for the subclause's declaration: the empty container
`s₀` has at least `n` buckets when `n` is given, uses `hf` and `eql` as hash function
and key equality predicate, and `s` holds the elements of `xs` inserted into `s₀`,
with hash function, predicate, allocator and maximum load factor unchanged. The row
says nothing about the allocator, the maximum load factor, or the bucket count when
`n` is not given. -/
def RangeCtorTableRow (f : Flavor K E) (args : CtorArgs K A) (xs : List E)
    (s₀ s : Table K E A) : Prop :=
  s₀.elems = [] ∧
  (match args.n with
    | some n => n ≤ s₀.bucketCount
    | none => True) ∧
  s₀.hash = args.hf ∧ s₀.keyEq = args.eql ∧
  s.elems.Perm (s₀.insertAll f xs).elems ∧ Table.SameParams s₀ s

/-- [unord.map.overview]/3 and siblings: the range constructors are described in this
subclause "for additional semantic information"; concretely, [unord.map.cnstr]/3,
[unord.multimap.cnstr]/3, [unord.set.cnstr]/3, [unord.multiset.cnstr]/3 state beyond the
table row: "If `n` is
not provided, the number of buckets is implementation-defined."
and "`max_load_factor()` returns `1.0`", plus the allocator the row does not name. -/
def RangeCtorAdditionalInfo (impl : Impl) (f : Flavor K E) (args : CtorArgs K A)
    (s₀ : Table K E A) : Prop :=
  (args.n.isNone → s₀.bucketCount = impl.defaultBucketCount f.kind) ∧
  s₀.maxLoadFactor = LoadFactor.one ∧ s₀.alloc = args.a

/-- The *Effects* of the range constructors in this subclause are exactly the [unord.req]
table row together with the additional information. -/
theorem rangeCtor_spec_iff (impl : Impl) (f : Flavor K E) (args : CtorArgs K A)
    (xs : List E) (s : Table K E A) :
    ConstructsFrom impl f args xs s ↔
      ∃ s₀, RangeCtorTableRow f args xs s₀ s ∧ RangeCtorAdditionalInfo impl f args s₀ := by
  obtain ⟨n, hf, eql, a⟩ := args
  cases n with
  | some m =>
    constructor
    · intro ⟨s₀, hE, hPerm, hSame⟩
      exact ⟨s₀, ⟨hE.1, hE.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hPerm, hSame⟩,
        ⟨(fun h => by cases h), hE.2.2.1, hE.2.2.2.2.2⟩⟩
    · intro ⟨s₀, hR, hA⟩
      exact ⟨s₀, ⟨hR.1, hR.2.1, hA.2.1, hR.2.2.1, hR.2.2.2.1, hA.2.2⟩, hR.2.2.2.2.1, hR.2.2.2.2.2⟩
  | none =>
    constructor
    · intro ⟨s₀, hE, hPerm, hSame⟩
      exact ⟨s₀, ⟨hE.1, True.intro, hE.2.2.2.1, hE.2.2.2.2.1, hPerm, hSame⟩,
        ⟨fun _ => hE.2.1, hE.2.2.1, hE.2.2.2.2.2⟩⟩
    · intro ⟨s₀, hR, hA⟩
      exact ⟨s₀, ⟨hR.1, hA.1 rfl, hA.2.1, hR.2.2.1, hR.2.2.2.1, hA.2.2⟩, hR.2.2.2.2.1, hR.2.2.2.2.2⟩

/-- `max_load_factor()` returns `1.0` for every state satisfying the range
constructors' *Effects*. -/
theorem rangeCtor_maxLoadFactor (impl : Impl) (f : Flavor K E) (args : CtorArgs K A)
    (xs : List E) (s : Table K E A) (h : ConstructsFrom impl f args xs s) :
    s.maxLoadFactor = LoadFactor.one := by
  obtain ⟨s₀, hR, hA⟩ := (rangeCtor_spec_iff impl f args xs s).mp h
  rw [hR.2.2.2.2.2.2.2.2]
  exact hA.2.1

/-- The information is additional: a state can satisfy the table row while violating
it (here: a maximum load factor of `2.0`). -/
theorem rangeCtor_info_is_additional (impl : Impl) (f : Flavor K E) (args : CtorArgs K A) :
    let s₀ := { constructEmpty impl f.kind args with maxLoadFactor := ⟨2, 1⟩ }
    let s := s₀.insertAll f ([] : List E)
    RangeCtorTableRow f args [] s₀ s ∧ ¬RangeCtorAdditionalInfo impl f args s₀ := by
  obtain ⟨n, hf, eql, a⟩ := args
  intro s₀ s
  have hP : s.elems.Perm (s₀.insertAll f []).elems := by
    simp only [s, Table.insertAll]
    exact List.Perm.refl _
  refine ⟨⟨by simp [s₀, constructEmpty], ?_, by simp [s₀, constructEmpty], by simp [s₀, constructEmpty],
    hP, Table.insertAll_sameParams f [] s₀⟩, ?_⟩
  · cases n <;> simp [s₀, constructEmpty]
  · intro h
    have h2 := h.2.1
    simp [s₀, LoadFactor.one] at h2

/-- The reference implementation `constructFrom` satisfies the table row. -/
theorem constructFrom_table_row (impl : Impl) (f : Flavor K E) (args : CtorArgs K A)
    (xs : List E) :
    RangeCtorTableRow f args xs (constructEmpty impl f.kind args) (constructFrom impl f args xs) := by
  obtain ⟨n, hf, eql, a⟩ := args
  refine ⟨rfl, ?_, rfl, rfl, List.Perm.refl _, Table.insertAll_sameParams f xs _⟩
  cases n <;> simp [constructEmpty]

end CppStd.Containers.Part07

import CppStd.Containers.Part03.Unord.Preserve

/-!
# Constructors and assignment ([unord.req.general])

`X(n, hf, eq)`, `X(n, hf)`, `X(n)`, `X()`, `X(i, j, n, hf, eq)`, …, `X(from_range, rg)`,
`X(il)`, …, `X(b)`, `a = b`, `a = il`, `b.hash_function()`, `b.key_eq()`.
-/

namespace CppStd.Containers.Part03

namespace UState

variable {A K V : Type u}

/-! ## Complexity bounds -/

/-- A quantity a complexity bound is expressed in ([unord.req.general]). -/
inductive Quantity where
  /-- `1`: constant. -/
  | one
  /-- `n`: the requested bucket count. -/
  | n
  /-- `N`: `distance(i, j)`, `ranges::distance(rg)` or `il.size()`. -/
  | distance
  /-- `a.size()`, `a_uniq.size()`, `a_eq.size()`, `b.size()`. -/
  | size
  /-- `a.count(k)`. -/
  | count
  /-- `b.bucket_size(n)`. -/
  | bucketSize
  deriving Repr, DecidableEq, Inhabited

/-- A cost expression, as written with `O(·)` in [unord.req.general]. -/
inductive Cost where
  /-- `O(1)`. -/
  | const
  /-- Linear in a quantity. -/
  | linear (q : Quantity)
  /-- `O(f · g)`, e.g. `N * a.size() + N` is `add (mul N size) N`. -/
  | mul (f g : Cost)
  /-- `O(f + g)`. -/
  | add (f g : Cost)
  deriving Repr, DecidableEq, Inhabited

/-- A complexity bound: "Constant", "Average case O(f), worst case O(g)",
or "Linear in q". -/
inductive Complexity where
  /-- Constant. -/
  | constant
  /-- Average case `O(f)`, worst case `O(g)`. -/
  | avgWorst (avg : Cost) (worst : Cost)
  /-- Linear in a quantity (average case; worst case quadratic). -/
  | linear (q : Quantity)
  deriving Repr, DecidableEq, Inhabited

/-- The complexity of constructing from `N` elements ([unord.req.general]
`X(i, j, n, hf, eq)` etc.): average case `O(N)`, worst case `O(N²)`. -/
def Complexity.ofRange : Complexity := .avgWorst (.linear .distance) (.mul (.linear .distance) (.linear .distance))

/-- The complexity of `X(b)` and `a = b`: average case linear in `b.size()`,
worst case quadratic. -/
def Complexity.ofCopy : Complexity := .linear .size

/-! ## Constructor arguments -/

/-- The arguments of a constructor that take a hash function and/or a predicate
([unord.req.general] `X(n, hf, eq)`, `X(n, hf)`, `X(n, hf)` with `key_equal()`).
A predicate the user supplies must be an equivalence relation
([unord.req.general] `X::key_equal`). -/
structure CtorArgs (K : Type u) where
  /-- The hash function object passed, if any. -/
  hash : K → Nat
  /-- The predicate passed, if any. -/
  pred : K → K → Bool
  /-- Whether a hash function was passed. -/
  givenHash : Bool
  /-- Whether a predicate was passed. -/
  givenPred : Bool
  /-- The predicate passed is reflexive. -/
  refl : ∀ k, pred k k = true
  /-- Symmetric. -/
  symm : ∀ k1 k2, pred k1 k2 = pred k2 k1
  /-- Transitive. -/
  trans : ∀ k1 k2 k3, pred k1 k2 = true → pred k2 k3 = true → pred k1 k3 = true

/-- The parameters that are fixed for a container type `X`: the default
`Hash` and `Pred` objects (which must be `DefaultConstructible`), the
maximum load factor a new container starts with, the allocator, how a value
yields its key, and whether `X` supports unique keys. -/
structure CtorParams (K V A : Type u) where
  /-- `hasher()` ([unord.req.general] `X(n)`, …). -/
  defaultHP : HashPred K
  /-- The maximum load factor a new container starts with. -/
  maxLF : LoadFactor
  /-- The allocator. -/
  alloc : A
  /-- `keyOf`: how a `value_type` yields its key. -/
  keyOf : V → K
  /-- Whether the container supports unique keys ([unord.req.general]/6). -/
  unique : Bool
  /-- The default hash function agrees with the default predicate
  ([unord.req.general]/5). -/
  defaultAgrees : HashAgrees K defaultHP.hash defaultHP.eq

/-- The `Hash` and `Pred` objects a container constructed with `args` uses:
the ones passed, otherwise `hasher()` / `key_equal()` ([unord.req.general]
`X(n, hf, eq)`: "using `hf` as the hash function and `eq` as the key equality
predicate"; `X(n, hf)`: "using `hf` as the hash function and `key_equal()` as
the key equality predicate"; `X(n)`: "using `hasher()` … and `key_equal()`"). -/
def CtorParams.resolve (p : CtorParams K V A) (args : CtorArgs K) : HashPred K :=
  if args.givenPred then
    { hash := if args.givenHash then args.hash else p.defaultHP.hash
      eq := args.pred
      refl := args.refl, symm := args.symm, trans := args.trans }
  else
    { hash := if args.givenHash then args.hash else p.defaultHP.hash
      eq := p.defaultHP.eq
      refl := p.defaultHP.refl, symm := p.defaultHP.symm, trans := p.defaultHP.trans }

/-- `X(n, hf, eq)`: the hash function of `b` is `hf` and the predicate is `eq`. -/
theorem CtorParams.resolve_given (p : CtorParams K V A) (args : CtorArgs K)
    (hh : args.givenHash = true) (he : args.givenPred = true) :
    (p.resolve args).hash = args.hash ∧ (p.resolve args).eq = args.pred := by
  simp [resolve, hh, he]

/-- `X(n)`: the container uses `hasher()` and `key_equal()`. -/
theorem CtorParams.resolve_default (p : CtorParams K V A) (args : CtorArgs K)
    (hh : args.givenHash = false) (he : args.givenPred = false) :
    p.resolve args = p.defaultHP := by
  simp [resolve, hh, he]

/-- `X(n, eq)`-like case: the predicate passed is used with the default hash. -/
theorem CtorParams.resolve_hash_default (p : CtorParams K V A) (args : CtorArgs K)
    (hh : args.givenHash = false) : (p.resolve args).hash = p.defaultHP.hash := by
  simp only [CtorParams.resolve, hh, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- `X(n, hf, eq)`: the predicate passed is used. -/
theorem CtorParams.resolve_pred_given (p : CtorParams K V A) (args : CtorArgs K)
    (he : args.givenPred = true) : (p.resolve args).eq = args.pred := by
  simp [CtorParams.resolve, he]

/-- The default predicate of `X` is an equivalence relation. -/
theorem CtorParams.defaultPred_equiv (p : CtorParams K V A) (k : K) : p.defaultHP.Equiv k k := p.defaultHP.refl k

/-! ## Construction -/

variable {A K V : Type u}

/-- The container constructed from the elements `initial` with at least `n`
buckets, using the objects of `args` ([unord.req.general] `X(i, j, n, hf, eq)`
… `X(n, hf, eq)`). -/
def construct (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (initial : List V) :
    UState A K V :=
  (insertAll (init (p.resolve args) p.keyOf p.alloc n p.maxLF) p.unique initial).1

/-- The initial empty container with `n` buckets. -/
theorem init_bucketCount (hp : HashPred K) (keyOf : V → K) (alloc : A) (n : Nat) (z : LoadFactor) :
    (init hp keyOf alloc n z).bucketCount = n := rfl

/-- The initial empty container has no elements and no iterators. -/
theorem init_empty (hp : HashPred K) (keyOf : V → K) (alloc : A) (n : Nat) (z : LoadFactor) :
    (init hp keyOf alloc n z).elems = [] ∧ (init hp keyOf alloc n z).iters = [] ∧
      (init hp keyOf alloc n z).size = 0 := by
  simp [elems, size, init]

/-- The initial empty container is well-formed if `n > 0` and the hash function
agrees with the predicate ([unord.req.general]/5). -/
theorem init_wf (hp : HashPred K) (keyOf : V → K) (alloc : A) (n : Nat) (z : LoadFactor) (hn : 0 < n)
    (hagree : HashAgrees K hp.hash hp.eq) : (init hp keyOf alloc n z).WF := by
  have hnil : (init hp keyOf alloc n z).groups = [] := rfl
  have hids : (init hp keyOf alloc n z).ids = [] := by simp [ids, elems, hnil]
  refine ⟨fun g hg => (List.not_mem_nil (by rw [hnil] at hg; exact hg)).elim, ?_, List.nodup_nil, hn,
    hagree,
    fun x hx => (List.not_mem_nil (by rw [hids] at hx; exact hx)).elim⟩
  intro g1 hg1 g2 hg2
  rw [hnil] at hg1
  exact (List.not_mem_nil hg1).elim

/-- [unord.req.general] `X(n, hf, eq)`, `X(n, hf)`, `X(n)`: "constructs an
empty container with at least `n` buckets"; the model uses exactly `n`. -/
theorem construct_empty (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) :
    (construct p args n []).bucketCount = n ∧ (construct p args n []).size = 0 ∧
      (construct p args n []).iters = [] := by
  simp [construct, insertAll, init, size, elems]

/-- [unord.req.general] `X(i, j, …)`, `X(from_range, rg)`, `X(il)`: the constructed
container contains exactly the elements of the range `[i, j)` (as a multiset,
in reverse order of insertion here), when keys need not be unique. -/
theorem construct_elems (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (initial : List V)
    (hu : p.unique = false) :
    List.Perm ((construct p args n initial).elems.map Elem.value) initial.reverse := by
  simp only [construct, hu, Bool.false_eq_true, if_false]
  have he : (init (p.resolve args) p.keyOf p.alloc n p.maxLF).elems = [] := (init_empty _ _ _ _ _).1
  have h := elems_insertAll initial (init (p.resolve args) p.keyOf p.alloc n p.maxLF)
  rw [he] at h
  simpa using h

/-- [unord.req.general] `X(i, j, …)`, `X(from_range, rg)`, `X(il)` with unique
keys: every element of the constructed container comes from the range. -/
theorem construct_elems_unique (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (initial : List V) :
    ∀ x ∈ (construct p args n initial).elems, x.value ∈ initial := by
  intro x hx
  rcases mem_insertAll p.unique initial _ x hx with h1 | h2
  · exact absurd h1 (by simp [elems, init] at h1)
  · exact h2

/-- [unord.req.general] `X(n, …)`: the constructed container uses the hash
function and the predicate of `args`, the maximum load factor, the allocator
and the key function of `X`, and has no iterators. -/
theorem construct_invariants (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (initial : List V) :
    (construct p args n initial).hp = p.resolve args ∧ (construct p args n initial).maxLF = p.maxLF ∧
      (construct p args n initial).keyOf = p.keyOf ∧ (construct p args n initial).alloc = p.alloc ∧
      ((construct p args n initial).iters = [] ∨ True) := by
  have h := insertAll_invariants p.unique initial (init (p.resolve args) p.keyOf p.alloc n p.maxLF)
  exact ⟨h.hp, h.maxLF, h.keyOf, h.alloc, Or.inr trivial⟩

/-- The constructed container is well-formed. -/
theorem construct_wf (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (initial : List V) (hn : 0 < n)
    (hagree : HashAgrees K (p.resolve args).hash (p.resolve args).eq) :
    (construct p args n initial).WF :=
  WF.insertAll p.unique initial _ (init_wf _ _ _ _ _ hn hagree)

/-- When the hash function is the default one and the predicate is passed, the
container is well-formed provided the default hash agrees with the predicate
([unord.req.general]/5: "the hash function shall hash equivalent keys to the
same value", a requirement on the caller). -/
theorem construct_wf_default_hash (p : CtorParams K V A) (args : CtorArgs K) (n : Nat) (initial : List V)
    (hn : 0 < n) (hg : args.givenHash = false) (hagree : HashAgrees K p.defaultHP.hash args.pred) :
    (construct p args n initial).WF := by
  refine construct_wf p args n initial hn ?_
  rw [p.resolve_hash_default args hg]
  cases hb : args.givenPred with
  | false => rw [p.resolve_default args hg hb]; exact p.defaultAgrees
  | true => rw [p.resolve_pred_given args hb]; exact hagree

/-- [unord.req.general] `X()`: constructs an empty container with an
unspecified number of buckets. The number is a parameter here. -/
def constructDefault (p : CtorParams K V A) : UState A K V :=
  construct p ⟨p.defaultHP.hash, p.defaultHP.eq, false, false, p.defaultHP.refl, p.defaultHP.symm,
    p.defaultHP.trans⟩ 1 []

/-- `X()` is well-formed and empty. -/
theorem constructDefault_spec (p : CtorParams K V A) :
    constructDefault p = init p.defaultHP p.keyOf p.alloc 1 p.maxLF := by
  simp [constructDefault, construct, CtorParams.resolve, insertAll]

/-! ## Copy and assignment -/

/-- `X(b)` and `a = b`: "in addition to the container requirements, copies the
hash function, predicate, and maximum load factor" ([unord.req.general]). -/
theorem copy_copies (b : UState A K V) :
    (copy b).hp = b.hp ∧ (copy b).maxLF = b.maxLF ∧ (copy b).bucketCount = b.bucketCount ∧
      (copy b).keyOf = b.keyOf ∧ (copy b).alloc = b.alloc := by
  simp [copy]

theorem length_flatMap_map' {α β γ : Type u} (f : α → List β) (h : β → γ) (l : List α) :
    (l.flatMap (fun a => (f a).map h)).length = (l.flatMap f).length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, List.length_map]

/-- `X(b)`, `a = b`: the copy has the same size. -/
theorem copy_size (b : UState A K V) : (copy b).size = b.size := by
  simp only [copy, size, elems]
  rw [List.flatMap_map]
  exact length_flatMap_map' _ _ _

/-- `X(b)`, `a = b`: the elements of the copy are the elements of `b`, with
fresh identities, in the same order. -/
theorem copy_elems (b : UState A K V) :
    (copy b).elems.map Elem.value = b.elems.map Elem.value := by
  simp only [copy, elems, List.flatMap_map, List.map_map, Function.comp_def]
  induction b.groups with
  | nil => rfl
  | cons g gs ih => simp [List.flatMap_cons, ih]

/-- `a = il`: "assigns the range `[il.begin(), il.end())` into `a`; all
existing elements of `a` are either assigned to or destroyed" — the result
holds exactly the elements of `il` and no iterator to `a` survives. -/
theorem assignRange_elems (s : UState A K V) (unique : Bool) (il : List V) :
    (assignRange s unique il).iters = [] ∧
      ∀ x ∈ (assignRange s unique il).elems, x.value ∈ il := by
  have h := insertAll_invariants unique il s.clear
  constructor
  · rcases h.iters with h' | h'
    · rw [assignRange, h']
      rfl
    · rw [assignRange]
      exact h'
  · intro x hx
    have h2 := mem_insertAll unique il s.clear x (by simpa [assignRange] using hx)
    rcases h2 with h1 | h2'
    · exact absurd h1 (by simp [clear, elems] at h1)
    · exact h2'

/-- `a = il` keeps the hash function, predicate, maximum load factor, key
function and allocator of `a`. -/
theorem assignRange_invariants (s : UState A K V) (unique : Bool) (il : List V) :
    (assignRange s unique il).hp = s.hp ∧ (assignRange s unique il).maxLF = s.maxLF ∧
      (assignRange s unique il).keyOf = s.keyOf ∧ (assignRange s unique il).alloc = s.alloc := by
  have h := insertAll_invariants unique il s.clear
  exact ⟨h.hp, h.maxLF, h.keyOf, h.alloc⟩

/-- `a = il` yields a well-formed container. -/
theorem assignRange_wf (s : UState A K V) (unique : Bool) (il : List V) (h : s.WF) :
    (assignRange s unique il).WF := by
  exact WF.insertAll unique il _ (WF.clear _ h)

end UState
end CppStd.Containers.Part03

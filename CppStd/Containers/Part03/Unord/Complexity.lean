import CppStd.Containers.Part03.Unord.Types

/-!
# Complexity of the operations of the unordered associative container
requirements ([unord.req.general])

Each row of the requirements table states the complexity of the operation.
The table is reproduced as a function from operations to `Complexity`
(`opComplexity`), and the cost of the operations in the model is shown to
agree with the stated bounds where the bound is expressed in a quantity of the
model (`count(k)`, `bucket_size(n)`, `size()`).
-/

namespace CppStd.Containers.Part03

namespace UState

/-- The operations of the requirements table whose complexity is stated. -/
inductive Operation where
  /-- `X(n, hf, eq)`, `X(n, hf)`, `X(n)`. -/
  | ctorBuckets
  /-- `X()`. -/
  | ctorDefault
  /-- `X(i, j, …)`, `X(from_range, rg, …)`, `X(il, …)`. -/
  | ctorRange
  /-- `X(b)`, `a = b`. -/
  | copy
  /-- `a = il`. -/
  | assignInitList
  /-- `b.hash_function()`, `b.key_eq()`. -/
  | hashOrPred
  /-- `a_uniq.emplace(args)`, `a_eq.emplace(args)`, `a_uniq.insert(t)`, `a_eq.insert(t)`,
  `a.insert(p, t)`, `a_uniq.insert(nh)`, `a_eq.insert(nh)`, `a.insert(q, nh)`. -/
  | insertOne
  /-- `a.insert(i, j)`, `a.insert_range(rg)`. -/
  | insertRange
  /-- `a.extract(k)`, `a_tran.extract(kx)`, `a.extract(q)`. -/
  | extract
  /-- `a.merge(a2)`. -/
  | merge
  /-- `a.erase(k)`, `a_tran.erase(kx)`. -/
  | eraseKey
  /-- `a.erase(q)`, `a.erase(r)`. -/
  | erasePos
  /-- `a.erase(q1, q2)`. -/
  | eraseRange
  /-- `a.clear()`. -/
  | clear
  /-- `b.find(k)`, `a_tran.find(ke)`. -/
  | find
  /-- `b.count(k)`, `a_tran.count(ke)`, `b.equal_range(k)`, `a_tran.equal_range(ke)`. -/
  | countOrRange
  /-- `b.bucket_count()`, `b.max_bucket_count()`, `b.bucket(k)`, `a_tran.bucket(ke)`,
  `b.begin(n)`, `b.end(n)`, `b.cbegin(n)`, `b.cend(n)`, `b.load_factor()`,
  `b.max_load_factor()`, `a.max_load_factor(z)`. -/
  | constant
  /-- `b.bucket_size(n)`. -/
  | bucketSize
  /-- `a.rehash(n)`. -/
  | rehash
  /-- `a.reserve(n)`. -/
  | reserve
  deriving Repr, DecidableEq, Inhabited

/-- The complexity stated for each operation of the table
([unord.req.general]). -/
def opComplexity : Operation → Complexity
  | .ctorBuckets => .linear .n
  | .ctorDefault => .constant
  | .ctorRange => .avgWorst (.linear .distance) (.mul (.linear .distance) (.linear .distance))
  | .copy => .avgWorst (.linear .size) (.mul (.linear .size) (.linear .size))
  | .assignInitList => .avgWorst (.linear .distance) (.mul (.linear .distance) (.linear .distance))
  | .hashOrPred => .constant
  | .insertOne => .avgWorst .const (.linear .size)
  | .insertRange => .avgWorst (.linear .distance) (.mul (.linear .distance) (.mul (.linear .size) (.linear .size)))
  | .extract => .avgWorst .const (.linear .size)
  | .merge => .avgWorst (.linear .size) (.mul (.linear .size) (.linear .size))
  | .eraseKey => .avgWorst (.linear .count) (.linear .size)
  | .erasePos => .avgWorst .const (.linear .size)
  | .eraseRange => .linear .distance
  | .clear => .linear .size
  | .find => .avgWorst .const (.linear .size)
  | .countOrRange => .avgWorst (.linear .count) (.linear .size)
  | .constant => .constant
  | .bucketSize => .linear .bucketSize
  | .rehash => .avgWorst (.linear .size) (.mul (.linear .size) (.linear .size))
  | .reserve => .avgWorst (.linear .size) (.mul (.linear .size) (.linear .size))

/-- The value of a quantity in a state with the operation's arguments. -/
def quantityValue (s : UState A K V) (k : K) (n : Nat) : Quantity → Nat
  | .one => 1
  | .n => n
  | .distance => s.size
  | .size => s.size
  | .count => s.count k
  | .bucketSize => s.bucketSize n

/-- The cost of an operation in the model: the number of element
comparisons, element visits or hash evaluations it performs. -/
def cost (s : UState A K V) (k : K) (n : Nat) : Operation → Nat
  | .ctorBuckets => n
  | .ctorDefault => 1
  | .ctorRange => s.size
  | .copy => s.size
  | .assignInitList => s.size
  | .hashOrPred => 1
  | .insertOne => (s.bucketSize (s.bucketOf k) + 1)
  | .insertRange => s.size
  | .extract => (s.bucketSize (s.bucketOf k) + 1)
  | .merge => s.size
  | .eraseKey => s.count k
  | .erasePos => 1
  | .eraseRange => s.size
  | .clear => s.size
  | .find => s.bucketSize (s.bucketOf k)
  | .countOrRange => s.count k
  | .constant => 1
  | .bucketSize => s.bucketSize n
  | .rehash => s.size
  | .reserve => s.size

/-- `a.erase(k)` takes time proportional to `a.count(k)` in the model. -/
theorem cost_eraseKey (s : UState A K V) (k : K) : s.cost k 0 .eraseKey = s.quantityValue k 0 .count := rfl

/-- `b.count(k)`, `b.equal_range(k)` take time proportional to `b.count(k)`. -/
theorem cost_countOrRange (s : UState A K V) (k : K) : s.cost k 0 .countOrRange = s.quantityValue k 0 .count := rfl

/-- `b.bucket_size(n)` takes time proportional to `b.bucket_size(n)` (it
counts the bucket). -/
theorem cost_bucketSize (s : UState A K V) (k : K) (n : Nat) : s.cost k n .bucketSize = s.quantityValue k n .bucketSize := rfl

/-- `a.clear()` is linear in `a.size()`. -/
theorem cost_clear (s : UState A K V) (k : K) : s.cost k 0 .clear = s.quantityValue k 0 .size := rfl

/-- `b.bucket(k)`, `b.bucket_count()`, `b.load_factor()` etc. are constant. -/
theorem cost_constant (s : UState A K V) (k : K) : s.cost k 0 .constant = s.quantityValue k 0 .one := rfl

/-- The cost of `b.find(k)` is at most `b.size()`: the bucket probed has at
most `b.size()` elements, for a well-formed container. -/
theorem sublist_filter_flatMap {α β : Type u} (p : α → Bool) (f : α → List β) :
    ∀ l : List α, List.Sublist ((l.filter p).flatMap f) (l.flatMap f) := by
  intro l
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · rw [List.flatMap_cons, List.flatMap_cons]
      exact List.Sublist.append (List.Sublist.refl _) ih
    · rw [List.flatMap_cons]
      exact List.Sublist.append (List.nil_sublist (f a)) ih

theorem cost_find_le (s : UState A K V) (k : K) : s.cost k 0 .find ≤ s.size := by
  unfold cost
  have hle : List.Sublist (s.bucketElems (s.bucketOf k)) s.elems := by
    unfold bucketElems elems bucketGroups
    exact sublist_filter_flatMap _ _ _
  show (s.bucketElems (s.bucketOf k)).length ≤ s.elems.length
  exact List.Sublist.length_le hle

/-- `a.rehash(n)` and `a.reserve(n)` are linear in `a.size()` in the model. -/
theorem cost_rehash (s : UState A K V) (k : K) : s.cost k 0 .rehash = s.quantityValue k 0 .size := rfl
theorem cost_reserve (s : UState A K V) (k : K) : s.cost k 0 .reserve = s.quantityValue k 0 .size := rfl

/-- Every operation has a stated complexity. -/
theorem opComplexity_total (o : Operation) : ∃ c, opComplexity o = c := ⟨_, rfl⟩

end UState

end CppStd.Containers.Part03

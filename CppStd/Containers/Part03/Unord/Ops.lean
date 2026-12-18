import CppStd.Containers.Part03.Unord.Groups

/-!
# Operations on the abstract state ([unord.req.general])

The operations the members of [unord.req.general] are specified with:
construction, insertion, erasure, extraction, merging, lookup and rehashing.
Each keeps the state well-formed; each updates the set of valid iterators as
[unord.req.general] prescribes (iterators to elements that stay are preserved
unless a rehash happens, which invalidates all iterators).
-/

namespace CppStd.Containers.Part03

namespace UState

variable {A K V : Type u}

/-- The state of a default-constructed container: no elements, `n` buckets,
maximum load factor `z`, no iterators. -/
def init (hp : HashPred K) (keyOf : V → K) (alloc : A) (n : Nat) (z : LoadFactor) : UState A K V where
  groups := []
  bucketCount := n
  maxLF := z
  hp := hp
  keyOf := keyOf
  alloc := alloc
  nextId := 1
  iters := []

/-- The state with the fresh-identity counter bumped. -/
def bump (s : UState A K V) : UState A K V := { s with nextId := s.nextId + 1 }

/-- A fresh element identity and the state with the counter bumped. -/
def fresh (s : UState A K V) : Nat × UState A K V := (s.nextId, s.bump)

/-- Replace the first group satisfying `p` by `f` of it. -/
def replaceFirst (p : KeyGroup K V → Bool) (f : KeyGroup K V → KeyGroup K V) :
    List (KeyGroup K V) → List (KeyGroup K V)
  | [] => []
  | g :: gs => if p g then f g :: gs else g :: replaceFirst p f gs

/-- Does some group satisfy `p`? -/
def anyGroup (p : KeyGroup K V → Bool) (l : List (KeyGroup K V)) : Bool := (l.find? p).isSome

/-- The identities of the elements of a group list. -/
def idsOf (l : List (KeyGroup K V)) : List Nat := (l.flatMap (·.elems)).map Elem.id

/-- Append `e` to the group whose key is equivalent to `k` (the first such),
keeping the order of the other elements ([unord.req.general]/6: relative order
within a group is preserved). -/
def appendToGroup (s : UState A K V) (k : K) (e : Elem V) : UState A K V :=
  { s with groups := replaceFirst (fun g => s.eq g.key k) (fun g => { g with elems := g.elems ++ [e] }) s.groups }

/-- Add a new single-element group at the end of the iteration order. -/
def addGroup (s : UState A K V) (k : K) (e : Elem V) : UState A K V :=
  { s with groups := s.groups ++ [⟨k, [e]⟩] }

/-- Whether inserting one more element keeps the load factor within bounds
(`(N + 1) <= z * B`). -/
def fitsOne (s : UState A K V) : Prop := s.maxLF.mulGe (s.size + 1) s.bucketCount

instance (s : UState A K V) : Decidable s.fitsOne := by
  unfold fitsOne; infer_instance

/-- Increase the bucket count so that the load factor bound holds: the new
bucket count is at least `ceil((N+1)/z)` and more than the old one. -/
def growBuckets (s : UState A K V) : Nat := max (s.bucketCount + 1) (s.maxLF.divCeil (s.size + 1))

/-- Rehash to `B` buckets: same elements (in some order), all iterators
invalidated ([unord.req.general]/9: rehashing invalidates iterators, changes
ordering between elements and bucket membership, but does not invalidate
pointers or references to elements). -/
def rehashTo (s : UState A K V) (B : Nat) : UState A K V :=
  { s with bucketCount := B, iters := [] }

/-- The insertion of a single element as an operation on states: `keepsIterators`
records whether a rehash happened. -/
structure InsertResult (A K V : Type u) where
  /-- The state after the insertion. -/
  state : UState A K V
  /-- Whether the element was inserted. -/
  inserted : Bool
  /-- The iterator returned: to the element with the key, or `end()`. -/
  iter : Iter
  /-- Whether the iterators to the container were invalidated. -/
  rehashed : Bool

/-- Insert `v` into a container with equivalent keys (`a_eq.emplace`,
`a_eq.insert(t)`): appends to the equivalent-key group, or starts a new one. -/
def insertEquiv (s : UState A K V) (v : V) : InsertResult A K V :=
  let k := s.keyOf v
  -- Rehash first if the insertion would exceed the maximum load factor.
  let s' := if s.fitsOne then s else s.rehashTo s.growBuckets
  if anyGroup (fun g => s.eq g.key k) s'.groups then
    ⟨s'.bump.appendToGroup k ⟨s'.nextId, v⟩, true, some s'.nextId, !s.fitsOne⟩
  else
    ⟨s'.bump.addGroup k ⟨s'.nextId, v⟩, true, some s'.nextId, !s.fitsOne⟩

def insertUnique (s : UState A K V) (v : V) : InsertResult A K V :=
  let k := s.keyOf v
  match s.find k with
  | some id => ⟨s, false, some id, false⟩
  | none => insertEquiv s v

/-- Insert each element of `l` in order (`a.insert(i, j)`, `a.insert_range`,
`X(i, j)`); the number of inserted elements is returned with the final state. -/
def insertAll (s : UState A K V) (unique : Bool) : List V → UState A K V × Nat
  | [] => (s, 0)
  | v :: vs =>
    let r := if unique then s.insertUnique v else s.insertEquiv v
    let (s', n) := insertAll r.state unique vs
    (s', n + r.inserted.toNat)

/-- Erase all elements with keys equivalent to `k` (`a.erase(k)`); returns the
number erased, which is `count(k)`. -/
def eraseKey (s : UState A K V) (k : K) : UState A K V × Nat :=
  let keep := s.groups.filter (fun g => !s.eq g.key k)
  let removed := s.groups.filter (fun g => s.eq g.key k) |>.flatMap (·.elems) |>.map (·.id)
  let kept := keep.flatMap (·.elems) |>.map (·.id)
  ({ s with groups := keep, iters := s.iters.filter (fun it => it.all (· ∈ kept)) }, removed.length)

/-- Erase the element with identity `id` (`a.erase(q)`, `a.erase(r)`); returns
the iterator immediately following it prior to the erasure. -/
def erasePos (s : UState A K V) (id : Nat) : UState A K V × Iter :=
  let nxt := s.next (some id)
  let groups := s.groups.map (fun g => { g with elems := g.elems.filter (·.id != id) })
    |>.filter (fun g => !g.elems.isEmpty)
  -- Iterators are kept iff they still refer to an element of the container.
  let kept := groups.flatMap (·.elems) |>.map (·.id)
  ({ s with groups := groups, iters := s.iters.filter (fun it => it.all (· ∈ kept)) }, nxt)

/-- Erase the elements at positions `[p1, p2)` (`a.erase(q1, q2)`). -/
def eraseRange (s : UState A K V) (p1 p2 : Nat) : UState A K V × Iter :=
  let removed := (s.elems.drop p1 |>.take (p2 - p1)).map (·.id)
  let groups := s.groups.map (fun g => { g with elems := g.elems.filter (fun e => !(removed.contains e.id)) })
    |>.filter (fun g => !g.elems.isEmpty)
  let nxt := s.elems[p2]? |>.map (·.id)
  ({ s with groups := groups, iters := s.iters.filter (fun it => it.all (fun id => !(removed.contains id))) },
    nxt.getD none)

/-- Extract one element with a key equivalent to `k` into a node handle
(`a.extract(k)`): the node owns the element if found. -/
def extractKey (s : UState A K V) (k : K) : UState A K V × Node V :=
  match s.find k with
  | some id =>
    let (s', _) := s.erasePos id
    let e := s.elems.find? (·.id == id)
    (s', e)
  | none => (s, Node.empty)

/-- Extract the element with identity `id` (`a.extract(q)`). -/
def extractPos (s : UState A K V) (id : Nat) : UState A K V × Node V :=
  let (s', _) := s.erasePos id
  (s', s.elems.find? (·.id == id))

/-- Erase all elements (`a.clear()`). -/
def clear (s : UState A K V) : UState A K V := { s with groups := [], iters := [] }

/-- The copy of `b` (`X(b)`, `a = b`): the same elements as new objects, the
same hash function, predicate and maximum load factor, no iterators. -/
def copy (b : UState A K V) : UState A K V :=
  let re (e : Elem V) : Elem V := ⟨e.id + b.nextId, e.value⟩
  { b with
    groups := b.groups.map (fun g => { g with elems := g.elems.map re })
    nextId := b.nextId + b.nextId + b.elems.length
    iters := [] }

/-- Reassign from a range (`a = il`): all existing elements are destroyed or
assigned; the result holds exactly the elements of the range, inserted. -/
def assignRange (s : UState A K V) (unique : Bool) (l : List V) : UState A K V :=
  (insertAll (s.clear) unique l).1

/-- `a.rehash(n)`: the bucket count is increased as needed; elements keep their
order within equivalent-key groups; all iterators are invalidated. -/
def rehash (s : UState A K V) (n : Nat) : UState A K V :=
  -- The bucket count is at least `n`, at least `size / max_load_factor`, and at least one.
  s.rehashTo (max 1 (max n (s.maxLF.divCeil s.size)))

/-- `a.reserve(n)` is equivalent to `a.rehash(ceil(n / a.max_load_factor()))`. -/
def reserve (s : UState A K V) (n : Nat) : UState A K V :=
  s.rehash (s.maxLF.divCeil n)

end UState

namespace CppStd.Containers.Part03
end CppStd.Containers.Part03

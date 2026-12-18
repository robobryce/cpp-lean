import CppStd.Containers.Part07.Basic

/-!
# [unord.map.elem], [unord.map.modifiers], [unord.multimap.modifiers], [unord.set.modifiers]

Member functions the draft specifies in the class subclauses themselves.
-/

namespace CppStd.Containers.Part07

/-- Which of `Hash::is_transparent` and `Pred::is_transparent` "are valid and denote
types" ([unord.map.elem]/3, /9, /13, [unord.map.modifiers]/13, /29,
[unord.set.modifiers]/1). -/
structure Transparency where
  hashIsTransparent : Bool
  predIsTransparent : Bool
  deriving Repr, DecidableEq

/-- The *Constraints* shared by all heterogeneous-key overloads of this unit: both
*qualified-id*s are valid and denote types. -/
def Transparency.heterogeneous (t : Transparency) : Bool :=
  t.hashIsTransparent && t.predIsTransparent

/-- [unord.map.modifiers]/13, [unord.set.modifiers]/1: the additional *Constraints*
that keep a `K&&` overload from colliding with the `const_iterator hint` overloads:
`is_convertible_v<K&&, const_iterator>` and `is_convertible_v<K&&, iterator>` are both
`false`. -/
structure IterConvertibility where
  toConstIterator : Bool
  toIterator : Bool
  deriving Repr, DecidableEq

/-- Neither conversion exists. -/
def IterConvertibility.neither (c : IterConvertibility) : Bool :=
  !c.toConstIterator && !c.toIterator

/-- A heterogeneous key type `K'` usable with a transparent hash and predicate: how
`key_eq()` compares a stored key with a `K'`, how `hash_function()` hashes a `K'`, and
how a `key_type` is constructed from `std::forward<K>(k)`. -/
structure Hetero (K K' : Type) where
  eqv : K → K' → Bool
  hash : K' → Nat
  toKey : K' → K

/-- [unord.map.elem]/10, /14 *Preconditions*: "The expression `find(k)` is well-formed
and has well-defined behavior": per [unord.req] the heterogeneous comparison must agree
with the container's partition into equivalent-key groups, i.e. keys comparing
equivalent to `k` hash like `k`. -/
def Hetero.FindWellDefined {K K' E A : Type} (h : Hetero K K') (f : Flavor K E)
    (s : Table K E A) : Prop :=
  ∀ e ∈ s.elems, ∀ k' : K', h.eqv (f.keyOf e) k' = true → s.hash (f.keyOf e) = h.hash k'

namespace Table

variable {K E A : Type}

/-- Heterogeneous `contains(k)` ([unord.req]). -/
def containsH {K' : Type} (f : Flavor K E) (h : Hetero K K') (s : Table K E A) (k : K') : Bool :=
  s.elems.any (fun e => h.eqv (f.keyOf e) k)

/-- Heterogeneous `find(k)` ([unord.req]). -/
def findH {K' : Type} (f : Flavor K E) (h : Hetero K K') (s : Table K E A) (k : K') : Iter :=
  s.elems.findIdx (fun e => h.eqv (f.keyOf e) k)

/-- The element heterogeneous `find(k)` points to. -/
def findElemH {K' : Type} (f : Flavor K E) (h : Hetero K K') (s : Table K E A) (k : K') :
    Option E :=
  s.elems.find? (fun e => h.eqv (f.keyOf e) k)

end Table

/-- If some element satisfies `p`, the position `findIdx p` holds such an element. -/
theorem findIdx_points {E : Type} (p : E → Bool) (l : List E) (h : l.any p = true) :
    ∃ e, l[l.findIdx p]? = some e ∧ p e = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hp : p a = true
    · exact ⟨a, by simp [List.findIdx_cons, hp], hp⟩
    · have h' : l.any p = true := by simpa [hp] using h
      obtain ⟨e, he, hpe⟩ := ih h'
      exact ⟨e, by simpa [List.findIdx_cons, hp] using he, hpe⟩

/-- `find?` returns the element at position `findIdx`. -/
theorem find?_eq_getElem?_findIdx {E : Type} (p : E → Bool) (l : List E) :
    l.find? p = l[l.findIdx p]? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hp : p a = true
    · simp [List.findIdx_cons, hp]
    · simp [List.findIdx_cons, hp, ih]

/-! ## Heterogeneous insertion ([unord.map.modifiers]/15, /31, [unord.set.modifiers]/3) -/

/-- The common *Effects* of the heterogeneous-key insertions: "If the [container]
already contains an element whose key is equivalent to `k`, there is no effect.
Otherwise, let `h` be `hash_function()(k)`. Constructs an object `u` of type
`value_type` [...]. If `hash_function()(u.first) != h || contains(u.first)` is `true`,
the behavior is undefined. Inserts `u` into `*this`." Returns the new state, the
iterator to the element with key equivalent to `k`, and whether insertion took place
([unord.map.modifiers]/16, [unord.set.modifiers]/4). -/
def heteroInsert {K K' E A : Type} (f : Flavor K E) (h : Hetero K K') (s : Table K E A)
    (k : K') (u : E) : Outcome (Table K E A × Iter × Bool) :=
  if s.containsH f h k then .ok (s, s.findH f h k, false)
  else
    let hv := h.hash k
    if s.hash (f.keyOf u) != hv || s.contains f (f.keyOf u) then .undefined
    else .ok (s.pushBack u, s.size, true)

/-- A defined heterogeneous insertion keeps keys unique: this is what the undefined
behavior clause protects. -/
theorem heteroInsert_unique {K K' E A : Type} (f : Flavor K E) (h : Hetero K K')
    (s : Table K E A) (k : K') (u : E) (r : Table K E A × Iter × Bool)
    (hu : Table.UniqueKeys f s) (hr : heteroInsert f h s k u = .ok r) :
    Table.UniqueKeys f r.1 := by
  unfold heteroInsert at hr
  by_cases h1 : s.containsH f h k = true
  · simp only [h1, ite_true] at hr
    cases hr; exact hu
  · simp only [h1] at hr
    by_cases h2 : (s.hash (f.keyOf u) != h.hash k || s.contains f (f.keyOf u)) = true
    · simp [h2] at hr
    · simp only [h2] at hr
      cases hr
      have hc : s.contains f (f.keyOf u) = false := by
        cases hh : s.contains f (f.keyOf u) <;> simp_all
      exact Table.pushBack_unique f s u hu hc

/-- The `bool` component is `true` iff the insertion took place, i.e. iff no element
with an equivalent key existed ([unord.map.modifiers]/16, [unord.set.modifiers]/4). -/
theorem heteroInsert_bool {K K' E A : Type} (f : Flavor K E) (h : Hetero K K')
    (s : Table K E A) (k : K') (u : E) (r : Table K E A × Iter × Bool)
    (hr : heteroInsert f h s k u = .ok r) :
    r.2.2 = !s.containsH f h k := by
  unfold heteroInsert at hr
  by_cases h1 : s.containsH f h k = true
  · simp only [h1, ite_true] at hr
    cases hr; simp [h1]
  · simp only [h1] at hr
    by_cases h2 : (s.hash (f.keyOf u) != h.hash k || s.contains f (f.keyOf u)) = true
    · simp [h2] at hr
    · simp only [h2] at hr
      cases hr; simp [h1]

/-! ## `unordered_map` -/

namespace Map

variable {K T A : Type}

/-- State of an `unordered_map<Key, T, Hash, Pred, Allocator>`: [unord.map.overview]/2,
`value_type` is `pair<const Key, T>`. -/
abbrev State (K T A : Type) := Table K (K × T) A

/-- The flavor of `unordered_map`. -/
abbrev fl (K T : Type) : Flavor K (K × T) := Flavor.map K T

/-- [unord.map.modifiers]/5–/8 and /9–/12: `try_emplace(k, args...)` (both the
`const key_type&` and `key_type&&` forms and their `hint` variants). `v` is the
`mapped_type` that `forward_as_tuple(std::forward<Args>(args)...)` constructs.
*Effects*: "If the map already contains an element whose key is equivalent to `k`,
there is no effect. Otherwise inserts an object of type `value_type` constructed with
`piecewise_construct, forward_as_tuple(k), forward_as_tuple(args...)`."
*Returns*: the iterator to the element whose key is equivalent to `k`, and `true` iff
the insertion took place. -/
def tryEmplace (s : State K T A) (k : K) (v : T) : State K T A × Iter × Bool :=
  if s.contains (fl K T) k then (s, s.find (fl K T) k, false)
  else (s.pushBack (k, v), s.size, true)

/-- [unord.map.modifiers]/6: no effect when the key is present. -/
theorem tryEmplace_noEffect (s : State K T A) (k : K) (v : T)
    (h : s.contains (fl K T) k = true) : (tryEmplace s k v).1 = s := by
  simp [tryEmplace, h]

/-- [unord.map.modifiers]/7: the `bool` is `true` iff the insertion took place. -/
theorem tryEmplace_bool (s : State K T A) (k : K) (v : T) :
    (tryEmplace s k v).2.2 = !s.contains (fl K T) k := by
  unfold tryEmplace; cases s.contains (fl K T) k <;> rfl

/-- [unord.map.modifiers]/7: "The returned iterator points to the map element whose
key is equivalent to `k`" (given a reflexive key equality, [unord.req]). -/
theorem tryEmplace_points (s : State K T A) (k : K) (v : T) (hrefl : s.keyEq k k = true) :
    ∃ e, (tryEmplace s k v).1.elems[(tryEmplace s k v).2.1]? = some e ∧
      s.keyEq e.1 k = true := by
  unfold tryEmplace
  cases h : s.contains (fl K T) k
  · exact ⟨(k, v), by simp [Table.pushBack, Table.size], hrefl⟩
  · exact findIdx_points _ _ h

/-- `try_emplace` maintains [unord.map.overview]/1 (at most one of each key value). -/
theorem tryEmplace_unique (s : State K T A) (k : K) (v : T)
    (hu : Table.UniqueKeys (fl K T) s) : Table.UniqueKeys (fl K T) (tryEmplace s k v).1 := by
  unfold tryEmplace
  cases h : s.contains (fl K T) k
  · exact Table.pushBack_unique (fl K T) s (k, v) hu h
  · exact hu

/-- [unord.map.modifiers]/8, /12, /17, /22, /27, /33: *Complexity*: "The same as
`emplace` and `emplace_hint`, respectively" — which [unord.req] gives as average case
constant, worst case linear. -/
def emplaceComplexity : Complexity := .avgConstWorstLinear

/-- [unord.map.modifiers]/5–/8, /9–/12 as a specification. `emplaceConstructible` is
the *Preconditions*: "`value_type` is *Cpp17EmplaceConstructible* into `unordered_map`
from `piecewise_construct`, `forward_as_tuple(k)` [or `std::move(k)`],
`forward_as_tuple(std::forward<Args>(args)...)`" ([container.alloc.reqmts]). -/
def tryEmplaceSpec (emplaceConstructible : Prop) (k : K) (v : T) :
    FnSpec (State K T A) (Iter × Bool) where
  expects := fun _ => emplaceConstructible
  run := fun s => .ok (tryEmplace s k v)
  complexity := emplaceComplexity

/-- [unord.map.modifiers]/13–/17: `template<class K, class... Args> try_emplace(K&& k,
Args&&... args)` and its `hint` variant. `withHint = false` is "the first overload",
which additionally requires that `K&&` converts to neither iterator type. -/
def tryEmplaceHSpec {K' : Type} (tr : Transparency) (conv : IterConvertibility)
    (withHint : Bool) (emplaceConstructible : Prop) (h : Hetero K K') (k : K') (v : T) :
    FnSpec (State K T A) (Iter × Bool) where
  constraints := tr.heterogeneous && (withHint || conv.neither)
  expects := fun _ => emplaceConstructible
  run := fun s => heteroInsert (fl K T) h s k (h.toKey k, v)
  complexity := emplaceComplexity

/-- [unord.map.modifiers]/1–/2: `template<class P> pair<iterator, bool> insert(P&& obj)`.
*Constraints*: `is_constructible_v<value_type, P&&>`. *Effects*: equivalent to
`return emplace(std::forward<P>(obj));`. -/
def insertPSpec {P : Type} (isConstructible : Bool) (construct : P → K × T) (obj : P) :
    FnSpec (State K T A) (Iter × Bool) where
  constraints := isConstructible
  run := fun s => .ok (s.emplaceUnique (fl K T) (construct obj))
  complexity := emplaceComplexity

/-- [unord.map.modifiers]/3–/4: `template<class P> iterator insert(const_iterator hint,
P&& obj)`. *Effects*: equivalent to `return emplace_hint(hint, std::forward<P>(obj));`
(the hint does not affect the abstract result, [unord.req]). -/
def insertHintPSpec {P : Type} (isConstructible : Bool) (construct : P → K × T)
    (_hint : Iter) (obj : P) : FnSpec (State K T A) Iter where
  constraints := isConstructible
  run := fun s => let r := s.emplaceUnique (fl K T) (construct obj); .ok (r.1, r.2.1)
  complexity := emplaceComplexity

/-- Assign `v` to the mapped value of the first element whose key satisfies `p`. -/
def assignFirst (p : K → Bool) (v : T) : List (K × T) → List (K × T)
  | [] => []
  | e :: l => if p e.1 then (e.1, v) :: l else e :: assignFirst p v l

theorem assignFirst_keys (p : K → Bool) (v : T) (l : List (K × T)) :
    (assignFirst p v l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    unfold assignFirst
    by_cases h : p e.1 = true <;> simp [h, ih]

theorem assignFirst_find (p : K → Bool) (v : T) (l : List (K × T))
    (h : l.any (fun e => p e.1) = true) :
    ((assignFirst p v l).find? (fun e => p e.1)).map Prod.snd = some v := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    unfold assignFirst
    by_cases hp : p e.1 = true
    · simp [hp]
    · have h' : l.any (fun e => p e.1) = true := by simpa [hp] using h
      simpa [hp] using ih h'

/-- [unord.map.modifiers]/18–/22 and /23–/27: `insert_or_assign(k, obj)` (both key
forms and their `hint` variants). *Effects*: "If the map already contains an element
`e` whose key is equivalent to `k`, assigns `std::forward<M>(obj)` to `e.second`.
Otherwise inserts an object of type `value_type` constructed with `k`,
`std::forward<M>(obj)`." *Returns* as for `try_emplace`. -/
def insertOrAssign (s : State K T A) (k : K) (v : T) : State K T A × Iter × Bool :=
  if s.contains (fl K T) k then
    ({ s with elems := assignFirst (fun k' => s.keyEq k' k) v s.elems }, s.find (fl K T) k, false)
  else (s.pushBack (k, v), s.size, true)

/-- [unord.map.modifiers]/21: the `bool` is `true` iff the insertion took place. -/
theorem insertOrAssign_bool (s : State K T A) (k : K) (v : T) :
    (insertOrAssign s k v).2.2 = !s.contains (fl K T) k := by
  unfold insertOrAssign; cases s.contains (fl K T) k <;> rfl

/-- `lookup(k)`'s value: [unord.map.elem]/13 below; defined here for the theorems. -/
def lookup (s : State K T A) (k : K) : Option T :=
  (s.findElem (fl K T) k).map Prod.snd

/-- After `insert_or_assign(k, obj)` the element with key equivalent to `k` holds
`obj` ([unord.map.modifiers]/20). -/
theorem insertOrAssign_lookup (s : State K T A) (k : K) (v : T)
    (hrefl : s.keyEq k k = true) :
    lookup (insertOrAssign s k v).1 k = some v := by
  unfold insertOrAssign lookup Table.findElem
  cases h : s.contains (fl K T) k
  · have hn : ∀ e ∈ s.elems, s.keyEq e.1 k = false := by
      intro e he
      have := List.any_eq_false.mp h e he
      simpa [Flavor.map] using this
    simp only [Table.pushBack, Bool.false_eq_true, ite_false, List.find?_append]
    have : s.elems.find? (fun e => s.keyEq ((fl K T).keyOf e) k) = none := by
      rw [List.find?_eq_none]; intro e he; simpa [Flavor.map] using hn e he
    rw [this]
    simp [Flavor.map, hrefl]
  · exact assignFirst_find (fun k' => s.keyEq k' k) v s.elems h

/-- `insert_or_assign` never changes the keys already present, hence maintains
[unord.map.overview]/1. -/
theorem insertOrAssign_unique (s : State K T A) (k : K) (v : T)
    (hu : Table.UniqueKeys (fl K T) s) :
    Table.UniqueKeys (fl K T) (insertOrAssign s k v).1 := by
  unfold insertOrAssign
  cases h : s.contains (fl K T) k
  · exact Table.pushBack_unique (fl K T) s (k, v) hu h
  · unfold Table.UniqueKeys at *
    have e1 : ∀ l : List (K × T),
        l.Pairwise (fun a b => s.keyEq ((fl K T).keyOf a) ((fl K T).keyOf b) = false) ↔
        (l.map Prod.fst).Pairwise (fun a b => s.keyEq a b = false) := by
      intro l; rw [List.pairwise_map]; rfl
    simp only [ite_true]
    rw [e1, assignFirst_keys, ← e1]
    exact hu

/-- [unord.map.modifiers]/18–/22, /23–/27 as a specification. *Mandates*:
`is_assignable_v<mapped_type&, M&&>` is `true`. *Preconditions*: `value_type` is
*Cpp17EmplaceConstructible* into `unordered_map` from `k` (or `std::move(k)`),
`std::forward<M>(obj)`. -/
def insertOrAssignSpec (isAssignable : Bool) (emplaceConstructible : Prop) (k : K) (v : T) :
    FnSpec (State K T A) (Iter × Bool) where
  mandates := isAssignable
  expects := fun _ => emplaceConstructible
  run := fun s => .ok (insertOrAssign s k v)
  complexity := emplaceComplexity

/-- [unord.map.modifiers]/31 *Effects* of the heterogeneous `insert_or_assign(K&& k,
M&& obj)`: assign if an element with key equivalent to `k` exists; "Otherwise, let `h`
be `hash_function()(k)`. Constructs an object `u` of type `value_type` with
`std::forward<K>(k), std::forward<M>(obj)`. If `hash_function()(u.first) != h ||
contains(u.first)` is `true`, the behavior is undefined. Inserts `u` into `*this`." -/
def insertOrAssignH {K' : Type} (h : Hetero K K') (s : State K T A) (k : K') (v : T) :
    Outcome (State K T A × Iter × Bool) :=
  if s.containsH (fl K T) h k then
    .ok ({ s with elems := assignFirst (fun key => h.eqv key k) v s.elems },
         s.findH (fl K T) h k, false)
  else heteroInsert (fl K T) h s k (h.toKey k, v)

/-- [unord.map.modifiers]/28–/33 as a specification: *Constraints* (transparent hash
and predicate), *Mandates* (`is_assignable_v<mapped_type&, M&&>`), *Preconditions*
(*Cpp17EmplaceConstructible* from `std::forward<K>(k), std::forward<M>(obj)`). -/
def insertOrAssignHSpec {K' : Type} (tr : Transparency) (isAssignable : Bool)
    (emplaceConstructible : Prop) (h : Hetero K K') (k : K') (v : T) :
    FnSpec (State K T A) (Iter × Bool) where
  constraints := tr.heterogeneous
  mandates := isAssignable
  expects := fun _ => emplaceConstructible
  run := fun s => insertOrAssignH h s k v
  complexity := emplaceComplexity

/-! ### [unord.map.elem] Element access -/

/-- The `mapped_type&` that `it->second` denotes, read from the state. -/
def mappedAt (s : State K T A) (it : Iter) : Option T := (s.elems[it]?).map Prod.snd

/-- [unord.map.elem]/1, /2: `operator[](const key_type& k)` and `operator[](key_type&&
k)`. *Effects*: equivalent to `return try_emplace(k).first->second;` (resp. with
`std::move(k)`). `dflt` is the value-initialized `mapped_type` that `try_emplace` with
no further arguments constructs. Returns the new state and the mapped value the
returned reference denotes. -/
def subscript (s : State K T A) (k : K) (dflt : T) : State K T A × Option T :=
  let r := tryEmplace s k dflt
  (r.1, mappedAt r.1 r.2.1)

/-- `m[k]` on a present key yields the stored value and leaves the map unchanged. -/
theorem subscript_present (s : State K T A) (k : K) (dflt v : T)
    (h : lookup s k = some v) : subscript s k dflt = (s, some v) := by
  have hc : s.contains (fl K T) k = true := by
    unfold lookup Table.findElem at h
    unfold Table.contains
    cases hf : s.elems.find? (fun e => s.keyEq ((fl K T).keyOf e) k) with
    | none => simp [hf] at h
    | some e =>
      rw [List.any_eq_true]
      have hp := List.find?_some hf
      exact ⟨e, List.mem_of_find?_eq_some hf, hp⟩
  unfold subscript tryEmplace mappedAt
  simp only [hc, ite_true]
  unfold lookup Table.findElem at h
  rw [find?_eq_getElem?_findIdx] at h
  simp only [Table.find]
  rw [h]

/-- `m[k]` on an absent key inserts `(k, T())` and yields that value. -/
theorem subscript_absent (s : State K T A) (k : K) (dflt : T)
    (h : s.contains (fl K T) k = false) :
    subscript s k dflt = (s.pushBack (k, dflt), some dflt) := by
  simp [subscript, tryEmplace, mappedAt, h, Table.pushBack, Table.size]

/-- [unord.map.elem]/3–/4: `template<class K> mapped_type& operator[](K&& k)`.
*Constraints*: transparent hash and predicate. *Effects*: equivalent to
`return try_emplace(std::forward<K>(k)).first->second;`. -/
def subscriptHSpec {K' : Type} (tr : Transparency) (h : Hetero K K') (k : K') (dflt : T) :
    FnSpec (State K T A) (Option T) where
  constraints := tr.heterogeneous
  run := fun s =>
    match heteroInsert (fl K T) h s k (h.toKey k, dflt) with
    | .ok r => .ok (r.1, mappedAt r.1 r.2.1)
    | .throws e => .throws e
    | .undefined => .undefined
  complexity := emplaceComplexity

/-- [unord.map.elem]/5–/6: `at(const key_type& k)` (const and non-const). *Returns*:
"A reference to `x.second`, where `x` is the (unique) element whose key is equivalent
to `k`." *Throws*: "An exception object of type `out_of_range` if no such element is
present." -/
def atKey (s : State K T A) (k : K) : Except Exn T :=
  match s.findElem (fl K T) k with
  | some x => .ok x.2
  | none => .error .outOfRange

/-- [unord.map.elem]/7–/10: `template<class K> at(const K& k)` (const and non-const).
*Returns*: a reference to `find(k)->second`. *Throws*: `out_of_range` if
`find(k) == end()` is `true`. -/
def atH {K' : Type} (h : Hetero K K') (s : State K T A) (k : K') : Except Exn T :=
  if s.findH (fl K T) h k = s.endIter then .error .outOfRange
  else match mappedAt s (s.findH (fl K T) h k) with
    | some v => .ok v
    | none => .error .outOfRange

/-- [unord.map.elem]/7–/10 as a specification: *Constraints* /7 (transparency),
*Preconditions* /8 (`find(k)` is well-formed and has well-defined behavior). The state
is not modified. -/
def atHSpec {K' : Type} (tr : Transparency) (h : Hetero K K') (k : K') :
    FnSpec (State K T A) T where
  constraints := tr.heterogeneous
  expects := fun s => h.FindWellDefined (fl K T) s
  run := fun s =>
    match atH h s k with
    | .ok v => .ok (s, v)
    | .error e => .throws e
  complexity := .avgConstWorstLinear

/-- [unord.map.elem]/11–/14, third and fourth overloads: `template<class K>
optional<mapped_type&> lookup(const K& k)`. *Returns*: "`find(k)->second` if
`contains(k)` is `true`, otherwise `nullopt`." -/
def lookupH {K' : Type} (h : Hetero K K') (s : State K T A) (k : K') : Option T :=
  if s.containsH (fl K T) h k then mappedAt s (s.findH (fl K T) h k) else none

/-- [unord.map.elem]/13: the first two overloads of `lookup` in the same words:
`find(k)->second` if `contains(k)`, otherwise `nullopt`. -/
theorem lookup_eq (s : State K T A) (k : K) :
    lookup s k = if s.contains (fl K T) k then mappedAt s (s.find (fl K T) k) else none := by
  unfold lookup Table.findElem mappedAt Table.find
  rw [find?_eq_getElem?_findIdx]
  cases hc : s.contains (fl K T) k
  · have : s.elems.find? (fun e => s.keyEq ((fl K T).keyOf e) k) = none := by
      rw [List.find?_eq_none]; intro e he
      have := List.any_eq_false.mp hc e he
      simpa using this
    rw [find?_eq_getElem?_findIdx] at this
    simp [this]
  · simp

/-- `lookup` returns a value exactly when `contains(k)` ([unord.map.elem]/13). -/
theorem lookup_isSome (s : State K T A) (k : K) :
    (lookup s k).isSome = s.contains (fl K T) k := by
  rw [lookup_eq]
  cases hc : s.contains (fl K T) k
  · rfl
  · obtain ⟨e, he, _⟩ := findIdx_points _ _ hc
    simp [mappedAt, Table.find, he]

/-- `at` and `lookup` agree: `at(k)` returns `v` iff `lookup(k)` holds `v`, and `at`
throws `out_of_range` iff `lookup` returns `nullopt` ([unord.map.elem]/5, /6, /13). -/
theorem at_eq_lookup (s : State K T A) (k : K) :
    atKey s k = match lookup s k with
      | some v => .ok v
      | none => .error .outOfRange := by
  unfold atKey lookup
  cases s.findElem (fl K T) k <;> rfl

/-- [unord.map.elem]/11–/14 as a specification. `hetero = true` selects the third and
fourth overloads, which carry the transparency *Constraints* (/11). *Preconditions*
/12; *Complexity* /14: "Average case constant, worst case linear in `size()`." -/
def lookupSpec (tr : Transparency) (hetero : Bool) (findWellDefined : State K T A → Prop)
    (result : State K T A → Option T) : FnSpec (State K T A) (Option T) where
  constraints := !hetero || tr.heterogeneous
  expects := findWellDefined
  run := fun s => .ok (s, result s)
  complexity := .avgConstWorstLinear

/-- The `lookup(const key_type&)` overloads. -/
def lookupKeySpec (tr : Transparency) (k : K) : FnSpec (State K T A) (Option T) :=
  lookupSpec tr false (fun _ => True) (fun s => lookup s k)

/-- The `lookup(const K&)` overloads. -/
def lookupHSpec {K' : Type} (tr : Transparency) (h : Hetero K K') (k : K') :
    FnSpec (State K T A) (Option T) :=
  lookupSpec tr true (fun s => h.FindWellDefined (fl K T) s) (fun s => lookupH h s k)

end Map

/-! ## `unordered_multimap` -/

namespace Multimap

variable {K T A : Type}

/-- State of an `unordered_multimap<Key, T, ...>` ([unord.multimap.overview]/2). -/
abbrev State (K T A : Type) := Table K (K × T) A

/-- [unord.multimap.modifiers]/1–/2: `template<class P> iterator insert(P&& obj)`.
*Constraints*: `is_constructible_v<value_type, P&&>` is `true`. *Effects*: equivalent
to `return emplace(std::forward<P>(obj));`. -/
def insertPSpec {P : Type} (isConstructible : Bool) (construct : P → K × T) (obj : P) :
    FnSpec (State K T A) Iter where
  constraints := isConstructible
  run := fun s => .ok (s.emplaceMulti (Flavor.multimap K T) (construct obj))
  complexity := .avgConstWorstLinear

/-- [unord.multimap.modifiers]/3–/4: `template<class P> iterator insert(const_iterator
hint, P&& obj)`. *Effects*: equivalent to
`return emplace_hint(hint, std::forward<P>(obj));`. -/
def insertHintPSpec {P : Type} (isConstructible : Bool) (construct : P → K × T)
    (_hint : Iter) (obj : P) : FnSpec (State K T A) Iter where
  constraints := isConstructible
  run := fun s => .ok (s.emplaceMulti (Flavor.multimap K T) (construct obj))
  complexity := .avgConstWorstLinear

end Multimap

/-! ## `unordered_set` -/

namespace Set

variable {K A : Type}

/-- State of an `unordered_set<Key, ...>`: [unord.set.overview]/2, `key_type` and
`value_type` are both `Key`. -/
abbrev State (K A : Type) := Table K K A

/-- [unord.set.modifiers]/1–/5: `template<class K> pair<iterator, bool> insert(K&& obj)`
and `template<class K> iterator insert(const_iterator hint, K&& obj)`.
*Constraints* /1: transparency; "For the second overload" (`withHint = true`),
`K&&` converts to neither iterator type. *Preconditions* /2: `value_type` is
*Cpp17EmplaceConstructible* into `unordered_set` from `std::forward<K>(obj)`.
*Effects* /3 and *Returns* /4: `heteroInsert` with `u` constructed from `obj`.
*Complexity* /5: average case constant, worst case linear. -/
def insertHSpec {K' : Type} (tr : Transparency) (conv : IterConvertibility)
    (withHint : Bool) (emplaceConstructible : Prop) (h : Hetero K K') (obj : K') :
    FnSpec (State K A) (Iter × Bool) where
  constraints := tr.heterogeneous && (!withHint || conv.neither)
  expects := fun _ => emplaceConstructible
  run := fun s => heteroInsert (Flavor.set K) h s obj (h.toKey obj)
  complexity := .avgConstWorstLinear

end Set

/-! ## Checks -/

section Checks

private def m0 : Map.State Nat String Unit :=
  constructFrom ⟨fun _ => 1, fun _ => .unsignedLong, fun _ => .long, fun _ => rfl,
    fun _ => rfl, fun _ => true⟩ (Flavor.map Nat String) ⟨none, id, (· == ·), ()⟩
    [(1, "one"), (2, "two"), (1, "uno")]

#guard m0.elems == [(1, "one"), (2, "two")]
#guard Map.lookup m0 2 == some "two"
#guard Map.lookup m0 3 == none
#guard (match Map.atKey m0 3 with | .error .outOfRange => true | _ => false)
#guard (Map.tryEmplace m0 1 "eins").2 == (0, false)
#guard (Map.tryEmplace m0 3 "drei").2 == (2, true)
#guard (Map.insertOrAssign m0 1 "eins").1.elems == [(1, "eins"), (2, "two")]
#guard (Map.subscript m0 7 "").1.elems == [(1, "one"), (2, "two"), (7, "")]
#guard (Map.subscript m0 2 "").2 == some "two"

/-- A multimap keeps both elements with key 1, adjacent in iteration order. -/
private def mm0 : Multimap.State Nat String Unit :=
  constructFrom ⟨fun _ => 1, fun _ => .unsignedLong, fun _ => .long, fun _ => rfl,
    fun _ => rfl, fun _ => true⟩ (Flavor.multimap Nat String) ⟨some 4, id, (· == ·), ()⟩
    [(1, "one"), (2, "two"), (1, "uno")]

#guard mm0.elems == [(1, "one"), (1, "uno"), (2, "two")]
#guard mm0.bucketCount == 4

/-- A transparent comparison of `Nat` keys with `String` spellings. -/
private def strKey : Hetero Nat String := ⟨fun n s => toString n == s, fun s => s.toNat!, fun s => s.toNat!⟩

private def s0 : Set.State Nat Unit := ⟨[1, 2], 8, .one, id, (· == ·), ()⟩

#guard (match heteroInsert (Flavor.set Nat) strKey s0 "2" 2 with
  | .ok r => r.2 == (1, false) | _ => false)
#guard (match heteroInsert (Flavor.set Nat) strKey s0 "3" 3 with
  | .ok r => r.1.elems == [1, 2, 3] && r.2 == (2, true) | _ => false)
-- "02" is not equivalent to any stored key under `strKey`, yet constructs the key 2,
-- which is already contained: `contains(u)` is true and the behavior is undefined.
#guard (match heteroInsert (Flavor.set Nat) strKey s0 "02" 2 with
  | .undefined => true | _ => false)

end Checks

end CppStd.Containers.Part07

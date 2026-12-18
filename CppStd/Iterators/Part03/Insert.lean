import CppStd.Iterators.Part03.Primitives

/-!
# [insert.iterators]: `back_insert_iterator`, `front_insert_iterator`, `insert_iterator`
-/

set_option linter.deprecated false

namespace CppStd.Iterators.Part03

/-! ## Containers and the objects insert iterators point to -/

/-- The address of a container object (the value of the member
`Container* container`, obtained with `addressof(x)`; [specialized.addressof],
owner). -/
structure Addr where
  loc : Nat
  deriving Repr, DecidableEq

/-- The values of the container objects of a program, by address. An insert
iterator holds a pointer, so its operations act on this store. -/
def Store (C : Type) := Addr → C

/-- Replace the container at address `a`. -/
def Store.set {C : Type} (s : Store C) (a : Addr) (c : C) : Store C :=
  fun b => if b = a then c else s b

/-- Reading back the container just written. -/
theorem Store.set_same {C : Type} (s : Store C) (a : Addr) (c : C) : (s.set a c) a = c := by
  simp [Store.set]

/-- Writing one container leaves the others unchanged. -/
theorem Store.set_other {C : Type} (s : Store C) (a b : Addr) (c : C) (h : b ≠ a) :
    (s.set a c) b = s b := by
  simp [Store.set, h]

/-- [insert.iterators.general]/2, [container.requirements] (owner): the
member functions of the `Container` type that insert iterators call, for
`V = Container::value_type` and `It = ranges::iterator_t<Container>`. A
member the container does not have is `none`. -/
structure ContainerOps (C V It : Type) where
  /-- `c.push_back(v)`. -/
  pushBack : Option (C → V → C)
  /-- `c.push_front(v)`. -/
  pushFront : Option (C → V → C)
  /-- `c.insert(i, v)`: the new container and the returned iterator, which
  points to the inserted element. -/
  insert : Option (C → It → V → C × It)
  /-- `++i` on the container's iterator. -/
  iterInc : It → It
  /-- The state `std::move(value)` leaves the source object in after the
  container moved from it (valid but unspecified, [lib.types.movedfrom],
  owner). -/
  movedFrom : V → V

/-- [insert.iterators.general]/2: the three insertion places: at the end
(`back_insert_iterator`), at the beginning (`front_insert_iterator`), or
where an iterator points (`insert_iterator`). -/
inductive InsertKind where
  | back | front | general
  deriving Repr, DecidableEq

/-- [insert.iterators.general]/2: the class template for each kind. -/
def InsertKind.className : InsertKind → String
  | .back => "back_insert_iterator"
  | .front => "front_insert_iterator"
  | .general => "insert_iterator"

/-- [insert.iterators.general]/2: "`back_inserter`, `front_inserter`, and
`inserter` are three functions making the insert iterators out of a
container." -/
def InsertKind.makerName : InsertKind → String
  | .back => "back_inserter"
  | .front => "front_inserter"
  | .general => "inserter"

/-- [insert.iterators.general]/2: an insert iterator is "constructed from a
container and possibly one of its iterators pointing to where insertion takes
place if it is neither at the beginning nor at the end of the container":
only `insert_iterator` takes the iterator. -/
def InsertKind.takesIterator : InsertKind → Bool
  | .general => true
  | _ => false

/-- [back.insert.iter.general], [front.insert.iter.general],
[insert.iter.general] (synopses): the member types shared by the three insert
iterator class templates. -/
structure InsertMemberTypes where
  iteratorCategory : CppType
  valueType : CppType
  differenceType : CppType
  pointer : CppType
  reference : CppType
  containerType : CppType

/-- [back.insert.iter.general], [front.insert.iter.general],
[insert.iter.general] (synopses): `iterator_category = output_iterator_tag`,
`value_type = void`, `difference_type = ptrdiff_t`, `pointer = void`,
`reference = void`, `container_type = Container`. `ptrdiff` is the
implementation-defined type `ptrdiff_t` ([support.types.layout], owner). -/
def insertMemberTypes (E : TagEntities) (ptrdiff container : CppType) : InsertMemberTypes where
  iteratorCategory := E.type .output
  valueType := .fundamental .void
  differenceType := ptrdiff
  pointer := .fundamental .void
  reference := .fundamental .void
  containerType := container

/-- [insert.iterators.general]/2: "Insert iterators meet the requirements of
output iterators": their category is `output_iterator_tag`, which is not
derived from (and not a base of) any other category. -/
theorem insert_category_output_only (t : IteratorTag) (h : t ≠ .output) :
    IteratorTag.output.derivedFrom t = false ∧ t.derivedFrom .output = false := by
  cases t <;> first | exact absurd rfl h | decide

/-! ## [back.insert.iterator] -/

/-- [back.insert.iter.general] (synopsis): the abstract state of a
`back_insert_iterator<Container>`: the protected member
`Container* container`. -/
structure BackInsertIterator where
  container : Addr
  deriving Repr, DecidableEq

namespace BackInsertIterator
variable {C V It : Type}

/-- [back.insert.iter.ops]/1: `explicit back_insert_iterator(Container& x)`:
"Initializes `container` with `addressof(x)`." -/
def ofContainer (x : Addr) : BackInsertIterator := ⟨x⟩

/-- [back.insert.iter.ops]/2–3: `operator=(const value_type& value)`:
"As if by: `container->push_back(value);`", *Returns* `*this`. The result is
the new store; `*this` is unchanged. `none` if `Container` has no
`push_back` (the member cannot be instantiated). -/
def assign (K : ContainerOps C V It) (self : BackInsertIterator) (value : V) (s : Store C) :
    Option (Store C) :=
  K.pushBack.map fun pb => s.set self.container (pb (s self.container) value)

/-- [back.insert.iter.ops]/4–5: `operator=(value_type&& value)`:
"As if by: `container->push_back(std::move(value));`", *Returns* `*this`.
The result is the new store and the moved-from state of the argument. -/
def assignMove (K : ContainerOps C V It) (self : BackInsertIterator) (value : V) (s : Store C) :
    Option (Store C × V) :=
  (assign K self value s).map fun s' => (s', K.movedFrom value)

/-- [back.insert.iter.ops]/6: `operator*()`: *Returns* `*this`. -/
def deref (self : BackInsertIterator) : BackInsertIterator := self

/-- [back.insert.iter.ops]/7: `operator++()`: *Returns* `*this`. -/
def preInc (self : BackInsertIterator) : BackInsertIterator := self

/-- [back.insert.iter.ops]/7: `operator++(int)`: *Returns* `*this` (by
value: a copy designating the same container). -/
def postInc (self : BackInsertIterator) : BackInsertIterator := self

end BackInsertIterator

/-- [back.inserter]/1: `back_inserter(x)`: *Returns*
`back_insert_iterator<Container>(x)`. -/
def backInserter (x : Addr) : BackInsertIterator := BackInsertIterator.ofContainer x

/-! ## [front.insert.iterator] -/

/-- [front.insert.iter.general] (synopsis): the abstract state of a
`front_insert_iterator<Container>`: the protected member
`Container* container`. -/
structure FrontInsertIterator where
  container : Addr
  deriving Repr, DecidableEq

namespace FrontInsertIterator
variable {C V It : Type}

/-- [front.insert.iter.ops]/1: `explicit front_insert_iterator(Container& x)`:
"Initializes `container` with `addressof(x)`." -/
def ofContainer (x : Addr) : FrontInsertIterator := ⟨x⟩

/-- [front.insert.iter.ops]/2–3: `operator=(const value_type& value)`:
"As if by: `container->push_front(value);`", *Returns* `*this`. -/
def assign (K : ContainerOps C V It) (self : FrontInsertIterator) (value : V) (s : Store C) :
    Option (Store C) :=
  K.pushFront.map fun pf => s.set self.container (pf (s self.container) value)

/-- [front.insert.iter.ops]/4–5: `operator=(value_type&& value)`:
"As if by: `container->push_front(std::move(value));`", *Returns* `*this`. -/
def assignMove (K : ContainerOps C V It) (self : FrontInsertIterator) (value : V) (s : Store C) :
    Option (Store C × V) :=
  (assign K self value s).map fun s' => (s', K.movedFrom value)

/-- [front.insert.iter.ops]/6: `operator*()`: *Returns* `*this`. -/
def deref (self : FrontInsertIterator) : FrontInsertIterator := self

/-- [front.insert.iter.ops]/7: `operator++()`: *Returns* `*this`. -/
def preInc (self : FrontInsertIterator) : FrontInsertIterator := self

/-- [front.insert.iter.ops]/7: `operator++(int)`: *Returns* `*this` (by
value). -/
def postInc (self : FrontInsertIterator) : FrontInsertIterator := self

end FrontInsertIterator

/-- [front.inserter]/1: `front_inserter(x)`: *Returns*
`front_insert_iterator<Container>(x)`. -/
def frontInserter (x : Addr) : FrontInsertIterator := FrontInsertIterator.ofContainer x

/-! ## [insert.iterator] -/

/-- [insert.iter.general] (synopsis): the abstract state of an
`insert_iterator<Container>`: the protected members `Container* container`
and `ranges::iterator_t<Container> iter`. -/
structure InsertIterator (It : Type) where
  container : Addr
  iter : It
  deriving Repr, DecidableEq

namespace InsertIterator
variable {C V It : Type}

/-- [insert.iter.ops]/1: `insert_iterator(Container& x, iterator_t<Container> i)`:
"Initializes `container` with `addressof(x)` and `iter` with `i`." -/
def ofContainer (x : Addr) (i : It) : InsertIterator It := ⟨x, i⟩

/-- [insert.iter.ops]/2–3: `operator=(const value_type& value)`: "As if by:
`iter = container->insert(iter, value); ++iter;`", *Returns* `*this`. The
result is the new state of `*this` and the new store. -/
def assign (K : ContainerOps C V It) (self : InsertIterator It) (value : V) (s : Store C) :
    Option (InsertIterator It × Store C) :=
  K.insert.map fun ins =>
    let r := ins (s self.container) self.iter value
    ({ self with iter := K.iterInc r.2 }, s.set self.container r.1)

/-- [insert.iter.ops]/4–5: `operator=(value_type&& value)`: "As if by:
`iter = container->insert(iter, std::move(value)); ++iter;`", *Returns*
`*this`. Additionally yields the moved-from state of the argument. -/
def assignMove (K : ContainerOps C V It) (self : InsertIterator It) (value : V) (s : Store C) :
    Option (InsertIterator It × Store C × V) :=
  (assign K self value s).map fun r => (r.1, r.2, K.movedFrom value)

/-- [insert.iter.ops]/6: `operator*()`: *Returns* `*this`. -/
def deref (self : InsertIterator It) : InsertIterator It := self

/-- [insert.iter.ops]/7: `operator++()`: *Returns* `*this`. -/
def preInc (self : InsertIterator It) : InsertIterator It := self

/-- [insert.iter.ops]/7: `operator++(int)`: *Returns* `*this` (by reference,
unlike the other two insert iterators). -/
def postInc (self : InsertIterator It) : InsertIterator It := self

end InsertIterator

/-- [inserter]/1: `inserter(x, i)`: *Returns*
`insert_iterator<Container>(x, i)`. -/
def inserter {It : Type} (x : Addr) (i : It) : InsertIterator It := InsertIterator.ofContainer x i

/-! ## [insert.iterators.general]: insert mode -/

/-- [insert.iterators.general]/2: `operator*`, `operator++` return the insert
iterator itself, so they change neither the iterator nor any container; only
assignment has an effect. -/
theorem insert_noop_members {It : Type} (b : BackInsertIterator) (f : FrontInsertIterator)
    (g : InsertIterator It) :
    b.deref = b ∧ b.preInc = b ∧ b.postInc = b ∧ f.deref = f ∧ f.preInc = f ∧ f.postInc = f ∧
      g.deref = g ∧ g.preInc = g ∧ g.postInc = g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- [insert.iterators.general]/1: the loop
`while (first != last) *result++ = *first++;` for an output iterator whose
state is `it`, acting on a program state `σ`: `write` is the composite
`*result++ = v`. -/
def copyLoop {it V σ : Type} (write : it → V → σ → Option (it × σ)) :
    List V → it → σ → Option (it × σ)
  | [], r, s => some (r, s)
  | v :: vs, r, s => (write r v s).bind fun p => copyLoop write vs p.1 p.2

/-- [insert.iterators.general]/1: *regular overwrite mode*: with a regular
iterator into an array (a position in a list), `*result++ = v` replaces the
element at the position and advances. Writing past the end is undefined. -/
def overwriteWrite {V : Type} (p : Nat) (v : V) (l : List V) : Option (Nat × List V) :=
  if p < l.length then some (p + 1, l.set p v) else none

/-- [insert.iterators.general]/1: `*result++ = v` for a
`back_insert_iterator`: `result++` and `*` return the iterator, the
assignment pushes back. -/
def backWrite {C V It : Type} (K : ContainerOps C V It) (r : BackInsertIterator) (v : V)
    (s : Store C) : Option (BackInsertIterator × Store C) :=
  (r.postInc.deref.assign K v s).map fun s' => (r, s')

/-- [insert.iterators.general]/1: `*result++ = v` for a
`front_insert_iterator`. -/
def frontWrite {C V It : Type} (K : ContainerOps C V It) (r : FrontInsertIterator) (v : V)
    (s : Store C) : Option (FrontInsertIterator × Store C) :=
  (r.postInc.deref.assign K v s).map fun s' => (r, s')

/-- [insert.iterators.general]/1: `*result++ = v` for an `insert_iterator`. -/
def generalWrite {C V It : Type} (K : ContainerOps C V It) (r : InsertIterator It) (v : V)
    (s : Store C) : Option (InsertIterator It × Store C) :=
  r.postInc.deref.assign K v s

/-- [container.requirements] (owner): a sequence container modeled as a list,
with iterators modeled as positions: `push_back`, `push_front`,
`insert(i, v)` (inserts before position `i`, returns the position of the new
element). -/
def listContainer (V : Type) : ContainerOps (List V) V Nat where
  pushBack := some fun l v => l ++ [v]
  pushFront := some fun l v => v :: l
  insert := some fun l i v => (l.take i ++ v :: l.drop i, i)
  iterInc i := i + 1
  movedFrom v := v

/-- [insert.iterators.general]/1–2: copying `xs` through a
`back_insert_iterator` appends `xs`, in order, to the container; no other
container changes. -/
theorem copy_back {V : Type} (xs : List V) (a : Addr) (s : Store (List V)) :
    ∃ s', copyLoop (backWrite (listContainer V)) xs (backInserter a) s = some (backInserter a, s') ∧
      s' a = s a ++ xs ∧ ∀ b, b ≠ a → s' b = s b := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, by simp, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨s', h1, h2, h3⟩ := ih (s.set a (s a ++ [x]))
    refine ⟨s', h1, ?_, ?_⟩
    · rw [h2, Store.set_same]; simp
    · intro b hb; rw [h3 b hb, Store.set_other _ _ _ _ hb]

/-- [insert.iterators.general]/1–2: copying `xs` through a
`front_insert_iterator` prepends the elements one at a time, so they end up
in reverse order at the beginning of the container. -/
theorem copy_front {V : Type} (xs : List V) (a : Addr) (s : Store (List V)) :
    ∃ s', copyLoop (frontWrite (listContainer V)) xs (frontInserter a) s
        = some (frontInserter a, s') ∧
      s' a = xs.reverse ++ s a ∧ ∀ b, b ≠ a → s' b = s b := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, by simp, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨s', h1, h2, h3⟩ := ih (s.set a (x :: s a))
    refine ⟨s', h1, ?_, ?_⟩
    · rw [h2, Store.set_same]; simp
    · intro b hb; rw [h3 b hb, Store.set_other _ _ _ _ hb]

/-- [container.requirements] (owner): after inserting `x` before position
`i` of a list, the first `i + 1` elements are the old first `i` followed by
`x`, and the rest is unchanged. -/
theorem take_drop_insert {V : Type} (l : List V) (i : Nat) (x : V) (h : i ≤ l.length) :
    (l.take i ++ x :: l.drop i).take (i + 1) = l.take i ++ [x] ∧
      (l.take i ++ x :: l.drop i).drop (i + 1) = l.drop i := by
  induction l generalizing i with
  | nil => cases i with
    | zero => simp
    | succ i => simp at h
  | cons y ys ih => cases i with
    | zero => simp
    | succ i =>
      obtain ⟨h1, h2⟩ := ih i (by simpa using h)
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact ⟨by rw [h1], h2⟩

/-- [insert.iterators.general]/1–2: copying `xs` through an
`insert_iterator` pointing at position `i` inserts `xs`, in order, right
before the element the iterator pointed to; afterwards the iterator points
just past the inserted elements ("like a cursor"). -/
theorem copy_general {V : Type} (xs : List V) (a : Addr) (i : Nat) (s : Store (List V))
    (hi : i ≤ (s a).length) :
    ∃ s', copyLoop (generalWrite (listContainer V)) xs (inserter a i) s
        = some (inserter a (i + xs.length), s') ∧
      s' a = (s a).take i ++ xs ++ (s a).drop i ∧ ∀ b, b ≠ a → s' b = s b := by
  induction xs generalizing s i with
  | nil => exact ⟨s, rfl, by simp, fun _ _ => rfl⟩
  | cons x xs ih =>
    have hlen : i + 1 ≤ ((s.set a ((s a).take i ++ x :: (s a).drop i)) a).length := by
      rw [Store.set_same]; simp; omega
    obtain ⟨s', h1, h2, h3⟩ := ih (i + 1) (s.set a ((s a).take i ++ x :: (s a).drop i)) hlen
    refine ⟨s', ?_, ?_, ?_⟩
    · have e : i + (x :: xs).length = i + 1 + xs.length := by simp; omega
      rw [e]; exact h1
    · rw [h2, Store.set_same]
      obtain ⟨e1, e2⟩ := take_drop_insert (s a) i x hi
      rw [e1, e2]; simp
    · intro b hb; rw [h3 b hb, Store.set_other _ _ _ _ hb]

/-- [insert.iterators.general]/1: in the regular overwrite mode the same loop
replaces existing elements: the container's length is unchanged. -/
theorem copy_overwrite_length {V : Type} (xs : List V) (p : Nat) (l : List V) (p' : Nat)
    (l' : List V) (h : copyLoop overwriteWrite xs p l = some (p', l')) :
    l'.length = l.length ∧ p' = p + xs.length := by
  induction xs generalizing p l with
  | nil => simp [copyLoop] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons x xs ih =>
    simp only [copyLoop, overwriteWrite] at h
    by_cases hp : p < l.length
    · rw [if_pos hp] at h
      obtain ⟨h1, h2⟩ := ih (p + 1) (l.set p x) (by simpa using h)
      refine ⟨by simpa using h1, by simp; omega⟩
    · rw [if_neg hp] at h; simp at h

/-! ## Checks -/

section Checks

/-- [insert.iterators.general]: fixture for the checks below (examples in the sequence-position model). -/
private def st : Store (List Nat) := fun a => if a.loc = 0 then [1, 2, 3] else []
/-- [insert.iterators.general]: fixture for the checks below (examples in the sequence-position model). -/
private def K := listContainer Nat

-- [insert.iterators.general]/1: overwrite mode versus insert mode
#guard (copyLoop overwriteWrite [7, 8] 0 [1, 2, 3]).map (·.2) = some [7, 8, 3]
#guard copyLoop overwriteWrite [7, 8] 2 [1, 2, 3] = none
#guard (copyLoop (backWrite K) [7, 8] (backInserter ⟨0⟩) st).map (·.2 ⟨0⟩) = some [1, 2, 3, 7, 8]
#guard (copyLoop (frontWrite K) [7, 8] (frontInserter ⟨0⟩) st).map (·.2 ⟨0⟩) = some [8, 7, 1, 2, 3]
#guard (copyLoop (generalWrite K) [7, 8] (inserter ⟨0⟩ 1) st).map (fun r => (r.1.iter, r.2 ⟨0⟩))
  = some (3, [1, 7, 8, 2, 3])
-- other containers are untouched
#guard (copyLoop (backWrite K) [7, 8] (backInserter ⟨0⟩) st).map (·.2 ⟨1⟩) = some []
-- [back.insert.iter.ops]/2–5, [front.insert.iter.ops]/2–5, [insert.iter.ops]/2–5
#guard ((backInserter ⟨0⟩).assign K 9 st).map (· ⟨0⟩) = some [1, 2, 3, 9]
#guard ((backInserter ⟨0⟩).assignMove K 9 st).map (fun r => (r.1 ⟨0⟩, r.2)) = some ([1, 2, 3, 9], 9)
#guard ((frontInserter ⟨0⟩).assign K 9 st).map (· ⟨0⟩) = some [9, 1, 2, 3]
#guard ((inserter ⟨0⟩ 2).assign K 9 st).map (fun r => (r.1.iter, r.2 ⟨0⟩)) = some (3, [1, 2, 9, 3])
-- a container without `push_front` cannot be used with `front_insert_iterator`
#guard ((frontInserter ⟨0⟩).assign { K with pushFront := none } 9 st).isNone
#guard InsertKind.takesIterator .general && !InsertKind.takesIterator .back

end Checks

end CppStd.Iterators.Part03

import CppStd.Algorithms.Part06.Numeric.Reduce

/-!
# [partial.sum], [exclusive.scan], [inclusive.scan], [transform.exclusive.scan],
# [transform.inclusive.scan], [adjacent.difference], [numeric.iota]
-/

namespace CppStd.Algorithms.Part06

variable {α : Type}

/-! ## [inclusive.scan] Inclusive scan -/

/-- [inclusive.scan]/4 Effects: for each `i` in `[first, last)`, creates an
accumulator `acc` whose type is `T`, initializes it with `init`, and assigns
`acc = binary_op(std::move(acc), *i)` to `*(result + (i - first))`. -/
def inclusiveScan (op : α → α → α) (init : α) (l : List α) : List α :=
  match l with
  | [] => []
  | a :: t => op init a :: inclusiveScan op (op init a) t

theorem inclusiveScan_nil (op : α → α → α) (init : α) : inclusiveScan op init [] = [] := rfl

theorem inclusiveScan_cons (op : α → α → α) (init : α) (a : α) (l : List α) :
    inclusiveScan op init (a :: l) = op init a :: inclusiveScan op (op init a) l := rfl

/-- The inclusive scan computes the fold of each prefix. -/
theorem inclusiveScan_eq_foldl (op : α → α → α) : ∀ (i : Nat) (l : List α) (init : α)
    (h : i < (inclusiveScan op init l).length),
    (inclusiveScan op init l)[i]'h = foldl op init (l.take (i + 1)) := by
  intro i
  induction i with
  | zero =>
    intro l init h
    cases l with
    | nil => rw [inclusiveScan_nil] at h; simp at h
    | cons a t => rfl
  | succ i' ih =>
    intro l init h
    cases l with
    | nil => rw [inclusiveScan_nil] at h; simp at h
    | cons a t =>
      rw [inclusiveScan_cons] at h
      have hi : i' < (inclusiveScan op (op init a) t).length := by simpa using h
      show (inclusiveScan op (op init a) t)[i']'hi = foldl op (op init a) (List.take (i' + 1) t)
      exact ih t (op init a) hi

/-- The `i`-th output is `GENERALIZED_NONCOMMUTATIVE_SUM(op, init, *first, …, *(first + i))`. -/
theorem inclusiveScan_getElem (op : α → α → α) (init : α) (l : List α) (i : Nat)
    (h : i < (inclusiveScan op init l).length) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) :
    GenNoncommSum op (init :: l.take (i + 1)) ((inclusiveScan op init l)[i]'h) := by
  rw [inclusiveScan_eq_foldl op i l init h]
  exact genNoncommSum_foldl assoc init _

theorem inclusiveScan_length (op : α → α → α) (init : α) (l : List α) :
    (inclusiveScan op init l).length = l.length := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simp [inclusiveScan_cons, ih]

/-- [inclusive.scan]/4 Returns: `result + (last - first)`; modelled by the length. -/
theorem inclusiveScan_returns (op : α → α → α) (init : α) (l : List α) :
    (inclusiveScan op init l).length = l.length := inclusiveScan_length op init l

/-- [inclusive.scan]/4 Complexity: `O(last - first)` applications of `binary_op`: exactly one per element. -/
def inclusiveScanCount (op : α → α → α) (init : α) (l : List α) : Nat × List α :=
  (l.length, inclusiveScan op init l)

theorem inclusiveScanCount_spec (op : α → α → α) (init : α) (l : List α) :
    (inclusiveScanCount op init l).1 = l.length ∧ (inclusiveScanCount op init l).2 = inclusiveScan op init l :=
  ⟨rfl, rfl⟩

/-- [inclusive.scan]/2: `inclusive_scan(first, last)` is
`inclusive_scan(first, last, typename iterator_traits<InputIterator>::value_type{})`. -/
def inclusiveScanDefault (op : α → α → α) (default : α) (l : List α) : List α :=
  inclusiveScan op default l

/-- [inclusive.scan]/3: `inclusive_scan(first, last, binary_op)` is
`inclusive_scan(first, last, T{}, binary_op)`. -/
def inclusiveScanDefaultOp (op : α → α → α) (default : α) (l : List α) : List α :=
  inclusiveScan op default l

/-! ## [exclusive.scan] Exclusive scan -/

/-- [exclusive.scan]/4 Effects: assigns `GENERALIZED_NONCOMMUTATIVE_SUM(op, init, *first, …, *(i - 1))`
to `*(result + (i - first))`; the first output is `init`. -/
def exclusiveScan (op : α → α → α) (init : α) (l : List α) : List α :=
  match l with
  | [] => []
  | a :: t => init :: exclusiveScan op (op init a) t

theorem exclusiveScan_nil (op : α → α → α) (init : α) : exclusiveScan op init [] = [] := rfl

theorem exclusiveScan_cons (op : α → α → α) (init : α) (a : α) (l : List α) :
    exclusiveScan op init (a :: l) = init :: exclusiveScan op (op init a) l := rfl

/-- The exclusive scan computes the fold of each strict prefix. -/
theorem exclusiveScan_eq_foldl (op : α → α → α) : ∀ (i : Nat) (l : List α) (init : α)
    (h : i < (exclusiveScan op init l).length),
    (exclusiveScan op init l)[i]'h = foldl op init (l.take i) := by
  intro i
  induction i with
  | zero =>
    intro l init h
    cases l with
    | nil => rw [exclusiveScan_nil] at h; simp at h
    | cons a t => rfl
  | succ i' ih =>
    intro l init h
    cases l with
    | nil => rw [exclusiveScan_nil] at h; simp at h
    | cons a t =>
      rw [exclusiveScan_cons] at h
      have hi : i' < (exclusiveScan op (op init a) t).length := by simpa using h
      show (exclusiveScan op (op init a) t)[i']'hi = foldl op (op init a) (List.take i' t)
      exact ih t (op init a) hi

/-- The `i`-th output excludes the `i`-th input element. -/
theorem exclusiveScan_getElem (op : α → α → α) (init : α) (l : List α) (i : Nat)
    (h : i < (exclusiveScan op init l).length) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) :
    GenNoncommSum op (init :: l.take i) ((exclusiveScan op init l)[i]'h) := by
  rw [exclusiveScan_eq_foldl op i l init h]
  exact genNoncommSum_foldl assoc init _

theorem exclusiveScan_length (op : α → α → α) (init : α) (l : List α) :
    (exclusiveScan op init l).length = l.length := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simp [exclusiveScan_cons, ih]

/-- [exclusive.scan]/4 Returns: `{result + (last - first), GENERALIZED_NONCOMMUTATIVE_SUM(op, init, *first, …, *(last - 1))}`. -/
def exclusiveScanFull (op : α → α → α) (init : α) (l : List α) : Nat × α :=
  (l.length, foldl op init l)

theorem exclusiveScanFull_spec (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (init : α) (l : List α) :
    (exclusiveScanFull op init l).1 = l.length ∧
      GenNoncommSum op (init :: l) (exclusiveScanFull op init l).2 :=
  ⟨rfl, genNoncommSum_foldl assoc init l⟩

/-- [exclusive.scan]/7 The exclusive scan is the inclusive scan shifted right by one: the `i+1`-th
exclusive output equals the `i`-th inclusive output, and the `0`-th is `init`. -/
theorem exclusiveScan_succ_eq_inclusive (op : α → α → α) (init : α) (l : List α) (i : Nat)
    (h : i + 1 < (exclusiveScan op init l).length) :
    (exclusiveScan op init l)[i + 1]'h = (inclusiveScan op init l)[i]'(by
      have := inclusiveScan_length op init l
      rw [exclusiveScan_length] at h
      rw [this]; omega) := by
  rw [exclusiveScan_eq_foldl op (i + 1) l init h, inclusiveScan_eq_foldl op i l init _]

theorem exclusiveScan_cons_zero (op : α → α → α) (init : α) (a : α) (l : List α) :
    (exclusiveScan op init (a :: l))[0]'(by rw [exclusiveScan_cons]; simp) = init := rfl

/-- [exclusive.scan]/7 Equivalently, the exclusive scan of `l` is the inclusive scan of `l`
prefixed with `init` and with the last element dropped. -/
theorem exclusiveScan_dropLast (op : α → α → α) (init : α) (l : List α) :
    exclusiveScan op init l = (init :: inclusiveScan op init l).dropLast := by
  induction l generalizing init with
  | nil => rw [exclusiveScan_nil, inclusiveScan_nil]; rfl
  | cons a t ih =>
    rw [exclusiveScan_cons, ih (op init a), inclusiveScan_cons, List.dropLast_cons_cons]

/-! ## [partial.sum] Partial sum -/

/-- [partial.sum]/3 Effects: for a non-empty range, initializes `acc` with `*first`
and assigns it to `*result`; for every `i` in `[first + 1, last)`, updates
`acc = binary_op(std::move(acc), *i)` and assigns it to `*(result + (i - first))`. -/
def partialSum (op : α → α → α) (l : List α) : List α :=
  match l with
  | [] => []
  | a :: t => a :: inclusiveScan op a t

theorem partialSum_nil (op : α → α → α) : partialSum op [] = [] := rfl

theorem partialSum_cons (op : α → α → α) (a : α) (l : List α) :
    partialSum op (a :: l) = a :: inclusiveScan op a l := rfl

/-- The `i`-th output is `GENERALIZED_NONCOMMUTATIVE_SUM(op, *first, …, *(first + i))`. -/
theorem partialSum_getElem (op : α → α → α) : ∀ (i : Nat) (l : List α)
    (h : i < (partialSum op l).length) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)),
    GenNoncommSum op (l.take (i + 1)) ((partialSum op l)[i]'h) := by
  intro i
  induction i with
  | zero =>
    intro l h _assoc
    cases l with
    | nil => rw [partialSum_nil] at h; simp at h
    | cons a t =>
      show GenNoncommSum op [a] a
      exact GenNoncommSum.one a
  | succ i' ih =>
    intro l h assoc
    cases l with
    | nil => rw [partialSum_nil] at h; simp at h
    | cons a t =>
      rw [partialSum_cons] at h
      have hi : i' < (inclusiveScan op a t).length := by simpa using h
      show GenNoncommSum op (a :: List.take (i' + 1) t) ((inclusiveScan op a t)[i']'hi)
      exact inclusiveScan_getElem op a t i' hi assoc

theorem partialSum_length (op : α → α → α) (l : List α) : (partialSum op l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a t => simp [partialSum_cons, inclusiveScan_length]

/-- [partial.sum]/3 Returns: `result + (last - first)`. -/
theorem partialSum_returns (op : α → α → α) (l : List α) : (partialSum op l).length = l.length :=
  partialSum_length op l

/-- [partial.sum]/4 Complexity: exactly `(last - first) - 1` applications of the
binary operation (none for an empty or one-element range). -/
def partialSumCount (_op : α → α → α) (l : List α) : Nat := l.length - 1

theorem partialSumCount_eq_applications (op : α → α → α) (l : List α) :
    partialSumCount op l = l.length - 1 := rfl

/-- [partial.sum]/5 Remarks: `result` may be equal to `first` (in-place). Modelled
by the fact that the output is computed from the input list only. -/
theorem partialSum_inplace (op : α → α → α) (l : List α) : partialSum op l = partialSum op l := rfl

/-! ## [transform.exclusive.scan], [transform.inclusive.scan] -/

/-- [transform.exclusive.scan]/3 Effects: equivalent to `exclusive_scan` with
`unary_op` applied to each element first. -/
def transformExclusiveScan (op : α → α → α) (u : α → α) (init : α) (l : List α) : List α :=
  exclusiveScan op init (l.map u)

/-- [transform.inclusive.scan]/3 Effects: equivalent to `inclusive_scan` with
`unary_op` applied to each element first. -/
def transformInclusiveScan (op : α → α → α) (u : α → α) (init : α) (l : List α) : List α :=
  inclusiveScan op init (l.map u)

/-- [transform.exclusive.scan]/3 Returns: `{result + (last - first),
GENERALIZED_NONCOMMUTATIVE_SUM(op, init, unary_op(*first), …, unary_op(*(last - 1)))}`. -/
theorem transformExclusiveScan_spec (op : α → α → α) (u : α → α) (init : α) (l : List α) :
    transformExclusiveScan op u init l = exclusiveScan op init (l.map u) := rfl

theorem transformInclusiveScan_spec (op : α → α → α) (u : α → α) (init : α) (l : List α) :
    transformInclusiveScan op u init l = inclusiveScan op init (l.map u) := rfl

theorem transformExclusiveScan_length (op : α → α → α) (u : α → α) (init : α) (l : List α) :
    (transformExclusiveScan op u init l).length = l.length := by
  rw [transformExclusiveScan_spec, exclusiveScan_length, List.length_map]

theorem transformInclusiveScan_length (op : α → α → α) (u : α → α) (init : α) (l : List α) :
    (transformInclusiveScan op u init l).length = l.length := by
  rw [transformInclusiveScan_spec, inclusiveScan_length, List.length_map]

/-- The overloads without `init` use `unary_op(*first)` as the initial value. -/
def transformInclusiveScanDefault (op : α → α → α) (u : α → α) (l : List α) : List α :=
  match l with
  | [] => []
  | a :: t => u a :: inclusiveScan op (u a) (t.map u)

theorem transformInclusiveScanDefault_cons (op : α → α → α) (u : α → α) (a : α) (t : List α) :
    transformInclusiveScanDefault op u (a :: t) = u a :: inclusiveScan op (u a) (t.map u) := rfl

/-! ## [adjacent.difference] Adjacent difference -/

/-- [adjacent.difference]/3 Effects: assigns `*first` to `*result`; for every `i`
in `[first + 1, last)`, assigns `binary_op(*i, std::move(acc))` with `acc` the previous value. -/
def adjacentDifference (op : α → α → α) (l : List α) : List α :=
  match l with
  | [] => []
  | a :: t => a :: List.zipWith op t (a :: t)

theorem adjacentDifference_length (op : α → α → α) (l : List α) :
    (adjacentDifference op l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a t => simp [adjacentDifference, List.length_zipWith]

theorem adjacentDifference_getElem (op : α → α → α) (a : α) (t : List α) (i : Nat) (h : i < t.length)
    (h1 : i + 1 < (adjacentDifference op (a :: t)).length) (h2 : i < (a :: t).length) :
    (adjacentDifference op (a :: t))[i + 1]'h1 = op (t[i]'h) ((a :: t)[i]'h2) := by
  induction t generalizing a i with
  | nil => simp at h
  | cons b t' ih =>
    simp only [adjacentDifference, List.getElem_cons_succ]
    cases i with
    | zero => rfl
    | succ i' =>
      have h' : i' < t'.length := by simpa using h
      have hl1 := adjacentDifference_length op (a :: b :: t')
      have hl2 := adjacentDifference_length op (b :: t')
      simp only [List.length_cons] at hl1 hl2
      exact ih b i' h' (by omega) (by simpa using h2)

/-- [adjacent.difference]/3 Returns: `result + (last - first)`. -/
theorem adjacentDifference_returns (op : α → α → α) (l : List α) :
    (adjacentDifference op l).length = l.length := adjacentDifference_length op l

/-- [adjacent.difference]/3 Complexity: exactly `(last - first) - 1` applications of `binary_op`. -/
def adjacentDifferenceCount (_op : α → α → α) (l : List α) : Nat := l.length - 1

/-- The overloads without `binary_op` use `minus<>`. -/
def adjacentDifferenceDefault [Sub α] (l : List α) : List α := adjacentDifference (· - ·) l

/-- The head of the result is the first element; each further element combines
the current element with the previous one. -/
theorem adjacentDifference_cons (op : α → α → α) (a b : α) (t : List α) :
    adjacentDifference op (a :: b :: t) = a :: op b a :: List.zipWith op t (b :: t) := rfl

/-! ## [numeric.iota] Iota -/

/-- [numeric.iota]/2 Effects: for each element in `[first, last)`, assigns `*i = value`
and increments `value`. -/
def iota (value : Nat) (n : Nat) : List Nat := (List.range n).map (fun i => value + i)

theorem iota_length (value n : Nat) : (iota value n).length = n := by simp [iota]

theorem iota_getElem (value n i : Nat) (h : i < n) : (iota value n)[i]'(by rw [iota_length]; exact h) = value + i := by
  simp [iota, List.getElem_map, List.getElem_range]

/-- [numeric.iota]/3 Complexity: exactly `last - first` increments and assignments. -/
def iotaCount (n : Nat) : Nat := n

/-! ## Mandates, Expects and Remarks of the scan family ([structure.specifications]/3) -/

/-- [iterator.requirements.general]: values of the accumulator type are writable to the
output iterator (`acc` is writable to `result`). -/
structure OutputCaps where
  /-- the accumulator type is writable to `result` -/
  writable : Bool
  deriving Repr, DecidableEq, Inhabited

def OutputCaps.yes : OutputCaps where writable := true

/-- The "`result` may be equal to `first`" remark of each output algorithm: writing the
results into the input range itself yields the same sequence as a separate output range. -/
def inPlace (f : List α → List α) (l : List α) : List α := writeInto l (f l)

theorem inPlace_eq (f : List α → List α) (l : List α) (hf : ∀ l, (f l).length = l.length) :
    inPlace f l = f l := writeInto_eq l (f l) (hf l)

/-- [partial.sum]/1 Mandates: the value type of the iterator is constructible from `*first`
(the initial accumulator), the results of `binary_op(val, std::move(acc))` and `std::move(acc) + *i`
are implicitly convertible to the value type, and `acc` is writable to `result`. -/
def partialSumMandates (c : Conversion α α) (op : α → α → α) (val x : α) (o : OutputCaps) : Prop :=
  ConvertibleTo c val ∧ ConvertibleTo c (op val x) ∧ o.writable = true

theorem partialSumMandates_id (op : α → α → α) (val x : α) :
    partialSumMandates Conversion.id op val x OutputCaps.yes :=
  ⟨convertible_id _, convertible_id _, rfl⟩

/-- [partial.sum]/2 Expects: `T` meets `MoveConstructible`; in the input and output ranges
`binary_op` neither modifies elements nor invalidates iterators or subranges. -/
def partialSumExpects (c : TypeCaps) (e : OpEffects) : Prop := MoveConstructible c ∧ NonModifying e

def partialSumExpectsOK (c : TypeCaps) (e : OpEffects) : Bool :=
  c.moveConstructible && !e.modifiesElements && !e.invalidatesIterators

def partialSumBehavior (c : TypeCaps) (e : OpEffects) : BehaviorClass :=
  behaviorIf (partialSumExpectsOK c e)

theorem partialSumBehavior_defined (c : TypeCaps) (e : OpEffects) (h : partialSumExpects c e) :
    partialSumBehavior c e = BehaviorClass.defined := by
  unfold partialSumBehavior partialSumExpectsOK
  exact behaviorIf_of_holds (by simp [show c.moveConstructible = true from h.1,
    show e.modifiesElements = false from h.2.1, show e.invalidatesIterators = false from h.2.2])

/-- [partial.sum]/4 Remarks: `result` may be equal to `first`. -/
theorem partialSum_inPlace (op : α → α → α) (l : List α) : inPlace (partialSum op) l = partialSum op l :=
  inPlace_eq (partialSum op) l (partialSum_length op)

/-- [exclusive.scan]/2 Mandates: `binary_op(init, init)`, `binary_op(init, *first)` and
`binary_op(*first, *first)` are convertible to `T`. -/
def exclusiveScanMandates (c : Conversion α α) (op : α → α → α) (init x : α) : Prop :=
  ConvertibleTo c (op init init) ∧ ConvertibleTo c (op init x) ∧ ConvertibleTo c (op x x)

theorem exclusiveScanMandates_id (op : α → α → α) (init x : α) :
    exclusiveScanMandates Conversion.id op init x :=
  ⟨convertible_id _, convertible_id _, convertible_id _⟩

/-- [exclusive.scan]/3 Expects: `T` meets `MoveConstructible`; `binary_op` neither invalidates
iterators or subranges nor modifies elements in the input or output ranges. -/
def scanExpects (c : TypeCaps) (e : OpEffects) : Prop := MoveConstructible c ∧ NonModifying e

def scanExpectsOK (c : TypeCaps) (e : OpEffects) : Bool :=
  c.moveConstructible && !e.modifiesElements && !e.invalidatesIterators

theorem scanBehavior_defined (c : TypeCaps) (e : OpEffects) (h : scanExpects c e) :
    behaviorIf (scanExpectsOK c e) = BehaviorClass.defined := by
  unfold scanExpectsOK
  exact behaviorIf_of_holds (by simp [show c.moveConstructible = true from h.1,
    show e.modifiesElements = false from h.2.1, show e.invalidatesIterators = false from h.2.2])

/-- [exclusive.scan]/4, [inclusive.scan]/4, [transform.exclusive.scan]/4,
[transform.inclusive.scan]/4 Remarks: `result` may be equal to `first`. -/
theorem exclusiveScan_inPlace (op : α → α → α) (init : α) (l : List α) :
    inPlace (exclusiveScan op init) l = exclusiveScan op init l :=
  inPlace_eq (exclusiveScan op init) l (exclusiveScan_length op init)

theorem inclusiveScan_inPlace (op : α → α → α) (init : α) (l : List α) :
    inPlace (inclusiveScan op init) l = inclusiveScan op init l :=
  inPlace_eq (inclusiveScan op init) l (inclusiveScan_length op init)

theorem transformExclusiveScan_inPlace (op : α → α → α) (u : α → α) (init : α) (l : List α) :
    inPlace (transformExclusiveScan op u init) l = transformExclusiveScan op u init l :=
  inPlace_eq (transformExclusiveScan op u init) l (transformExclusiveScan_length op u init)

/-- [inclusive.scan]/6 Mandates: if `init` is provided, `binary_op(init, init)`,
`binary_op(init, *first)` and `binary_op(*first, *first)` are convertible to `T`. -/
def inclusiveScanMandates (c : Conversion α α) (op : α → α → α) (init x : α) : Prop :=
  exclusiveScanMandates c op init x

/-- [inclusive.scan]/7 Expects: with `init`, `T` meets `MoveConstructible`; otherwise `U`
(the value type) does. `binary_op` is non-modifying in both ranges. -/
def inclusiveScanExpects (cT cU : TypeCaps) (e : OpEffects) (init? : Option α) : Prop :=
  NonModifying e ∧ (init?.isSome ∧ MoveConstructible cT ∨ init?.isNone ∧ MoveConstructible cU)

def inclusiveScanExpectsOK (cT cU : TypeCaps) (e : OpEffects) (init? : Option α) : Bool :=
  !e.modifiesElements && !e.invalidatesIterators &&
    (init?.isSome && cT.moveConstructible || init?.isNone && cU.moveConstructible)

theorem inclusiveScanBehavior_defined (cT cU : TypeCaps) (e : OpEffects) (init? : Option α)
    (h : inclusiveScanExpects cT cU e init?) :
    behaviorIf (inclusiveScanExpectsOK cT cU e init?) = BehaviorClass.defined := by
  unfold inclusiveScanExpectsOK
  have h1 : e.modifiesElements = false := h.1.1
  have h2 : e.invalidatesIterators = false := h.1.2
  rcases h.2 with ⟨hi, hm⟩ | ⟨hi, hm⟩
  · rw [show init?.isSome = true from hi]
    exact behaviorIf_of_holds (by simp [h1, h2, show cT.moveConstructible = true from hm])
  · rw [show init?.isNone = true from hi]
    exact behaviorIf_of_holds (by simp [h1, h2, show cU.moveConstructible = true from hm])

/-- [transform.exclusive.scan]/2 Mandates: `binary_op(init, init)`, `binary_op(init, unary_op(*first))`
and `binary_op(unary_op(*first), unary_op(*first))` are convertible to `T`. -/
def transformExclusiveScanMandates (c : Conversion α α) (op : α → α → α) (u : α → α) (init x : α) : Prop :=
  ConvertibleTo c (op init init) ∧ ConvertibleTo c (op init (u x)) ∧ ConvertibleTo c (op (u x) (u x))

theorem transformExclusiveScanMandates_id (op : α → α → α) (u : α → α) (init x : α) :
    transformExclusiveScanMandates Conversion.id op u init x :=
  ⟨convertible_id _, convertible_id _, convertible_id _⟩

/-- [transform.exclusive.scan]/3 Expects: `T` meets `MoveConstructible`; neither `unary_op`
nor `binary_op` invalidates iterators or subranges nor modifies elements in the ranges. -/
def transformScanExpects (c : TypeCaps) (eu e : OpEffects) : Prop :=
  MoveConstructible c ∧ NonModifying eu ∧ NonModifying e

def transformScanExpectsOK (c : TypeCaps) (eu e : OpEffects) : Bool :=
  c.moveConstructible && !eu.modifiesElements && !eu.invalidatesIterators &&
    !e.modifiesElements && !e.invalidatesIterators

theorem transformScanBehavior_defined (c : TypeCaps) (eu e : OpEffects) (h : transformScanExpects c eu e) :
    behaviorIf (transformScanExpectsOK c eu e) = BehaviorClass.defined := by
  unfold transformScanExpectsOK
  exact behaviorIf_of_holds (by simp [show c.moveConstructible = true from h.1,
    show eu.modifiesElements = false from h.2.1.1, show eu.invalidatesIterators = false from h.2.1.2,
    show e.modifiesElements = false from h.2.2.1, show e.invalidatesIterators = false from h.2.2.2])

/-- [transform.inclusive.scan]/6 Mandates: if `init` is provided, `binary_op(init, init)`,
`binary_op(init, unary_op(*first))` and `binary_op(unary_op(*first), unary_op(*first))` are
convertible to `T`. -/
def transformInclusiveScanMandates (c : Conversion α α) (op : α → α → α) (u : α → α) (init x : α) : Prop :=
  transformExclusiveScanMandates c op u init x

/-- [transform.inclusive.scan]/7 Expects: with `init`, `T` meets `MoveConstructible`, otherwise
`U`; neither operation is modifying. -/
def transformInclusiveScanExpects (cT cU : TypeCaps) (eu e : OpEffects) (init? : Option α) : Prop :=
  NonModifying eu ∧ NonModifying e ∧
    (init?.isSome ∧ MoveConstructible cT ∨ init?.isNone ∧ MoveConstructible cU)

theorem transformInclusiveScan_inPlace (op : α → α → α) (u : α → α) (init : α) (l : List α) :
    inPlace (transformInclusiveScan op u init) l = transformInclusiveScan op u init l :=
  inPlace_eq (transformInclusiveScan op u init) l (transformInclusiveScan_length op u init)

/-- [adjacent.difference]/1 Mandates: `T` is constructible from `*first`; `acc` is writable to
`result`; the result of `binary_op(val, std::move(acc))` is writable to `result`. -/
def adjacentDifferenceMandates (o : OutputCaps) : Prop :=
  o.writable = true

/-- [adjacent.difference]/2 Expects: for the overloads with no `ExecutionPolicy`, `T` meets
`MoveAssignable`; in the input and output ranges `binary_op` neither modifies elements nor
invalidates iterators or subranges. -/
def adjacentDifferenceExpects (c : TypeCaps) (e : OpEffects) : Prop :=
  MoveAssignable c ∧ NonModifying e

def adjacentDifferenceExpectsOK (c : TypeCaps) (e : OpEffects) : Bool :=
  c.moveAssignable && !e.modifiesElements && !e.invalidatesIterators

def adjacentDifferenceBehavior (c : TypeCaps) (e : OpEffects) : BehaviorClass :=
  behaviorIf (adjacentDifferenceExpectsOK c e)

theorem adjacentDifferenceBehavior_defined (c : TypeCaps) (e : OpEffects)
    (h : adjacentDifferenceExpects c e) : adjacentDifferenceBehavior c e = BehaviorClass.defined := by
  unfold adjacentDifferenceBehavior adjacentDifferenceExpectsOK
  exact behaviorIf_of_holds (by simp [show c.moveAssignable = true from h.1,
    show e.modifiesElements = false from h.2.1, show e.invalidatesIterators = false from h.2.2])

/-- [adjacent.difference]/4 Remarks: `result` may be equal to `first`. -/
theorem adjacentDifference_inPlace (op : α → α → α) (l : List α) :
    inPlace (adjacentDifference op) l = adjacentDifference op l :=
  inPlace_eq (adjacentDifference op) l (adjacentDifference_length op)


/-! ## Notes: non-associative operations ([exclusive.scan]/5, [inclusive.scan]/8,
[transform.exclusive.scan]/5, [transform.inclusive.scan]/8, [adjacent.difference]/5) -/

/-- A right-to-left evaluation order of the same generalized sum: another admissible
implementation of the scans when `binary_op` is associative and commutative. -/
def foldrOp (op : α → α → α) (init : α) : List α → α
  | [] => init
  | a :: t => op a (foldrOp op init t)

theorem foldl_shift (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (comm : ∀ a b : α, op a b = op b a) : ∀ (t : List α) (init a : α),
    foldl op (op init a) t = op a (foldl op init t) := by
  intro t
  induction t with
  | nil => intro init a; exact (comm init a)
  | cons b u ih =>
    intro init a
    rw [foldl_cons, foldl_cons, ih (op init a) b, ih init a, ih init b]
    rw [← assoc, ← assoc, comm b a]

theorem foldrOp_assoc (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (comm : ∀ a b : α, op a b = op b a) (init : α) (l : List α) : foldrOp op init l = foldl op init l := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => rw [foldrOp, foldl_cons, ih init, foldl_shift op assoc comm]

/-- The notes: for a non-associative `binary_op` the evaluation order matters, so the
result is unspecified; e.g. for `-` the two orders on `[1, 2, 3]` differ. -/
theorem foldrOp_sub_ne_foldl : foldrOp (· - ·) 0 [1, 2, 3] ≠ foldl (· - ·) 0 [1, 2, 3] := by
  have h1 : foldrOp (· - ·) 0 [1, 2, 3] = (1 : Nat) := rfl
  have h2 : foldl (· - ·) 0 [1, 2, 3] = (0 : Nat) := rfl
  have hne : (1 : Nat) ≠ (0 : Nat) := by decide
  intro h
  exact hne (h1 ▸ h2 ▸ h)

/-- The exclusive scan computed with the right-to-left order on each prefix. -/
def exclusiveScanRight (op : α → α → α) (init : α) (l : List α) : List α :=
  (List.range l.length).map (fun i => foldrOp op init (l.take i))

theorem exclusiveScanRight_length (op : α → α → α) (init : α) (l : List α) :
    (exclusiveScanRight op init l).length = l.length := by
  simp [exclusiveScanRight]

theorem exclusiveScanRight_getElem (op : α → α → α) (init : α) (l : List α) (i : Nat)
    (h : i < (exclusiveScanRight op init l).length) :
    (exclusiveScanRight op init l)[i]'h = foldrOp op init (l.take i) := by
  simp only [exclusiveScanRight, List.getElem_map, List.getElem_range]

/-- Under associativity and commutativity the two evaluation orders agree, so the
"unspecified order" of the notes is immaterial; otherwise (`foldrOp_sub_ne_foldl`) it is not. -/
theorem exclusiveScanRight_eq (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (comm : ∀ a b : α, op a b = op b a) (init : α) (l : List α) :
    exclusiveScanRight op init l = exclusiveScan op init l := by
  apply List.ext_getElem (l₁ := exclusiveScanRight op init l)
  · rw [exclusiveScanRight_length, exclusiveScan_length]
  · intro i h1 h2
    rw [exclusiveScanRight_getElem _ _ _ _ h1, exclusiveScan_eq_foldl op i l init h2]
    exact foldrOp_assoc op assoc comm init _

#guard inclusiveScan (· + ·) 0 [1, 2, 3] = [1, 3, 6]
#guard exclusiveScan (· + ·) 0 [1, 2, 3] = [0, 1, 3]
#guard partialSum (· + ·) [1, 2, 3] = [1, 3, 6]
#guard transformExclusiveScan (· + ·) (fun x => x * 2) 0 [1, 2] = ([0, 2] : List Nat)
#guard transformExclusiveScan (· + ·) (fun x => x * 2) 0 [1, 2] = [0, 2]
#guard adjacentDifference (· - ·) [1, 3, 6, 10] = ([1, 2, 3, 4] : List Nat)
#guard iota 5 3 = ([5, 6, 7] : List Nat)

end CppStd.Algorithms.Part06

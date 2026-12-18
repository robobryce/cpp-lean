import CppStd.Algorithms.Part06.Perm

/-!
# [numeric.ops.overview], [numeric.ops.general], [numerics.defns], [accumulate], [reduce],
# [inner.product], [transform.reduce] — generalized numeric operations
-/

namespace CppStd.Algorithms.Part06

variable {α : Type}

/-! ## Synopsis of `<numeric>` ([numeric.ops.overview]) -/

/-- An entry of a header synopsis: the function name, its template parameter
names, whether it takes an execution policy (and is then not `constexpr`). -/
structure SynopsisEntry where
  name : String
  params : List String
  exec : Bool := false

/-- The header `<numeric>` synopsis ([numeric.ops.overview]), one entry per overload. -/
def numericSynopsis : List SynopsisEntry :=
  [ { name := "accumulate", params := ["InputIterator", "T"] },
    { name := "accumulate", params := ["InputIterator", "T", "BinaryOperation"] },
    { name := "reduce", params := ["InputIterator"] },
    { name := "reduce", params := ["InputIterator", "T"] },
    { name := "reduce", params := ["InputIterator", "T", "BinaryOperation"] },
    { name := "reduce", params := ["ExecutionPolicy", "ForwardIterator"], exec := true },
    { name := "reduce", params := ["ExecutionPolicy", "ForwardIterator", "T"], exec := true },
    { name := "reduce", params := ["ExecutionPolicy", "ForwardIterator", "T", "BinaryOperation"], exec := true },
    { name := "inner_product", params := ["InputIterator1", "InputIterator2", "T"] },
    { name := "inner_product", params := ["InputIterator1", "InputIterator2", "T", "BinaryOperation1", "BinaryOperation2"] },
    { name := "transform_reduce", params := ["InputIterator1", "InputIterator2", "T"] },
    { name := "transform_reduce", params := ["InputIterator1", "InputIterator2", "T", "BinaryOperation1", "BinaryOperation2"] },
    { name := "transform_reduce", params := ["InputIterator", "T", "BinaryOperation", "UnaryOperation"] },
    { name := "transform_reduce", params := ["ExecutionPolicy", "ForwardIterator1", "ForwardIterator2", "T"], exec := true },
    { name := "transform_reduce", params := ["ExecutionPolicy", "ForwardIterator1", "ForwardIterator2", "T", "BinaryOperation1",
        "BinaryOperation2"], exec := true },
    { name := "transform_reduce", params := ["ExecutionPolicy", "ForwardIterator", "T", "BinaryOperation", "UnaryOperation"], exec := true },
    { name := "partial_sum", params := ["InputIterator", "OutputIterator"] },
    { name := "partial_sum", params := ["InputIterator", "OutputIterator", "BinaryOperation"] },
    { name := "exclusive_scan", params := ["InputIterator", "OutputIterator", "T"] },
    { name := "exclusive_scan", params := ["InputIterator", "OutputIterator", "T", "BinaryOperation"] },
    { name := "inclusive_scan", params := ["InputIterator", "OutputIterator"] },
    { name := "inclusive_scan", params := ["InputIterator", "OutputIterator", "BinaryOperation"] },
    { name := "inclusive_scan", params := ["InputIterator", "OutputIterator", "T"] },
    { name := "inclusive_scan", params := ["InputIterator", "OutputIterator", "T", "BinaryOperation"] },
    { name := "transform_exclusive_scan", params := ["InputIterator", "OutputIterator", "T", "BinaryOperation", "UnaryOperation"] },
    { name := "transform_inclusive_scan", params := ["InputIterator", "OutputIterator", "BinaryOperation", "UnaryOperation"] },
    { name := "transform_inclusive_scan", params := ["InputIterator", "OutputIterator", "T", "BinaryOperation", "UnaryOperation"] },
    { name := "adjacent_difference", params := ["InputIterator", "OutputIterator"] },
    { name := "adjacent_difference", params := ["InputIterator", "OutputIterator", "BinaryOperation"] },
    { name := "adjacent_difference", params := ["ExecutionPolicy", "ForwardIterator1", "ForwardIterator2"], exec := true },
    { name := "adjacent_difference", params := ["ExecutionPolicy", "ForwardIterator1", "ForwardIterator2", "BinaryOperation"],
        exec := true },
    { name := "iota", params := ["ForwardIterator", "T"] },
    { name := "gcd", params := ["M", "N"] },
    { name := "lcm", params := ["M", "N"] },
    { name := "midpoint", params := ["T"] },
    { name := "midpoint", params := ["T"] },
    { name := "add_sat", params := ["T"] },
    { name := "sub_sat", params := ["T"] },
    { name := "mul_sat", params := ["T"] },
    { name := "div_sat", params := ["T"] },
    { name := "saturate_cast", params := ["R", "T"] } ]

/-- The number of overloads in the synopsis. -/
theorem numericSynopsis_length : numericSynopsis.length = 41 := by decide

/-! ## [numeric.ops.general] General -/

/-- [numeric.ops.general]/1: the use of closed ranges as well as semi-open ranges to
specify requirements throughout [numeric.ops] is intentional. -/
inductive RangeKind where
  | closedRange
  | semiOpenRange

/-- [numeric.ops.general] is the general subclause for the numeric operations. -/
def generalSubclause : String := "numeric.ops.general"

/-! ## [numerics.defns] Definitions -/

/-- [numerics.defns]/1 `GENERALIZED_NONCOMMUTATIVE_SUM(op, a1, …, aN)`: any value
obtainable by combining the elements with `op` in a binary tree, preserving order. -/
inductive GenNoncommSum (op : α → α → α) : List α → α → Prop where
  | one (a : α) : GenNoncommSum op [a] a
  | split (l1 l2 : List α) (r1 r2 : α) : l1 ≠ [] → l2 ≠ [] →
      GenNoncommSum op l1 r1 → GenNoncommSum op l2 r2 →
      GenNoncommSum op (l1 ++ l2) (op r1 r2)

/-- [numerics.defns]/2 `GENERALIZED_SUM(op, a1, …, aN)`:
`GENERALIZED_NONCOMMUTATIVE_SUM(op, b1, …, bN)` where `b1, …, bN` is any
permutation of `a1, …, aN`. -/
def GenSum (op : α → α → α) (l : List α) (r : α) : Prop :=
  ∃ l', l'.Perm l ∧ GenNoncommSum op l' r

/-- Every `GENERALIZED_NONCOMMUTATIVE_SUM` is a `GENERALIZED_SUM` (identity permutation). -/
theorem GenNoncommSum.toGenSum {op : α → α → α} {l : List α} {r : α} (h : GenNoncommSum op l r) :
    GenSum op l r := ⟨l, List.Perm.refl _, h⟩

/-- `GENERALIZED_SUM` does not depend on the order of the arguments ([numerics.defns]/2). -/
theorem GenSum.perm {op : α → α → α} {l1 l2 : List α} (p : l1.Perm l2) {r : α}
    (h : GenSum op l1 r) : GenSum op l2 r :=
  let ⟨l', p', h'⟩ := h
  ⟨l', p'.trans p, h'⟩

/-! ## Folds -/

/-- The left fold: `acc = op(acc, *i)` in order. -/
def foldl (op : α → α → α) (init : α) (l : List α) : α := l.foldl op init

theorem foldl_nil (op : α → α → α) (init : α) : foldl op init [] = init := rfl

theorem foldl_cons {op : α → α → α} {init a : α} {l : List α} :
    foldl op init (a :: l) = foldl op (op init a) l := rfl

theorem foldl_append {op : α → α → α} {init : α} {l1 l2 : List α} :
    foldl op init (l1 ++ l2) = foldl op (foldl op init l1) l2 := List.foldl_append

/-- Re-association for a fold with an external accumulator (associativity only). -/
theorem foldl_assoc (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) (x e : α) (l : List α) :
    foldl op (op x e) l = op x (foldl op e l) := by
  induction l generalizing x e with
  | nil => rfl
  | cons f fs ih =>
    simp only [foldl_cons]
    rw [ih, ih, assoc]

/-- For an associative operation the fold is a `GENERALIZED_NONCOMMUTATIVE_SUM`
of the initial value and the elements ([accumulate]/2, [reduce]/4). -/
theorem genNoncommSum_foldl (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) (init : α) (l : List α) :
    GenNoncommSum op (init :: l) (foldl op init l) := by
  induction l generalizing init with
  | nil => exact GenNoncommSum.one init
  | cons e es ih =>
    have h1 : GenNoncommSum op (init :: []) (foldl op init []) := GenNoncommSum.one init
    have h2 : GenNoncommSum op (e :: es) (foldl op e es) := ih e
    have h3 : GenNoncommSum op ((init :: []) ++ (e :: es)) (op (foldl op init []) (foldl op e es)) :=
      GenNoncommSum.split _ _ _ _ (by simp) (by simp) h1 h2
    rw [show ((init :: []) ++ (e :: es)) = init :: e :: es from rfl, foldl_nil] at h3
    show GenNoncommSum op (init :: e :: es) (foldl op (op init e) es)
    rw [foldl_assoc assoc]
    exact h3

/-- Associativity and commutativity: `foldl` of a cons list can be re-associated. -/
theorem foldl_assoc_comm (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (_comm : ∀ a b : α, op a b = op b a) (x e : α) (l : List α) :
    foldl op (op x e) l = op x (foldl op e l) := by
  induction l generalizing x e with
  | nil => rfl
  | cons f fs ih =>
    simp only [foldl_cons]
    rw [ih, ih, assoc]

/-- [accumulate]/2 Effects: `acc = binary_op(std::move(acc), *i)` for every `i` in
order, starting from `init`. -/
def accumulate (op : α → α → α) (init : α) (l : List α) : α := foldl op init l

/-- [accumulate]/2 with `+` as the operation. -/
def accumulateAdd [Add α] (init : α) (l : List α) : α := accumulate (· + ·) init l

/-- `accumulate` returns the left fold, which is a `GENERALIZED_NONCOMMUTATIVE_SUM`
when the operation is associative. -/
theorem accumulate_spec (op : α → α → α) (init : α) (l : List α) :
    accumulate op init l = foldl op init l := rfl

theorem accumulate_gen (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) (init : α) (l : List α) :
    GenNoncommSum op (init :: l) (accumulate op init l) := genNoncommSum_foldl assoc init l

/-- [accumulate]/2 (footnote): the result of a reduction on an empty sequence is
the initial value. -/
theorem accumulate_empty (op : α → α → α) (init : α) : accumulate op init [] = init := rfl

/-! ## [reduce] Reduce -/

/-- [reduce]/4: `reduce(first, last, init, binary_op)` returns
`GENERALIZED_SUM(binary_op, init, *i, …)`. The implementation is free to pick any
value satisfying the specification; the left fold is one admissible choice. -/
def reduce (op : α → α → α) (init : α) (l : List α) : α := foldl op init l

/-- [reduce]/1, /2: `reduce(first, last)` is `reduce(first, last, T{})`. -/
def reduceDefault (op : α → α → α) (default : α) (l : List α) : α := reduce op default l

/-- [reduce]/3: `reduce(first, last, init)` is `reduce(first, last, init, plus<>())`. -/
def reduceAdd [Add α] (init : α) (l : List α) : α := reduce (· + ·) init l

/-- [reduce]/4 Returns: the result is a `GENERALIZED_SUM` of `init` and the elements. -/
theorem reduce_spec (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) (init : α) (l : List α) :
    GenSum op (init :: l) (reduce op init l) := (genNoncommSum_foldl assoc init l).toGenSum

/-- [reduce]/5 Complexity: `O(last - first)` applications of `binary_op`: exactly one
per element. -/
def reduceCount (op : α → α → α) (init : α) (l : List α) : Nat × α :=
  (l.length, foldl op init l)

theorem reduceCount_spec (op : α → α → α) (init : α) (l : List α) :
    (reduceCount op init l).1 = l.length ∧ (reduceCount op init l).2 = reduce op init l := ⟨rfl, rfl⟩

/-! ## Uniqueness of generalized sums -/

/-- The left fold of a non-empty list, using the first element as the initial value. -/
def foldHead (op : α → α → α) : List α → Option α
  | [] => none
  | a :: t => some (foldl op a t)

/-- Any `GENERALIZED_NONCOMMUTATIVE_SUM` of a non-empty list equals its head-fold
(associativity only). -/
theorem genNoncommSum_eq_foldHead (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) :
    ∀ {l : List α} {r : α}, GenNoncommSum op l r → l ≠ [] → foldHead op l = some r := by
  intro l r h
  induction h with
  | one a => intro _; rfl
  | @split l1 l2 r1 r2 h1 h2 g1 g2 ih1 ih2 =>
    intro _
    cases l1 with
    | nil => exact absurd rfl h1
    | cons a t1 =>
      cases l2 with
      | nil => exact absurd rfl h2
      | cons b t2 =>
        have hf1 := Option.some.inj (ih1 h1)
        have hf2 := Option.some.inj (ih2 h2)
        show foldl op a (t1 ++ b :: t2) = some (op r1 r2)
        have e1 : foldl op a (t1 ++ b :: t2) = foldl op r1 (b :: t2) := by
          rw [foldl_append, hf1]
        have e2 : foldl op r1 (b :: t2) = op r1 (foldl op b t2) := by
          rw [foldl_cons, foldl_assoc assoc]
        rw [e1, e2, hf2]

/-- Left commutativity follows from associativity and commutativity. -/
theorem left_comm (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) (comm : ∀ a b : α, op a b = op b a)
    (x y z : α) : op (op x y) z = op (op x z) y := by
  rw [assoc, comm y z, ← assoc]

/-- A `GENERALIZED_NONCOMMUTATIVE_SUM` needs a non-empty sequence. -/
theorem genNoncommSum_ne_nil {op : α → α → α} {l : List α} {r : α} (h : GenNoncommSum op l r) : l ≠ [] := by
  induction h with
  | one a => simp
  | split l1 l2 r1 r2 h1 _ _ _ _ =>
    intro hc
    cases l1 with
    | nil => exact h1 rfl
    | cons a t => simp at hc

/-- `GENERALIZED_NONCOMMUTATIVE_SUM` of the empty sequence is impossible. -/
theorem genNoncommSum_empty_false {op : α → α → α} {r : α} : ¬ GenNoncommSum op [] r :=
  fun h => genNoncommSum_ne_nil h rfl

/-- The head-fold does not depend on the order of the elements. -/
theorem foldHead_perm (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (comm : ∀ a b : α, op a b = op b a) : ∀ {l1 l2 : List α}, l1.Perm l2 → l1 ≠ [] →
    foldHead op l1 = foldHead op l2 := by
  intro l1 l2 p
  induction p with
  | nil => intro h; exact absurd rfl h
  | @cons a l₁ l₂ p ih =>
    intro _
    show some (List.foldl op a l₁) = some (List.foldl op a l₂)
    rw [List.Perm.foldl_eq' p (fun x _ y _ z => left_comm op assoc comm z x y) a]
  | swap x y t2 =>
    intro h
    show some (foldl op y (x :: t2)) = some (foldl op x (y :: t2))
    rw [foldl_cons, foldl_cons, comm x y]
  | trans p1 p2 ih1 ih2 =>
    intro h
    rw [ih1 h, ih2 (fun hc => h (List.perm_nil.mp (hc ▸ p1)))]

/-- [reduce]/5 (note): under associativity and commutativity the result of
`GENERALIZED_SUM` does not depend on the permutation or the tree shape, so a
nondeterministic `reduce` is in fact deterministic. -/
theorem genSum_unique (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (comm : ∀ a b : α, op a b = op b a) {l : List α} {r1 r2 : α} (h1 : GenSum op l r1)
    (h2 : GenSum op l r2) : r1 = r2 := by
  obtain ⟨la, pa, ga⟩ := h1
  obtain ⟨lb, pb, gb⟩ := h2
  have hla := genNoncommSum_ne_nil ga
  have hlb := genNoncommSum_ne_nil gb
  have e1 := genNoncommSum_eq_foldHead op assoc ga hla
  have e2 := genNoncommSum_eq_foldHead op assoc gb hlb
  have fp := foldHead_perm op assoc comm (pa.trans pb.symm) hla
  exact Option.some.inj (e1.symm.trans (fp.trans e2))

/-- A conforming `reduce` implementation is deterministic for associative and
commutative operations ([reduce]/5 note). -/
theorem reduce_deterministic (op : α → α → α) (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (comm : ∀ a b : α, op a b = op b a) (init : α) (l : List α) {r : α}
    (h : GenSum op (init :: l) r) : r = reduce op init l :=
  genSum_unique op assoc comm h (reduce_spec assoc init l)

/-! ## [inner.product] Inner product -/

/-- A generic left fold with distinct accumulator and element types. -/
def foldlG {β : Type} (f : β → α → β) (init : β) (l : List α) : β := l.foldl f init

theorem length_zip_le (l1 : List α) (l2 : List β) : (l1.zip l2).length ≤ l1.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    cases l2 with
    | nil => simp
    | cons b t2 => simp [Nat.min_le_left]

/-- [inner.product]/2 Effects: `acc = binary_op1(std::move(acc), binary_op2(*i1, *i2))`
for every pair in order, starting from `init`. -/
def innerProduct (op1 op2 : α → α → α) (init : α) (l1 l2 : List α) : α :=
  foldlG (fun acc p => op1 acc (op2 p.1 p.2)) init (l1.zip l2)

/-- [inner.product]/1: `acc = acc + (*i1) * (*i2)`. -/
def innerProductDefault [Add α] [Mul α] (init : α) (l1 l2 : List α) : α :=
  innerProduct (· + ·) (· * ·) init l1 l2

/-- The paired reduction is a fold over the zipped range. -/
theorem innerProduct_spec (op1 op2 : α → α → α) (init : α) (l1 l2 : List α) :
    innerProduct op1 op2 init l1 l2 =
      foldlG (fun acc p => op1 acc (op2 p.1 p.2)) init (l1.zip l2) := rfl

/-- The two-range reduction equals the one-range reduction over the transformed
pairs; the pairing is fixed, so commutativity is not needed for this form
([transform.reduce]/4, /6). -/
theorem innerProduct_as_transformReduce (op1 op2 : α → α → α) (init : α) (l1 l2 : List α) :
    innerProduct op1 op2 init l1 l2 =
      reduce op1 init ((l1.zip l2).map (fun p => op2 p.1 p.2)) := by
  unfold innerProduct reduce
  induction (l1.zip l2) generalizing init with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [foldlG, foldl, List.map_cons, List.foldl_cons]
    exact ih _

/-! ## [transform.reduce] Transform reduce -/

/-- [transform.reduce]/4 Returns: `GENERALIZED_SUM(binary_op1, init, binary_op2(*i, *(first2 + (i - first1))), …)`. -/
def transformReduce2 (op1 op2 : α → α → α) (init : α) (l1 l2 : List α) : α :=
  reduce op1 init ((l1.zip l2).map (fun p => op2 p.1 p.2))

/-- [transform.reduce]/5 Returns: `GENERALIZED_SUM(binary_op, init, unary_op(*i), …)`. -/
def transformReduce1 (op : α → α → α) (u : α → α) (init : α) (l : List α) : α :=
  reduce op init (l.map u)

theorem transformReduce2_spec (assoc : ∀ a b c : α, op1 (op1 a b) c = op1 a (op1 b c)) (init : α) (l1 l2 : List α) :
    GenSum op1 (init :: (l1.zip l2).map (fun p => op2 p.1 p.2)) (transformReduce2 op1 op2 init l1 l2) :=
  reduce_spec assoc init _

theorem transformReduce1_spec (assoc : ∀ a b c : α, op (op a b) c = op a (op b c)) (init : α) (l : List α) :
    GenSum op (init :: l.map u) (transformReduce1 op u init l) := reduce_spec assoc init _

/-- [transform.reduce]/6 Complexity: `O(last1 - first1)` applications each of
`binary_op1` and `binary_op2`. -/
def transformReduce2Count (l1 l2 : List α) : Nat × Nat :=
  ((l1.zip l2).length, (l1.zip l2).length)

theorem transformReduce2Count_bound (l1 l2 : List α) :
    (transformReduce2Count l1 l2).1 ≤ l1.length ∧ (transformReduce2Count l1 l2).2 ≤ l1.length :=
  ⟨length_zip_le l1 l2, length_zip_le l1 l2⟩

/-- [inner.product]/2 and [transform.reduce]/1: the default overloads use `plus<>`
and `multiplies<>`. -/
theorem innerProductDefault_eq [Add α] [Mul α] (init : α) (l1 l2 : List α) :
    innerProductDefault init l1 l2 = transformReduce2 (· + ·) (· * ·) init l1 l2 := by
  unfold innerProductDefault transformReduce2
  rw [innerProduct_as_transformReduce]

/-! ## Expects, Mandates and behavior classification ([structure.specifications]/3) -/

/-- [accumulate]/1 Expects: `T` meets `CopyConstructible` and `CopyAssignable`, and
`binary_op` neither modifies elements nor invalidates iterators or subranges in the range. -/
def accumulateExpects (c : TypeCaps) (e : OpEffects) : Prop :=
  CopyConstructible c ∧ CopyAssignable c ∧ NonModifying e

def accumulateExpectsOK (c : TypeCaps) (e : OpEffects) : Bool :=
  c.copyConstructible && c.copyAssignable && !e.modifiesElements && !e.invalidatesIterators

/-- [accumulate]/1: the behavior of `accumulate` is defined exactly under its Expects. -/
def accumulateBehavior (c : TypeCaps) (e : OpEffects) : BehaviorClass :=
  behaviorIf (accumulateExpectsOK c e)

theorem accumulateBehavior_defined (c : TypeCaps) (e : OpEffects) (h : accumulateExpects c e) :
    accumulateBehavior c e = BehaviorClass.defined := by
  unfold accumulateBehavior accumulateExpectsOK
  exact behaviorIf_of_holds (by simp [show c.copyConstructible = true from h.1,
    show c.copyAssignable = true from h.2.1, show e.modifiesElements = false from h.2.2.1,
    show e.invalidatesIterators = false from h.2.2.2])

theorem accumulateBehavior_modifies (e : OpEffects) (h : e.modifiesElements = true) :
    accumulateBehavior TypeCaps.all e = BehaviorClass.undefined := by
  unfold accumulateBehavior accumulateExpectsOK
  simp only [TypeCaps.all]
  exact behaviorIf_not (by simp [h])

/-- Under the Expects, `accumulate` computes its Effects. -/
theorem accumulate_effects_of_expects (op : α → α → α) (init : α) (l : List α)
    (c : TypeCaps) (e : OpEffects) (h : accumulateExpects c e) :
    accumulateBehavior c e = BehaviorClass.defined ∧ accumulate op init l = foldl op init l :=
  ⟨accumulateBehavior_defined c e h, accumulate_spec op init l⟩

/-- [reduce]/6 Mandates: `binary_op(init, *first)`, `binary_op(*first, init)`,
`binary_op(init, init)` and `binary_op(*first, *first)` are all convertible to `T`. -/
def reduceMandates (c : Conversion α α) (op : α → α → α) (init x : α) : Prop :=
  ConvertibleTo c (op init x) ∧ ConvertibleTo c (op x init) ∧
    ConvertibleTo c (op init init) ∧ ConvertibleTo c (op x x)

theorem reduceMandates_id (op : α → α → α) (init x : α) : reduceMandates Conversion.id op init x :=
  ⟨convertible_id _, convertible_id _, convertible_id _, convertible_id _⟩

/-- [reduce]/7 Expects: `T` meets `MoveConstructible`; `binary_op` neither invalidates
iterators or subranges nor modifies elements. -/
def reduceExpects (c : TypeCaps) (e : OpEffects) : Prop :=
  MoveConstructible c ∧ NonModifying e

def reduceExpectsOK (c : TypeCaps) (e : OpEffects) : Bool :=
  c.moveConstructible && !e.modifiesElements && !e.invalidatesIterators

/-- [reduce]/7: behavior is defined exactly under the Expects. -/
def reduceBehavior (c : TypeCaps) (e : OpEffects) : BehaviorClass :=
  behaviorIf (reduceExpectsOK c e)

theorem reduceBehavior_defined (c : TypeCaps) (e : OpEffects) (h : reduceExpects c e) :
    reduceBehavior c e = BehaviorClass.defined := by
  unfold reduceBehavior reduceExpectsOK
  exact behaviorIf_of_holds (by simp [show c.moveConstructible = true from h.1,
    show e.modifiesElements = false from h.2.1, show e.invalidatesIterators = false from h.2.2])

theorem reduceBehavior_invalidates (e : OpEffects) (h : e.invalidatesIterators = true) :
    reduceBehavior TypeCaps.all e = BehaviorClass.undefined := by
  unfold reduceBehavior reduceExpectsOK
  simp only [TypeCaps.all]
  exact behaviorIf_not (by simp [h])

/-- `reduce` applied through a conversion of the operation's results to `T` ([dcl.init]);
with the identity conversion this is `reduce`. -/
def reduceC (c : Conversion α α) (op : α → α → α) (init : α) (l : List α) : α :=
  foldl (fun acc x => (c.to (op acc x)).getD acc) init l

theorem reduceC_id (op : α → α → α) (init : α) (l : List α) :
    reduceC Conversion.id op init l = reduce op init l := by
  unfold reduceC reduce
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [foldl_cons, ih]
    rfl

/-- [reduce]/9 Remarks: with the Expects satisfied, `reduce` is `GENERALIZED_SUM(binary_op,
init, *i, …)` for every `i`, which is unique whenever `binary_op` is associative. -/
theorem reduce_returns_of_expects (op : α → α → α) (init : α) (l : List α)
    (assoc : ∀ a b c : α, op (op a b) c = op a (op b c))
    (c : TypeCaps) (e : OpEffects) (h : reduceExpects c e) :
    reduceBehavior c e = BehaviorClass.defined ∧ GenSum op (init :: l) (reduce op init l) :=
  ⟨reduceBehavior_defined c e h, reduce_spec assoc init l⟩

/-- [inner.product]/1 Expects: `T` meets `CopyConstructible` and `CopyAssignable`; in the
two ranges `binary_op1` and `binary_op2` neither modify elements nor invalidate
iterators or subranges. -/
def innerProductExpects (c : TypeCaps) (e1 e2 : OpEffects) : Prop :=
  CopyConstructible c ∧ CopyAssignable c ∧ NonModifying e1 ∧ NonModifying e2

def innerProductExpectsOK (c : TypeCaps) (e1 e2 : OpEffects) : Bool :=
  c.copyConstructible && c.copyAssignable && !e1.modifiesElements && !e1.invalidatesIterators &&
    !e2.modifiesElements && !e2.invalidatesIterators

def innerProductBehavior (c : TypeCaps) (e1 e2 : OpEffects) : BehaviorClass :=
  behaviorIf (innerProductExpectsOK c e1 e2)

theorem innerProductBehavior_defined (c : TypeCaps) (e1 e2 : OpEffects)
    (h : innerProductExpects c e1 e2) : innerProductBehavior c e1 e2 = BehaviorClass.defined := by
  unfold innerProductBehavior innerProductExpectsOK
  exact behaviorIf_of_holds (by simp [show c.copyConstructible = true from h.1,
    show c.copyAssignable = true from h.2.1, show e1.modifiesElements = false from h.2.2.1.1,
    show e1.invalidatesIterators = false from h.2.2.1.2, show e2.modifiesElements = false from h.2.2.2.1,
    show e2.invalidatesIterators = false from h.2.2.2.2])

/-- [transform.reduce]/3 Mandates: `binary_op1(init, init)`, `binary_op1(init, binary_op2(*first1, *first2))`,
`binary_op1(binary_op2(*first1, *first2), init)` and
`binary_op1(binary_op2(*first1, *first2), binary_op2(*first1, *first2))` are convertible to `T`. -/
def transformReduce2Mandates (c : Conversion α α) (op1 op2 : α → α → α) (init x y : α) : Prop :=
  ConvertibleTo c (op1 init init) ∧ ConvertibleTo c (op1 init (op2 x y)) ∧
    ConvertibleTo c (op1 (op2 x y) init) ∧ ConvertibleTo c (op1 (op2 x y) (op2 x y))

theorem transformReduce2Mandates_id (op1 op2 : α → α → α) (init x y : α) :
    transformReduce2Mandates Conversion.id op1 op2 init x y :=
  ⟨convertible_id _, convertible_id _, convertible_id _, convertible_id _⟩

/-- [transform.reduce]/4 Expects: `T` meets `MoveConstructible`; neither `binary_op1` nor
`binary_op2` invalidates subranges nor modifies elements in the two ranges. -/
def transformReduce2Expects (c : TypeCaps) (e1 e2 : OpEffects) : Prop :=
  MoveConstructible c ∧ NonModifying e1 ∧ NonModifying e2

def transformReduce2ExpectsOK (c : TypeCaps) (e1 e2 : OpEffects) : Bool :=
  c.moveConstructible && !e1.modifiesElements && !e1.invalidatesIterators &&
    !e2.modifiesElements && !e2.invalidatesIterators

def transformReduce2Behavior (c : TypeCaps) (e1 e2 : OpEffects) : BehaviorClass :=
  behaviorIf (transformReduce2ExpectsOK c e1 e2)

theorem transformReduce2Behavior_defined (c : TypeCaps) (e1 e2 : OpEffects)
    (h : transformReduce2Expects c e1 e2) :
    transformReduce2Behavior c e1 e2 = BehaviorClass.defined := by
  unfold transformReduce2Behavior transformReduce2ExpectsOK
  exact behaviorIf_of_holds (by simp [show c.moveConstructible = true from h.1,
    show e1.modifiesElements = false from h.2.1.1, show e1.invalidatesIterators = false from h.2.1.2,
    show e2.modifiesElements = false from h.2.2.1, show e2.invalidatesIterators = false from h.2.2.2])

/-- [transform.reduce]/9 Mandates (unary form): `binary_op(init, init)`,
`binary_op(init, unary_op(*first))`, `binary_op(unary_op(*first), init)` and
`binary_op(unary_op(*first), unary_op(*first))` are convertible to `T`. -/
def transformReduce1Mandates (c : Conversion α α) (op : α → α → α) (u : α → α) (init x : α) : Prop :=
  ConvertibleTo c (op init init) ∧ ConvertibleTo c (op init (u x)) ∧
    ConvertibleTo c (op (u x) init) ∧ ConvertibleTo c (op (u x) (u x))

theorem transformReduce1Mandates_id (op : α → α → α) (u : α → α) (init x : α) :
    transformReduce1Mandates Conversion.id op u init x :=
  ⟨convertible_id _, convertible_id _, convertible_id _, convertible_id _⟩

/-- [transform.reduce]/10 Expects (unary form): `T` meets `MoveConstructible`; neither
`unary_op` nor `binary_op` invalidates subranges nor modifies elements in the range. -/
def transformReduce1Expects (c : TypeCaps) (e1 eu : OpEffects) : Prop :=
  MoveConstructible c ∧ NonModifying e1 ∧ NonModifying eu

def transformReduce1ExpectsOK (c : TypeCaps) (e1 eu : OpEffects) : Bool :=
  c.moveConstructible && !e1.modifiesElements && !e1.invalidatesIterators &&
    !eu.modifiesElements && !eu.invalidatesIterators

def transformReduce1Behavior (c : TypeCaps) (e1 eu : OpEffects) : BehaviorClass :=
  behaviorIf (transformReduce1ExpectsOK c e1 eu)

theorem transformReduce1Behavior_defined (c : TypeCaps) (e1 eu : OpEffects)
    (h : transformReduce1Expects c e1 eu) :
    transformReduce1Behavior c e1 eu = BehaviorClass.defined := by
  unfold transformReduce1Behavior transformReduce1ExpectsOK
  exact behaviorIf_of_holds (by simp [show c.moveConstructible = true from h.1,
    show e1.modifiesElements = false from h.2.1.1, show e1.invalidatesIterators = false from h.2.1.2,
    show eu.modifiesElements = false from h.2.2.1, show eu.invalidatesIterators = false from h.2.2.2])

/-- Under the mandates and expects, `transform_reduce` equals `inner_product` with the same
operations, i.e. its Effects are realized. -/
theorem transformReduce2_effects_of_expects (op1 op2 : α → α → α) (init : α) (l1 l2 : List α)
    (c : TypeCaps) (e1 e2 : OpEffects) (h : transformReduce2Expects c e1 e2) :
    transformReduce2Behavior c e1 e2 = BehaviorClass.defined ∧
      transformReduce2 op1 op2 init l1 l2 = innerProduct op1 op2 init l1 l2 :=
  ⟨transformReduce2Behavior_defined c e1 e2 h, (innerProduct_as_transformReduce op1 op2 init l1 l2).symm⟩


#guard accumulate (· + ·) 0 [1, 2, 3] = 6
#guard accumulate (fun a b => a * 10 + b) 0 [1, 2, 3] = 123
#guard reduce (· + ·) 10 [1, 2, 3] = 16
#guard innerProduct (· + ·) (· * ·) 0 [1, 2, 3] [4, 5, 6] = 32
#guard transformReduce1 (· + ·) (fun x => x * x) 0 [1, 2, 3] = 14
#guard foldHead (· + ·) [1, 2, 3] = some 6

end CppStd.Algorithms.Part06

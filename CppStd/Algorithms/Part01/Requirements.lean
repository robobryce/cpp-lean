import CppStd.Core

/-!
# [algorithms.general], [algorithms.requirements]

Draft source: `source/algorithms.tex`, lines 1–274.
-/

namespace CppStd.Algorithms.Part01

/-! ## [algorithms.general] -/

/-- [algorithms.general]/2, Table [tab:algorithms.summary]: one row of the
"Algorithms library summary" table. `header` is the header cell as printed
(blank cells are `none`); `group` numbers the blocks separated by `\rowsep`,
so that all rows of a block share the header printed in that block. -/
structure SummaryRow where
  /-- Subclause label in the first column. -/
  subclause : String
  /-- Subclause title in the second column. -/
  title : String
  /-- Header cell as printed in the third column. -/
  header : Option String
  /-- Index of the `\rowsep`-delimited block the row belongs to. -/
  group : Nat
  deriving Repr, DecidableEq

/-- [algorithms.general]/2, Table [tab:algorithms.summary]: the rows of the
table, in order. -/
def algorithmsSummary : List SummaryRow := [
  ⟨"algorithms.requirements", "Algorithms requirements", none, 0⟩,
  ⟨"algorithms.parallel", "Parallel algorithms", some "<execution>", 0⟩,
  ⟨"algorithms.results", "Algorithm result types", some "<algorithm>", 1⟩,
  ⟨"alg.nonmodifying", "Non-modifying sequence operations", none, 1⟩,
  ⟨"alg.modifying.operations", "Mutating sequence operations", none, 1⟩,
  ⟨"alg.sorting", "Sorting and related operations", none, 1⟩,
  ⟨"numeric.ops", "Generalized numeric operations", some "<numeric>", 2⟩,
  ⟨"specialized.algorithms", "Specialized <memory> algorithms", some "<memory>", 3⟩,
  ⟨"alg.rand", "Specialized <random> algorithms", some "<random>", 4⟩,
  ⟨"alg.c.library", "C library algorithms", some "<cstdlib>", 5⟩]

/-- [algorithms.general]/2, Table [tab:algorithms.summary]: the header that
declares the components of a subclause, i.e. the header printed in the row's
block of the table. -/
def headerOfSubclause (label : String) : Option String :=
  match algorithmsSummary.find? (·.subclause == label) with
  | none => none
  | some row =>
    (algorithmsSummary.find? (fun r => r.group == row.group && r.header.isSome)).bind (·.header)

#guard algorithmsSummary.length == 10
#guard headerOfSubclause "alg.sorting" == some "<algorithm>"
#guard headerOfSubclause "algorithms.requirements" == some "<execution>"
#guard headerOfSubclause "alg.c.library" == some "<cstdlib>"
#guard headerOfSubclause "containers" == none

/-- [algorithms.general]/2: the four kinds of components the paragraph lists
(non-modifying sequence operations, mutating sequence operations, sorting and
related operations, algorithms from the C library) each have a row in the
summary table. -/
theorem summary_lists_named_components :
    ∀ t ∈ ["Non-modifying sequence operations", "Mutating sequence operations",
           "Sorting and related operations", "C library algorithms"],
      algorithmsSummary.any (·.title == t) = true := by decide

/-! ## [algorithms.requirements]/1: algorithms are parameterized by iterators -/

/-- [algorithms.requirements]/1: the operations through which an algorithm
sees a data structure. Algorithms in this unit are written against this
interface only, so they work for any (possibly program-defined) data structure
that supplies it. `next` is `++`, `prev` is `--` ([iterator.requirements]);
for iterators that are not bidirectional `prev` is never used with a
non-negative offset and may be any function. -/
structure IterOps (I : Type) where
  /-- `++i`. -/
  next : I → I
  /-- `--i`. -/
  prev : I → I

/-- [algorithms.requirements]/11: apply `f` (an increment or a decrement) `n`
times. -/
def stepN {I : Type} (f : I → I) : Nat → I → I
  | 0, a => a
  | n + 1, a => stepN f n (f a)

/-- [algorithms.requirements]/11: `n+1` steps are `n` steps followed by one. -/
theorem stepN_succ {I : Type} (f : I → I) (n : Nat) (a : I) :
    stepN f (n + 1) a = f (stepN f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

/-- [algorithms.requirements]/11: stepping composes additively. -/
theorem stepN_add {I : Type} (f : I → I) (m n : Nat) (a : I) :
    stepN f (m + n) a = stepN f n (stepN f m a) := by
  induction m generalizing a with
  | zero => simp [stepN]
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h]; exact ih (f a)

/-- [algorithms.requirements]/11: if `--` undoes `++`, then `n` decrements
undo `n` increments. -/
theorem stepN_inverse {I : Type} (f g : I → I) (h : ∀ x, g (f x) = x) (n : Nat) (a : I) :
    stepN g n (stepN f n a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [stepN_succ g]
    show g (stepN g n (stepN f n (f a))) = a
    rw [ih, h]

/-! ## [algorithms.requirements]/2 -/

/-- [algorithms.requirements]/2: the namespace an entity of this Clause is
defined in. -/
inductive LibNamespace where
  | std
  | stdRanges
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/2: how the draft's synopsis specifies an entity. -/
inductive SpecifiedAs where
  | functionTemplate
  | function
  | classTemplate
  | variable
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/2: what an entity actually is. An algorithm
function object is defined in [alg.func.obj]. -/
inductive EntityNature where
  | functionTemplate
  | algorithmFunctionObject
  | function
  | classTemplate
  | variable
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/2: entities defined in namespace `std::ranges`
in this Clause and specified as function templates are algorithm function
objects; everything else is what it is specified as. -/
def entityNature : LibNamespace → SpecifiedAs → EntityNature
  | .stdRanges, .functionTemplate => .algorithmFunctionObject
  | _, .functionTemplate => .functionTemplate
  | _, .function => .function
  | _, .classTemplate => .classTemplate
  | _, .variable => .variable

/-- [algorithms.requirements]/2: an entity is an algorithm function object
exactly when it is a `std::ranges` entity specified as a function template. -/
theorem entityNature_afo (ns : LibNamespace) (s : SpecifiedAs) :
    entityNature ns s = .algorithmFunctionObject ↔ ns = .stdRanges ∧ s = .functionTemplate := by
  cases ns <;> cases s <;> simp [entityNature]

/-! ## [algorithms.requirements]/3 -/

/-- [algorithms.requirements]/3: an access an algorithm makes to an object. -/
structure ObjectAccess (Obj : Type) where
  /-- The object accessed. -/
  obj : Obj
  /-- Whether the object is referenced through an iterator argument. -/
  viaIteratorArgument : Bool
  /-- Whether the access modifies the object. -/
  modifies : Bool

/-- [algorithms.requirements]/3: for purposes of determining the existence of
data races, an algorithm shall not modify objects referenced through an
iterator argument unless its specification requires such modification.
`specRequires o` says the specification requires modifying `o`. -/
def respectsModificationRule {Obj : Type} (specRequires : Obj → Bool)
    (accesses : List (ObjectAccess Obj)) : Bool :=
  accesses.all fun a => !(a.viaIteratorArgument && a.modifies) || specRequires a.obj

/-- [algorithms.requirements]/3: an algorithm whose specification requires no
modification (a non-modifying sequence operation) respects the rule exactly
when it never writes through an iterator argument. -/
theorem respectsModificationRule_nonmodifying {Obj : Type} (accesses : List (ObjectAccess Obj)) :
    respectsModificationRule (fun _ => false) accesses = true ↔
      ∀ a ∈ accesses, a.viaIteratorArgument = true → a.modifies = false := by
  simp only [respectsModificationRule, List.all_eq_true]
  constructor
  · intro h a ha hv
    have := h a ha
    cases hm : a.modifies <;> simp [hv, hm] at this ⊢
  · intro h a ha
    cases hv : a.viaIteratorArgument
    · simp
    · simp [h a ha hv]

-- `find` only reads; a `find` that wrote through `first` would violate the rule;
-- `fill` is required to write to the elements of its range (objects 0 and 1).
#guard respectsModificationRule (fun _ : Nat => false) [⟨0, true, false⟩, ⟨1, true, false⟩]
#guard !respectsModificationRule (fun _ : Nat => false) [⟨0, true, true⟩]
#guard respectsModificationRule (fun o : Nat => o < 2) [⟨0, true, true⟩, ⟨1, true, true⟩]
#guard !respectsModificationRule (fun o : Nat => o < 2) [⟨2, true, true⟩]

/-! ## [algorithms.requirements]/4, /8: template parameter names -/

/-- [algorithms.requirements]/4: the iterator categories named by template
parameters ([iterator.requirements]). -/
inductive IterCategory where
  | input | output | forward | bidirectional | randomAccess
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/4: a type requirement that the name of an
unconstrained template parameter imposes on the template argument. -/
inductive IterRequirement where
  /-- The requirements of a mutable iterator ([iterator.requirements]). -/
  | mutableIterator
  /-- The *Cpp17…Iterator* requirements of the category ([input.iterators],
  [output.iterators], [forward.iterators], [bidirectional.iterators],
  [random.access.iterators]). -/
  | cpp17 (c : IterCategory)
  /-- Modelling the corresponding concept (`forward_iterator`,
  `bidirectional_iterator`, `random_access_iterator`). -/
  | models (c : IterCategory)
  /-- No exceptions are thrown from increment, assignment, or comparison of,
  or indirection through, valid iterators. -/
  | noThrowOperations
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/4: the template parameter names that express
iterator requirements, each with its category. -/
def iteratorParamNames : List (String × IterCategory) := [
  ("InputIterator", .input), ("InputIterator1", .input), ("InputIterator2", .input),
  ("OutputIterator", .output), ("OutputIterator1", .output), ("OutputIterator2", .output),
  ("ForwardIterator", .forward), ("ForwardIterator1", .forward), ("ForwardIterator2", .forward),
  ("NoThrowForwardIterator", .forward),
  ("BidirectionalIterator", .bidirectional), ("BidirectionalIterator1", .bidirectional),
  ("BidirectionalIterator2", .bidirectional),
  ("RandomAccessIterator", .randomAccess), ("RandomAccessIterator1", .randomAccess),
  ("RandomAccessIterator2", .randomAccess)]

/-- [algorithms.requirements]/4: the category named by a template parameter
name, if it is one of the listed names. -/
def iteratorParamCategory (name : String) : Option IterCategory :=
  (iteratorParamNames.find? (·.1 == name)).map (·.2)

/-- [algorithms.requirements]/4: the requirements on the template argument for
an unconstrained template parameter called `name`. `effectsModify` says the
algorithm's *Effects* element specifies that a value pointed to by an iterator
of this parameter is modified (first bullet), which makes the argument
"required to be a mutable iterator" for the later bullets. -/
def iteratorParamRequirements (name : String) (effectsModify : Bool) : List IterRequirement :=
  (if effectsModify then [.mutableIterator] else []) ++
  (match iteratorParamCategory name with
   | none => []
   | some .input => [.cpp17 .input]
   | some .output => [.cpp17 .output]
   | some c => if effectsModify then [.cpp17 c] else [.models c]) ++
  (if name == "NoThrowForwardIterator" then [.noThrowOperations] else [])

#guard iteratorParamRequirements "InputIterator2" false == [.cpp17 .input]
#guard iteratorParamRequirements "OutputIterator" true == [.mutableIterator, .cpp17 .output]
#guard iteratorParamRequirements "ForwardIterator1" false == [.models .forward]
#guard iteratorParamRequirements "ForwardIterator1" true == [.mutableIterator, .cpp17 .forward]
#guard iteratorParamRequirements "NoThrowForwardIterator" false == [.models .forward, .noThrowOperations]
#guard iteratorParamRequirements "BidirectionalIterator" true == [.mutableIterator, .cpp17 .bidirectional]
#guard iteratorParamRequirements "RandomAccessIterator2" false == [.models .randomAccess]
-- Names that are not in the list (e.g. the parameter `I` of a constrained
-- `ranges` algorithm) impose nothing by their name (the paragraph's note).
#guard iteratorParamRequirements "I" false == []

/-- [algorithms.requirements]/4, first bullet: whenever the *Effects* modify a
value through the iterator, the mutable-iterator requirement is imposed,
whatever the parameter is called. -/
theorem mutable_required_of_effects (name : String) :
    IterRequirement.mutableIterator ∈ iteratorParamRequirements name true := by
  simp [iteratorParamRequirements]

/-- [algorithms.requirements]/6, /7, /8 and [algorithms.parallel.user]/1: the
template parameter names that stand for function objects. -/
inductive FunctionObjectParam where
  | predicate | binaryPredicate | compare
  | unaryOperation | binaryOperation | binaryOperation1 | binaryOperation2
  | binaryDivideOp
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/6–/8: the spelling of each function-object
template parameter name. -/
def FunctionObjectParam.spelling : FunctionObjectParam → String
  | .predicate => "Predicate" | .binaryPredicate => "BinaryPredicate" | .compare => "Compare"
  | .unaryOperation => "UnaryOperation" | .binaryOperation => "BinaryOperation"
  | .binaryOperation1 => "BinaryOperation1" | .binaryOperation2 => "BinaryOperation2"
  | .binaryDivideOp => "BinaryDivideOp"

/-- [algorithms.requirements]/8: the parameters `UnaryOperation`,
`BinaryOperation`, `BinaryOperation1` and `BinaryOperation2` are used whenever
an algorithm expects a function object ([function.objects]); no further
requirement follows from the name. -/
def operationParamNames : List FunctionObjectParam :=
  [.unaryOperation, .binaryOperation, .binaryOperation1, .binaryOperation2]

/-- [algorithms.requirements]/6–/8: what a function-object parameter name
requires of the argument. -/
inductive FunctionObjectRole where
  /-- /6: a unary predicate. -/
  | unaryPredicate
  /-- /7: a binary predicate. -/
  | binaryPredicate
  /-- /8: any function object. -/
  | functionObject
  /-- Named in [algorithms.parallel.user] only; its requirements are given
  elsewhere ([alg.sorting], [numeric.ops]). -/
  | specifiedElsewhere
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/6–/8: the role implied by a parameter name when
the parameter is not otherwise constrained. -/
def FunctionObjectParam.role : FunctionObjectParam → FunctionObjectRole
  | .predicate => .unaryPredicate
  | .binaryPredicate => .binaryPredicate
  | .unaryOperation | .binaryOperation | .binaryOperation1 | .binaryOperation2 => .functionObject
  | .compare | .binaryDivideOp => .specifiedElsewhere

/-- [algorithms.requirements]/8: exactly the four listed names mean "a
function object" with nothing more. -/
theorem role_functionObject_iff (p : FunctionObjectParam) :
    p.role = .functionObject ↔ p ∈ operationParamNames := by
  cases p <;> simp [FunctionObjectParam.role, operationParamNames]

/-! ## [algorithms.requirements]/5: naming -/

/-- [algorithms.requirements]/5: a member of an algorithm family: the base
algorithm, whether it is the copying version, and whether it takes a
predicate. -/
structure AlgorithmVariant where
  /-- The name of the in-place, value-taking algorithm, e.g. `"remove"`. -/
  base : String
  /-- Copying version (as opposed to in-place). -/
  copying : Bool
  /-- Takes a predicate. -/
  takesPredicate : Bool
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/5: the copying version of *algorithm* is called
*algorithm*`_copy`; algorithms that take predicates end with the suffix `_if`,
which follows the suffix `_copy`. -/
def AlgorithmVariant.name (v : AlgorithmVariant) : String :=
  v.base ++ (if v.copying then "_copy" else "") ++ (if v.takesPredicate then "_if" else "")

#guard (AlgorithmVariant.mk "remove" false false).name == "remove"
#guard (AlgorithmVariant.mk "remove" true false).name == "remove_copy"
#guard (AlgorithmVariant.mk "remove" false true).name == "remove_if"
#guard (AlgorithmVariant.mk "remove" true true).name == "remove_copy_if"
#guard (AlgorithmVariant.mk "replace" true true).name == "replace_copy_if"

/-- [algorithms.requirements]/5: when both suffixes are present, `_if` follows
`_copy`. -/
theorem AlgorithmVariant.name_copy_if (base : String) :
    (AlgorithmVariant.mk base true true).name = (base ++ "_copy") ++ "_if" := by
  simp [AlgorithmVariant.name]

/-! ## [algorithms.requirements]/6, /7: predicates -/

/-- [algorithms.requirements]/6: a function object passed as `Predicate pred`,
seen through the expressions the paragraph constrains. `T` is the value type
of the iterator argument `first`; `R` is `decltype(pred(*first))`. -/
structure UnaryPredicateModel (T R : Type) where
  /-- `pred(u)` for a glvalue `u` designating the object `x`, of type `T`
  (`false`) or `const T` (`true`); `none` if that expression is not valid. -/
  call : (constArg : Bool) → T → Option R
  /-- The contextual conversion to `bool`, present iff `R` models
  *boolean-testable* ([concept.booleantestable]). -/
  booleanTestable : Option (R → Bool)
  /-- Whether the call applies a non-constant function through its argument. -/
  appliesNonConstFunction : T → Bool

/-- [algorithms.requirements]/6: `pred(*first)` shall be well-formed;
`decltype(pred(*first))` shall model *boolean-testable*; `pred` shall not apply
any non-constant function through its argument; and for a glvalue `u` of type
(possibly const) `T` designating the same object as `*first`, `pred(u)` shall
be a valid expression equal to `pred(*first)`. -/
structure UnaryPredicateModel.Meets {T R : Type} (p : UnaryPredicateModel T R) : Prop where
  /-- `pred(u)` is valid for both const and non-const glvalues. -/
  valid : ∀ c x, (p.call c x).isSome = true
  /-- The result type models *boolean-testable*. -/
  testable : p.booleanTestable.isSome = true
  /-- No non-constant function is applied through the argument. -/
  nonModifying : ∀ x, p.appliesNonConstFunction x = false
  /-- `pred(u)` is equal to `pred(*first)` whatever the constness of `u`. -/
  equal : ∀ c c' x, p.call c x = p.call c' x

/-- [algorithms.requirements]/6: "a value testable as `true`": the truth value
an algorithm obtains by applying the predicate to the result of dereferencing
the iterator. `none` when the requirements are not met. -/
def UnaryPredicateModel.test {T R : Type} (p : UnaryPredicateModel T R) (x : T) : Option Bool :=
  match p.call false x, p.booleanTestable with
  | some r, some toBool => some (toBool r)
  | _, _ => none

/-- [algorithms.requirements]/6: a predicate meeting the requirements yields a
truth value for every element. -/
theorem UnaryPredicateModel.Meets.test_isSome {T R : Type} {p : UnaryPredicateModel T R}
    (h : p.Meets) (x : T) : (p.test x).isSome = true := by
  have h1 := h.valid false x
  have h2 := h.testable
  unfold UnaryPredicateModel.test
  cases hc : p.call false x <;> cases hb : p.booleanTestable <;> simp_all

/-- [algorithms.requirements]/6: an ordinary pure function is a conforming
predicate. -/
def UnaryPredicateModel.ofFun {T : Type} (f : T → Bool) : UnaryPredicateModel T Bool where
  call := fun _ x => some (f x)
  booleanTestable := some id
  appliesNonConstFunction := fun _ => false

/-- [algorithms.requirements]/6: `ofFun` meets the `Predicate` requirements. -/
theorem UnaryPredicateModel.ofFun_meets {T : Type} (f : T → Bool) :
    (UnaryPredicateModel.ofFun f).Meets :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- [algorithms.requirements]/6: the truth value of `ofFun f` is `f`. -/
theorem UnaryPredicateModel.ofFun_test {T : Type} (f : T → Bool) (x : T) :
    (UnaryPredicateModel.ofFun f).test x = some (f x) := rfl

/-- [algorithms.requirements]/6: a function object whose `operator()` is
overloaded on constness with different results does not meet the requirements
(`pred(u)` must equal `pred(*first)`). -/
theorem const_overload_violates :
    ¬ (UnaryPredicateModel.mk (T := Nat) (R := Bool) (fun c _ => some c) (some id)
        (fun _ => false)).Meets := by
  intro h
  have := h.equal true false 0
  simp at this

/-- [algorithms.requirements]/7: a function object passed as
`BinaryPredicate binary_pred`. `T1`, `T2` are the value types of `first1`,
`first2`; `T` is the type of `value` when `T value` is part of the signature;
`R` is the result type of the calls. -/
structure BinaryPredicateModel (T1 T2 T R : Type) where
  /-- `binary_pred(u, v)` for glvalues designating the given objects, each of
  the non-const (`false`) or const (`true`) type; `none` if not valid. -/
  call : (const1 const2 : Bool) → T1 → T2 → Option R
  /-- `binary_pred(u, value)`; `none` if not valid. -/
  callValue : (const1 : Bool) → T1 → T → Option R
  /-- Present iff the result type models *boolean-testable*. -/
  booleanTestable : Option (R → Bool)
  /-- Whether a call applies a non-constant function through its first
  argument. -/
  appliesNonConstFunction1 : T1 → Bool
  /-- Whether a call applies a non-constant function through its second
  argument. -/
  appliesNonConstFunction2 : T2 → Bool

/-- [algorithms.requirements]/7: `binary_pred(*first1, *first2)` shall be
well-formed with a *boolean-testable* type; `binary_pred` shall not apply any
non-constant function through any of its arguments; `binary_pred(u, *first2)`,
`binary_pred(*first1, v)` and `binary_pred(u, v)` shall each be valid and equal
to `binary_pred(*first1, *first2)`. -/
structure BinaryPredicateModel.Meets {T1 T2 T R : Type} (p : BinaryPredicateModel T1 T2 T R) :
    Prop where
  /-- All four const/non-const combinations are valid. -/
  valid : ∀ c1 c2 x y, (p.call c1 c2 x y).isSome = true
  /-- The result type models *boolean-testable*. -/
  testable : p.booleanTestable.isSome = true
  /-- No non-constant function through the first argument. -/
  nonModifying1 : ∀ x, p.appliesNonConstFunction1 x = false
  /-- No non-constant function through the second argument. -/
  nonModifying2 : ∀ y, p.appliesNonConstFunction2 y = false
  /-- All four combinations are equal. -/
  equal : ∀ c1 c2 c1' c2' x y, p.call c1 c2 x y = p.call c1' c2' x y

/-- [algorithms.requirements]/7: the additional requirements "in those cases
when `T value` is part of the signature": `binary_pred(*first1, value)` shall
be well-formed (the predicate takes the first iterator's `value_type` as its
first argument), and `binary_pred(u, value)` shall be valid and equal to it. -/
structure BinaryPredicateModel.MeetsWithValue {T1 T2 T R : Type}
    (p : BinaryPredicateModel T1 T2 T R) : Prop extends p.Meets where
  /-- `binary_pred(u, value)` is valid. -/
  validValue : ∀ c x v, (p.callValue c x v).isSome = true
  /-- `binary_pred(u, value)` equals `binary_pred(*first1, value)`. -/
  equalValue : ∀ c c' x v, p.callValue c x v = p.callValue c' x v

/-- [algorithms.requirements]/7: the truth value obtained from two
dereferenced iterators. -/
def BinaryPredicateModel.test {T1 T2 T R : Type} (p : BinaryPredicateModel T1 T2 T R)
    (x : T1) (y : T2) : Option Bool :=
  match p.call false false x y, p.booleanTestable with
  | some r, some toBool => some (toBool r)
  | _, _ => none

/-- [algorithms.requirements]/7: the truth value obtained from a dereferenced
iterator and `value`. -/
def BinaryPredicateModel.testValue {T1 T2 T R : Type} (p : BinaryPredicateModel T1 T2 T R)
    (x : T1) (v : T) : Option Bool :=
  match p.callValue false x v, p.booleanTestable with
  | some r, some toBool => some (toBool r)
  | _, _ => none

/-- [algorithms.requirements]/7: a conforming binary predicate yields a truth
value for every pair of elements. -/
theorem BinaryPredicateModel.Meets.test_isSome {T1 T2 T R : Type}
    {p : BinaryPredicateModel T1 T2 T R} (h : p.Meets) (x : T1) (y : T2) :
    (p.test x y).isSome = true := by
  have h1 := h.valid false false x y
  have h2 := h.testable
  unfold BinaryPredicateModel.test
  cases hc : p.call false false x y <;> cases hb : p.booleanTestable <;> simp_all

/-- [algorithms.requirements]/7: an ordinary pure binary function (used for
both the iterator/iterator and the iterator/value form) is a conforming binary
predicate. -/
def BinaryPredicateModel.ofFun {T1 T2 : Type} (f : T1 → T2 → Bool) :
    BinaryPredicateModel T1 T2 T2 Bool where
  call := fun _ _ x y => some (f x y)
  callValue := fun _ x v => some (f x v)
  booleanTestable := some id
  appliesNonConstFunction1 := fun _ => false
  appliesNonConstFunction2 := fun _ => false

/-- [algorithms.requirements]/7: `ofFun` meets the `BinaryPredicate`
requirements, including those for `T value`. -/
theorem BinaryPredicateModel.ofFun_meets {T1 T2 : Type} (f : T1 → T2 → Bool) :
    (BinaryPredicateModel.ofFun f).MeetsWithValue :=
  { valid := fun _ _ _ _ => rfl, testable := rfl, nonModifying1 := fun _ => rfl,
    nonModifying2 := fun _ => rfl, equal := fun _ _ _ _ _ _ => rfl,
    validValue := fun _ _ _ => rfl, equalValue := fun _ _ _ _ => rfl }

/-! ## [algorithms.requirements]/9 (note): copying function objects -/

/-- [algorithms.requirements]/9: a function object with internal state of type
`σ`: a call maps the state and an argument to a result and a new state. -/
structure StatefulFn (σ α β : Type) where
  /-- `operator()`. -/
  call : σ → α → β × σ

/-- [algorithms.requirements]/9: an algorithm may copy a function object
freely. `states c` is the state of copy number `c`; the `k`-th call is made on
copy `sched[k]`, and only that copy's state changes. Returns the results of
the calls. -/
def StatefulFn.runWithCopies {σ α β : Type} (f : StatefulFn σ α β) (states : Nat → σ) :
    List Nat → List α → List β
  | c :: cs, x :: xs =>
    let r := f.call (states c) x
    r.1 :: f.runWithCopies (fun i => if i = c then r.2 else states i) cs xs
  | _, _ => []

/-- [algorithms.requirements]/9: a function object for which object identity
is not important: calls do not change its state. -/
def StatefulFn.Stateless {σ α β : Type} (f : StatefulFn σ α β) : Prop :=
  ∀ s x, (f.call s x).2 = s

/-- [algorithms.requirements]/9: if object identity is not important, the
results do not depend on which copies the algorithm happens to use. -/
theorem StatefulFn.runWithCopies_stateless {σ α β : Type} (f : StatefulFn σ α β)
    (hf : f.Stateless) (init : σ) (sched : List Nat) :
    ∀ (states : Nat → σ) (xs : List α), (∀ i, states i = init) →
      f.runWithCopies states sched xs = (xs.take sched.length).map (fun x => (f.call init x).1) := by
  induction sched with
  | nil => intro states xs _; cases xs <;> simp [runWithCopies]
  | cons c cs ih =>
    intro states xs h
    cases xs with
    | nil => simp [runWithCopies]
    | cons x xs =>
      simp only [runWithCopies, List.length_cons, List.take_succ_cons, List.map_cons]
      rw [h c]
      congr 1
      apply ih
      intro i
      by_cases hi : i = c
      · simp [hi, hf init x]
      · simp [hi, h i]

/-- [algorithms.requirements]/9: a counting function object: returns the
number of earlier calls made on the same copy. -/
def countingFn : StatefulFn Nat Unit Nat := ⟨fun s _ => (s, s + 1)⟩

-- When object identity matters, the outcome depends on the copies made: one
-- object used throughout, versus a fresh copy for each call.
#guard countingFn.runWithCopies (fun _ => 0) [0, 0, 0] [(), (), ()] == [0, 1, 2]
#guard countingFn.runWithCopies (fun _ => 0) [0, 1, 2] [(), (), ()] == [0, 0, 0]

/-! ## [algorithms.requirements]/10 -/

/-- [algorithms.requirements]/10: the possible results of using an expression
such as `*first == value`, given in an algorithm's description as a condition,
in a boolean context. -/
inductive ConditionResult where
  /-- Evaluates to `true` or `false`. -/
  | value (b : Bool)
  /-- Not convertible to `bool` in a boolean context. -/
  | notBoolean
  deriving Repr, DecidableEq

/-- [algorithms.requirements]/10: the expression shall evaluate to either
`true` or `false` in boolean contexts. -/
def ConditionResult.meetsRequirement : ConditionResult → Bool
  | .value _ => true
  | .notBoolean => false

/-- [algorithms.requirements]/10: the condition `*first == value` for an
element type whose `==` yields `eq x v`, viewed in a boolean context through an
optional conversion of the result type to `bool`. -/
def equalityCondition {T R : Type} (eq : T → T → R) (toBool : Option (R → Bool)) (x v : T) :
    ConditionResult :=
  match toBool with
  | some f => .value (f (eq x v))
  | none => .notBoolean

/-- [algorithms.requirements]/10: the requirement holds for an `==` exactly
when its result is usable in a boolean context. -/
theorem equalityCondition_meets {T R : Type} (eq : T → T → R) (toBool : Option (R → Bool))
    (x v : T) : (equalityCondition eq toBool x v).meetsRequirement = toBool.isSome := by
  cases toBool <;> rfl

/-! ## [algorithms.requirements]/15 -/

/-- [algorithms.requirements]/15: the well-formedness and behavior of a call
to an algorithm with an explicitly-specified template argument list is
unspecified, except where explicitly stated otherwise. Returns the class of
the call's well-formedness and behavior. -/
def explicitTemplateArgumentsBehavior (hasExplicitTemplateArguments statedOtherwise : Bool) :
    BehaviorClass :=
  if hasExplicitTemplateArguments && !statedOtherwise then .unspecified else .defined

/-- [algorithms.requirements]/15: a call without an explicit template argument
list is never made unspecified by this rule. -/
theorem explicitTemplateArguments_absent (s : Bool) :
    explicitTemplateArgumentsBehavior false s = .defined := rfl

/-- [algorithms.requirements]/15: a portable call (one whose well-formedness
and behavior are not unspecified under this paragraph) either has no explicit
template argument list or relies on an explicit statement. -/
theorem explicitTemplateArguments_defined_iff (e s : Bool) :
    explicitTemplateArgumentsBehavior e s = .defined ↔ e = false ∨ s = true := by
  cases e <;> cases s <;> simp [explicitTemplateArgumentsBehavior]

end CppStd.Algorithms.Part01

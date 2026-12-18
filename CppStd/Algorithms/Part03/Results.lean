import CppStd.Algorithms.Part03.Common

/-!
# [algorithms.results] Algorithm result types
-/

namespace CppStd.Algorithms.Part03

/-- A heterogeneous tuple: one value per element of a list of types. -/
inductive HTuple : List (Type u) → Type (u+1) where
  | nil : HTuple []
  | cons (x : α) (xs : HTuple l) : HTuple (α :: l)

/-- The `k`-th component of a heterogeneous tuple. -/
def HTuple.get : (l : List (Type u)) → HTuple l → (k : Nat) → (h : k < l.length) → l[k]'h
  | _, .nil, _, h => absurd h (by simp)
  | _ :: _, .cons x _, 0, _ => x
  | _ :: _, .cons _ xs, k + 1, h => HTuple.get _ xs k (by simpa using h)

/-- A list of componentwise functions between two tuples of types; the
witnesses of the `convertible_to` constraints of the converting operators. -/
inductive HMap : List (Type u) → List (Type v) → Type (max u v + 1) where
  | nil : HMap [] []
  | cons (f : α → β) (fs : HMap l₁ l₂) : HMap (α :: l₁) (β :: l₂)

/-- The `k`-th function of an `HMap`. -/
def HMap.get : HMap l₁ l₂ → HTuple l₁ → (k : Nat) → (h : k < l₂.length) → l₂[k]'h
  | .nil, _, _, h => absurd h (by simp)
  | .cons f _, .cons x _, 0, _ => f x
  | .cons _ fs, .cons _ xs, k + 1, h => HMap.get fs xs k (by simpa using h)

/-- Apply the functions componentwise. -/
def HMap.apply : HMap l₁ l₂ → HTuple l₁ → HTuple l₂
  | .nil, .nil => .nil
  | .cons f fs, .cons x xs => .cons (f x) (HMap.apply fs xs)

theorem HMap.length (fs : HMap l₁ l₂) : l₁.length = l₂.length := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Componentwise application converts each component with its own function. -/
theorem HTuple.get_apply (fs : HMap l₁ l₂) (v : HTuple l₁) (k : Nat) (h : k < l₂.length) :
    HTuple.get _ (HMap.apply fs v) k h = HMap.get fs v k h := by
  induction fs generalizing k with
  | nil => cases v; contradiction
  | cons f fs ih =>
    cases v with | cons x xs =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [HMap.apply, HMap.get, HTuple.get]
      exact ih xs k (by simpa using h)

/-! ## The nine class templates -/

/-- Which of the two converting operators of [algorithms.results]/1. -/
inductive ConvKind where
  /-- `operator R<P2...>() const &`: converts the members as `const` lvalues. -/
  | constLvalue
  /-- `operator R<P2...>() &&`: converts the members as rvalues (`std::move`). -/
  | rvalue
  deriving Repr, DecidableEq, Inhabited

/-- `convertible_to<From, To>` ([concept.convertible]), as a parameter; the
source is the member type qualified as for the operator's kind. -/
structure Convertible where
  /-- `ConvertibleTo<Source, To>` where `Source` is the member type read as
  a `const` lvalue (`constLvalue`) or as an rvalue (`rvalue`). -/
  convertibleTo : ConvKind → Type → Type → Prop
  /-- `convertible_to<const T&, T>` and `convertible_to<T, T>` both hold
  (identity conversions). -/
  refl (r : ConvKind) (T : Type) : convertibleTo r T T

/-- The type of a data member: a template parameter, or `bool`. -/
inductive MemberType where
  /-- The template parameter with this index. -/
  | param (k : Nat)
  /-- `bool`. -/
  | bool
  deriving Repr, DecidableEq

/-- A data member of a result template. -/
structure Member where
  /-- The member's name. -/
  name : String
  /-- The member's type. -/
  type : MemberType
  deriving Repr, DecidableEq

/-- A class template of [algorithms.results]: `template<class P...> struct R { M...; }`. -/
structure ResultTemplate where
  name : String
  /-- Template parameter names. -/
  params : List String
  /-- Data members, in declaration order. -/
  members : List Member
  /-- Base classes: [algorithms.results]/1 specifies none. -/
  bases : List String
  /-- Members other than the data members and the converting operators:
  [algorithms.results]/1 specifies none. -/
  others : List String
  deriving Repr, DecidableEq

/-- Table of the class templates in the code block of [algorithms.results]/1,
in order. -/
def resultTemplates : List ResultTemplate :=
  [{ name := "in_fun_result", params := ["I", "F"],
     members := [{ name := "in", type := .param 0 }, { name := "fun", type := .param 1 }],
     bases := [], others := [] },
   { name := "in_in_result", params := ["I1", "I2"],
     members := [{ name := "in1", type := .param 0 }, { name := "in2", type := .param 1 }],
     bases := [], others := [] },
   { name := "in_out_result", params := ["I", "O"],
     members := [{ name := "in", type := .param 0 }, { name := "out", type := .param 1 }],
     bases := [], others := [] },
   { name := "in_in_out_result", params := ["I1", "I2", "O"],
     members := [{ name := "in1", type := .param 0 }, { name := "in2", type := .param 1 },
                 { name := "out", type := .param 2 }],
     bases := [], others := [] },
   { name := "in_out_out_result", params := ["I", "O1", "O2"],
     members := [{ name := "in", type := .param 0 }, { name := "out1", type := .param 1 },
                 { name := "out2", type := .param 2 }],
     bases := [], others := [] },
   { name := "min_max_result", params := ["T"],
     members := [{ name := "min", type := .param 0 }, { name := "max", type := .param 0 }],
     bases := [], others := [] },
   { name := "in_found_result", params := ["I"],
     members := [{ name := "in", type := .param 0 }, { name := "found", type := .bool }],
     bases := [], others := [] },
   { name := "in_value_result", params := ["I", "T"],
     members := [{ name := "in", type := .param 0 }, { name := "value", type := .param 1 }],
     bases := [], others := [] },
   { name := "out_value_result", params := ["O", "T"],
     members := [{ name := "out", type := .param 0 }, { name := "value", type := .param 1 }],
     bases := [], others := [] }]

namespace ResultTemplate

/-- Every member's type is one of the declared template parameters (or
`bool`), every parameter has one name, and member names are distinct. -/
def WellFormed (t : ResultTemplate) : Prop :=
  t.params.Nodup ∧ (t.members.map Member.name).Nodup ∧
  ∀ m ∈ t.members, match m.type with
    | .param k => k < t.params.length
    | .bool => True

/-- [algorithms.results]/1 for the table: each template has no base classes
and no members other than those specified, and is well-formed. -/
theorem resultTemplates_spec :
    ∀ t ∈ resultTemplates, t.WellFormed ∧ t.bases = [] ∧ t.others = [] := by
  intro t ht
  simp only [resultTemplates, List.mem_cons, List.not_mem_nil, or_false] at ht
  repeat' rcases ht with rfl | ht
  all_goals simp [WellFormed]
  all_goals trivial

/-- The nine names of the code block, in order. -/
theorem resultTemplates_names :
    resultTemplates.map ResultTemplate.name =
      ["in_fun_result", "in_in_result", "in_out_result", "in_in_out_result", "in_out_out_result",
       "min_max_result", "in_found_result", "in_value_result", "out_value_result"] := rfl

/-- The data members whose type is a template parameter, in order. -/
def paramMembers (t : ResultTemplate) : List Member :=
  (t.members.filter fun m => match m.type with | .param _ => true | .bool => false)

/-- The `bool` data members, in order. -/
def boolMembers (t : ResultTemplate) : List Member :=
  (t.members.filter fun m => match m.type with | .param _ => false | .bool => true)

/-- A specialization `t<Args...>` of a template: one argument per template
parameter, with a value for each parameter-typed member and each `bool`
member. -/
structure Specialization (t : ResultTemplate) where
  /-- The template arguments, in order. -/
  args : List Type
  args_length : args.length = t.params.length
  /-- One value per template argument: the values of the parameter-typed
  members (`min` and `max` of `min_max_result` share one). -/
  value : HTuple args
  /-- The values of the `bool` members. -/
  bools : List Bool
  bools_length : bools.length = t.boolMembers.length

/-- The value of the member of `s` whose type is the parameter number `k`
(that is, of every member `m` with `m.type = .param k`). -/
def Specialization.paramMember (s : Specialization t) (k : Nat) (h : k < s.args.length) : s.args[k]'h :=
  HTuple.get _ s.value k h

/-- The value of the `i`-th `bool` member of `s`. -/
def Specialization.boolMember (s : Specialization t) (i : Nat) : i < t.boolMembers.length → Bool :=
  fun h => s.bools[i]'(by rw [s.bools_length]; exact h)

/-- The constraint of a converting operator `operator R<Args2...>()` of kind
`r` ([algorithms.results]/1, the requires-clauses): for every template
parameter, `Args2[k]` is convertible from the corresponding argument as read
by the operator (`const X&` for the `const &` operator, `X` for the `&&`
operator). -/
def conversionConstraint (C : Convertible) (r : ConvKind) (args args2 : List Type) : Prop :=
  match args, args2 with
  | [], [] => True
  | a :: as, b :: bs => C.convertibleTo r a b ∧ conversionConstraint C r as bs
  | _, _ => False

theorem conversionConstraint_refl (C : Convertible) (r : ConvKind) (args : List Type) :
    conversionConstraint C r args args := by
  induction args with
  | nil => exact True.intro
  | cons a as ih => exact ⟨C.refl r a, ih⟩

/-- Effects of the converting operators ([algorithms.results]/1): the result
`{in, fun, ...}` has each parameter-typed member converted to the
corresponding argument type of the target and each `bool` member copied. `fs`
is the tuple of conversions witnessing the requires-clause. -/
def Specialization.convert (s : Specialization t) (args2 : List Type) (fs : HMap s.args args2) :
    Specialization t where
  args := args2
  args_length := by rw [← HMap.length fs, s.args_length]
  value := HMap.apply fs s.value
  bools := s.bools
  bools_length := s.bools_length

/-- Each parameter-typed member of the converted result is the converted member. -/
theorem Specialization.convert_paramMember (s : Specialization t) (args2 : List Type)
    (fs : HMap s.args args2) (k : Nat) (h : k < args2.length) :
    (s.convert args2 fs).paramMember k h = fs.get s.value k h :=
  HTuple.get_apply fs s.value k _

/-- Each `bool` member is copied unchanged. -/
theorem Specialization.convert_boolMember (s : Specialization t) (args2 : List Type)
    (fs : HMap s.args args2) (i : Nat) (h : i < t.boolMembers.length) :
    (s.convert args2 fs).boolMember i h = s.boolMember i h := rfl

end ResultTemplate

/-! ## The aliases used by this unit's algorithms -/

/-- `ranges::for_each_result<I, F>` is `in_fun_result<I, F>` ([alg.foreach]). -/
def for_each_result : ResultTemplate := resultTemplates[0]
/-- `ranges::for_each_n_result<I, F>` is `in_fun_result<I, F>` ([alg.foreach]). -/
def for_each_n_result : ResultTemplate := resultTemplates[0]
/-- `ranges::mismatch_result<I1, I2>` is `in_in_result<I1, I2>` ([alg.mismatch]). -/
def mismatch_result : ResultTemplate := resultTemplates[1]
/-- `ranges::fold_left_with_iter_result<I, U>` is `in_value_result<I, U>` ([alg.fold]). -/
def fold_left_with_iter_result : ResultTemplate := resultTemplates[7]
/-- `ranges::fold_left_first_with_iter_result<I, optional<U>>` is
`in_value_result<I, optional<U>>` ([alg.fold]). -/
def fold_left_first_with_iter_result : ResultTemplate := resultTemplates[7]

/-- The aliases of this unit denote the templates of the code block. -/
theorem aliases_spec :
    for_each_result.name = "in_fun_result" ∧ for_each_n_result.name = "in_fun_result" ∧
    mismatch_result.name = "in_in_result" ∧ fold_left_with_iter_result.name = "in_value_result" ∧
    fold_left_first_with_iter_result.name = "in_value_result" := by decide

/-- `in_fun_result<Nat, String>{3, "f"}`. -/
def inFunExample : ResultTemplate.Specialization resultTemplates[0] where
  args := [Nat, String]
  args_length := rfl
  value := .cons 3 (.cons "f" .nil)
  bools := []
  bools_length := rfl

/-- `in` of the example. -/
def inFunExampleIn : Nat :=
  inFunExample.paramMember 0 (by decide)

/-- `fun` of the example. -/
def inFunExampleFun : String :=
  inFunExample.paramMember 1 (by decide)

#guard inFunExampleIn = 3
#guard inFunExampleFun = "f"
-- The converting operator with identity conversions returns `{in, fun}`.
def inFunConverted :=
  inFunExample.convert [Nat, String] (.cons id (.cons id .nil))

example : (3 : Nat) = HTuple.get _ inFunConverted.value 0 (by decide) := rfl
example : ("f" : String) = HTuple.get _ inFunConverted.value 1 (by decide) := rfl

/-- The identity conversions satisfy the requires-clause of both operators
(the `convertible_to<const T&, T>` and `convertible_to<T, T>` identity
conversions). -/
example (C : Convertible) (r : ConvKind) :
    ResultTemplate.conversionConstraint C r [Nat, String] [Nat, String] :=
  ResultTemplate.conversionConstraint_refl C r _

/-- `in_found_result<I>` has a `bool` member `found` and `min_max_result<T>`
has two members of the same type `T`. -/
example :
    (ResultTemplate.boolMembers resultTemplates[6]).map Member.name = ["found"] ∧
    (resultTemplates[5].members.map Member.type) = [.param 0, .param 0] ∧
    resultTemplates[6].WellFormed := by
  simp [resultTemplates, ResultTemplate.boolMembers, ResultTemplate.WellFormed]

end CppStd.Algorithms.Part03

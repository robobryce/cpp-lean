import CppStd.Core

/-!
# Deduction guides for the container adaptors

The synopses of [queue.defn], [stack.defn] and [priqueue.overview] end with
deduction guides (`queue(Container) -> queue<...>`). A guide is a pattern on
the argument types together with an expression for each template argument of
the class. The type-level functions the expressions use (`Container::value_type`,
`iter-value-type`, `ranges::range_value_t`, `alloc-rebind`, and the class
templates `deque`, `vector`, `less`) are owned by other subclauses and are
parameters of this unit (a `TypeEnv`).
-/

namespace CppStd.Containers.Part08

-- Structural equality of possibly cv-qualified types (used to compare
-- deduced template arguments).
mutual
def beqQualType : QualType → QualType → Bool
    | .mk c₁ t₁, .mk c₂ t₂ => c₁ == c₂ && beqCppType t₁ t₂
  def beqCppType : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer a, .pointer b => beqQualType a b
    | .reference k₁ a, .reference k₂ b => k₁ == k₂ && beqQualType a b
    | .array a n₁, .array b n₂ => n₁ == n₂ && beqQualType a b
    | .function r₁ p₁ v₁ c₁ q₁ n₁, .function r₂ p₂ v₂ c₂ q₂ n₂ =>
        v₁ == v₂ && c₁ == c₂ && q₁ == q₂ && n₁ == n₂ && beqQualType r₁ r₂ &&
          beqQualTypes p₁ p₂
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c₁ m₁, .memberPointer c₂ m₂ => c₁ == c₂ && beqQualType m₁ m₂
    | _, _ => false
  def beqQualTypes : List QualType → List QualType → Bool
    | [], [] => true
    | a :: as, b :: bs => beqQualType a b && beqQualTypes as bs
    | _, _ => false
end

instance : BEq QualType := ⟨beqQualType⟩
instance : BEq CppType := ⟨beqCppType⟩

/-- Type-level facts about the argument types of a deduction guide that the
guide's pattern and result expression may use. -/
structure TypeEnv where
  /-- `A::value_type` for the i-th argument type, if it has one. -/
  valueType : Nat → Option CppType
  /-- `iter-value-type<InputIterator>` ([iterator.concept.input]). -/
  iterValueType : Nat → Option CppType
  /-- `ranges::range_value_t<R>` ([range.iterators]). -/
  rangeValueT : Nat → Option CppType
  /-- `alloc-rebind<Allocator, T>` ([allocator.syn] exposition-only alias). -/
  allocRebind : CppType → CppType → Option CppType
  /-- Whether a type is an allocator ([allocator.traits]). -/
  isAllocator : CppType → Bool
  /-- Whether a type is a class type. -/
  isClass : CppType → Bool
  /-- Whether a type is the exposition-only tag named `from_range_t`,
  `sorted_unique_t`, etc. -/
  isTag : String → CppType → Bool
  /-- `Name<Args...>` for a library class template (`deque`, `vector`, `less`). -/
  applyTemplate : String → List CppType → Option CppType

/-- An expression for one template argument of a guide's result. -/
inductive TArgExpr where
  /-- The argument type itself. -/
  | arg (i : Nat)
  /-- `A_i::value_type`. -/
  | valueType (i : Nat)
  /-- `iter-value-type<A_i>`. -/
  | iterValueType (i : Nat)
  /-- `ranges::range_value_t<A_i>`. -/
  | rangeValueT (i : Nat)
  /-- `alloc-rebind<A_j, E>`. -/
  | allocRebind (j : Nat) (e : TArgExpr)
  /-- `Name<E...>`. -/
  | app (name : String) (args : List TArgExpr)
  deriving Repr, Inhabited

/-- The value of a template-argument expression; `none` if a needed member
type does not exist. -/
def TArgExpr.eval (env : TypeEnv) (args : List CppType) : TArgExpr → Option CppType
  | .arg i => args[i]?
  | .valueType i => env.valueType i
  | .iterValueType i => env.iterValueType i
  | .rangeValueT i => env.rangeValueT i
  | .allocRebind j e => do let a ← args[j]?; let t ← eval env args e; env.allocRebind a t
  | .app name es => do let ts ← es.mapM (eval env args); env.applyTemplate name ts

/-- A pattern on one argument type of a deduction guide. -/
inductive Pattern where
  /-- Any type. -/
  | any
  /-- A class with a `value_type` member (a container). -/
  | container
  /-- An input iterator: `iter-value-type` is defined. -/
  | inputIterator
  /-- An input range: `ranges::range_value_t` is defined. -/
  | inputRange
  /-- An allocator. -/
  | allocator
  /-- An exposition-only tag type such as `from_range_t`. -/
  | tag (name : String)
  deriving Repr, Inhabited

/-- A deduction guide `Name(Patterns...) -> Name<Result...>`. -/
structure Guide where
  patterns : List Pattern
  result : List TArgExpr
  deriving Repr, Inhabited

/-- Whether the i-th argument type satisfies a pattern. -/
def Pattern.matches (env : TypeEnv) (args : List CppType) (i : Nat) : Pattern → Bool
  | .any => true
  | .container => env.isClass (args.getD i default) && (env.valueType i).isSome
  | .inputIterator => (env.iterValueType i).isSome
  | .inputRange => (env.rangeValueT i).isSome
  | .allocator => env.isAllocator (args.getD i default)
  | .tag n => env.isTag n (args.getD i default)

/-- Whether the argument list matches a guide's pattern: same arity and
each argument satisfies its pattern. -/
def Guide.matches (env : TypeEnv) (args : List CppType) (g : Guide) : Bool :=
  args.length == g.patterns.length &&
    g.patterns.zipIdx.all fun x => x.1.matches env args x.2

/-- Template-argument deduction for one guide ([temp.deduct.call],
[temp.deduct.class.template]): `some` the template arguments if the argument
types match the pattern and every expression is evaluable, else `none`. -/
def Guide.deduce (env : TypeEnv) (args : List CppType) (g : Guide) : Option (List CppType) :=
  if Guide.matches env args g then g.result.mapM (TArgExpr.eval env args) else none

/-- A guide never deduces for an argument list of the wrong arity. -/
theorem Guide.deduce_arity (env : TypeEnv) (args : List CppType) (g : Guide)
    (h : args.length ≠ g.patterns.length) : g.deduce env args = none := by
  simp [deduce, Guide.matches, h]

/-- A guide never deduces when an argument does not satisfy its pattern. -/
theorem Guide.deduce_no_match (env : TypeEnv) (args : List CppType) (g : Guide)
    (h : g.matches env args = false) : g.deduce env args = none := by
  simp [deduce, h]

/-- Deduction by a list of guides ([over.match.class.object]): the first
guide whose pattern matches. -/
def deduceFirst (env : TypeEnv) (args : List CppType) : List Guide → Option (List CppType)
  | [] => none
  | g :: gs => match g.deduce env args with
    | some r => some r
    | none => deduceFirst env args gs

/-- A test environment: the i-th argument's derived types are given by lookup
tables (`valueTypes[i]?`); the allocator is the class with id 42, every tag
is the class with id 1, `alloc-rebind` yields the class with id 7 and
`Name<Args...>` a class whose id encodes the name and the number of arguments. -/
def testEnv (valueTypes iterTypes rangeTypes : List (Option CppType)) : TypeEnv where
  valueType := fun i => (valueTypes[i]?).join
  iterValueType := fun i => (iterTypes[i]?).join
  rangeValueT := fun i => (rangeTypes[i]?).join
  allocRebind := fun _ _ => some (.class_ ⟨7⟩)
  isAllocator := fun t => match t with | .class_ ⟨42⟩ => true | _ => false
  isClass := CppType.isClass
  isTag := fun _ t => match t with | .class_ ⟨1⟩ => true | _ => false
  applyTemplate := fun name ts => some (.class_ ⟨name.length + ts.length⟩)

end CppStd.Containers.Part08

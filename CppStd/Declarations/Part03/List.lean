import CppStd.Declarations.Part03.Narrow
import CppStd.Declarations.Part03.Aggr

/-!
# List-initialization ([dcl.init.list])

`T{}`, `T{a, b}` and `= {a, b}` initialize an object of type `T` by
list-initialization. The dispatch of [dcl.init.list]/3 is computed on the
`InitType` of the destination, the constructor table of the class and the
braced-init-list; narrowing conversions ([dcl.init.list]/7) come from `Narrow`.
-/

namespace CppStd.Declarations.Part03

/-- [dcl.init.list]/1: list-initialization is direct-list-initialization when
the initializer is a braced-init-list in a direct-initialization context,
otherwise copy-list-initialization. -/
inductive ListInitKind where
  /-- `T t{a, b}` / `T{a, b}` / `new T{a, b}` -/
  | directList
  /-- `T t = {a, b}` / `f({a, b})` / `return {a, b}` -/
  | copyList
  deriving Repr, BEq, DecidableEq

/-- The context's kind of list-initialization. -/
def InitContext.listInitKind (ctx : InitContext) : ListInitKind :=
  match ctx.initKind with
  | .direct => .directList
  | .copy => .copyList

/-- The constructors of class type `T`. -/
def InitType.ctors (tbl : ClassTable) (T : InitType) : List CtorDesc :=
  match T.classId? with
  | some i => (tbl i).ctors
  | none => []

/-- The expressions of the initializer-list ([dcl.init.list]/4): the
initializer-clauses of the braced-init-list, in order. -/
def BracedInitList.initListElems (b : BracedInitList) : List Expr := b.exprs

/-- Whether a braced-init-list consists of designated-initializer-clauses
only ([dcl.init.aggr]/1). -/
def BracedInitList.isAllDesignated : BracedInitList → Bool
  | .designated _ => true
  | .empty => true
  | _ => false

/-! ## Phases of overload resolution ([over.match.list]) -/

/-- The first phase of [over.match.list]: the initializer-list constructors of
`T` that are viable for a single argument of type `std::initializer_list<E>`. -/
def InitType.phase1Ctors (tbl : ClassTable) (T : InitType) : List CtorDesc :=
  (T.ctors tbl).filter fun c => c.isInitListCtor && c.isViableFor 1

/-- The second phase of [over.match.list]: all other constructors of `T` that
are viable for the argument list consisting of the elements of the
initializer-list. -/
def InitType.phase2Ctors (tbl : ClassTable) (T : InitType) (b : BracedInitList) : List CtorDesc :=
  if b.isAllDesignated then []
  else (T.ctors tbl).filter fun c => !c.isInitListCtor && c.isViableFor b.initListElems.length

/-- The result of the dispatch of [dcl.init.list]/3. -/
inductive ListInitStep where
  /-- [dcl.init.list]/3: `T` is an aggregate: aggregate initialization
  ([dcl.init.aggr]) of `T` with the braced-init-list; `ok` is false when
  the initialization is ill-formed. -/
  | aggregate (T : InitType) (ok : Bool)
  /-- [dcl.init.list]/3: `T` has an initializer-list constructor and overload
  resolution selects `c` ([over.match.list], first phase). -/
  | initListCtor (c : CtorDesc) (elems : List Expr)
  /-- Overload resolution over `cs` ([over.match.list], second phase). -/
  | ctorOverload (cs : List CtorDesc) (elems : List Expr)
  /-- [dcl.init.list]/6: a single clause of type `T` or derived from `T`
  copy-initializes (or, for a scalar or reference `T`, the single element
  initializes the object, [dcl.init.list]/3 last bullet); `direct` is false
  for copy-list-initialization, in which case an explicit constructor is not
  considered. -/
  | copyClause (T : InitType) (e : Expr) (direct : Bool)
  /-- [dcl.init.list]/3: `T` is a class type with a default constructor and the
  initializer list is empty ([dcl.init]/8: value-initialization). -/
  | valueInit (T : InitType)
  /-- Ill-formed; `msg` says why. -/
  | illFormed (msg : String)
  deriving Repr, BEq

/-- [dcl.init.list]/3: the step chosen for list-initialization of an object
of type `T` whose initializer is the braced-init-list `b`. -/
abbrev listInitStep (tbl : ClassTable) (conv : Conversions) (kind : ListInitKind) (T : InitType)
    (b : BracedInitList) : ListInitStep :=
  if T.isAggregate tbl then
    match aggrInit tbl conv T b with
    | .ok _ => .aggregate T true
    | .error _ => .aggregate T false
  else match T.classId? with
  | none =>
      -- [dcl.init.list]/3: a non-class, non-array type `T` with a single clause is
      -- initialized from it ([dcl.init.list]/3 last bullet).
      if b.initListElems.length == 1 then .copyClause T b.initListElems.head! (kind == .directList)
      else .illFormed "too many initializers"
  | some i =>
      let phase1 := T.phase1Ctors tbl
      if !phase1.isEmpty then
        -- The elements are passed as a single argument; if a narrowing
        -- conversion ([dcl.init.list]/7) is needed, the program is ill-formed.
        .initListCtor phase1.head! b.initListElems
      else
        -- Otherwise, if the initializer list is `{}` and `T` has a default
        -- constructor, the object is value-initialized ([dcl.init]/8).
        if b == .empty && (T.ctors tbl).any (·.takesEmptyArgs) then .valueInit T
        else
        let phase2 := T.phase2Ctors tbl b
        match b.initListElems with
        | [e] =>
            if e.ty.ty.isClass && conv.sameOrDerived (InitType.ofClassOrScalar e.ty) T then
              .copyClause T e (kind == .directList)
            else if !phase2.isEmpty then .ctorOverload phase2 [e]
            else .illFormed "no viable constructor"
        | _ =>
            if !phase2.isEmpty then .ctorOverload phase2 b.initListElems
            else .illFormed "no viable constructor"

/-! ## Order of evaluation and the backing array ([dcl.init.list]/4–5) -/

/-- [dcl.init.list]/4: the initializer-clauses are evaluated in the order in
which they appear in the braced-init-list; with fewer clauses than
parameters, the default arguments (`defaults`, in parameter order) are
appended, all as part of the initialization. -/
def ListInitStep.argumentOrder (defaults : List (Option Expr)) : ListInitStep → List Expr
  | .initListCtor _ elems => elems ++ (defaults.drop elems.length).filterMap id
  | .ctorOverload _ elems => elems ++ (defaults.drop elems.length).filterMap id
  | .copyClause _ e _ => [e]
  | _ => []

/-- The backing array of a `std::initializer_list<E>` ([initializer.list.syn]):
an array of `n` elements of type `E`, initialized from the elements. -/
structure BackingArray where
  /-- The element type `E`. -/
  elem : InitType
  /-- The elements. -/
  elems : List Expr
  deriving Repr, BEq

/-- [dcl.init.list]/5: the lifetime of the backing array. -/
inductive BackingArrayLifetime where
  /-- A temporary array associated with the full-expression of its use. -/
  | fullExpression
  /-- The lifetime of the array object: initialized like any other object. -/
  | variable
  /-- Ill-formed: the array is bound to a reference member in a
  constructor's `ctor-initializer`, where it does not live long enough. -/
  | illFormed
  deriving Repr, BEq, DecidableEq

/-- [dcl.init.list]/5: an `initializer-list-construction` in a
`mem-initializer` that binds a reference member produces a dangling array. -/
def BackingArray.lifetime (isReferenceMember : Bool) (inMemInitializer : Bool) (isVariable : Bool) :
    BackingArrayLifetime :=
  if inMemInitializer && isReferenceMember then .illFormed
  else if isVariable then .variable else .fullExpression

/-- The `initializer_list<E>` formed from a braced-init-list. -/
def backingArray (E : InitType) (b : BracedInitList) : BackingArray :=
  ⟨E, b.initListElems⟩

/-! ## Checks on the examples -/

namespace ListInitExamples

/-- `std::initializer_list<T>` for a class-type element. -/
def dInitListDouble : ClassDesc :=
  { name := "initializer_list<double>", ctors :=
      [{ id := 0, params := [{ ty := ptrT (constT doubleT) }, { ty := ptrT (constT doubleT) }] }] }

/-- `struct S { S(std::initializer_list<double>); S(int); S(); S(const S&); S(S&&); };` -/
def dS : ClassDesc :=
  { name := "S", ctors :=
      [ { id := 0, params := [{ ty := initListT }] },
        { id := 1, params := [{ ty := intT }] },
        { id := 2 },
        { id := 3, params := [{ ty := constT (lrefT (classT 2)) }] },
        { id := 4, params := [{ ty := rrefT (classT 2) }] } ] }

/-- `template<class T> struct C { C(T); };` for `T = std::initializer_list<int>`. -/
def dC : ClassDesc := { name := "C", ctors := [{ id := 0, params := [{ ty := initListT }] }] }

/-- `struct A { A(std::initializer_list<int>); };`. -/
def dA : ClassDesc := { name := "A", ctors := [{ id := 0, params := [{ ty := initListT }] }] }

/-- `struct X { template<class T> X(T); };`. -/
def dX : ClassDesc := { name := "X", ctors := [{ id := 0, params := [{ ty := initListT }] }] }

/-- An empty class, used for identifiers without a descriptor. -/
def dEmpty : ClassDesc := { name := "" }

/-- `struct Y { Y(const int&); Y(int&&); };`. -/
def dY : ClassDesc :=
  { name := "Y", ctors := [ { id := 0, params := [{ ty := constT (lrefT intT) }] },
                            { id := 1, params := [{ ty := rrefT intT }] } ] }

/-- `struct Z { Z(); };`: a non-aggregate with a default constructor. -/
def dZ : ClassDesc := { name := "Z", ctors := [{ id := 0 }] }

def tbl : ClassTable := fun i =>
  match i.id with
  | 1 => dInitListDouble
  | 2 => dS
  | 3 => dC
  | 4 => dA
  | 5 => dX
  | 6 => dY
  | 7 => dZ
  | _ => dEmpty

/-- `S`, `C`, `A`, `X`, `Y` as destination types. -/
def ST : InitType := tbl.cls (cid 2)
def CT : InitType := tbl.cls (cid 3)
def AT : InitType := tbl.cls (cid 4)
def YT : InitType := tbl.cls (cid 6)
def ZT : InitType := tbl.cls (cid 7)

-- The initializer-list constructor of `S` is the one selected by `{1, 2, 3}`.
#guard ((ST).phase1Ctors tbl |>.map (·.id)) == [0]
#guard ((ST).phase2Ctors tbl (.list [.expr (.lit intT 1)]) |>.map (·.id)) == [1, 3, 4]
-- `S{1}`: `S(int)` is viable in the second phase but the first phase applies.
#guard listInitStep tbl simpleConversions .directList (ST) (.list [.expr (.lit intT 1)])
  == .initListCtor ({ id := 0, params := [{ ty := initListT }] } : CtorDesc) [.lit intT 1]
-- The initializer-list is `1`; the output of the example is `12`, not `21`.
-- Parameters: `(std::initializer_list<int> l, int m = 2)`: the clause `1` then the
-- default argument `2`.
#guard (ListInitStep.initListCtor ({ id := 0 } : CtorDesc) [.lit intT 1]).argumentOrder [none, some (.lit intT 2)]
  == [.lit intT 1, .lit intT 2]
#guard (ListInitStep.initListCtor ({ id := 0 } : CtorDesc) [.lit intT 1]).argumentOrder [] == [.lit intT 1]
-- `S<int> s{1}` with `C(T)` a template constructor whose first parameter is
-- an `initializer_list<int>`: it is an initializer-list constructor.
#guard ({ id := 0, params := [{ ty := initListT }] } : CtorDesc).isInitListCtor == true
-- `template <typename T> C(T)` is not an initializer-list constructor: its
-- first parameter is a template parameter, not `initializer_list<E>`.
#guard ({ id := 0, params := [{ ty := classT 99 }] } : CtorDesc).isInitListCtor == false
#guard ({ id := 0, params := [{ ty := constT (lrefT (initListT)) }] } : CtorDesc).isInitListCtor == true
#guard ({ id := 0, params := [{ ty := initListT }, { ty := intT }] } : CtorDesc).isInitListCtor == false
#guard listInitStep tbl simpleConversions .directList (CT) (.list [.expr (.lit intT 1)])
  == .initListCtor ({ id := 0, params := [{ ty := initListT }] } : CtorDesc) [.lit intT 1]

-- `S s1 = {1};` is copy-list-initialization: same step, with `explicit`
-- constructors not considered.
#guard listInitStep tbl simpleConversions .copyList (ST) (.list [.expr (.lit intT 1)])
  matches .initListCtor _ _

-- `A a = {1, 2, 3};`: the initializer-list constructor is used, narrowing to `int`
-- is not required for `1`, `2`, `3`.
#guard listInitStep tbl simpleConversions .copyList (AT) (.list [.expr (.lit intT 1), .expr (.lit intT 2), .expr (.lit intT 3)])
  matches .initListCtor _ _
-- `A a = {1.0, 2.0, 3.0}`: narrowing `double` → `int`: error (checked below
-- with `isNarrowing`).

/-- Does an element of a braced-init-list narrow when converted to `E`? -/
def narrowsTo (E : InitType) (b : BracedInitList) : Bool :=
  b.initListElems.any fun e => isNarrowing narrowCtx e E

#guard narrowsTo (.scalar intT) (.list [.expr (.lit doubleT 1), .expr (.lit doubleT 2)]) == true
#guard narrowsTo (.scalar intT) (.list [.expr (.lit intT 1), .expr (.lit intT 2)]) == false

-- A single clause of the same class type: [dcl.init.list]/6.
#guard listInitStep tbl simpleConversions .copyList YT
    (.list [.expr (.var "y2" (classT 6) .lvalue 0)])
  == .copyClause YT (.var "y2" (classT 6) .lvalue 0) false

-- A single clause of a different type goes through overload resolution.
#guard listInitStep tbl simpleConversions .directList (YT) (.list [.expr (.var "i" intT .lvalue 0)])
  matches .ctorOverload _ _

-- `Y y = {1};` with a `const int&` constructor: copy-list-initialization of a
-- non-aggregate with no initializer-list constructor.
#guard (YT).phase1Ctors tbl == []
#guard ((YT).phase2Ctors tbl (.list [.expr (.lit intT 1)])).length == 2

-- Designated-initializer-clauses on a non-aggregate: no second phase.
#guard (ST).phase2Ctors tbl (.designated [{ name := "x", init := .expr (.lit intT 1) }]) == []
#guard listInitStep tbl simpleConversions .copyList YT (.designated [{ name := "x", init := .expr (.lit intT 1) }])
  == .illFormed "no viable constructor"

-- `S s = {}` and `S{}`: the initializer-list constructor is called with an empty
-- list (the first phase applies before the `{}` case of [dcl.init.list]/3).
#guard listInitStep tbl simpleConversions .directList ST .empty matches .initListCtor _ []
-- `Z{}`: a non-aggregate class type with a default constructor and an empty
-- initializer list is value-initialized ([dcl.init]/8).
#guard listInitStep tbl simpleConversions .directList ZT .empty == .valueInit ZT
-- `Y{}`: `Y` has no default constructor and no initializer-list constructor: error.
#guard listInitStep tbl simpleConversions .directList YT .empty == .illFormed "no viable constructor"

-- `A a = {1, 2, 3};` (an aggregate with `initializer_list<int>` member, as in the
-- example of [dcl.init.list]/5): its backing array bound to a reference member.
#guard backingArray (.scalar intT) (.list [.expr (.lit intT 1), .expr (.lit intT 2)]) == ⟨.scalar intT, [.lit intT 1, .lit intT 2]⟩
#guard BackingArray.lifetime true true false == .illFormed
#guard BackingArray.lifetime true false false == .fullExpression
#guard BackingArray.lifetime false true false == .fullExpression
#guard BackingArray.lifetime false false true == .variable
#guard BackingArray.lifetime true false true == .variable

end ListInitExamples

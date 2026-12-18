import CppStd.Declarations.Part03.Aggr

/-!
# Checks of aggregate initialization on the examples of [dcl.init.aggr]
-/

namespace CppStd.Declarations.Part03

/-- A non-static data member `name` of type `t`, with optional default
member initializer. -/
def mem (name : String) (t : InitType) (dmi : Option InitClause := none) : SubDesc :=
  { name := name, ty := t, dmi := dmi }

/-- A direct base class subobject. -/
def base (t : InitType) : SubDesc := { ty := t, isBase := true }

/-- The class type of the class `i` with description `d`. -/
def descType (i : Nat) (d : ClassDesc) : InitType := .class_ CV.none (cid i) (d.subs.map (·.ty))

/-- A user-declared constructor with `n` parameters of type `int`. -/
def ctor (id n : Nat) : CtorDesc := { id := id, params := List.replicate n { ty := intT } }

/-- `union { int a2; char a3; }` -/
def dAnon : ClassDesc :=
  { name := "", isUnion := true, subs := [mem "a2" (.scalar intT), mem "a3" (.scalar charT)] }

/-- `struct A { int a1; union { int a2; char a3; } };` ([dcl.init.aggr]/3) -/
def dA : ClassDesc :=
  { name := "A", subs := [mem "a1" (.scalar intT), { ty := descType 10 dAnon, isAnonymousUnion := true }] }

/-- `union { double b2; }` -/
def dAnon2 : ClassDesc := { name := "", isUnion := true, subs := [mem "b2" (.scalar doubleT)] }

/-- `struct B : A { int b1; union { double b2; } };` -/
def dB : ClassDesc :=
  { name := "B", subs :=
      [base (descType 1 dA), mem "b1" (.scalar intT), { ty := descType 11 dAnon2, isAnonymousUnion := true }] }

/-- Table of these classes. -/
def abTbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 1 => dA
  | 10 => dAnon
  | 11 => dAnon2
  | _ => dB

-- The associated element of each of the members `A::a1`, `A::a2`, `A::a3` of
-- `B` is `A`; of `B::b1` it is itself; of `B::b2` it is the anonymous union
-- containing it ([dcl.init.aggr]/3).
#guard (descType 2 dB).associatedElement abTbl (mem "a1" default) == some 0
#guard (descType 2 dB).associatedElement abTbl (mem "a2" default) == some 0
#guard (descType 2 dB).associatedElement abTbl (mem "a3" default) == some 0
#guard (descType 2 dB).associatedElement abTbl (mem "b1" default) == some 1
#guard (descType 2 dB).associatedElement abTbl (mem "b2" default) == some 2
-- The elements of `B` are the `A` base, `B::b1` and the anonymous union.
#guard ((descType 2 dB).elementList? abTbl).map (·.map fun e => (e.desc.isBase, e.desc.name)) ==
  some [(true, ""), (false, "b1"), (false, "")]

/-! ### The designated-initializer example of [dcl.init.aggr]/4 -/

/-- `struct A { int a1, a2; };` -/
def dA2 : ClassDesc := { name := "A", subs := [mem "a1" (.scalar intT), mem "a2" (.scalar intT)] }

/-- `struct B : A { int b; };` -/
def dB2 : ClassDesc := { name := "B", subs := [base (descType 3 dA2), mem "b" (.scalar intT)] }

/-- `struct C : A { int a1; };` -/
def dC2 : ClassDesc := { name := "C", subs := [base (descType 3 dA2), mem "a1" (.scalar intT)] }

def desTbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 3 => dA2
  | 5 => dC2
  | _ => dB2

/-- Whether an initializer analysis fails. -/
def isErr (e : Except String α) : Bool := e matches .error _

/-- The clauses assigned by `assignClauses`, with their paths. -/
def assignedOf (r : Except String ((List (List Nat × InitClause)) × AssignState)) :
    Except String (List (List Nat × InitClause)) := r.map (·.1)

/-- The paths of the clauses assigned by `assignClauses`. -/
def pathsOf (r : Except String ((List (List Nat × InitClause)) × AssignState)) : Except String (List (List Nat)) :=
  r.map (·.1.map (·.1))

/-- Explicitly initialized elements of aggregate `T` under initializer list `b`. -/
def explicitOf (tbl : ClassTable) (T : InitType) (b : BracedInitList) : Except String (List Nat) :=
  analyzeAggregate tbl simpleConversions T b |>.map (·.explicit)

-- `A v0 = A{1, .a2=2};`: the `initializer-clause` appertains to a non-static
-- data member, not to a base class subobject.
#guard isErr (explicitOf desTbl (descType 3 dA2)
  (.listAndDesignated [.expr (.lit intT 1)] [{ name := "a2", init := .expr (.lit intT 2) }]))
-- `B v1 = B{.a1=1, .b=2};` and `B v2 = B{.a1=1, .a2=2, .b=3};`: the explicitly
-- initialized elements are `[A, B::b]`.
#guard explicitOf desTbl (descType 4 dB2)
    (.designated [{ name := "a1", init := .expr (.lit intT 1) }, { name := "b", init := .expr (.lit intT 2) }]) ==
  .ok [0, 1]
#guard explicitOf desTbl (descType 4 dB2)
    (.designated [{ name := "a1", init := .expr (.lit intT 1) }, { name := "a2", init := .expr (.lit intT 2) },
      { name := "b", init := .expr (.lit intT 3) }]) == .ok [0, 1]
-- `B v3 = B{A{1, 2}, .b=3};`: the explicitly initialized elements are `[A, B::b]`.
#guard explicitOf desTbl (descType 4 dB2)
    (.listAndDesignated [.braced (.list [.expr (.lit intT 1), .expr (.lit intT 2)])]
      [{ name := "b", init := .expr (.lit intT 3) }]) == .ok [0, 1]
-- `B v4 = B{A{}, .a2=1, .b=3};`: error, `A` initialized two different ways.
#guard isErr (explicitOf desTbl (descType 4 dB2)
  (.listAndDesignated [.braced .empty] [{ name := "a2", init := .expr (.lit intT 1) },
    { name := "b", init := .expr (.lit intT 3) }]))
-- `C v5 = C{.a1=4};`: the explicitly initialized elements are `[C::a1]`.
#guard explicitOf desTbl (descType 5 dC2) (.designated [{ name := "a1", init := .expr (.lit intT 4) }]) ==
  .ok [1]

/-! ### Initialization of explicitly initialized elements ([dcl.init.aggr]/6) -/

/-- `struct A { int a; };` -/
def dA3 : ClassDesc := { name := "A", subs := [mem "a" (.scalar intT)] }
/-- `struct B : A { int b; };` -/
def dB3 : ClassDesc := { name := "B", subs := [base (descType 7 dA3), mem "b" (.scalar intT)] }
/-- `struct C : B { int c; };` -/
def dC3 : ClassDesc := { name := "C", subs := [base (descType 8 dB3), mem "c" (.scalar intT)] }
def c3Tbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 7 => dA3
  | 8 => dB3
  | _ => dC3

-- `B x = B{.a=1};`: the `A` element is initialized from `{.a=1}` and `B::b`,
-- not being explicitly initialized, from `{}`.
#guard aggrInit c3Tbl simpleConversions (descType 8 dB3) (.designated [{ name := "a", init := .expr (.lit intT 1) }]) ==
  .ok [(0, .fromDesignatedSublist [{ name := "a", init := .expr (.lit intT 1) }]), (1, .fromEmptyList)]
-- `C y = C{.a=2, .b=3, .c=4}`: the `B` element is initialized from `{.a=2, .b=3}`.
#guard aggrInit c3Tbl simpleConversions (descType 9 dC3)
      (.designated [{ name := "a", init := .expr (.lit intT 2) }, { name := "b", init := .expr (.lit intT 3) },
        { name := "c", init := .expr (.lit intT 4) }]) ==
  .ok [(0, .fromDesignatedSublist [{ name := "a", init := .expr (.lit intT 2) },
      { name := "b", init := .expr (.lit intT 3) }]), (1, .fromDesignated (.expr (.lit intT 4)))]
-- ... which leads to its `A` element being initialized from `{.a=2}`.
#guard aggrInit c3Tbl simpleConversions (descType 8 dB3)
    (.designated [{ name := "a", init := .expr (.lit intT 2) }, { name := "b", init := .expr (.lit intT 3) }]) ==
  .ok [(0, .fromDesignatedSublist [{ name := "a", init := .expr (.lit intT 2) }]),
    (1, .fromDesignated (.expr (.lit intT 3)))]

/-- `struct C { union { int a; const char* p; }; int x; }` -/
def dAnonC : ClassDesc :=
  { name := "", isUnion := true, subs := [mem "a" (.scalar intT), mem "p" (.scalar (ptrT (constT charT)))] }
def dC : ClassDesc :=
  { name := "C", subs := [{ ty := descType 36 dAnonC, isAnonymousUnion := true }, mem "x" (.scalar intT)] }
def cTbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 35 => dC
  | _ => dAnonC

-- `c = { .a = 1, .x = 3 };` initializes `c.a` with 1 (via `{ .a = 1 }` for the
-- anonymous union) and `c.x` with 3.
#guard aggrInit cTbl simpleConversions (descType 35 dC)
    (.designated [{ name := "a", init := .expr (.lit intT 1) }, { name := "x", init := .expr (.lit intT 3) }]) ==
  .ok [(0, .fromDesignatedAnon { name := "a", init := .expr (.lit intT 1) }),
    (1, .fromDesignated (.expr (.lit intT 3)))]

/-- `struct A { int x; struct B { int i, j; } b; }` -/
def dInnerB : ClassDesc := { name := "B", subs := [mem "i" (.scalar intT), mem "j" (.scalar intT)] }
def dOuterA : ClassDesc := { name := "A", subs := [mem "x" (.scalar intT), mem "b" (descType 40 dInnerB)] }
def ab2Tbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 39 => dOuterA
  | _ => dInnerB

-- `a = { 1, { 2, 3 } }`: `a.x` with 1, `a.b` from `{2, 3}`, i.e. `a.b.i`
-- with 2 and `a.b.j` with 3.
#guard aggrInit ab2Tbl simpleConversions (descType 39 dOuterA)
    (.list [.expr (.lit intT 1), .braced (.list [.expr (.lit intT 2), .expr (.lit intT 3)])]) ==
  .ok [(0, .fromClause (.expr (.lit intT 1))),
    (1, .fromBracedSublist [.expr (.lit intT 2), .expr (.lit intT 3)])]
#guard aggrInit ab2Tbl simpleConversions (descType 40 dInnerB) (.list [.expr (.lit intT 2), .expr (.lit intT 3)]) ==
  .ok [(0, .fromClause (.expr (.lit intT 2))), (1, .fromClause (.expr (.lit intT 3)))]

/-- `struct base1 { int b1, b2 = 42; };` -/
def dBase1 : ClassDesc :=
  { name := "base1", subs := [mem "b1" (.scalar intT), mem "b2" (.scalar intT) (some (.expr (.lit intT 42)))] }
/-- `struct base2 { base2() { b3 = 42; } int b3; };` -/
def dBase2 : ClassDesc :=
  { name := "base2", subs := [mem "b3" (.scalar intT)], ctors := [ctor 0 0] }
/-- `struct derived : base1, base2 { int d; };` -/
def dDerived : ClassDesc :=
  { name := "derived", subs := [base (descType 42 dBase1), base (descType 43 dBase2), mem "d" (.scalar intT)] }
def derTbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 42 => dBase1
  | 43 => dBase2
  | _ => dDerived

-- `derived d1{{1, 2}, {}, 4};`: `base1` from `{1, 2}` (so `b1` with 1, `b2`
-- with 2), `base2` (not an aggregate, it has a constructor) from `{}` (its
-- default constructor sets `b3` to 42) and `d` with 4.
#guard aggrInit derTbl simpleConversions (descType 44 dDerived)
      (.list [.braced (.list [.expr (.lit intT 1), .expr (.lit intT 2)]), .braced .empty,
        .expr (.lit intT 4)]) ==
  .ok [(0, .fromBracedSublist [.expr (.lit intT 1), .expr (.lit intT 2)]),
    (1, .fromClause (.braced .empty)), (2, .fromClause (.expr (.lit intT 4)))]
-- `derived d2{{}, {}, 4};`: `base1` from `{}`: `b1` from `{}` (0) and `b2`
-- from its default member initializer (42).
#guard aggrInit derTbl simpleConversions (descType 42 dBase1) (.list [.braced .empty]) ==
  .ok [(0, .fromClause (.braced .empty)), (1, .fromDMI (.expr (.lit intT 42)))]

/-! ### Elements that are not explicitly initialized ([dcl.init.aggr]/7–8) -/

/-- `struct S { int a; const char* b; int c; int d = b[a]; };` -/
def dS : ClassDesc :=
  { name := "S", subs := [mem "a" (.scalar intT), mem "b" (.scalar (ptrT (constT charT))), mem "c" (.scalar intT),
    mem "d" (.scalar intT) (some (.expr (.var "b[a]" intT .lvalue 115)))] }

-- `S ss = { 1, "asdf" };`: `ss.a` with 1, `ss.b` with `"asdf"`, `ss.c` with
-- `int{}` and `ss.d` with the default member initializer.
#guard aggrInit (fun _ => dS) simpleConversions (descType 45 dS)
    (.list [.expr (.lit intT 1), .expr (.str ⟨.ordinary, "asdf".toList⟩)]) ==
  .ok [(0, .fromClause (.expr (.lit intT 1))), (1, .fromClause (.expr (.str ⟨.ordinary, "asdf".toList⟩))),
    (2, .fromEmptyList), (3, .fromDMI (.expr (.var "b[a]" intT .lvalue 115)))]

/-- A class with a default constructor standing in for `std::string`. -/
def dString : ClassDesc := { name := "string", ctors := [ctor 0 0], subs := [] }
/-- `struct A { string a; int b = 42; int c = -1; };` -/
def dA4 : ClassDesc :=
  { name := "A", subs := [mem "a" (descType 46 dString), mem "b" (.scalar intT) (some (.expr (.lit intT 42))),
    mem "c" (.scalar intT) (some (.expr (.lit intT (-1))))] }

-- `A{.c=21}`: `a` with `{}`, `b` with `= 42`, `c` with `= 21`.
#guard aggrInit (fun _ => dA4) simpleConversions (descType 47 dA4)
    (.designated [{ name := "c", init := .expr (.lit intT 21) }]) ==
  .ok [(0, .fromEmptyList), (1, .fromDMI (.expr (.lit intT 42))), (2, .fromDesignated (.expr (.lit intT 21)))]

/-- A reference member without default member initializer not explicitly
initialized: ill-formed. -/
def dRef : ClassDesc :=
  { name := "R", subs := [mem "r" (.ref .lvalue intT), mem "i" (.scalar intT) (some (.expr (.lit intT 0)))] }

#guard aggrInit (fun _ => dRef) simpleConversions (descType 200 dRef) .empty ==
  .ok [(0, .illFormedRef), (1, .fromDMI (.expr (.lit intT 0)))]

/-! ### Arrays of unknown bound, evaluation order, destructors ([dcl.init.aggr]/9–12) -/

-- `int x[] = { 1, 3, 5 };` declares an array of three elements: the number of
-- elements is the number of explicitly initialized elements.
#guard pathsOf (assignClauses emptyTable simpleConversions (.array (.scalar intT) none) {}
    [.expr (.lit intT 1), .expr (.lit intT 3), .expr (.lit intT 5)]) == .ok [[0], [1], [2]]
#guard explicitOf emptyTable (.array (.scalar intT) none)
    (.list [.expr (.lit intT 1), .expr (.lit intT 3), .expr (.lit intT 5)]) == .ok [0, 1, 2]

/-- `struct A { int i; static int s; int j; int :17; int k; }` -/
def dA5 : ClassDesc :=
  { name := "A", subs := [mem "i" (.scalar intT), { name := "s", ty := .scalar intT, isStatic := true },
    mem "j" (.scalar intT), { ty := .scalar intT, isUnnamedBitfield := true }, mem "k" (.scalar intT)] }

-- `a = { 1, 2, 3 };`: `2` initializes `a.j` and `3` initializes `a.k`
-- ([dcl.init.aggr]/13 note).
#guard ((descType 48 dA5).elementList? (fun _ => dA5)).map (·.map (·.desc.name)) == some ["i", "j", "k"]
#guard aggrInit (fun _ => dA5) simpleConversions (descType 48 dA5)
    (.list [.expr (.lit intT 1), .expr (.lit intT 2), .expr (.lit intT 3)]) ==
  .ok [(0, .fromClause (.expr (.lit intT 1))), (1, .fromClause (.expr (.lit intT 2))),
    (2, .fromClause (.expr (.lit intT 3)))]

-- `float y[4][3] = { { 1 }, { 2 }, { 3 }, { 4 } };` initializes the first
-- column; `y[3]`'s elements are not initialized.
def y44 : InitType := .array (.array (.scalar floatT) (some 3)) (some 4)

#guard explicitOf emptyTable y44
      (.list [.braced (.list [.expr (.lit floatT 1)]), .braced (.list [.expr (.lit floatT 2)]),
        .braced (.list [.expr (.lit floatT 3)]), .braced (.list [.expr (.lit floatT 4)])]) == .ok [0, 1, 2, 3]
-- The braced-list form `{ 1, 3, 5, 2, 4, 6, 3, 5, 7 }` has the same effect.
#guard pathsOf (assignClauses emptyTable simpleConversions y44 {}
      (List.map (fun i : Nat => InitClause.expr (Expr.lit floatT (i + 1))) (List.range 9))) ==
  .ok [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]]

-- `int x[2][2] = { 3, 1, 4, 2 };` initializes `x[0][0]`, `x[0][1]`, `x[1][0]`,
-- `x[1][1]` ([dcl.init.aggr]/14]).
#guard pathsOf (assignClauses emptyTable simpleConversions (.array (.array (.scalar intT) (some 2)) (some 2)) {}
      [.expr (.lit intT 3), .expr (.lit intT 1), .expr (.lit intT 4), .expr (.lit intT 2)]) ==
  .ok [[0, 0], [0, 1], [1, 0], [1, 1]]

/-! ### Brace elision ([dcl.init.aggr]/16–19) -/

/-- `struct S1 { int a, b; };` -/
def dS1 : ClassDesc := { name := "S1", subs := [mem "a" (.scalar intT), mem "b" (.scalar intT)] }
/-- `struct S2 { S1 s, t; };` -/
def dS2 : ClassDesc := { name := "S2", subs := [mem "s" (descType 50 dS1), mem "t" (descType 50 dS1)] }
def s2Tbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 50 => dS1
  | _ => dS2

-- `S2 x[2] = { 1, ..., 8 };` and the completely braced `y` have the same
-- leaf assignments, so `x` and `y` have the same value.
#guard pathsOf (assignClauses s2Tbl simpleConversions (.array (descType 51 dS2) (some 2)) {}
      (List.map (fun i : Nat => InitClause.expr (Expr.lit intT (i + 1))) (List.range 8))) ==
  .ok [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

def yClauses : List InitClause :=
  [.braced (.list [.braced (.list [.expr (.lit intT 1), .expr (.lit intT 2)]),
      .braced (.list [.expr (.lit intT 3), .expr (.lit intT 4)])]),
    .braced (.list [.braced (.list [.expr (.lit intT 5), .expr (.lit intT 6)]),
      .braced (.list [.expr (.lit intT 7), .expr (.lit intT 8)])])]

#guard (analyzeAggregate s2Tbl simpleConversions (.array (descType 51 dS2) (some 2)) (.list yClauses)).map (·.fromList.map (·.1)) ==
  .ok [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

-- `char cv[4] = { 'a', 's', 'd', 'f', 0 };` is an error: too many initializers.
#guard isErr (assignClauses emptyTable simpleConversions (.array (.scalar charT) (some 4)) {}
    [.expr (.lit charT 97), .expr (.lit charT 115), .expr (.lit charT 100), .expr (.lit charT 102),
      .expr (.lit charT 0)])

-- `struct A { int i; operator int(); }; struct B { A a1, a2; int z; };`
-- `B b = { 4, a, a };`: braces are elided around the clause for `b.a1.i`
-- (4), `b.a2` is initialized with `a`, `b.z` with `a.operator int()`.
def dA6 : ClassDesc := { name := "A", subs := [mem "i" (.scalar intT)] }
def dB6 : ClassDesc :=
  { name := "B", subs := [mem "a1" (descType 60 dA6), mem "a2" (descType 60 dA6), mem "z" (.scalar intT)] }
def b6Tbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 60 => dA6
  | _ => dB6

#guard aggrInit b6Tbl simpleConversions (descType 61 dB6)
    (.list [.expr (.lit intT 4), .expr (.var "a" (classT 60) .lvalue 0),
      .expr (.var "a" (classT 60) .lvalue 0)]) ==
  .ok [(0, .fromBracedSublist [.expr (.lit intT 4)]),
    (1, .fromClause (.expr (.var "a" (classT 60) .lvalue 0))),
    (2, .fromClause (.expr (.var "a" (classT 60) .lvalue 0)))]

/-- The empty-subaggregate example of [dcl.init.aggr]/19 note. -/
def dEmpty : ClassDesc := { name := "S", subs := [] }
def dA7 : ClassDesc :=
  { name := "A", subs := [mem "s1" (descType 70 dEmpty), mem "i1" (.scalar intT), mem "s2" (descType 70 dEmpty),
    mem "i2" (.scalar intT), mem "s3" (descType 70 dEmpty), mem "i3" (.scalar intT)] }
def a7Tbl : ClassTable := fun ⟨i⟩ =>
  match i with
  | 70 => dEmpty
  | _ => dA7

-- `a = { { }, 0, s, 0 };`: `A::s3` and `A::i3` are not initialized.
#guard explicitOf a7Tbl (descType 71 dA7)
    (.list [.braced .empty, .expr (.lit intT 0), .expr (.var "s" (classT 70) .lvalue 0), .expr (.lit intT 0)]) ==
  .ok [0, 1, 2, 3]
#guard aggrInit a7Tbl simpleConversions (descType 71 dA7)
    (.list [.braced .empty, .expr (.lit intT 0), .expr (.var "s" (classT 70) .lvalue 0), .expr (.lit intT 0)]) ==
  .ok [(0, .fromClause (.braced .empty)), (1, .fromClause (.expr (.lit intT 0))),
    (2, .fromClause (.expr (.var "s" (classT 70) .lvalue 0))), (3, .fromClause (.expr (.lit intT 0))),
    (4, .fromEmptyList), (5, .fromEmptyList)]

/-! ### Unions ([dcl.init.aggr]/20) -/

/-- `union u { int a; const char* b; };` -/
def dU : ClassDesc :=
  { name := "u", isUnion := true, subs := [mem "a" (.scalar intT), mem "b" (.scalar (ptrT (constT charT)))] }
def uTbl : ClassTable := fun _ => dU
def uD : InitType := descType 80 dU

-- `u a = { 1 };` and `u f = { .b = "asdf" };` are fine; `u d = { 0, "asdf" }`
-- and `u g = { .a = 1, .b = "asdf" }` are errors.
#guard aggrInit uTbl simpleConversions uD (.list [.expr (.lit intT 1)]) == .ok [(0, .fromClause (.expr (.lit intT 1)))]
#guard isErr (aggrInit uTbl simpleConversions uD (.list [.expr (.lit intT 0), .expr (.str ⟨.ordinary, "asdf".toList⟩)]))
#guard aggrInit uTbl simpleConversions uD
    (.designated [{ name := "b", init := .expr (.str ⟨.ordinary, "asdf".toList⟩) }]) ==
  .ok [(1, .fromDesignated (.expr (.str ⟨.ordinary, "asdf".toList⟩)))]
#guard isErr (aggrInit uTbl simpleConversions uD (.designated [{ name := "a", init := .expr (.lit intT 1) },
  { name := "b", init := .expr (.str ⟨.ordinary, "asdf".toList⟩) }]))
-- A union with an empty initializer list: the first member is copy-initialized
-- from an empty initializer list.
#guard aggrInit uTbl simpleConversions uD .empty == .ok [(0, .fromEmptyList)]
-- `u e = { "asdf" };` is an error: the string literal appertains to the first
-- member `a`, which it cannot initialize.
#guard isErr (aggrInit uTbl simpleConversions uD (.list [.expr (.str ⟨.ordinary, "asdf".toList⟩)]))

/-- `union u { int a; int b = 2; };`: `u e = { }` initializes the member with
the default member initializer from it. -/
def dU2 : ClassDesc :=
  { name := "u", isUnion := true, subs := [mem "a" (.scalar intT), mem "b" (.scalar intT) (some (.expr (.lit intT 2)))] }

#guard aggrInit (fun _ => dU2) simpleConversions (descType 81 dU2) .empty == .ok [(1, .fromDMI (.expr (.lit intT 2)))]

/-! ### Arrays of class type ([dcl.init.aggr]/12) -/

/-- `struct X { int i, j, k; };` -/
def dX : ClassDesc := { name := "X", subs := [mem "i" (.scalar intT), mem "j" (.scalar intT), mem "k" (.scalar intT)] }
def xTbl : ClassTable := fun _ => dX

-- `X a[] = { 1, 2, 3, 4, 5, 6 };` and `X b[2] = { { 1, 2, 3 }, { 4, 5, 6 } };`
-- have the same leaf assignments, so `a` and `b` have the same value.
#guard pathsOf (assignClauses xTbl simpleConversions (.array (descType 90 dX) none) {}
      (List.map (fun i : Nat => InitClause.expr (Expr.lit intT (i + 1))) (List.range 6))) ==
  .ok [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]]
#guard (analyzeAggregate xTbl simpleConversions (.array (descType 90 dX) (some 2))
      (.list [.braced (.list [.expr (.lit intT 1), .expr (.lit intT 2), .expr (.lit intT 3)]),
        .braced (.list [.expr (.lit intT 4), .expr (.lit intT 5), .expr (.lit intT 6)])])).map (·.fromList.map (·.1)) ==
  .ok [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]]

/-- An array of unknown bound shall not be initialized with a `braced-init-list`
that has no elements ([dcl.init.aggr]/12). -/
def unknownBoundInitOK : InitType → BracedInitList → Bool
  | .array _ none, b => b.numElements > 0
  | _, _ => true

#guard unknownBoundInitOK (.array (.scalar intT) none) .empty == false
#guard unknownBoundInitOK (.array (.scalar intT) none) (.list [.expr (.lit intT 0)]) == true

/-- The initializations of the elements of the aggregate are evaluated in
element order ([dcl.init.aggr]/9). -/
def elementOrder (tbl : ClassTable) (T : InitType) : List Nat :=
  ((T.elementList? tbl).getD []).map (·.index)

#guard elementOrder (fun _ => dA5) (descType 48 dA5) == [0, 1, 2]
#guard elementOrder emptyTable (.array (.scalar intT) (some 3)) == [0, 1, 2]

/-- The destructor for each element of class type other than an anonymous
union member is potentially invoked from the context where the aggregate
initialization occurs ([dcl.init.aggr]/10). -/
def potentiallyInvokedDestructors (tbl : ClassTable) (T : InitType) : List EntityId :=
  ((T.elementList? tbl).getD []).filterMap fun e =>
    if e.ty.isClass && !e.desc.isAnonymousUnion then e.ty.classId? else none

#guard potentiallyInvokedDestructors derTbl (descType 44 dDerived) == [cid 42, cid 43]
#guard potentiallyInvokedDestructors a7Tbl (descType 71 dA7) == [cid 70, cid 70, cid 70]
#guard potentiallyInvokedDestructors abTbl (descType 2 dB) == [cid 1]

/-! ### Aggregates ([dcl.init.aggr]/1) -/

#guard (descType 44 dDerived).isAggregate derTbl == true
#guard (descType 42 dBase1).isAggregate derTbl == true
#guard uD.isAggregate uTbl == true
#guard (InitType.array (.scalar intT) (some 2)).isAggregate emptyTable == true
#guard (InitType.scalar intT).isAggregate emptyTable == false
-- A class with a private member or a virtual function is not an aggregate.
def dPriv : ClassDesc := { name := "P", subs := [{ name := "x", ty := .scalar intT, access := .private_ }] }
def dVirt : ClassDesc := { name := "V", hasVirtualFunction := true, subs := [] }
def dInh : ClassDesc := { name := "I", hasInheritedCtors := true, subs := [] }

#guard (descType 100 dPriv).isAggregate (fun _ => dPriv) == false
#guard (descType 101 dVirt).isAggregate (fun _ => dVirt) == false
#guard (descType 102 dInh).isAggregate (fun _ => dInh) == false

-- An aggregate `B` is an aggregate base of a class `D` if it is `D` or a
-- direct base class of an aggregate base of `D`.
#guard derTbl.aggregateBase (cid 42) 8 (cid 44) == true
#guard derTbl.aggregateBase (cid 43) 8 (cid 44) == false
#guard derTbl.aggregateBase (cid 44) 8 (cid 44) == true

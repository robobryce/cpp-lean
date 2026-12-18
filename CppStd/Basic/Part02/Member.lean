import CppStd.Basic.Part02.Search

/-!
# [class.member.lookup]: member name lookup
-/

namespace CppStd.Basic.Part02

/-! ## Subobjects -/

/-- A subobject of a most-derived object: the path of base-class edges leading
to it, canonicalized so that everything before the last virtual edge is
dropped; a virtual base has one subobject per most-derived object. -/
abbrev Path := List Edge

/-- Extend a subobject by a direct base: a virtual base resets the path. -/
def extendPath (p : Path) (e : Edge) : Path := if e.virtual then [e] else p ++ [e]

namespace ClassGraph

/-- The class of the subobject `p` of most-derived object of class `md`. -/
def classAt (_g : ClassGraph) (md : Nat) (p : Path) : Nat :=
  match p.getLast? with
  | some e => e.cls
  | none => md

/-- The proper base class subobjects of `p`, each step adding one direct base;
computed with `fuel` steps. -/
def belowAux (g : ClassGraph) (md : Nat) : Nat → Path → List Path
  | 0, _ => []
  | fuel + 1, p =>
    (g.basesOf (g.classAt md p)).flatMap fun e =>
      extendPath p e :: g.belowAux md fuel (extendPath p e)

/-- The proper base class subobjects of `p`. A path has at most `n` non-virtual
edges between two virtual edges, and at most `n` virtual edges, where `n` is
the number of classes; so this many steps suffice. -/
def below (g : ClassGraph) (md : Nat) (p : Path) : List Path :=
  (g.belowAux md ((g.classes.length + 1) ^ 2) p).eraseDups

/-- Whether `s` is a proper base class subobject of `t`. -/
def isStrictBaseOf (g : ClassGraph) (md : Nat) (s t : Path) : Bool := (g.below md t).contains s

/-- All subobjects of an object of class `md`: itself and its proper base class subobjects. -/
def allSubobjects (g : ClassGraph) (md : Nat) : List Path := [] :: g.below md []

/-- The subobjects of class `c` in an object of class `md`. -/
def subobjectsOfClass (g : ClassGraph) (md c : Nat) : List Path :=
  (g.allSubobjects md).filter fun p => g.classAt md p == c

/-- [class.member.lookup]/9: a conversion to a base class `c` unambiguously
refers to a unique object representing it iff exactly one subobject of class
`c` exists. -/
def hasUniqueBaseSubobject (g : ClassGraph) (md c : Nat) : Bool :=
  (g.subobjectsOfClass md c).length == 1

end ClassGraph

/-! ## [class.member.lookup]/2, /5: Lookup sets and merging -/

/-- A lookup set `S(N,C)` ([class.member.lookup]/2): a declaration set, which
may be *invalid* (`none`), and a subobject set. -/
structure LookupSet where
  /-- The declaration set; `none` is an invalid declaration set. -/
  decls : Option (List Nat)
  /-- The subobjects in which the declarations were found. -/
  subobjs : List Path
  deriving Repr, DecidableEq, Inhabited

/-- The empty lookup set: `S(N,C)` when `C` declares no `N`. -/
def emptyLookupSet : LookupSet := ⟨some [], []⟩

/-- What a declaration in a declaration set denotes: type declarations
(including injected-class-names) are replaced by the types they designate
([class.member.lookup]/2). -/
def LookupSet.designates (d : Decl) : Nat := if d.kind.isType then d.entity.id else d.id

/-- [class.member.lookup]/2: the lookup set of a single search in `C` that
found declarations `ds` in the subobject `p`. -/
def LookupSet.ofSearch (ds : List Decl) (p : Path) : LookupSet := ⟨some ((ds.map (·.id)).eraseDups), [p]⟩

/-- Whether the declaration set is empty (and valid). -/
def LookupSet.isEmpty (S : LookupSet) : Bool := S.decls == some []

/-- Whether the declaration set is invalid. -/
def LookupSet.isInvalid (S : LookupSet) : Bool := S.decls.isNone

/-- [class.member.lookup]/5: merge the lookup set `Bi` of a base class subobject
into the intermediate lookup set `S`; `isBaseOf s t` says that `s` is a proper
base class subobject of `t`, and `designates` gives what a declaration in a
declaration set denotes (type declarations are compared by the types they
designate). An invalid declaration set is considered different from any other. -/
def mergeLookupSet (isBaseOf : Path → Path → Bool) (designates : Nat → Nat) (S Bi : LookupSet) : LookupSet :=
  let same := S.decls.isSome && Bi.decls.isSome &&
    (((S.decls.getD []).map designates).eraseDups == ((Bi.decls.getD []).map designates).eraseDups)
  if Bi.isEmpty then S
  else if Bi.subobjs.all fun s => S.subobjs.any fun t => isBaseOf s t then S
  else if S.subobjs.all fun t => Bi.subobjs.any fun s => isBaseOf t s then Bi
  else if S.isEmpty then Bi
  else if !same then ⟨none, (S.subobjs ++ Bi.subobjs).eraseDups⟩
  else ⟨S.decls, (S.subobjs ++ Bi.subobjs).eraseDups⟩

/-! ## [class.member.lookup]/1, /3, /4, /6: Search in a class scope -/

/-- The parameters of a member lookup that the draft takes from other clauses. -/
structure MemberContext where
  /-- The translation unit of the lookup. -/
  tu : Nat
  /-- The program point of the lookup. -/
  point : Point := 0
  /-- The point from which a class's own members are searched when `point` is
  in a complete-class context of the class ([class.member.lookup]/3]): the
  `class-specifier`'s end; `none` when not in a complete-class context. -/
  completeClassEnd : Option Nat := none
  /-- The direct non-dependent base classes to consider for each class
  ([class.member.lookup]/4; only base classes whose `base-specifier` appears
  before the point when the class is incomplete). -/
  bases : Nat → List Edge := fun _ => []
  deriving Inhabited

/-- The point from which the members of `C` itself are searched. -/
def MemberContext.ownSearchPoint (ctx : MemberContext) : Point :=
  ctx.completeClassEnd.getD ctx.point

namespace Program

/-- `S(N, C)` for the class `C` whose subobject in the most-derived object is
`p` ([class.member.lookup]/2–5), computed with `fuel` levels of base classes. -/
def memberLookupSetAux (p : Program) (ctx : MemberContext) (md : Nat) : Nat → Nat → Path → Name →
    LookupSet
  | 0, _, _, _ => emptyLookupSet
  | fuel + 1, C, sub, N =>
    let own := p.singleSearch ctx.tu ctx.ownSearchPoint C N
    if own.isEmpty then
      (ctx.bases C).foldl (fun S e =>
        mergeLookupSet (p.graph.isStrictBaseOf md) (fun i => LookupSet.designates (p.decl i)) S
          (p.memberLookupSetAux ctx md fuel e.cls (extendPath sub e) N)) emptyLookupSet
    else LookupSet.ofSearch own sub

/-- [class.member.lookup]/2–5: the lookup set `S(N,C)` for the class `C` as a
most-derived object. -/
def memberLookupSet (p : Program) (ctx : MemberContext) (C : Nat) (N : Name) : LookupSet :=
  p.memberLookupSetAux ctx C (p.graph.classes.length + 1) C [] N

/-- The end of the `class-specifier` of `T` ([class.mem] complete-class context):
after every member of `T`; since only `T`'s own scope is searched from there,
the end of the translation unit serves for every class. -/
def completeClassEnd (p : Program) (_T : Nat) : Nat :=
  ((p.decls.map (·.locus)).foldr max 0) + 1

/-- [class.member.lookup]/1, /6, /7: the result of a search in the scope of a
class or class template `T` for a name `M` from `ctx.point`: the declaration
set of `S(M,T)`; for a non-dependent conversion-function-id, the conversion
function templates corresponding to `M` are included ([class.member.lookup]/7). -/
def memberSearch (p : Program) (ctx : MemberContext) (T : Nat) (M : Name) : Option (List Nat) :=
  let S := p.memberLookupSet ctx T M
  let templates :=
    if M.isNonDependentConversionFunctionId then
      (p.declarationsIn T).filter (fun d => d.name.isConversionFunctionId && d.kind == .functionTemplate) |>.map (·.id)
    else []
  S.decls.map fun ds => (ds ++ templates).eraseDups

/-- [class.member.lookup]/6: the conformance of a search in a class scope. The
result is ill-formed if it is an invalid set; it is ill-formed, no diagnostic
required, if it differs from the result of the search in a complete-class
context of the class. -/
def memberSearchConformance (p : Program) (ctx : MemberContext) (T : Nat) (M : Name) :
    CppStd.Conformance :=
  match p.memberSearch ctx T M with
  | none => .illFormed
  | some ds =>
    let complete := p.memberSearch { ctx with completeClassEnd := some (p.completeClassEnd T) } T M
    if complete == some ds then .wellFormed else .illFormedNDR

end Program

/-- [class.member.lookup]/10: even if name lookup is unambiguous, the use of a
non-static member found in several subobjects is ambiguous. -/
def useIsAmbiguous (ds : List Decl) (S : LookupSet) : Bool :=
  S.subobjs.length > 1 && ds.any fun d => d.kind == .member || d.kind == .function

/-! ### Checks: the examples of [class.member.lookup]/6, /8, /9, /10 -/

namespace MemberChecks

/-- The hierarchy `struct A { int x; }; struct B { float x; }; struct C : A, B {};
struct D : virtual C {}; struct E : virtual C { char x; }; struct F : D, E {};` -/
def graph : ClassGraph :=
  { bases := [(3, [⟨false, 1⟩, ⟨false, 2⟩]), (4, [⟨true, 3⟩]), (5, [⟨true, 3⟩]), (6, [⟨false, 4⟩, ⟨false, 5⟩])] }

/-- Class scopes `1`–`6` nested in namespace scope `0`. -/
def classScopes : List Scope :=
  (List.range 7).map fun i =>
    if i = 0 then { id := 0, kind := .namespace } else { id := i, kind := .class_, parent := some 0, cls := some i }

def member (id c : Nat) (n : String) (k : DeclKind := .member) : Decl :=
  Decl.mkSimple id c (.ordinary n) k id

/-- `A::x`, `B::x`, `E::x`. -/
def prog1 : Program :=
  { scopes := classScopes, units := [{ id := 0 }], graph := graph,
    decls := [member 1 1 "x", member 2 2 "x", { member 5 5 "x" with locus := 50 }] }

def ctx : MemberContext := { tu := 0, point := 100, bases := fun c => graph.basesOf c }

def S1 (c : Nat) : LookupSet := prog1.memberLookupSet ctx c (.ordinary "x")

-- S(x,A) = { {A::x}, {A} }
#guard S1 1 == ⟨some [1], [[]]⟩
-- S(x,B) = { {B::x}, {B} }
#guard S1 2 == ⟨some [2], [[]]⟩
-- S(x,C) = { invalid, { A in C, B in C } }
#guard S1 3 == ⟨none, [[⟨false, 1⟩], [⟨false, 2⟩]]⟩
-- S(x,D) = S(x,C)
#guard S1 4 == ⟨none, [[⟨true, 3⟩, ⟨false, 1⟩], [⟨true, 3⟩, ⟨false, 2⟩]]⟩
-- S(x,E) = { {E::x}, {E} }
#guard S1 5 == ⟨some [5], [[]]⟩
-- S(x,F) = S(x,E): the A and B subobjects of D are also subobjects of E.
#guard S1 6 == ⟨some [5], [[⟨false, 5⟩]]⟩
#guard prog1.memberSearch ctx 6 (.ordinary "x") == some [5]

-- The subobject lattice of `F`: F, D, the virtual C, A and B in C, and E.
#guard (graph.allSubobjects 6).length == 6
#guard graph.isStrictBaseOf 6 [⟨true, 3⟩, ⟨false, 1⟩] []
#guard graph.isStrictBaseOf 6 [⟨false, 4⟩] []
#guard !graph.isStrictBaseOf 6 [⟨false, 5⟩] [⟨false, 4⟩]
#guard graph.isStrictBaseOf 6 [⟨true, 3⟩, ⟨false, 1⟩] [⟨false, 5⟩]
#guard graph.isStrictBaseOf 6 [] [] == false

/-- The hierarchy of the example of [class.member.lookup]/8:
`V { f; x }; W { g; y }; B : virtual V, W { f; x; g; y }; C : virtual V, W; D : B, C`. -/
def graph2 : ClassGraph :=
  { bases := [(3, [⟨true, 1⟩, ⟨false, 2⟩]), (4, [⟨true, 1⟩, ⟨false, 2⟩]), (5, [⟨false, 3⟩, ⟨false, 4⟩])] }
def member2 (id c : Nat) (n : String) : Decl := Decl.mkSimple id c (.ordinary n) .function id

/-- Members: `V::f, V::x, W::g, W::y, B::f, B::x, B::g, B::y`. -/
def prog2 : Program :=
  { scopes := classScopes, units := [{ id := 0 }], graph := graph2,
    decls := [member2 1 1 "f", member 2 1 "x", member2 3 2 "g", member 4 2 "y",
      member2 5 3 "f", member 6 3 "x", member2 7 3 "g", member 8 3 "y"] }
def ctx2 : MemberContext := { tu := 0, point := 100, bases := fun c => graph2.basesOf c }
def S2 (c : Nat) (n : String) : LookupSet := prog2.memberLookupSet ctx2 c (.ordinary n)

-- `x++` and `f()` in `D::glorp`: `B::x` and `B::f` hide `V::x` and `V::f`.
#guard S2 5 "x" == ⟨some [6], [[⟨false, 3⟩]]⟩
#guard S2 5 "f" == ⟨some [5], [[⟨false, 3⟩]]⟩
-- `y++` and `g()`: `B::y` and the `W` subobject of `C` are ambiguous.
#guard S2 5 "y" |>.isInvalid
#guard (S2 5 "y").subobjs == [[⟨false, 3⟩], [⟨false, 4⟩, ⟨false, 2⟩]]
#guard S2 5 "g" |>.isInvalid
-- A hidden declaration reached through a virtual base is not an ambiguity.
#guard S2 4 "f" == ⟨some [1], [[⟨true, 1⟩]]⟩
#guard S2 3 "f" == ⟨some [5], [[]]⟩
#guard prog2.memberSearchConformance ctx2 5 (.ordinary "y") == .illFormed
#guard prog2.memberSearchConformance ctx2 5 (.ordinary "x") == .wellFormed

/-- The hierarchy of the example of [class.member.lookup]/9 and /10:
`V {}; A { a; s; e }; B : A, virtual V; C : A, virtual V; D : B, C`. -/
def graph3 : ClassGraph :=
  { bases := [(3, [⟨false, 2⟩, ⟨true, 1⟩]), (4, [⟨false, 2⟩, ⟨true, 1⟩]), (5, [⟨false, 3⟩, ⟨false, 4⟩])] }
def prog3 : Program :=
  { scopes := classScopes, units := [{ id := 0 }], graph := graph3,
    decls := [member 1 1 "v", member 2 2 "a", { member 3 2 "s" with kind := .variable_ },
      { member 4 2 "e" with kind := .enumerator }, member 5 1 "w"] }
def ctx3 : MemberContext := { tu := 0, point := 100, bases := fun c => graph3.basesOf c }

-- `pd->v`: only one `v` (virtual).
#guard (prog3.memberLookupSet ctx3 5 (.ordinary "v")).subobjs == [[⟨true, 1⟩]]
-- `pd->a`: two `a`s in `D`; the lookup is unambiguous but the use is not.
#guard prog3.memberLookupSet ctx3 5 (.ordinary "a") == ⟨some [2], [[⟨false, 3⟩, ⟨false, 2⟩], [⟨false, 4⟩, ⟨false, 2⟩]]⟩
#guard useIsAmbiguous [prog3.decl 2] (prog3.memberLookupSet ctx3 5 (.ordinary "a"))
-- `pd->s` and `pd->e`: a static member and an enumerator are found unambiguously.
#guard !useIsAmbiguous [prog3.decl 3] (prog3.memberLookupSet ctx3 5 (.ordinary "s"))
#guard !useIsAmbiguous [prog3.decl 4] (prog3.memberLookupSet ctx3 5 (.ordinary "e"))
-- `A* pa = &d` is ambiguous; `V* pv = &d` is not ([class.member.lookup]/9).
#guard !graph3.hasUniqueBaseSubobject 5 2
#guard graph3.hasUniqueBaseSubobject 5 1
#guard graph3.hasUniqueBaseSubobject 5 5

/-- The example of [class.member.lookup]/10: `B1 { f(); static f(int); i }; B2 { f(double); };
`I1 : B1; I2 : B1; D : I1, I2, B2 { using B1::f; using B2::f; ... }`. -/
def graph4 : ClassGraph :=
  { bases := [(5, [⟨false, 3⟩, ⟨false, 4⟩, ⟨false, 2⟩]), (3, [⟨false, 1⟩]), (4, [⟨false, 1⟩])] }
def b1f : Decl := member2 11 1 "f"
def b1fs : Decl := { member2 12 1 "f" with kind := .variable_ }
def b2f : Decl := member2 13 2 "f"
def usingB1 : Decl :=
  { Decl.mkSimple 14 5 (.ordinary "f") .usingDeclarator 60 with names := [11, 12] }
def usingB2 : Decl := { Decl.mkSimple 15 5 (.ordinary "f") .usingDeclarator 61 with names := [13] }
def prog4 : Program :=
  { scopes := classScopes, units := [{ id := 0 }], graph := graph4,
    decls := [b1f, b1fs, { member 16 1 "i" with kind := .member }, b2f, usingB1, usingB2] }
def ctx4 : MemberContext := { tu := 0, point := 100, bases := fun c => graph4.basesOf c }

-- `f(0.0)`: unambiguous, only `B2::f` is considered by overload resolution among the using-declarations.
#guard prog4.memberSearch ctx4 5 (.ordinary "f") == some [11, 12, 13]
-- `int D::* mpD = &D::i`: `i` is found in both `B1` subobjects: the lookup is unambiguous, the use is not.
#guard prog4.memberLookupSet ctx4 5 (.ordinary "i") ==
  ⟨some [16], [[⟨false, 3⟩, ⟨false, 1⟩], [⟨false, 4⟩, ⟨false, 1⟩]]⟩
#guard useIsAmbiguous [prog4.decl 16] (prog4.memberLookupSet ctx4 5 (.ordinary "i"))
-- `int B1::* mpB1 = &D::i`: in `B1` itself there is one subobject.
#guard !useIsAmbiguous [prog4.decl 16] (prog4.memberLookupSet ctx4 1 (.ordinary "i"))

/-- [class.member.lookup]/6: a lookup whose result differs from the one in a
complete-class context is ill-formed, no diagnostic required. -/
def ctxPartial : MemberContext := { tu := 0, point := 30, bases := fun c => graph4.basesOf c }
-- At point 30 the using-declarations (locus 60, 61) are not yet declared: `f` is not found in `D`.
-- ... but `f` is still found (ambiguously) through `I1` and `I2`.
#guard prog4.memberSearch ctxPartial 5 (.ordinary "f") == none
#guard prog4.memberSearchConformance ctxPartial 5 (.ordinary "f") == .illFormed
-- A result that differs from the complete-class-context result is ill-formed, no diagnostic required.
#guard prog4.memberSearch { ctxPartial with bases := fun c => if c == 5 then [] else graph4.basesOf c } 5
    (.ordinary "f") == some []
#guard prog4.memberSearchConformance { ctxPartial with bases := fun c => if c == 5 then [] else graph4.basesOf c } 5
    (.ordinary "f") == .illFormedNDR
-- In a complete-class context they are found.
#guard prog4.memberSearch { ctxPartial with completeClassEnd := some 100 } 5 (.ordinary "f") == some [11, 12, 13]
#guard prog4.memberSearchConformance { ctxPartial with completeClassEnd := some 100 } 5 (.ordinary "f") == .wellFormed

/-- [class.member.lookup]/7: a non-dependent conversion-function-id also finds the
conversion function templates of the class; a dependent one is not so looked up. -/
def conv : Decl := Decl.mkSimple 21 1 (.conversion "int") .function 21
def convTpl : Decl := { Decl.mkSimple 22 1 (.dependentConversion 22) .functionTemplate 22 with locus := 5 }
def prog5 : Program :=
  { scopes := classScopes, units := [{ id := 0 }], decls := [conv, convTpl] }
#guard prog5.memberSearch ctx 1 (.conversion "int") == some [21, 22]
#guard prog5.memberSearch ctx 1 (.conversion "double") == some [22]
#guard prog5.memberSearch ctx 1 (.dependentConversion 22) == some [22]
-- In a class without conversion templates nothing is found.
#guard prog5.memberSearch ctx 2 (.conversion "int") == some []

/-- [class.member.lookup]/3: type declarations are replaced by the types they
designate, so the injected-class-name of `A` found through `B` and through `C`
is the same declaration set. -/
def prog6 : Program :=
  { prog3 with decls := [{ member 2 2 "A" with kind := .class_ }] }
#guard prog6.memberLookupSet ctx3 5 (.ordinary "A") ==
  ⟨some [2], [[⟨false, 3⟩, ⟨false, 2⟩], [⟨false, 4⟩, ⟨false, 2⟩]]⟩

end MemberChecks

end CppStd.Basic.Part02

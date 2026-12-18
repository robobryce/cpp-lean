import CppStd.Declarations.Part02.FctOverload

/-!
# [dcl.fct.default]: values, lookup, complete-class context and virtual calls

Default arguments as expressions with values (/1, /2), name lookup from a scope
chain at the point of appearance (/5), the complete-class context of a default
argument and access checking for the names in it (/6), default arguments not
being part of the function type (/12), default arguments of an overload set
(/12 notes) and the default arguments used by a virtual call (/13).
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.fct.default]/1, /2: default arguments as expressions -/

/-- Functions callable from a default argument in the examples, by name. -/
abbrev FunctionTable := List (String × (List Int → Int))

/-- Lookup of a function by name. -/
def FunctionTable.lookup : FunctionTable → String → Option (List Int → Int)
  | [], _ => none
  | (n, f) :: rest, g => if n == g then some f else lookup rest g

/-- Objects with storage, by identity. -/
abbrev ObjectStore := List (Nat × Int)

/-- The value of an expression: a literal, the stored value of the object the
name denotes (`denotes` maps names to object identities), or a call with the
values of the arguments. Evaluation is owned by [expr]; this is the fragment
the examples of [dcl.fct.default] need. -/
def InitExpr.evalWith (denotes : String → Nat) (objects : ObjectStore) (functions : FunctionTable) :
    InitExpr → Int
  | .intLit v => v
  | .id n => (objects.lookup (denotes n)).getD 0
  | .call f args =>
      (FunctionTable.lookup functions f).getD (fun _ => 0)
        (args.map (fun a => (objects.lookup (denotes a)).getD 0))

/-- The default argument expressions of a clause, by parameter position. -/
def defaultExprs (c : ParameterClause) : List (Option InitExpr) :=
  c.parameters.map (fun p => p.default.bind (·.value))

/-- The arguments of a call, with the defaults filled in: each supplied
argument is kept, each missing one is taken from the parameter's default
argument; `none` if an argument is missing and has no default, or if more
arguments than parameters are supplied. -/
def fillDefaultExprs : List (Option InitExpr) → List InitExpr → Option (List InitExpr)
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: ds, a :: args => (fillDefaultExprs ds args).map (fun l => a :: l)
  | some d :: ds, [] => (fillDefaultExprs ds []).map (fun l => d :: l)
  | none :: _, [] => none

/-- A missing default argument with no supplied argument yields `none`, whether
or not further parameters follow. -/
theorem fillDefaultExprs_missing_default (ds : List (Option InitExpr)) :
    fillDefaultExprs (none :: ds) [] = none := rfl

/-- Supplied arguments are used as they are: the first `k` arguments of a
filled argument list are the `k` supplied ones. -/
theorem fillDefaultExprs_take (ds : List (Option InitExpr)) :
    ∀ (args : List InitExpr) (l : List InitExpr), fillDefaultExprs ds args = some l →
      l.take args.length = args := by
  induction ds with
  | nil =>
      intro args l h
      cases args with
      | nil => simp only [fillDefaultExprs, Option.some.injEq] at h; simp [← h]
      | cons a rest => simp [fillDefaultExprs] at h
  | cons d ds ih =>
      intro args l h
      cases args with
      | nil => simp
      | cons a rest =>
          simp only [fillDefaultExprs] at h
          cases h' : fillDefaultExprs ds rest with
          | none => rw [h'] at h; simp at h
          | some l' =>
              rw [h'] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              simp only [List.length_cons, List.take_succ_cons, ih rest l' h']

/-- The length of a filled argument list is the number of parameters. -/
theorem fillDefaultExprs_length (ds : List (Option InitExpr)) :
    ∀ (args : List InitExpr) (l : List InitExpr), fillDefaultExprs ds args = some l →
      l.length = ds.length := by
  induction ds with
  | nil =>
      intro args l h
      cases args with
      | nil => simp only [fillDefaultExprs, Option.some.injEq] at h; simp [← h]
      | cons a rest => simp [fillDefaultExprs] at h
  | cons d ds ih =>
      intro args l h
      cases args with
      | nil =>
          cases d with
          | some e =>
              simp only [fillDefaultExprs] at h
              cases h' : fillDefaultExprs ds [] with
              | none => rw [h'] at h; simp at h
              | some l' =>
                  rw [h'] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  simp only [List.length_cons, ih [] l' h']
          | none => simp [fillDefaultExprs] at h
      | cons a rest =>
          simp only [fillDefaultExprs] at h
          cases h' : fillDefaultExprs ds rest with
          | none => rw [h'] at h; simp at h
          | some l' =>
              rw [h'] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              simp only [List.length_cons, ih rest l' h']

/-- A default argument with the given expression and no names (a literal). -/
def literalDefault (v : Int) : InitializerClause :=
  ⟨[], [], false, [], [], some (.intLit v)⟩

namespace Ex

/-- `int f(int);` : adds 100 to its argument, for the example of /5. -/
def exFunctions : FunctionTable := [("f", fun xs => xs.head?.getD 0 + 100)]

/-- `void point(int = 3, int = 4);` -/
def pointV : ParameterClause :=
  .params [{ type := .unqual (.fundamental .int), default := some (literalDefault 3) },
    { type := .unqual (.fundamental .int), default := some (literalDefault 4) }]

/-- The values of a list of argument expressions. -/
def argValues (l : List InitExpr) : List Int := l.map (InitExpr.evalWith (fun _ => 0) [] exFunctions)

/-- `point(1,2)`, `point(1)` and `point()` yield the argument lists
`(1, 2)`, `(1, 4)` and `(3, 4)`. -/
example : fillDefaultExprs (defaultExprs pointV) [.intLit 1, .intLit 2] = some [.intLit 1, .intLit 2] ∧
    fillDefaultExprs (defaultExprs pointV) [.intLit 1] = some [.intLit 1, .intLit 4] ∧
    fillDefaultExprs (defaultExprs pointV) [] = some [.intLit 3, .intLit 4] := by decide

/-- The values of the calls. -/
example : (fillDefaultExprs (defaultExprs pointV) [.intLit 1]).map argValues = some [1, 4] ∧
    (fillDefaultExprs (defaultExprs pointV) []).map argValues = some [3, 4] := by decide

/-- `point(1, 2, 3)` : error, too many arguments. -/
example : fillDefaultExprs (defaultExprs pointV) [.intLit 1, .intLit 2, .intLit 3] = none := by decide

/-- `void f(int, int);` called with one argument: error, no default. -/
example : fillDefaultExprs [none, none] [.intLit 1] = none := by decide

/-- The numeric stand-in `fillDefaults` of the earlier model agrees with the
expression model on the values. -/
example : fillDefaults [3, 4] [1] = [1, 4] ∧ fillDefaults [3, 4] [] = [3, 4] := by decide

end Ex

/-! ## [dcl.fct.default]/5: name lookup at the point of appearance -/

/-- A declared name: its scope, its declaration point and the identity of the
object or function it denotes. -/
structure Decl where
  /-- The name. -/
  name : String
  /-- Host scope. -/
  scope : Nat
  /-- Position of the declaration in the translation unit. -/
  point : Nat
  /-- Identity of the entity (object storage or function). -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A translation unit's declarations and its scope nesting. -/
structure ScopeGraph where
  /-- Declarations in order of appearance. -/
  decls : List Decl
  /-- Pairs `(inner, outer)`: `inner` is a block scope directly inside `outer`. -/
  nesting : List (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The scopes visible from `s`, innermost first: `s` and its enclosing
scopes ([basic.scope.scope]), computed with a fuel of 16 nesting levels. -/
def ScopeGraph.chainAux (g : ScopeGraph) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s =>
      match g.nesting.lookup s with
      | some outer => s :: chainAux g n outer
      | none => [s]

/-- The scopes visible from `s`, innermost first: `s` and its enclosing
scopes ([basic.scope.scope]), computed with a fuel of 16 nesting levels. -/
def ScopeGraph.chain (g : ScopeGraph) (s : Nat) : List Nat := chainAux g 16 s

/-- A scope graph is well-formed if every inner scope has at most one
directly enclosing scope (its pair is the one found by lookup). -/
def ScopeGraph.wf (g : ScopeGraph) : Bool :=
  g.nesting.all (fun p => g.nesting.lookup p.1 == some p.2)

/-- In a well-formed scope graph, the outer scope of a nesting pair is the one
lookup finds. -/
theorem ScopeGraph.lookup_of_mem (g : ScopeGraph) (h : g.wf = true) (inner outer : Nat)
    (hm : (inner, outer) ∈ g.nesting) : g.nesting.lookup inner = some outer := by
  have h' := (List.all_eq_true.mp h) (inner, outer) hm
  simpa using h'

/-- Every scope in the nesting relation is enclosed by its outer scope: the
chain of `inner` extends the chain of `outer`. -/
theorem ScopeGraph.chain_nesting (g : ScopeGraph) (hw : g.wf = true) (n : Nat) (inner outer : Nat)
    (h : (inner, outer) ∈ g.nesting) : chainAux g (n + 1) inner = inner :: chainAux g n outer := by
  simp only [chainAux, lookup_of_mem g hw inner outer h]

/-- The chain of a scope that is nested in `outer` starts with the scope and
continues with the chain of `outer`. -/
theorem ScopeGraph.chain_nested (g : ScopeGraph) (hw : g.wf = true) (s outer : Nat)
    (h : (s, outer) ∈ g.nesting) : g.chain s = s :: chainAux g 15 outer :=
  chain_nesting g hw 15 s outer h

/-- A chain never has more scopes than the fuel allows. -/
theorem ScopeGraph.chain_length_le (g : ScopeGraph) (n : Nat) (s : Nat) : (chainAux g n s).length ≤ n := by
  induction n generalizing s with
  | zero => simp [chainAux]
  | succ n ih =>
      simp only [chainAux]
      split
      · simp only [List.length_cons, Nat.succ_le_succ_iff]; exact ih _
      · simp

/-- The declarations of `name` in scope `s` that precede `point`. -/
def ScopeGraph.declarationsBefore (g : ScopeGraph) (s : Nat) (point : Nat) (name : String) :
    List Decl :=
  g.decls.filter (fun d => d.scope == s && d.name == name && d.point ≤ point)

/-- [basic.lookup]/1 and [dcl.fct.default]/5: unqualified lookup of `name`
used at `point` in scope `s`: the innermost scope of the chain that has a
declaration of `name` before `point` supplies the last such declaration. -/
def ScopeGraph.lookup (g : ScopeGraph) (s : Nat) (point : Nat) (name : String) : Option Decl :=
  (g.chain s).findSome? (fun sc => (g.declarationsBefore sc point name).getLast?)

/-- A declaration found by lookup is declared in a visible scope, before the
point of use, with the name looked up. -/
theorem ScopeGraph.lookup_spec (g : ScopeGraph) (s point : Nat) (name : String) (d : Decl)
    (h : g.lookup s point name = some d) :
    d.scope ∈ g.chain s ∧ d.name = name ∧ d.point ≤ point ∧ d ∈ g.decls := by
  simp only [lookup, declarationsBefore] at h
  obtain ⟨l₁, sc, l₂, heq, hd, _⟩ := List.findSome?_eq_some_iff.mp h
  have hsc : sc ∈ g.chain s := by
    rw [heq]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  have hmem : d ∈ g.decls.filter (fun d => d.scope == sc && d.name == name && decide (d.point ≤ point)) :=
    List.mem_of_getLast? hd
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
  have hscope : (d.scope == sc) = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h2).1).1
  have hname : (d.name == name) = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h2).1).2
  have hle : (decide (d.point ≤ point)) = true := (Bool.and_eq_true_iff.1 h2).2
  rw [beq_iff_eq.mp hscope]
  exact ⟨hsc, beq_iff_eq.mp hname, of_decide_eq_true hle, h1⟩

/-- The default argument of a parameter of the function `f` (declaration point
`f.point`, host scope `f.scope`) looks its names up there. -/
def defaultArgumentDenotation (g : ScopeGraph) (f : Decl) (name : String) : Option Decl :=
  g.lookup f.scope f.point name

/-- The value of a default argument expression at a call: each name denotes
what lookup found at the point of appearance, each object has the value it
has at the time of the call. -/
def InitExpr.valueAt (g : ScopeGraph) (f : Decl) (objects : ObjectStore) (functions : FunctionTable)
    (e : InitExpr) : Int :=
  evalWith (fun n => (defaultArgumentDenotation g f n).map (·.id) |>.getD 0) objects functions e

namespace Ex

/-- `int a = 1;` at the global scope (scope 0, point 0), object 0. -/
def globalA : Decl := ⟨"a", 0, 0, 0⟩
/-- `int f(int);` (point 1), function 1. -/
def exF : Decl := ⟨"f", 0, 1, 1⟩
/-- `int g(int x = f(a));` (point 2): its default argument uses `a` at point 2. -/
def exG : Decl := ⟨"g", 0, 2, 2⟩
/-- `void h() { ... }` (point 3), whose body is scope 1. -/
def exH : Decl := ⟨"h", 0, 3, 3⟩
/-- The local `int a = 3;` in the inner block (scope 2, point 5), object 4. -/
def localA : Decl := ⟨"a", 2, 5, 4⟩

/-- The program of the example of /5. -/
def exGraph : ScopeGraph :=
  ⟨[globalA, exF, exG, exH, localA], [(1, 0), (2, 1)]⟩

/-- The body of `h` and its inner block are nested in the global scope. -/
example : exGraph.chain 2 = [2, 1, 0] := by decide

/-- At the point where the default argument appears (scope 0, point 2), `a`
denotes the global `a`. -/
example : exGraph.lookup 0 2 "a" = some globalA ∧ defaultArgumentDenotation exGraph exG "a" = some globalA := by
  decide

/-- At the call `g()` (inner block, point 6), unqualified `a` would denote the
local `a`; the default argument still denotes the global one, since lookup
happened at its own point of appearance. -/
example : exGraph.lookup 2 6 "a" = some localA ∧ defaultArgumentDenotation exGraph exG "a" = some globalA := by
  decide

/-- `g()` is called with the value of the global `a` at the time of the call
(2, after `a = 2`), not the local `3`. -/
example : InitExpr.valueAt exGraph exG [(0, 2), (4, 3)] exFunctions (.call "f" ["a"]) = 102 ∧
    InitExpr.valueAt exGraph exG [(0, 1), (4, 3)] exFunctions (.call "f" ["a"]) = 101 := by decide

/-- The earlier numeric model `gCalledWith` agrees. -/
example : gCalledWith 2 3 = 2 := by decide

/-- A name declared only in an inner scope is not visible at an outer point. -/
example : exGraph.lookup 0 6 "a" = some globalA := by decide

end Ex

/-! ## [dcl.fct.default]/6: complete-class context and access checking -/

/-- Access of a member ([class.access]/1). -/
inductive MemberAccess where
  /-- Can be named anywhere. -/
  | accessPublic
  /-- Members and friends of the class, of derived classes and their friends. -/
  | accessProtected
  /-- Members and friends of the class only. -/
  | accessPrivate
  deriving Repr, DecidableEq, Inhabited

/-- A member of a class. -/
structure ClassMember where
  /-- Name of the member. -/
  name : String
  /-- Position of the member-declaration in the member-specification. -/
  declIndex : Nat
  /-- Access ([class.access]/3: `private` by default in a `class`). -/
  access : MemberAccess := .accessPrivate
  /-- Whether the member is `static`. -/
  isStatic : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A class: its members in declaration order. -/
structure Class where
  /-- Identity of the class. -/
  id : Nat
  /-- Members in declaration order. -/
  members : List ClassMember
  deriving Repr, DecidableEq, Inhabited

/-- The contexts in which a name can be used inside the member-specification
of a class ([class.mem]: the first six are complete-class contexts). -/
inductive NameUseContext where
  /-- Function body ([dcl.fct.def.general]). -/
  | functionBody
  /-- Default argument ([dcl.fct.default]). -/
  | defaultArgument
  /-- Default template argument ([temp.param]). -/
  | defaultTemplateArgument
  /-- `noexcept-specifier` ([except.spec]). -/
  | noexceptSpecifier
  /-- `function-contract-specifier` ([dcl.contract.func]). -/
  | functionContractSpecifier
  /-- Default member initializer. -/
  | defaultMemberInitializer
  /-- A parameter type of a member function. -/
  | parameterType
  /-- The declarator of a member declaration. -/
  | memberDeclarator
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.default]/6, [class.mem]: a default argument is a complete-class
context of the class in whose member-specification it appears. -/
def isCompleteClassContextOf : NameUseContext → Bool
  | .functionBody | .defaultArgument | .defaultTemplateArgument | .noexceptSpecifier
  | .functionContractSpecifier | .defaultMemberInitializer => true
  | .parameterType | .memberDeclarator => false

/-- The existing predicate of the earlier model agrees on default arguments. -/
example : isCompleteClassContextOf .defaultArgument = isCompleteClassContext true ∧
    isCompleteClassContextOf .parameterType = false := by decide

/-- [class.mem]/6: a class is complete at a program point `P` if `P` is in a
complete-class context of the class; otherwise only the members declared
before `P` are visible. -/
def Class.memberVisibleAt (C : Class) (ctx : NameUseContext) (point : Nat) (name : String) :
    Option ClassMember :=
  if isCompleteClassContextOf ctx then
    C.members.findSome? (fun m => if m.name == name then some m else none)
  else
    (C.members.filter (fun m => m.declIndex ≤ point)).findSome? (fun m => if m.name == name then some m else none)

/-- In a complete-class context every member is visible whatever the point of
use: the class is complete there ([class.mem]/6). -/
theorem Class.memberVisibleAt_independent_of_point (C : Class) (ctx : NameUseContext)
    (h : isCompleteClassContextOf ctx = true) (point point' : Nat) (name : String) :
    Class.memberVisibleAt C ctx point name = Class.memberVisibleAt C ctx point' name := by
  simp only [memberVisibleAt, h, ite_true]

/-- Outside a complete-class context a member declared after the point of use
is not visible. -/
theorem Class.memberVisibleAt_incomplete (C : Class) (ctx : NameUseContext)
    (h : isCompleteClassContextOf ctx = false) (m : ClassMember) (_hm : m ∈ C.members)
    (point : Nat) (hpos : point < m.declIndex) :
    Class.memberVisibleAt C ctx point m.name ≠ some m := by
  intro hcontra
  rw [memberVisibleAt, h] at hcontra
  obtain ⟨l₁, m', l₂, hm', hm'm, _⟩ := List.findSome?_eq_some_iff.mp hcontra
  have hmem' : m' ∈ List.filter (fun m => decide (m.declIndex ≤ point)) C.members := by
    rw [hm']
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  have hidx : m'.declIndex ≤ point := of_decide_eq_true (List.mem_filter.mp hmem').2
  split at hm'm
  · cases Option.some.inj hm'm
    omega
  · simp at hm'm

/-- A member visible outside a complete-class context is declared no later than
the point of use. -/
theorem Class.memberVisibleAt_incomplete_le (C : Class) (ctx : NameUseContext)
    (h : isCompleteClassContextOf ctx = false) (point : Nat) (name : String) (m : ClassMember)
    (hv : Class.memberVisibleAt C ctx point name = some m) : m.declIndex ≤ point := by
  rw [memberVisibleAt, h] at hv
  obtain ⟨l₁, m', l₂, hm', hm'm, _⟩ := List.findSome?_eq_some_iff.mp hv
  have hmem' : m' ∈ List.filter (fun m => decide (m.declIndex ≤ point)) C.members := by
    rw [hm']
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  have hidx : m'.declIndex ≤ point := of_decide_eq_true (List.mem_filter.mp hmem').2
  split at hm'm
  · cases Option.some.inj hm'm
    exact hidx
  · simp at hm'm

namespace Ex

/-- `struct X { void f(int = n); static const int n = 1; };` : `n` is declared
after `f`. -/
def memN : ClassMember := ⟨"n", 1, .accessPrivate, true⟩
/-- The class of that example. -/
def Xc : Class := ⟨7, [⟨"f", 0, .accessPublic, false⟩, memN]⟩

/-- The default argument of `f` (declared at index 0) sees `n`, declared at
index 1: a default argument is a complete-class context. -/
example : Class.memberVisibleAt Xc .defaultArgument 0 "n" = some memN := by decide

/-- The parameter type of `f` would not see `n`. -/
example : Class.memberVisibleAt Xc .parameterType 0 "n" = none := by decide

end Ex

/-- A site at which a member is named ([class.access]/1): the class whose
member contains the use (if any), whether the naming context is a friend of
the class owning the member, and the base-class relation. -/
structure UseSite where
  /-- The class whose member function (body or default argument) contains the
  use; `none` outside any class. -/
  inClass : Option Nat
  /-- Whether the context is a friend of the class owning the member. -/
  isFriend : Bool := false
  /-- Pairs `(derived, base)`. -/
  bases : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- [class.access]/1: a private member can be named only by members and friends
of its class; a protected member additionally by members of derived classes
(their friends included); a public member anywhere. -/
def memberAccessible (site : UseSite) (owner : Nat) (m : ClassMember) : Bool :=
  m.access == .accessPublic
    || site.inClass == some owner
    || site.isFriend
    || (m.access == .accessProtected &&
        site.inClass.any fun c => site.bases.any (fun p => p.1 == c && p.2 == owner))

/-- A public member can be named anywhere. -/
theorem memberAccessible_public (site : UseSite) (owner : Nat) (m : ClassMember)
    (h : m.access = .accessPublic) : memberAccessible site owner m = true := by
  simp [memberAccessible, h]

/-- A private member can be named exactly by members and friends of its class. -/
theorem memberAccessible_private_iff (site : UseSite) (owner : Nat) (m : ClassMember)
    (h : m.access = .accessPrivate) :
    memberAccessible site owner m = true ↔ (site.inClass == some owner) = true ∨ site.isFriend = true := by
  simp only [memberAccessible, h]
  cases hsite : (site.inClass == some owner) with
  | true => simp
  | false => cases hfriend : site.isFriend <;> simp

/-- A protected member can be named by a member function of a derived class. -/
theorem memberAccessible_protected_derived (site : UseSite) (derived owner : Nat) (m : ClassMember)
    (h : m.access = .accessProtected) (hbase : (derived, owner) ∈ site.bases) :
    memberAccessible { site with inClass := some derived } owner m = true := by
  have hany : ((some derived : Option Nat).any fun c => site.bases.any (fun p => p.1 == c && p.2 == owner)) = true := by
    exact List.any_eq_true.mpr ⟨_, hbase, by simp⟩
  simp [memberAccessible, h, hany]

/-- The use site of a name in a default argument of a member function of class
`C`: the default argument is part of the member, so the name is named by a
member of `C` ([dcl.fct.default]/6, [class.access]/2). -/
def defaultArgumentSite (C : Nat) : UseSite := ⟨some C, false, []⟩

/-- The use site of a name in a default argument of a non-member function. -/
def nonMemberSite : UseSite := ⟨none, false, []⟩

namespace Ex

/-- `int b;` global; `class X { int a; int mem1(int i = a); int mem2(int i = b); static int b; };`
with `b` named by `mem2` denoting `X::b`, declared later in the class. -/
def xA : ClassMember := ⟨"a", 0, .accessPrivate, false⟩
/-- `int mem1(int i = a);` -/
def xMem1 : ClassMember := ⟨"mem1", 1, .accessPrivate, false⟩
/-- `int mem2(int i = b);` -/
def xMem2 : ClassMember := ⟨"mem2", 2, .accessPrivate, false⟩
/-- `static int b;` -/
def xB : ClassMember := ⟨"b", 3, .accessPrivate, true⟩
/-- The class `X` of the example of /11. -/
def classX : Class := ⟨1, [xA, xMem1, xMem2, xB]⟩

/-- `int mem2(int i = b);` : the default argument names `X::b`, declared after
`mem2`, since a default argument is a complete-class context. -/
example : Class.memberVisibleAt classX .defaultArgument 2 "b" = some xB := by decide

/-- `X::b` is private but named by a member of `X`: accessible. -/
example : memberAccessible (defaultArgumentSite 1) 1 xB = true ∧
    memberAccessible nonMemberSite 1 xB = false := by decide

/-- `int mem1(int i = a);` is ill-formed for a different reason ([dcl.fct.default]/11:
the non-static member `a` is designated without an object); access to `a`
itself is granted since `mem1` is a member of `X`. -/
example : memberAccessible (defaultArgumentSite 1) 1 xA = true ∧
    memberDesignation_wf .unqualified = false := by decide

end Ex

/-! ## [dcl.fct.default]/12: default arguments and the function type -/

/-- The function type of a declaration with clause `c` and the given other
components; default arguments are not among them ([dcl.fct]/12, /1). -/
def declaredFunctionType (c : ParameterClause) (U : QualType) (cv : CV) (ref : RefQualifier) (ne : Bool) :
    FunctionTypeParts :=
  ⟨U, parameterTypeList c, c.variadic, cv, ref, ne⟩

/-- The type of a declaration does not change when default arguments are
added to its parameters: its parameter-type-list is the same. -/
theorem declaredFunctionType_independent_of_defaults (c c' : ParameterClause)
    (h : c.parameters.map (·.type) = c'.parameters.map (·.type)) (hv : c.variadic = c'.variadic)
    (U cv ref ne) :
    (declaredFunctionType c U cv ref ne).params = (declaredFunctionType c' U cv ref ne).params := by
  simp only [declaredFunctionType]
  exact functionType_independent_of_default_arguments c c' h hv

/-- The other components of the type are those given; default arguments
occur nowhere in them. -/
theorem declaredFunctionType_components (c : ParameterClause) (U : QualType) (cv : CV) (ref : RefQualifier)
    (ne : Bool) :
    (declaredFunctionType c U cv ref ne).ret = U ∧
      (declaredFunctionType c U cv ref ne).cv = cv ∧
      (declaredFunctionType c U cv ref ne).ref = ref ∧
      (declaredFunctionType c U cv ref ne).noexcept = ne := by
  simp [declaredFunctionType]

/-- A pointer to function initialized with a function whose declaration has a
default argument has the parameter-type-list of the declaration: `int f(int = 0)`
has type `int(int)`. -/
def pointerAssignment_wf (c : ParameterClause) (U : QualType) (target : FunctionTypeParts) : Bool :=
  functionTypesCompatible (declaredFunctionType c U {} none false) target

namespace Ex

/-- `int f(int = 0);` -/
def fDefault0 : ParameterClause :=
  .params [{ type := .unqual (.fundamental .int), default := some (literalDefault 0) }]

/-- `int (*p1)(int) = &f;` : OK. -/
example : pointerAssignment_wf fDefault0 (.unqual (.fundamental .int))
    ⟨.unqual (.fundamental .int), [.unqual (.fundamental .int)], false, {}, none, false⟩ = true := by decide

/-- `int (*p2)() = &f;` : error, type mismatch. -/
example : pointerAssignment_wf fDefault0 (.unqual (.fundamental .int))
    ⟨.unqual (.fundamental .int), [], false, {}, none, false⟩ = false := by decide

/-- `int j = f(1);` and `int k = f();` : both calls are well-formed, the second
uses the default `0`. -/
example : fillDefaultExprs (defaultExprs fDefault0) [.intLit 1] = some [.intLit 1] ∧
    fillDefaultExprs (defaultExprs fDefault0) [] = some [.intLit 0] := by decide

end Ex

/-! ## [dcl.fct.default]/12 (notes): default arguments of an overload set -/

/-- The default arguments available to a call of a candidate found by overload
resolution: those of every reachable declaration of the function that has the
candidate's host scope, by parameter position ([dcl.fct.default]/12 note,
[over.match.viable]). -/
def defaultsAvailableFor (reachable : List FunctionDeclaration) (candidate : FunctionDeclaration) :
    List (Nat × InitializerClause) :=
  (reachable.filter (fun r => r.hostScope == candidate.hostScope)).flatMap (fun r =>
    (withIndex (effectiveParameters r.clause)).filterMap (fun x => x.1.default.map (fun v => (x.2, v))))

/-- A call with `argc` arguments is viable for a candidate if `argc` does not
exceed its parameter count and every parameter at position `argc` or later
has a default argument in the available set (or is a pack). -/
def overloadCall_wf (reachable : List FunctionDeclaration) (candidate : FunctionDeclaration) (argc : Nat) : Bool :=
  let ps := effectiveParameters candidate.clause
  let ds := defaultsAvailableFor reachable candidate
  argc ≤ ps.length && (withIndex ps).all (fun x =>
    x.2 < argc || x.1.pack || ds.any (fun dv => dv.1 == x.2))

namespace Ex

/-- `void f(int, int);` -/
def g_f1 : FunctionDeclaration :=
  ⟨0, .params [{ type := .unqual (.fundamental .int) }, { type := .unqual (.fundamental .int) }], false⟩

/-- `void f(int, int = 7);` : the later declaration in the global scope. -/
def g_f2 : FunctionDeclaration :=
  ⟨0, .params [{ type := .unqual (.fundamental .int) },
    { type := .unqual (.fundamental .int), default := some (literalDefault 7) }], false⟩

/-- The default argument of the later declaration is available to a call of
either candidate: `f(3)` calls `f(3, 7)`. -/
example : (defaultsAvailableFor [g_f2, g_f1] g_f1).map (·.1) = [1] ∧
    overloadCall_wf [g_f2, g_f1] g_f1 1 = true := by decide

/-- `void m() { void f(int, int); f(4); }` : the outer declaration's default
argument has another host scope and is not available to the inner candidate;
the inner declaration `void f(int, int = 5);` makes `f(4)` well-formed. -/
example : overloadCall_wf [f2, fInnerNoDefault] fInnerNoDefault 1 = false ∧
    overloadCall_wf [fInnerDefault5, fInnerNoDefault] fInnerNoDefault 1 = true := by decide

/-- A candidate found through a using-declarator from which the declaration
providing the default argument is not reachable gets no default argument. -/
example : overloadCall_wf [g_f1] g_f1 1 = false := by decide

end Ex

/-! ## [dcl.fct.default]/13: default arguments in virtual calls -/

/-- A virtual function call through a pointer or reference whose static type
is that of `staticTypeDecl`'s class, invoking the final overrider
`finalOverrider`. -/
structure VirtualCall where
  /-- The declaration that determines the default arguments: the virtual
  function declared for the static type of the pointer or reference. -/
  staticTypeDecl : FunctionDeclaration
  /-- The final overrider that is actually invoked ([class.virtual]). -/
  finalOverrider : FunctionDeclaration
  /-- Number of supplied arguments. -/
  argc : Nat
  deriving Repr, Inhabited

/-- [dcl.fct.default]/13: the call is well-formed and its missing arguments
are supplied from the declaration of the virtual function determined by the
static type, never from the overriding function. -/
def VirtualCall.wf (v : VirtualCall) : Bool :=
  callWithDefaultArguments_wf v.staticTypeDecl.clause v.argc

/-- The default argument expressions used by the call, if it is well-formed. -/
def VirtualCall.defaultArgsUsed (v : VirtualCall) : List (Option InitExpr) :=
  if v.wf then (defaultExprs v.staticTypeDecl.clause).drop v.argc else []

namespace Ex

/-- `struct A { virtual void f(int a = 7); };` -/
def aF : FunctionDeclaration :=
  ⟨0, .params [{ type := .unqual (.fundamental .int), name := some "a", default := some (literalDefault 7) }], false⟩

/-- `struct B : public A { void f(int a); };` : no default argument, and none
is acquired from `A::f`. -/
def bF : FunctionDeclaration := ⟨1, .params [{ type := .unqual (.fundamental .int), name := some "a" }], false⟩

/-- `pa->f();` with `pa : A*` pointing to a `B`: OK, calls `pa->B::f(7)`. -/
example : ({ staticTypeDecl := aF, finalOverrider := bF, argc := 0 } : VirtualCall).wf = true ∧
    callWithDefaultArguments_wf bF.clause 0 = false ∧
    (effectiveParameters bF.clause).all (fun p => p.default.isNone) = true := by decide

/-- `pb->f();` with `pb : B*` : error, wrong number of arguments for `B::f()`. -/
example : ({ staticTypeDecl := bF, finalOverrider := bF, argc := 0 } : VirtualCall).wf = false := by decide

/-- `pb->f(1);` : OK. -/
example : ({ staticTypeDecl := bF, finalOverrider := bF, argc := 1 } : VirtualCall).wf = true := by decide

end Ex

end CppStd.Declarations.Part02

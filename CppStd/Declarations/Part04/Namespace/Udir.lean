import CppStd.Declarations.Part04.Namespace.General

/-!
# [namespace.udir]: using namespace directive

[declarations.tex] lines 8695–8908 (paragraphs 1–8) and its grammar.
-/

namespace CppStd.Declarations.Part04

/-- [namespace.udir] grammar: `attribute-specifier-seq? using namespace
nested-name-specifier? namespace-name ;` or `... using namespace
splice-specifier ;`. -/
inductive UsingDirective where
  /-- `using namespace nested-name-specifier? namespace-name ;` -/
  | named (attrs : List String) (nested : Option String) (target : String)
  /-- `using namespace splice-specifier ;` -/
  | splice (attrs : List String) (splice : String)
  deriving Repr, DecidableEq, Inhabited

/-- [namespace.udir]/1: the splice-specifier shall designate a namespace that
is not the global namespace. -/
def UsingDirective.spliceOk : UsingDirective → Bool
  | .named _ _ _ => true
  | .splice _ s => s != "global"

theorem spliceDirective_global_illFormed : UsingDirective.spliceOk (.splice [] "global") = false := rfl
theorem namedDirective_ok (n : String) : UsingDirective.spliceOk (.named [] none n) = true := rfl

/-- [namespace.udir]/1: the nested-name-specifier, namespace-name and
splice-specifier shall not be dependent. -/
def UsingDirective.nonDependent (dep : Bool) : Bool := !dep

/-- [namespace.udir]/2: a using-directive shall not appear in class scope,
but may appear in namespace scope or in block scope. -/
def UsingDirective.scopeOk (s : ScopeKind) : Bool :=
  match s with
  | .namespace | .block => true
  | _ => false

theorem usingDirective_classScope_illFormed : UsingDirective.scopeOk .class_ = false := rfl
theorem usingDirective_namespaceScope_ok : UsingDirective.scopeOk .namespace = true := rfl
theorem usingDirective_blockScope_ok : UsingDirective.scopeOk .block = true := rfl

def usingDirectiveScopeConformance (s : ScopeKind) : Conformance :=
  if UsingDirective.scopeOk s then .wellFormed else .illFormed

/-- [namespace.udir]/2 note: only namespace names are considered when
looking up a namespace-name in a using-directive. -/
def namespaceOnlyLookup (p : Program) (i : Nat) (n : String) : List Decl :=
  (p.namedIn i n).filter (fun d => d.kind == .namespace_)

theorem namespaceOnlyLookup_onlyNamespaces (p : Program) (i : Nat) (n : String) :
    ∀ d ∈ namespaceOnlyLookup p i n, d.kind = .namespace_ := by
  intro d hd
  have h : d ∈ p.namedIn i n ∧ d.kind = DeclKind.namespace_ := by simpa [namespaceOnlyLookup] using hd
  exact h.2

/-- [namespace.udir]/2: the attribute-specifier-seq appertains to the
using-directive. -/
def UsingDirective.attributesAppertainTo (u : UsingDirective) : UsingDirective := u

/-- [namespace.udir]/3 note: a using-directive makes the names in the
designated namespace usable in the scope in which the using-directive
appears after the using-directive; during unqualified name lookup, the names
appear as if declared in the nearest enclosing namespace which contains both
the using-directive and the designated namespace. -/
def nearestCommonAux (p : Program) (target : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, x =>
    if p.contains x target then some x
    else match (p.ns x).parent with
      | some par => nearestCommonAux p target fuel par
      | none => none

def nearestCommonEnclosing (p : Program) (directiveScope target : Nat) : Option Nat :=
  nearestCommonAux p target (p.length + 1) directiveScope

theorem nearestCommonEnclosing_self (p : Program) (x : Nat) (h : p.contains x x = true) :
    nearestCommonEnclosing p x x = some x := by
  simp only [nearestCommonEnclosing, nearestCommonAux, h]
  simp

/-- [namespace.udir]/4 note: a using-directive does not introduce any names.
The names of the designated namespace are merely *visible*: they remain
declared in the designated namespace and are not added to the declarations of
the scope containing the directive. -/
def namesVisibleThrough (p : Program) (directiveScope target : Nat) (n : String) : Bool :=
  !(p.namedIn target n).isEmpty && !(p.namedIn directiveScope n).any (fun d => d.entity ∈ (p.namedIn target n).map (·.entity))

theorem namesVisibleThrough_notIntroduced (p : Program) (i t : Nat) (n : String)
    (h : namesVisibleThrough p i t n = true) : ∀ d ∈ p.namedIn t n, d ∉ p.namedIn i n := by
  intro d hd hdi
  have he : d.entity ∈ (p.namedIn t n).map (·.entity) := List.mem_map_of_mem hd
  have ha : (p.namedIn i n).any (fun e => e.entity ∈ (p.namedIn t n).map (·.entity)) = true :=
    List.any_eq_true.mpr ⟨d, hdi, decide_eq_true_iff.mpr he⟩
  rw [namesVisibleThrough, Bool.and_eq_true, ha] at h
  simp at h

/-- [namespace.udir]/5 note: a using-directive is transitive: if a scope
contains a using-directive designating a namespace that itself contains
using-directives, the namespaces designated by those are also eligible. -/
def transitiveTargets (p : Program) (i : Nat) : List Nat :=
  p.activeTargets [i] []

/-- [namespace.udir]/6 note: declarations appearing after a
using-directive for that namespace can be found through it after they
appear (a snapshot of the program after the declaration includes it). -/
def visibleAfter (p : Program) (i : Nat) (n : String) : Bool :=
  ¬(unqualifiedLookup p [] [] i n == .notFound)

/-- [namespace.udir]/7 note: if name lookup finds declarations of a name in
two different namespaces, the declarations do not declare the same entity
and do not declare functions or function templates, the use of the name is
ill-formed; a variable, function or enumerator does not hide the name of a
class or enumeration declared in a different namespace. -/
def useConformance (r : LookupResult) : Conformance :=
  match r with
  | .ambiguous _ => .illFormed
  | _ => .wellFormed

theorem useConformance_ambiguous_illFormed (ds : List Decl) :
    useConformance (.ambiguous ds) = .illFormed := rfl

theorem useConformance_overloadSet_ok (ds : List Decl) :
    useConformance (.overloadSet ds) = .wellFormed := rfl

-- The example of [namespace.udir]/7: `X` found in two namespaces is an
-- error; `g` refers to the same entity in both; `h` is an overload set.
namespace UdirExamples

def varDecl (n : String) (e : Nat) : Decl := { name := n, kind := .variable, entity := e }
def fnDecl (n : String) (e : Nat) (ps : List CppType) : Decl :=
  { name := n, kind := .function false, entity := e, params := ps }
def classDecl (n : String) (e : Nat) : Decl := { name := n, kind := .type_ false, entity := e }

-- `X(1)`: a class `X` in A and a function `X(int)` in B.
#guard classify [classDecl "X" 1, fnDecl "X" 2 [CppType.fundamental .int]] ==
  .ambiguous [classDecl "X" 1, fnDecl "X" 2 [CppType.fundamental .int]]
#guard useConformance (classify [classDecl "X" 1, fnDecl "X" 2 [CppType.fundamental .int]]) ==
  .illFormed

-- `g()`: both declare the same entity (language linkage `C`): a unique entity.
#guard classify [fnDecl "g" 7 [], fnDecl "g" 7 []] == .overloadSet [fnDecl "g" 7 [], fnDecl "g" 7 []]

-- `h()`: two functions: an overload set, resolved by overload resolution.
#guard classify [fnDecl "h" 3 [], fnDecl "h" 4 [CppType.fundamental .int]] ==
  .overloadSet [fnDecl "h" 3 [], fnDecl "h" 4 [CppType.fundamental .int]]

-- The example of [namespace.udir]/5: `M::i` and `N::i` are both visible
-- from `f` via `using namespace N;` and `N`'s `using namespace M;`.
def progMN : Program :=
  -- 0: global, 1: M, 2: N (with udir to M), 3: f's block
  [ { parent := none }
  , { parent := some 0, decls := [varDecl "i" 1] }
  , { parent := some 0, decls := [varDecl "i" 2], udirs := [1] }
  , { parent := some 0, udirs := [2] } ]

#guard (transitiveTargets progMN 3).length == 2
#guard unqualifiedLookup progMN [] [2] 0 "i" == .ambiguous [varDecl "i" 2, varDecl "i" 1]
#guard useConformance (unqualifiedLookup progMN [] [2] 0 "i") == .illFormed

end UdirExamples

/-- [namespace.udir]/8 note: the order in which namespaces are considered and
the relationships among the namespaces implied by the using-directives do not
affect overload resolution; no function is excluded because another has the
same signature. -/
def overloadCandidates (p : Program) (i : Nat) (n : String) : List Decl :=
  (unqualifiedLookup p [] [] i n).candidates

/-- Structural equality test for overload results. -/
instance : BEq OverloadResult :=
  ⟨fun a b => match a, b with
    | .noMatch, .noMatch => true
    | .selected d, .selected e => d == e
    | .ambiguous ds, .ambiguous es => ds == es
    | _, _ => false⟩

-- Two candidates with the same signature are both best: the call is
-- iguous; neither is excluded because of the other.
#guard resolveOverloaded
    (UdirExamples.fnDecl "f" 1 [CppType.fundamental .int] ::
     UdirExamples.fnDecl "f" 2 [CppType.fundamental .int] :: [])
    [.int] ==
  .ambiguous [UdirExamples.fnDecl "f" 1 [CppType.fundamental .int],
    UdirExamples.fnDecl "f" 2 [CppType.fundamental .int]]

/-- With no candidates there is no viable function. -/
theorem resolveOverloaded_nil (args : List Fundamental) : resolveOverloaded [] args = .noMatch := rfl

-- Every candidate takes part: a candidate with a unique best rank is
-- ected even when other candidates with worse ranks precede it.
#guard resolveOverloaded
    (UdirExamples.fnDecl "g" 1 [CppType.fundamental .double] ::
     UdirExamples.fnDecl "g" 2 [CppType.fundamental .int] :: [])
    [.int] == .selected (UdirExamples.fnDecl "g" 2 [CppType.fundamental .int])

/-- No function is excluded because another has the same signature: all
candidates take part in resolution. -/
theorem overloadCandidates_allParticipate (p : Program) (i : Nat) (n : String) :
    (overloadCandidates p i n) = LookupResult.candidates (unqualifiedLookup p [] [] i n) := rfl

end CppStd.Declarations.Part04

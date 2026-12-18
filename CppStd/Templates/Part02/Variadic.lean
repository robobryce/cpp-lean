/-
Formalization of [temp.variadic] (Variadic templates).
-/
import CppStd.Templates.Part02.Decl

namespace CppStd.Templates.Part02

/-! ## Packs -/

/-- The type of a constant template argument value, as carried by the value. -/
def ConstValue.typeOf : ConstValue → Option QualType
  | .integral t _ => some (QualType.unqual (.fundamental t))
  | .floating t _ => some (QualType.unqual (.fundamental t))
  | .nullptr => some (QualType.unqual (.fundamental .nullptrT))
  | .metaInfo _ => none
  | .enum e _ => some (QualType.unqual (.enum e))
  | .pointer t _ => some t
  | .memberPointer c _ => some (QualType.unqual (.memberPointer c default))
  | .reference t _ => some t
  | .union _ _ | .class_ _ | .closure => none

/-- Is the template parameter a pack? -/
def TemplateParam.isPack : TemplateParam → Bool
  | .type_ _ p _ | .constant _ p _ | .tt _ _ p _ => p

/-- Does a template argument match a template parameter's kind? -/
def argumentMatches (p : TemplateParam) (a : TemplateArgument) : Bool :=
  match p, a with
  | .type_ _ _ _, .type _ => true
  | .constant ty _ _, .constant v => v.typeOf == some ty
  | .tt _ _ _ _, .template _ => true
  | _, _ => false

/-- [temp.variadic]/1: a template parameter pack accepts zero or more template arguments; a
non-pack parameter accepts exactly one. Matching consumes arguments
left to right; a pack takes a prefix of the remaining arguments of any length
such that the rest can be matched. -/
def matchTemplateArgs : List TemplateParam → List TemplateArgument → Bool
  | [], [] => true
  | [], _ :: _ => false
  | p :: ps, as =>
      if p.isPack then
        (List.range (as.length + 1)).any fun k =>
          (as.take k).all (argumentMatches p) && matchTemplateArgs ps (as.drop k)
      else match as with
        | a :: as' => argumentMatches p a && matchTemplateArgs ps as'
        | [] => false

/-- `template<class ... Types> struct Tuple` -/
def tupleHead : TemplateHead := ⟨[.type_ none true false], none⟩

/-- [temp.variadic]/1 (example): `Tuple<>`, `Tuple<int>` and `Tuple<int, float>` are well-formed. -/
example : matchTemplateArgs tupleHead.params [] = true := by decide
example : matchTemplateArgs tupleHead.params [.type (QualType.unqual (.fundamental .int))] = true := by decide
example : matchTemplateArgs tupleHead.params [.type (QualType.unqual (.fundamental .int)), .type (QualType.unqual (.fundamental .float))] = true := by decide

/-- [temp.variadic]/1 (example): `Tuple<0>` is an error: `0` is not a type. -/
example : matchTemplateArgs tupleHead.params [.constant (.integral .int 0)] = false := by decide

/-- A pack that is not last gets the arguments left over by the parameters after it. -/
example : matchTemplateArgs [.type_ none false false, .type_ none true false]
    [.type (QualType.unqual (.fundamental .int))] = true := by decide

example : matchTemplateArgs [.type_ none false false, .type_ none false false]
    [.type (QualType.unqual (.fundamental .int))] = false := by decide

/-- [temp.variadic]/2: a function parameter. -/
structure FunctionParam where
  /-- Is it a function parameter pack (`...`)? -/
  pack : Bool
  /-- The parameter's type. -/
  ty : TypePattern
  deriving Inhabited

/-- [temp.variadic]/2: a function parameter pack accepts zero or more function arguments; the
number of arguments is matched against the parameter list. -/
def matchFunctionArgs : List FunctionParam → Nat → Bool
  | [], 0 => true
  | [], _ => false
  | p :: ps, n =>
      if p.pack then (List.range (n + 1)).any fun k => matchFunctionArgs ps (n - k)
      else n > 0 && matchFunctionArgs ps (n - 1)

/-- `template<class ... Types> void f(Types ... args)` -/
def fParams : List FunctionParam := [{ pack := true, ty := .param 0 }]

/-- [temp.variadic]/2 (example): `f()` has no arguments, `f(1)` one, `f(2, 1.0)` two. -/
example : matchFunctionArgs fParams 0 = true ∧ matchFunctionArgs fParams 1 = true ∧ matchFunctionArgs fParams 2 = true := by
  decide

/-- [temp.variadic]/3: an `init-capture pack` introduces an `init-capture` for each element of
the pack expansion of its initializer; its number of elements is the number of
elements in that expansion. -/
structure InitCapturePack where
  /-- The identifier. -/
  name : String
  /-- The number of elements in the pack expansion of the initializer. -/
  initializerElements : Nat
  deriving Repr, DecidableEq, Inhabited

def InitCapturePack.numElements (p : InitCapturePack) : Nat := p.initializerElements

/-- [temp.variadic]/3 (example): `[...xs=args]` in `foo()` has zero elements and in `foo(1)` one. -/
example : ({ name := "xs", initializerElements := 0 } : InitCapturePack).numElements = 0 := by decide
example : ({ name := "xs", initializerElements := 1 } : InitCapturePack).numElements = 1 := by decide

/-- [temp.variadic]/4: a structured binding pack is an `sb-identifier` that introduces zero or
more structured bindings. -/
structure StructuredBindingPack where
  /-- The identifier. -/
  name : String
  /-- The number of elements of the initializer (e.g. the bound of `int(&)[2]`). -/
  initializerElements : Nat
  /-- The number of structured bindings declared before the pack. -/
  precedingBindings : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The pack introduces the bindings left over by the non-pack identifiers. -/
def StructuredBindingPack.numElements (p : StructuredBindingPack) : Nat :=
  p.initializerElements - p.precedingBindings

/-- [temp.variadic]/4 (example): `auto [...a] = foo()` has two elements. -/
example : ({ name := "a", initializerElements := 2, precedingBindings := 0 } : StructuredBindingPack).numElements = 2 := by decide

/-- [temp.variadic]/4 (example): `auto [b, c, ...d] = foo()` has zero elements. -/
example : ({ name := "d", initializerElements := 2, precedingBindings := 2 } : StructuredBindingPack).numElements = 0 := by decide

/-- [temp.variadic]/5: the four kinds of packs. -/
inductive PackKind where
  /-- A template parameter pack. -/
  | templateParameterPack
  /-- A function parameter pack. -/
  | functionParameterPack
  /-- An `init-capture` pack. -/
  | initCapturePack
  /-- A structured binding pack. -/
  | structuredBindingPack
  deriving Repr, DecidableEq, Inhabited

/-- A pack ([temp.variadic]/5): its kind, the parameter or declaration naming it, its
pattern and the arguments provided for it. -/
structure Pack where
  /-- Kind of pack. -/
  kind : PackKind
  /-- The pack's name (index of the template or function parameter, or
  identifier number). -/
  name : Nat
  /-- The scope of the declaration of the pack: it is expanded by an expansion
  whose point lies in that scope ([temp.variadic]/8). -/
  targetScope : Nat
  /-- The arguments provided for the pack. -/
  args : List Expr
  /-- For an `init-capture` or structured binding pack: the number of elements
  in the pack expansion of its initializer minus the number of non-pack
  elements. -/
  initializerElements : Nat
  deriving Inhabited

/-- [temp.variadic]/5: the number of elements of a template parameter pack or a function
parameter pack is the number of arguments provided for the parameter pack;
for an `init-capture` pack it is the number of elements in the pack expansion
of its initializer (and likewise for a structured binding pack). -/
def Pack.numElements (p : Pack) : Nat :=
  match p.kind with
  | .templateParameterPack | .functionParameterPack => p.args.length
  | .initCapturePack | .structuredBindingPack => p.initializerElements

/-! ## Pack expansions -/

/-- A context in which a pack expansion can occur, and the form of its pattern
([temp.variadic]/6, the list of bullets). -/
structure ExpansionContext where
  /-- The grammatical context. -/
  context : String
  /-- The pattern. -/
  pattern : String
  deriving Repr, DecidableEq, Inhabited

/-- [temp.variadic]/6: the table of contexts and patterns. -/
def packExpansionContexts : List ExpansionContext :=
  [ { context := "function parameter pack", pattern := "parameter-declaration without the ellipsis" }
  , { context := "using-declaration", pattern := "using-declarator" }
  , { context := "friend-type-declaration", pattern := "friend-type-specifier" }
  , { context := "template parameter pack that is a parameter-declaration", pattern := "parameter-declaration without the ellipsis" }
  , { context := "template parameter pack that is a type-parameter", pattern := "type-parameter without the ellipsis" }
  , { context := "template parameter pack that is a template template parameter", pattern := "type-tt-parameter, variable-tt-parameter or concept-tt-parameter without the ellipsis" }
  , { context := "initializer-list", pattern := "initializer-clause" }
  , { context := "base-specifier-list", pattern := "base-specifier" }
  , { context := "mem-initializer-list (base class)", pattern := "mem-initializer" }
  , { context := "template-argument-list", pattern := "template-argument" }
  , { context := "attribute-list", pattern := "attribute" }
  , { context := "annotation-list", pattern := "annotation" }
  , { context := "alignment-specifier", pattern := "alignment-specifier without the ellipsis" }
  , { context := "capture-list", pattern := "capture without the ellipsis" }
  , { context := "sizeof... expression", pattern := "identifier" }
  , { context := "pack-index-expression", pattern := "identifier" }
  , { context := "pack-index-specifier", pattern := "typedef-name" }
  , { context := "pack-index-template-name", pattern := "simple-template-name" }
  , { context := "fold-expression", pattern := "cast-expression containing an unexpanded pack" }
  , { context := "fold expanded constraint", pattern := "constraint of the fold expanded constraint" } ]

/-- The draft lists eighteen contexts; the template-parameter-pack bullet has three
sub-bullets, so the table has twenty rows. -/
example : packExpansionContexts.length = 20 := by decide

mutual
  /-- The parameters referenced by an expression (structural recursion; the
  list-valued helper keeps the recursion structural). -/
  def Expr.freeParams : Expr → List Nat
    | .intLit _ => []
    | .param i => [i]
    | .add a b | .sub a b | .mul a b => a.freeParams ++ b.freeParams
    | .call _ args => freeParamsList args
    | .lambda _ => []

  /-- Helper for `Expr.freeParams`. -/
  def freeParamsList : List Expr → List Nat
    | [] => []
    | a :: as => a.freeParams ++ freeParamsList as
end

mutual
  /-- Replace `param i` by `e` in an expression (structural recursion). -/
  def Expr.substitute : Nat → Expr → Expr → Expr
    | _, _, .intLit n => .intLit n
    | i, e, .param j => if j = i then e else .param j
    | i, e, .add a b => .add (Expr.substitute i e a) (Expr.substitute i e b)
    | i, e, .sub a b => .sub (Expr.substitute i e a) (Expr.substitute i e b)
    | i, e, .mul a b => .mul (Expr.substitute i e a) (Expr.substitute i e b)
    | i, e, .call f args => .call f (substituteList i e args)
    | _, _, .lambda k => .lambda k

  /-- Helper for `Expr.substitute`. -/
  def substituteList : Nat → Expr → List Expr → List Expr
    | _, _, [] => []
    | i, e, a :: as => Expr.substitute i e a :: substituteList i e as
end

/-- A pack expansion: a pattern and an ellipsis, at a point (a scope number)
of the program. -/
structure PackExpansion where
  /-- The pattern. -/
  pattern : Expr
  /-- The point of the expansion (scope number). -/
  point : Nat
  deriving DecidableEq, Inhabited

/-- [temp.variadic]/7: for determining whether a pack satisfies a rule regarding entities
other than packs, the pack is considered to be the entity resulting from
instantiating the pattern with the pack's i-th argument. -/
def Pack.consideredEntity (p : Pack) (expansion : PackExpansion) (i : Nat) : Expr :=
  Expr.substitute p.name (p.args.getD i (.intLit 0)) expansion.pattern

/-- [temp.variadic]/8: a pack whose name appears within the pattern of a pack expansion is
expanded by that expansion if the target scope of the declaration of the pack
contains the point of the expansion. -/
def PackExpansion.expands (exp : PackExpansion) (p : Pack) : Bool :=
  exp.pattern.freeParams.contains p.name && Nat.ble p.targetScope exp.point

/-- The packs expanded by an expansion. -/
def PackExpansion.expandedPacks : PackExpansion → List Pack → List Pack
  | _, [] => []
  | exp, p :: ps => if exp.expands p then p :: PackExpansion.expandedPacks exp ps else PackExpansion.expandedPacks exp ps

/-- [temp.variadic]/8: the packs named in the pattern that are not expanded by the expansion
(the *unexpanded packs* of the pattern). -/
def PackExpansion.unexpandedPacks : PackExpansion → List Pack → List Pack
  | _, [] => []
  | exp, p :: ps =>
      if exp.pattern.freeParams.contains p.name && !exp.expands p then p :: PackExpansion.unexpandedPacks exp ps
      else PackExpansion.unexpandedPacks exp ps

/-- The packs named in the pattern. -/
def PackExpansion.namedPacks : PackExpansion → List Pack → List Pack
  | _, [] => []
  | exp, p :: ps =>
      if exp.pattern.freeParams.contains p.name then p :: PackExpansion.namedPacks exp ps
      else PackExpansion.namedPacks exp ps

/-- [temp.variadic]/8: the pattern of a pack expansion shall name one or more packs that are
not expanded by a nested pack expansion; all packs expanded by an expansion
shall have the same number of arguments. -/
def PackExpansion.requirements (exp : PackExpansion) (packs : List Pack) : List Requirement :=
  [ { holds := !(exp.namedPacks packs).isEmpty }
  , { holds := ((exp.expandedPacks packs).map Pack.numElements |>.eraseDups).length ≤ 1 } ]

/-- [temp.variadic]/8: an appearance of the name of a pack that is not expanded is ill-formed. -/
def appearanceConformance (e : Expr) (inExpansion : PackExpansion) (packs : List Pack) : Conformance :=
  if packs.all fun p => !e.freeParams.contains p.name || inExpansion.expands p then .wellFormed else .illFormed

/-- The example's packs: `Args` (a template parameter pack) and `args` (a function parameter pack). -/
def packArgs : Pack := { kind := .templateParameterPack, name := 0, targetScope := 1, args := [.intLit 1], initializerElements := 0 }
def packRest : Pack := { kind := .functionParameterPack, name := 1, targetScope := 2, args := [.intLit 2, .intLit 3], initializerElements := 0 }
def gPacks : List Pack := [packArgs, packRest]

/-- [temp.variadic]/9: the instantiation of a pack expansion considers items `E_1, …, E_N`, where
`N` is the number of elements of the expanded packs; each `E_i` is the pattern
with each pack expansion parameter replaced by its i-th element. -/
def PackExpansion.instantiate (exp : PackExpansion) (packs : List Pack) : List Expr :=
  match (exp.expandedPacks packs).map Pack.numElements with
  | [] => []   -- no expanded packs: an empty expansion produces an empty list
  | n :: _ =>
      (List.range n).map fun i =>
        (exp.expandedPacks packs).foldl (fun e p => Expr.substitute p.name (p.args.getD i (.intLit 0)) e) exp.pattern

/-- [temp.variadic]/9: when `N` is zero the instantiation produces no elements. -/
theorem PackExpansion.instantiate_of_zero (exp : PackExpansion) (packs : List Pack)
    (h : ∀ p ∈ exp.expandedPacks packs, p.numElements = 0) : exp.instantiate packs = [] := by
  cases he : exp.expandedPacks packs with
  | nil => simp [PackExpansion.instantiate, he]
  | cons p ps =>
      have h0 : p.numElements = 0 := h p (by simp [he])
      simp only [PackExpansion.instantiate, he, List.map_cons, h0, List.range_zero, List.map_nil]

/-- [temp.variadic]/9 (example): `f(&rest ...)` with `rest` of two elements produces two items. -/
def packRest2 : Pack := { packRest with args := [.intLit 7, .intLit 8] }

example : ({ pattern := .call "f" [.param 1], point := 3 } : PackExpansion).expands packRest2 = true := by decide
example :
    ({ pattern := .call "f" [.param 1], point := 3 } : PackExpansion).instantiate [packRest2]
      = [.call "f" [.intLit 7], .call "f" [.intLit 8]] := by
  decide

/-- [temp.variadic]/9: the form of each element depends on the kind of pack. -/
def elementForm : PackKind → String
  | .templateParameterPack => "typedef-name, id-expression or template-name for the i-th template argument"
  | .functionParameterPack => "id-expression designating the i-th function parameter"
  | .initCapturePack => "id-expression designating the variable introduced by the i-th init-capture"
  | .structuredBindingPack => "id-expression designating the i-th structured binding"

/-- [temp.variadic]/10: the instantiation of a `sizeof...` expression produces an integral
constant with value `N`, the number of elements in the pack. -/
def sizeofPack (p : Pack) : Int := p.numElements

example : sizeofPack packRest = 2 := by decide

/-- [temp.variadic]/11, /12, /13: the instantiation of a `pack-index-expression`,
`pack-index-specifier` or `pack-index-template-name` with index `K` is the `K`-th
element `E_K` (`none` if out of range). -/
def packIndex (elems : List Expr) (k : Nat) : Option Expr := elems[k]?

example : packIndex [.intLit 7, .intLit 8] 1 = some (.intLit 8) := by decide
example : packIndex [.intLit 7, .intLit 8] 2 = none := by decide

/-- [temp.variadic]/14: the instantiation of an `alignment-specifier` with an ellipsis
produces `E_1 … E_N`. -/
def alignmentSpecifierExpansion (exp : PackExpansion) (packs : List Pack) : List Expr :=
  exp.instantiate packs

/-! ## Fold expressions -/

/-- A `fold-operator` ([expr.prim.fold]). -/
inductive FoldOp where
  /-- `&&` -/
  | andAnd
  /-- `||` -/
  | orOr
  /-- `,` -/
  | comma
  /-- `+` -/
  | plus
  /-- `*` -/
  | times
  deriving Repr, DecidableEq, Inhabited

/-- An operand of a fold: a constant or a pack element. -/
inductive FoldExpr where
  /-- A boolean constant. -/
  | bool (b : Bool)
  /-- An integer constant. -/
  | int (n : Int)
  /-- `a op b`. -/
  | op (op : FoldOp) (a b : FoldExpr)
  /-- The `i`-th pack element. -/
  | elem (i : Nat)
  /-- `void()`. -/
  | void
  deriving Repr, DecidableEq, Inhabited

/-- The form of a fold expression. -/
inductive FoldForm where
  /-- `(... op pack)` -/
  | unaryLeft
  /-- `(pack op ...)` -/
  | unaryRight
  /-- `(init op pack op ...)` -/
  | binaryLeft
  /-- `(... op pack op init)` -/
  | binaryRight
  deriving Repr, DecidableEq, Inhabited

/-- Left-associated `e_1 op e_2 op … op e_N`. -/
def foldl (op : FoldOp) : List FoldExpr → FoldExpr
  | [] => .void
  | e :: es => es.foldl (fun a b => .op op a b) e

/-- Right-associated `e_1 op (e_2 op ( … op e_N))`. -/
def foldr (op : FoldOp) : List FoldExpr → FoldExpr
  | [] => .void
  | e :: es => match es with
    | [] => e
    | _ => .op op e (foldr op es)

/-- The result of instantiating a fold expression. -/
inductive FoldResult where
  /-- The produced expression. -/
  | expr (e : FoldExpr)
  /-- The instantiation is ill-formed. -/
  | illFormed
  deriving Repr, DecidableEq, Inhabited

/-- [temp.variadic]/15, table `temp.fold.empty`: the value of a unary fold of an empty
sequence, if the operator is listed. -/
def emptyFoldValue : FoldOp → Option FoldExpr
  | .andAnd => some (.bool true)
  | .orOr => some (.bool false)
  | .comma => some .void
  | .plus | .times => none

/-- [temp.variadic]/15: instantiation of a `fold-expression` over the elements `E_1 … E_N`
with the (binary) init `E`. -/
def instantiateFold (form : FoldForm) (op : FoldOp) (init : Option FoldExpr) (elems : List FoldExpr) :
    FoldResult :=
  match form, elems with
  | .unaryLeft, [] => match emptyFoldValue op with
    | some v => .expr v
    | none => .illFormed
  | .unaryRight, [] => match emptyFoldValue op with
    | some v => .expr v
    | none => .illFormed
  | .unaryLeft, _ => .expr (foldl op elems)
  | .unaryRight, _ => .expr (foldr op elems)
  | .binaryLeft, _ => .expr (foldl op ((init.getD .void) :: elems))
  | .binaryRight, _ => .expr (match elems with
    | [] => init.getD .void
    | _ => .op op (foldr op elems) (init.getD .void))

/-- Value of a fold expression's constants. -/
def FoldExpr.value : FoldExpr → Option (Sum Bool Int)
  | .bool b => some (.inl b)
  | .int n => some (.inr n)
  | .op o a b => match a.value, b.value with
    | some (.inl x), some (.inl y) => some (.inl (match o with
      | .andAnd => x && y
      | .orOr => x || y
      | _ => x))
    | some (.inr x), some (.inr y) => some (.inr (match o with
      | .plus => x + y
      | .times => x * y
      | _ => x))
    | _, _ => none
  | .elem _ | .void => none

/-- The value of a fold instantiation, if it has one. -/
def FoldResult.value : FoldResult → Option (Sum Bool Int)
  | .expr e => e.value
  | .illFormed => none

/-- [temp.variadic]/15 (example): within `all(true, true, true, false)`, `(... && args)`
expands to `((true && true) && true) && false`, which evaluates to `false`. -/
example :
    (instantiateFold .unaryLeft .andAnd none [.bool true, .bool true, .bool true, .bool false]) =
      .expr (.op .andAnd (.op .andAnd (.op .andAnd (.bool true) (.bool true)) (.bool true)) (.bool false)) := by
  decide

example :
    ((instantiateFold .unaryLeft .andAnd none [.bool true, .bool true, .bool true, .bool false]).value) =
      some (Sum.inl false) := by decide

/-- Folding an empty sequence with an operator not listed in the table is ill-formed. -/
example : instantiateFold .unaryLeft .plus none [] = .illFormed := by decide

/-- Folding an empty sequence of `&&` is `true`; of `||`, `false`; of `,`, `void()`. -/
example : instantiateFold .unaryLeft .andAnd none [] = .expr (.bool true) := by decide
example : instantiateFold .unaryRight .orOr none [] = .expr (.bool false) := by decide
example : instantiateFold .unaryLeft .comma none [] = .expr .void := by decide

/-- [temp.variadic]/16: a fold expanded constraint ([temp.constr.fold]); it is not
instantiated: instantiation leaves it unchanged. -/
structure FoldExpandedConstraint where
  /-- The fold operator (`&&` or `||`). -/
  op : FoldOp
  /-- The pack. -/
  pack : Nat
  /-- The constraint of the fold expanded constraint. -/
  constraint : Constraint
  deriving Repr, DecidableEq, Inhabited

/-- [temp.variadic]/16 -/
def FoldExpandedConstraint.instantiate (c : FoldExpandedConstraint) : FoldExpandedConstraint := c

/-- [temp.variadic]/17: the instantiation of any other pack expansion produces a list of
elements; when `N` is zero, an empty list. -/
def otherExpansion (exp : PackExpansion) (packs : List Pack) : List Expr := exp.instantiate packs

/-- The base-specifier-list of `X<>`, where `template<class... T> struct X : T... { }`:
no base classes. -/
example : otherExpansion { pattern := .param 0, point := 1 } [{ kind := .templateParameterPack, name := 0, targetScope := 1, args := [], initializerElements := 0 }] = [] := by
  decide

end CppStd.Templates.Part02

import CppStd.Declarations.Part03.General

/-!
# The semantics of initializers ([dcl.init.general]/12, /15–21)

The dispatch of [dcl.init.general]/15 is an executable classification: given
the destination type and the initializer it determines which bullet applies,
including the per-element plans for arrays and aggregates initialized from a
parenthesized expression list. Overload resolution and the existence of
conversion sequences are parameters ([over.match], [conv]).
-/

namespace CppStd.Declarations.Part03

/-- The parts of overload resolution and conversion that [dcl.init] relies
on but are defined in [over.match] and [conv]. -/
structure Conversions where
  /-- Whether an implicit conversion sequence ([over.match.ics]) can be formed
  from an expression to a type (a standard conversion sequence or a
  user-defined conversion). -/
  implicitConv : Expr → InitType → Bool
  /-- Whether a standard conversion sequence ([conv]) exists from an
  expression's type to the destination type (no user-defined conversions). -/
  standardConv : Expr → InitType → Bool
  /-- Whether a class type `src` is the same class as, or is derived from,
  class type `dst` ([conv.ptr], [class.derived]). -/
  sameOrDerived : InitType → InitType → Bool
  /-- Whether user-defined conversions ([over.match.copy], [over.match.conv])
  can convert from the class type `src` to `dst`. -/
  userConv : InitType → InitType → Bool
  /-- Whether a user-defined conversion (a conversion function,
  [class.conv.fct]) can convert the expression's class type to the type. -/
  userConvExpr : Expr → InitType → Bool
  /-- Whether the element type of a character array may be initialized by a
  string literal of this kind ([dcl.init.string]/1). -/
  stringOk : StringLiteralKind → InitType → Bool

/-- A rough instance: scalar types are interconvertible, class types convert
to themselves, every string literal kind initializes its own character type,
and UTF-8 literals also initialize `char` and `unsigned char` arrays. -/
def simpleConversions : Conversions where
  implicitConv e T :=
    (e.ty.ty.isScalar && T.isScalar && !T.isEnum) || (e.ty.ty.isClass && T.isClass) ||
      (e.isStringLiteral && T.isArray) || ((e.ty.ty.isClass && T.isScalar && !T.isEnum)) ||
      (e.isStringLiteral && T.isScalar && T.toQualType.ty.isPointer)
  standardConv e T :=
    (e.ty.ty.isScalar && T.isScalar && !T.isEnum) || (e.ty.ty.isClass && T.isClass) ||
      (e.isStringLiteral && T.isScalar && T.toQualType.ty.isPointer)
  sameOrDerived src dst :=
    match src.classId?, dst.classId? with
    | some a, some b => a == b
    | _, _ => false
  userConv _ _ := false
  userConvExpr e T := e.ty.ty.isClass && T.isScalar && !T.isEnum
  stringOk k T :=
    match T with
    | .array e _ =>
        (k.charType.removeCV == e.toQualType) ||
          (k == .utf8 && (e.toQualType == charT || e.toQualType == ucharT))
    | _ => false

/-! ## Evaluation of initializers -/

/-- All expressions of an initializer ([dcl.init.general]/18): the evaluation
of all subexpressions of each `initializer-clause`. -/
def Initializer.exprs : Initializer → List Expr
  | .braceOrEqual c => c.exprs
  | .parens es => es

/-- [dcl.init.general]/12: if the entity being initialized does not have class
or array type, the `expression-list` in a parenthesized initializer shall be a
single expression. -/
def parensWellFormed (dest : InitType) (es : List Expr) : Bool :=
  dest.isClass || dest.isArray || es.length == 1

/-- The evaluation order of the expressions of an initializer. -/
inductive EvalOrder where
  /-- Left to right, each sequenced before the next. -/
  | inOrder
  /-- The order specified for function calls ([expr.call]): unspecified. -/
  | asFunctionCall
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.init.general]/19: if the destination type is not an aggregate and the
initializer is a parenthesized `expression-list`, the expressions are evaluated
in the order specified for function calls. For a braced initializer list the
order is the order of appearance ([dcl.init.list]/4), and for the elements of
an array ([dcl.init.general]/15) or of an aggregate ([dcl.init.aggr]/9) it is
element order. -/
def Initializer.evalOrder (tbl : ClassTable) (dest : InitType) : Initializer → EvalOrder
  | .parens _ => if dest.isAggregate tbl then .inOrder else .asFunctionCall
  | .braceOrEqual _ => .inOrder

/-! ## Immediate invocations ([dcl.init.general]/16) -/

/-- Uses of an enclosing initializer ([dcl.init.general]/16). -/
inductive InitUse where
  | functionCall | ctorDefinition | aggregateInit
  deriving Repr, DecidableEq, Inhabited

/-- Where the evaluation of an immediate invocation ([expr.const.imm]) that is
not evaluated where it appears takes place, and where it is checked for being
a constant expression. -/
inductive EvalPoint where
  /-- Evaluated where it appears. -/
  | atAppearance
  /-- Evaluated where the enclosing initializer is used. -/
  | atUse (use : InitUse)
  deriving Repr, DecidableEq, Inhabited

/-- An immediate invocation in an initializer that is a default argument
([dcl.fct.default]) or a `mem-initializer` ([class.mem.general]) is not
evaluated where it appears; it is evaluated and checked for being a constant
expression at the point where the enclosing initializer is used. -/
def InitContext.immediateEvalPoint (c : InitContext) : EvalPoint :=
  match c with
  | .defaultArgument => .atUse .functionCall
  | .memInitializer => .atUse .ctorDefinition
  | _ => .atAppearance

/-- Uses at which an immediate invocation is evaluated and checked. -/
def InitContext.immediateEvaluatedAt (c : InitContext) : List InitUse :=
  match c.immediateEvalPoint with
  | .atAppearance => []
  | .atUse u => [u]

/-! ## Designators ([dcl.init.general]/20) -/

mutual
  /-- Whether the designators of `ds` are pairwise distinct, given the names
  `seen` so far. -/
  def designatorsDistinctAux : List String → List DesignatedClause → Bool
    | _, [] => true
    | seen, d :: ds => !(seen.contains d.name) && designatorsDistinctAux (d.name :: seen) ds
  /-- The same `identifier` shall not appear in multiple `designator`s of a
  `designated-initializer-list`. -/
  def designatorsDistinct (ds : List DesignatedClause) : Bool := designatorsDistinctAux [] ds
end

theorem designatorsDistinct_singleton (d : DesignatedClause) : designatorsDistinct [d] := by
  simp [designatorsDistinct, designatorsDistinctAux]

theorem designatorsDistinct_repeat (d : DesignatedClause) :
    ¬ designatorsDistinct [d, d] := by
  simp [designatorsDistinct, designatorsDistinctAux]

/-! ## Deemed construction and destruction ([dcl.init.general]/21) -/

/-- When the deemed construction of an object occurs. -/
inductive DeemedConstruction where
  /-- The initialization is not a full-expression: when it completes. -/
  | whenInitializationCompletes
  /-- The initialization is a full-expression: when the evaluation of that
  full-expression completes ([basic.start.term]). -/
  | whenFullExpressionCompletes
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.init.general]/21: the deemed construction of an object occurs when
its initialization completes; for the purposes of [basic.start.term], if the
initialization is a full-expression, when the evaluation of that
full-expression completes. The object is deemed constructed even if it is of
non-class type or no constructor is invoked. -/
def deemedConstruction (initIsFullExpression : Bool) : DeemedConstruction :=
  if initIsFullExpression then .whenFullExpressionCompletes else .whenInitializationCompletes

/-- What destroying an object of type `T` does ([dcl.init.general]/21). -/
inductive DestructionEffect where
  /-- The destructor of the class is invoked. -/
  | destructor (cls : EntityId)
  /-- No effect other than ending the lifetime of the object ([basic.life]). -/
  | endsLifetime
  /-- Each element is destroyed, in the given (reverse subscript) order. -/
  | elements (order : List Nat)
  deriving Repr, DecidableEq

/-- Destroying an object of class type invokes the destructor of the class.
Destroying an object of scalar type has no effect other than ending the
lifetime of the object. Destroying an array destroys each element in reverse
subscript order. -/
def destructionEffect (T : InitType) : DestructionEffect :=
  match T with
  | .class_ _ i _ => .destructor i
  | .array _ (some n) => .elements ((List.range n).reverse)
  | .array _ none => .elements []
  | _ => .endsLifetime

theorem destructionEffect_array_reverse (n : Nat) :
    destructionEffect (.array (.scalar intT) (some n)) = .elements ((List.range n).reverse) := by
  simp [destructionEffect]

/-! ## The semantics of initializers ([dcl.init.general]/15) -/

/-- How one element of an array (or of an aggregate initialized from a
parenthesized expression list) is initialized. -/
inductive ElemInit where
  /-- Copy-initialized with the expression. -/
  | copyInit (e : Expr)
  /-- Initialized from its default member initializer. -/
  | fromDMI (c : InitClause)
  /-- Value-initialized. -/
  | valueInit
  deriving Repr, BEq

/-- The sub-cases of initializing a class type object. -/
inductive ClassInit where
  /-- The initializer expression is a prvalue whose cv-unqualified type is the
  destination type: it is used to initialize the object directly. -/
  | elidedPrvalue (e : Expr)
  /-- A constructor selected by overload resolution is called with the
  arguments. -/
  | ctor (ctorId : Nat) (args : List Expr)
  /-- No constructor is viable, the destination is an aggregate class and the
  initializer is a parenthesized expression list: aggregate initialization. -/
  | aggregateFromParens (elems : List ElemInit)
  /-- Copy-initialization by a user-defined conversion ([over.match.copy]). -/
  | userConv (e : Expr)
  /-- Ill-formed. -/
  | illFormed
  deriving Repr, BEq

/-- Which bullet of [dcl.init.general]/15 applies. -/
inductive InitStep where
  /-- The initializer is a `braced-init-list` or `= braced-init-list`:
  list-initialization ([dcl.init.list]). -/
  | listInit (b : BracedInitList)
  /-- The destination type is a reference type: see [dcl.init.ref]. -/
  | refInit (c : InitClause)
  /-- The destination type is a character array and the initializer a
  `string-literal`: see [dcl.init.string]. -/
  | stringInit (s : StringLiteral)
  /-- The initializer is `()` (after pack expansion): value-initialization. -/
  | valueInit
  /-- The destination type is an array: elements `i < k` are copy-initialized
  with the expressions, the rest value-initialized; the array of unknown
  bound gets `n` elements. -/
  | arrayInit (n : Nat) (elems : List ElemInit)
  /-- More expressions than array elements: ill-formed. -/
  | tooManyInitializers (k n : Nat)
  /-- The destination type is a class type. -/
  | classInit (c : ClassInit)
  /-- The source type is a class type: conversion functions are considered
  ([over.match.conv]). -/
  | convFunctions (e : Expr) (possible : Bool)
  /-- Direct-initialization of `bool` from `std::nullptr_t`: the value is `false`. -/
  | nullptrToBool
  /-- A standard conversion sequence converts the initializer expression; `possible`
  is false when the conversion cannot be done and the initialization is ill-formed. -/
  | standardConversion (e : Expr) (possible : Bool)
  /-- Ill-formed: the initializer does not have the required form. -/
  | illFormed
  deriving Repr, BEq

namespace InitStep

/-- Whether the step is well-formed. -/
def wellFormed : InitStep → Bool
  | .listInit _ | .refInit _ | .stringInit _ | .valueInit | .arrayInit _ _ | .classInit _ | .convFunctions _ _ => true
  | .tooManyInitializers _ _ | .illFormed => false
  | .standardConversion _ p => p
  | .nullptrToBool => true

end InitStep

/-- The single expression of an initializer, if it is one (possibly
parenthesized) expression ([dcl.init.general]/15: the source type is undefined
otherwise). -/
def Initializer.expr? : Initializer → Option Expr
  | .braceOrEqual (.expr e _) => some e
  | .parens [e] => some e
  | _ => none

/-- The elements of an aggregate of type `T`, if finite. -/
def aggregateElems (tbl : ClassTable) (T : InitType) : List Element :=
  (T.elementList? tbl).getD []

/-- Aggregate initialization from a parenthesized `expression-list` with
expressions `xs` ([dcl.init.general]/15): `e_i` is copy-initialized with
`x_i`; remaining elements use their default member initializers, if any, and
are value-initialized otherwise. Ill-formed if `k > n`. -/
def aggregateFromParens (tbl : ClassTable) (T : InitType) (xs : List Expr) : ClassInit :=
  let els := aggregateElems tbl T
  if xs.length > els.length then .illFormed
  else
    .aggregateFromParens ((els.zipIdx.map fun (e, i) =>
      if i < xs.length then .copyInit xs[i]! else
        match e.desc.dmi with
        | some c => .fromDMI c
        | none => .valueInit))

/-- The class type (if any) of an expression's type as an `InitType`;
non-class types are mapped to a scalar type. -/
def InitType.ofClassOrScalar (q : QualType) : InitType :=
  match q.ty with
  | .class_ i => .class_ q.cv i []
  | _ => .scalar q

/-- Class-type initialization ([dcl.init.general]/15, class bullet). -/
def classInit (tbl : ClassTable) (conv : Conversions) (dest : InitType) (kind : InitKind)
    (init : Initializer) : ClassInit :=
  let args := init.exprs
  let src := init.expr?
  let isAggregate := dest.isAggregate tbl
  let direct := kind == .direct
  let viaCtors (sub : ClassInit) : ClassInit :=
    match tbl.resolveCtor (dest.classId?.getD (cid 0)) args.length with
    | .selected id => .ctor id args
    | .noViable =>
        if isAggregate && init matches .parens _ then aggregateFromParens tbl dest args
        else sub
    | .ambiguous => .illFormed
  match src with
  | some e =>
      if e.cat == .prvalue && e.ty.ty.isClass && e.ty.removeCV == dest.toQualType.removeCV then .elidedPrvalue e
      else if direct || conv.sameOrDerived (InitType.ofClassOrScalar e.ty) dest then
        viaCtors .illFormed
      else
        let s := InitType.ofClassOrScalar e.ty
        if conv.userConv s dest then .userConv e else .illFormed
  | none => viaCtors .illFormed

/-- The semantics of an initializer for a destination of type `dest`
initialized in context `ctx` ([dcl.init.general]/15). -/
def initStep (tbl : ClassTable) (conv : Conversions) (dest : InitType) (ctx : InitContext)
    (init : Initializer) : InitStep :=
  let kind := ctx.initKind
  match init with
  -- If the initializer is a (non-parenthesized) braced-init-list or is
  -- = braced-init-list, the object or reference is list-initialized.
  | .braceOrEqual (.braced b) => .listInit b
  | _ =>
      if dest.isReference then
        .refInit (init.expr?.map InitClause.expr |>.getD (.braced .empty))
      else
        -- If the destination type is an array of characters ... and the
        -- initializer is a string-literal, see [dcl.init.string].
        if init matches .parens [] then .valueInit
        else match init.expr?, dest with
        | some (.str s), T =>
            if T.isArray && (conv.stringOk s.kind T) then .stringInit s
            else if T.isClass then .classInit (classInit tbl conv T kind init)
            else if T.isArray then .illFormed
            else .standardConversion (.str s) (conv.standardConv (.str s) T)
        | _, T =>
            if T.isArray then
              -- If the initializer is of the form ( expression-list ) ...
              match init with
              | .parens es =>
                  if es.isEmpty then .valueInit
                  else
                    let n := T.elementCount? tbl |>.getD es.length
                    if es.length > n then .tooManyInitializers es.length n
                    else
                      .arrayInit n ((List.range n).map fun i =>
                        if i < es.length then .copyInit es[i]! else .valueInit)
              | _ => .illFormed
            else if T.isClass then .classInit (classInit tbl conv T kind init)
            else
              match init.expr? with
              -- Otherwise, if the source type is a (possibly cv-qualified) class
              -- type, conversion functions are considered.
              | some e =>
                  if e.ty.ty.isClass then .convFunctions e (conv.userConv (InitType.ofClassOrScalar e.ty) T)
                  else if kind == .direct && e.ty.ty == .fundamental .nullptrT && T.toQualType == boolT then
                    .nullptrToBool
                  else .standardConversion e (conv.standardConv e T)
              | none => .illFormed

/-! ## Checks of [dcl.init.general]/15 on the draft's examples -/

-- `int a = 2;`, `int b = f(a);` and `int c(b);` initialize a scalar from a
-- single expression by a standard conversion.
#guard initStep emptyTable simpleConversions (.scalar intT) .braceOrEqual
  (Initializer.copyInit (.lit intT 2)) == .standardConversion (.lit intT 2) true
#guard initStep emptyTable simpleConversions (.scalar intT) .braceOrEqual
  (Initializer.directInit [.var "b" intT .lvalue 0]) == .standardConversion (.var "b" intT .lvalue 0) true

-- `T x = T(T(T()));` value-initializes `x`; `()` as an initializer
-- value-initializes.
#guard initStep emptyTable simpleConversions (.scalar intT) .braceOrEqual (.parens []) == .valueInit

-- `int x[2] = {1, 2}` is list-initialization.
#guard initStep emptyTable simpleConversions (.array (.scalar intT) (some 2)) .braceOrEqual
  (Initializer.directListInit (.list [.expr (.lit intT 1), .expr (.lit intT 2)])) ==
  .listInit (.list [.expr (.lit intT 1), .expr (.lit intT 2)])

-- `int a[3](1, 2);` copy-initializes the first two elements and
-- value-initializes the third; an array of unknown bound gets `k` elements.
#guard initStep emptyTable simpleConversions (.array (.scalar intT) (some 3)) .braceOrEqual
  (Initializer.directInit [.lit intT 1, .lit intT 2]) ==
  .arrayInit 3 [.copyInit (.lit intT 1), .copyInit (.lit intT 2), .valueInit]
#guard initStep emptyTable simpleConversions (.array (.scalar intT) none) .braceOrEqual
  (Initializer.directInit [.lit intT 1, .lit intT 2]) == .arrayInit 2 [.copyInit (.lit intT 1), .copyInit (.lit intT 2)]

-- Too many expressions is ill-formed.
#guard initStep emptyTable simpleConversions (.array (.scalar intT) (some 1)) .braceOrEqual
  (Initializer.directInit [.lit intT 1, .lit intT 2]) == .tooManyInitializers 2 1

-- `char cv[4] = "asdf";` goes to [dcl.init.string].
#guard initStep emptyTable simpleConversions (.array (.scalar charT) (some 4)) .braceOrEqual
  (Initializer.copyInit (.str ⟨.ordinary, "asdf".toList⟩)) == .stringInit ⟨.ordinary, "asdf".toList⟩

-- A reference destination goes to [dcl.init.ref].
#guard initStep emptyTable simpleConversions (.ref .lvalue intT) .braceOrEqual
  (Initializer.copyInit (.var "i" intT .lvalue 0)) == .refInit (.expr (.var "i" intT .lvalue 0))

-- [dcl.init.general]/12: a parenthesized initializer of a scalar has one
-- expression.
#guard parensWellFormed (.scalar intT) [.lit intT 1]
#guard !parensWellFormed (.scalar intT) [.lit intT 1, .lit intT 2]
#guard parensWellFormed (.array (.scalar intT) (some 2)) [.lit intT 1, .lit intT 2]

-- [dcl.init.general]/16: immediate invocations in default arguments and
-- `mem-initializer`s are evaluated where the initializer is used.
#guard InitContext.defaultArgument.immediateEvalPoint == .atUse .functionCall
#guard InitContext.memInitializer.immediateEvalPoint == .atUse .ctorDefinition
#guard InitContext.braceOrEqual.immediateEvalPoint == .atAppearance

-- [dcl.init.general]/19: evaluation order.
#guard (Initializer.directInit [.lit intT 1]).evalOrder emptyTable (.scalar intT) == .asFunctionCall
#guard (Initializer.directListInit (.list [.expr (.lit intT 1)])).evalOrder emptyTable (.scalar intT) == .inOrder
#guard (Initializer.directInit [.lit intT 1]).evalOrder emptyTable (.array (.scalar intT) (some 1)) == .inOrder

-- [dcl.init.general]/20.
#guard designatorsDistinct [{ name := "a", init := .expr (.lit intT 1) }, { name := "b", init := .expr (.lit intT 1) }]
#guard !designatorsDistinct [{ name := "a", init := .expr (.lit intT 1) }, { name := "a", init := .expr (.lit intT 2) }]

-- [dcl.init.general]/21: destroying an array destroys the elements in
-- reverse subscript order.
#guard destructionEffect (.array (.scalar intT) (some 3)) == .elements [2, 1, 0]
#guard destructionEffect (.class_ CV.none (cid 1) []) == .destructor (cid 1)
#guard destructionEffect (.scalar intT) == .endsLifetime
#guard deemedConstruction true == .whenFullExpressionCompletes
#guard deemedConstruction false == .whenInitializationCompletes

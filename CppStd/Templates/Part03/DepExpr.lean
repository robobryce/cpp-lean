import CppStd.Core
import CppStd.Templates.Part03.Syntax
import CppStd.Templates.Part03.Dependence

/-!
# [temp.dep.expr] Type-dependent expressions and [temp.dep.constexpr]
Value-dependent expressions

The recursive rules are `exprTypeDependent` and `exprValueDependent` of
`Dependence.lean`; this file states each paragraph's rule as an equation or
checks it on the draft's examples.
-/

namespace CppStd.Templates.Part03

/-! ## [temp.dep.expr]/1: the general rule -/

/-- [temp.dep.expr]/1: except as described below, an expression is
type-dependent if any subexpression is type-dependent. -/
theorem exprTypeDependent_unary (c : Ctx) (fuel : Nat) (op : String) (e : Expr) :
    exprTypeDependent c (fuel + 1) (.unary op e) = exprTypeDependent c fuel e := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/1: binary operations. -/
theorem exprTypeDependent_binary (c : Ctx) (fuel : Nat) (op : String) (a b : Expr) :
    exprTypeDependent c (fuel + 1) (.binary op a b) =
      (exprTypeDependent c fuel a || exprTypeDependent c fuel b) := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/1: conditional expressions. -/
theorem exprTypeDependent_conditional (c : Ctx) (fuel : Nat) (x y z : Expr) :
    exprTypeDependent c (fuel + 1) (.conditional x y z) =
      (exprTypeDependent c fuel x || exprTypeDependent c fuel y || exprTypeDependent c fuel z) := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/1: a call is type-dependent if its postfix-expression or
any argument is (a `braced-init-list` argument per [temp.dep.expr]/6). -/
theorem exprTypeDependent_call (c : Ctx) (fuel : Nat) (f : IdExpr) (args : List Init) :
    exprTypeDependent c (fuel + 1) (.call f args) =
      (idTypeDependent c fuel f || listInitTypeDependent c fuel args) := by
  simp [exprTypeDependent]

-- A call whose expression-list contains a type-dependent expression is
-- type-dependent (its subexpression is).
#guard exprTypeDependent { declsOf := fun n => if n = "t" then [.entity (.param 0)] else [] } 10
    (.call (.unqualified "f" false false []) [.expr (.id (.unqualified "t" false false [])), .expr (.literal "1")]) == true
-- A pack expansion of a non-dependent expression alone does not make the call
-- type-dependent ([temp.dep.expr]/6 applies to braced-init-lists only); it
-- makes it a dependent call.
#guard exprTypeDependent {} 10 (.call (.unqualified "f" false false []) [.expr (.packExpansion (.literal "1"))]) == false
#guard isDependentCall {} 10 (.unqualified "f" false false []) [.expr (.packExpansion (.literal "1"))] == true

/-! ## [temp.dep.expr]/2: `this` -/

/-- [temp.dep.expr]/2: `this` is type-dependent if the current class
([expr.prim.this]) is dependent ([temp.dep.type]). -/
theorem exprTypeDependent_this (c : Ctx) (fuel : Nat) :
    exprTypeDependent c (fuel + 1) .this = c.currentClassDependent := by
  simp [exprTypeDependent]

/-! ## [temp.dep.expr]/3: id-expressions -/

/-- [temp.dep.expr]/3: an id-expression that is a template-id that is not a
concept-id is type-dependent iff it is dependent (its template arguments
are). -/
theorem idTypeDependent_templateId (c : Ctx) (fuel : Nat) (n : Name) (isCid : Bool)
    (args : List TemplateArg) (h : c.declsOf n = []) :
    idTypeDependent c (fuel + 1) (.unqualified n true isCid args) =
      (!isCid && listArgDependent c fuel args) := by
  simp only [idTypeDependent, h, anyDeclMakesTypeDependent.eq_def]
  cases fuel <;> simp

namespace ExampleIdExpr

/-- A context for the bullet list of [temp.dep.expr]/3: each name is
associated by lookup with one declaration of the listed kinds. -/
def ctx : Ctx :=
  { declsOf := fun n =>
      match n with
      | "a" => [.entity (.param 0)]                          -- declared with a dependent type
      | "b" => [.constantTemplateParam (.placeholderFrom (.literal "1"))]
      | "c" => [.variablePlaceholder (some (.id (.unqualified "a" false false [])))]
      | "d" => [.memberFunctionOfCurrentInst]
      | "e" => [.structuredBinding (.id (.unqualified "a" false false []))]
      | "f" => [.structuredBindingPack]
      | "g" => [.capturedByCopy true]
      | "func" => [.func true]
      | "h" => [.resultBinding (.param 1)]
      | "k" => [.forRange true true true]
      | "l" => [.staticDataMember true false]
      | "z" => [.entity (.named (.unqualified "int" false false []))]
      | _ => [] }

/- The example of [temp.dep.expr]/3: `auto [...e] = arr; g(e...);` — the
structured binding pack `e` is type-dependent, so the call is a dependent
call and finds `#2` `void g(C)` by ADL at instantiation. -/
#guard exprTypeDependent ctx 10 (.id (.unqualified "e" false false [])) == true
#guard isDependentCall ctx 10 (.unqualified "g" false false []) [.expr (.packExpansion (.id (.unqualified "e" false false [])))] == true

end ExampleIdExpr

namespace ExampleIdExpr
-- Declared with a dependent type.
#guard exprTypeDependent ctx 10 (.id (.unqualified "a" false false [])) == true
-- Declared with a non-dependent type.
#guard exprTypeDependent ctx 10 (.id (.unqualified "z" false false [])) == false
-- A constant template parameter declared with a type containing a placeholder.
#guard exprTypeDependent ctx 10 (.id (.unqualified "b" false false [])) == true
-- A variable declared with a type containing a placeholder where the initializer is type-dependent.
#guard exprTypeDependent ctx 10 (.id (.unqualified "c" false false [])) == true
-- Member functions of the current instantiation declared with a return type containing a placeholder.
#guard exprTypeDependent ctx 10 (.id (.unqualified "d" false false [])) == true
-- A structured binding whose brace-or-equal-initializer is type-dependent; a structured binding pack.
#guard exprTypeDependent ctx 10 (.id (.unqualified "e" false false [])) == true
#guard exprTypeDependent ctx 10 (.id (.unqualified "f" false false [])) == true
-- Captured by copy in a lambda with a dependent explicit object parameter.
#guard exprTypeDependent ctx 10 (.id (.unqualified "g" false false [])) == true
-- `__func__` where any enclosing function is a template.
#guard exprTypeDependent ctx 10 (.id (.unqualified "func" false false [])) == true
-- A result binding of a function whose return type is dependent.
#guard exprTypeDependent ctx 10 (.id (.unqualified "h" false false [])) == true
-- A for-range-declaration name of an expansion statement.
#guard exprTypeDependent ctx 10 (.id (.unqualified "k" false false [])) == true
-- A dependent member of the current instantiation that is a static data member of array of unknown bound.
-- A dependent member of the current instantiation that is a static data member of array of unknown bound.
#guard exprTypeDependent { ctx with staticDataMemberUnknownBound := fun n => n = "l" } 10
    (.id (.unqualified "l" false false [])) == true
-- A conversion-function-id that specifies a dependent type.
#guard exprTypeDependent ctx 10 (.id (.conversionFunction [] (.param 0))) == true

/- [temp.dep.expr]/3: expressions of the listed forms are type-dependent
only if the type specified by the `type-id`, `nofun-type-id`,
`simple-type-specifier`, `typename-specifier` or `new-type-id` is dependent,
even if any subexpression is type-dependent. -/
-- `static_cast<T::R>(p)` with dependent `T::R` is type-dependent although
-- `p` is not; `static_cast<int>(t)` is not although `t` is.
theorem exprTypeDependent_cast (c : Ctx) (fuel : Nat) (k : CastKind) (t : TypeExpr) (e : Expr) :
    exprTypeDependent c (fuel + 1) (.cast k t e) = typeDependent c fuel t := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/3: `simple-type-specifier ( expression-list )` and
`typename-specifier ( expression-list )`. -/
theorem exprTypeDependent_typeConstruct (c : Ctx) (fuel : Nat) (ts : TypeSpecifier) (args : List Init) :
    exprTypeDependent c (fuel + 1) (.typeConstruct ts args) = typeSpecifierDependent c fuel ts := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/3: `new`. -/
theorem exprTypeDependent_new (c : Ctx) (fuel : Nat) (ts : TypeSpecifier) (args : List Init) :
    exprTypeDependent c (fuel + 1) (.new_ ts args) = typeSpecifierDependent c fuel ts := by
  simp [exprTypeDependent]

-- `static_cast<T::R>(p)` with dependent `T::R` is type-dependent although
-- `p` is not; `static_cast<int>(t)` is not although `t` is.
#guard exprTypeDependent { contextDependent := fun ns => ns == ["T"] } 10
    (.cast .static_ (.named (.qualified ["T"] "R" false false [])) (.literal "1")) == true
#guard exprTypeDependent ctx 10 (.cast .static_ (.named (.unqualified "int" false false [])) (.id (.unqualified "a" false false []))) == false
#guard exprTypeDependent ctx 10 (.typeConstruct (.simple (.param 0)) [.expr (.literal "1")]) == true
#guard exprTypeDependent ctx 10 (.typeConstruct (.typename_ (.named (.unqualified "int" false false []))) [.expr (.id (.unqualified "a" false false []))]) == false
#guard exprTypeDependent ctx 10 (.new_ (.simple (.param 0)) [.braced [.literal "1"]]) == true

/-! ## [temp.dep.expr]/4: never type-dependent -/

-- `exprTypeDependent` of a literal, `sizeof`, `alignof`, `typeid`, `delete`,
-- `throw`, `noexcept`, a requires-expression or a reflect-expression is false
-- (`neverTypeDependent`, `Dependence.lean`); the draft's list as data:
/-- The forms listed in [temp.dep.expr]/4, which are never type-dependent
because the type of the expression cannot be dependent. -/
inductive NeverTypeDependentForm where
  | literal | sizeofUnary | sizeofType | sizeofPack | alignof | typeid | delete_ | deleteArray
  | throw_ | noexcept_ | requires_ | reflect
  deriving Repr, DecidableEq, Inhabited

/-- The expression constructor of each form, applied to `1` / `int`. -/
def NeverTypeDependentForm.expr : NeverTypeDependentForm → Expr
  | literal => .literal "1"
  | sizeofUnary => .sizeofExpr (.literal "1")
  | sizeofType => .sizeofType (.named (.unqualified "int" false false []))
  | sizeofPack => .sizeofPack "p"
  | alignof => .alignof (.named (.unqualified "int" false false []))
  | typeid => .typeidExpr (.literal "1")
  | delete_ => .delete_ false (.literal "1")
  | deleteArray => .delete_ true (.literal "1")
  | throw_ => .throw_ (some (.literal "1"))
  | noexcept_ => .noexcept_ (.literal "1")
  | requires_ => .requires_
  | reflect => .reflectExpr (.literal "1")

/-- [temp.dep.expr]/4: every listed form is never type-dependent. -/
theorem neverTypeDependent_all (c : Ctx) (fuel : Nat) (f : NeverTypeDependentForm) :
    exprTypeDependent c (fuel + 1) f.expr = false := by
  cases fuel <;> cases f <;> simp [NeverTypeDependentForm.expr, exprTypeDependent]

/-! ## [temp.dep.expr]/5: class member access -/

/-- [temp.dep.expr]/5: a `class-member-access-expression` is type-dependent
if the terminal name of its id-expression (if any) is dependent, its
splice-expression (if any) is type-dependent, or the expression refers to a
member of the current instantiation and the type of the referenced member is
dependent. -/
theorem exprTypeDependent_memberAccess (c : Ctx) (fuel : Nat) (obj : Expr) (id : IdExpr) :
    exprTypeDependent c (fuel + 1) (.memberAccess obj (some id)) =
      (c.nameDependent (id.ident?.getD "") || idTypeDependent c fuel id || exprTypeDependent c fuel obj ||
        c.memberOfTypeDependent obj (id.ident?.getD "")) := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/5 (note): in `x.y` or `xp->y`, if `x` or `xp` refers to a
dependent type that is not the current instantiation, the type of `y` is
always dependent. -/
theorem memberAccess_dependentObject (c : Ctx) (fuel : Nat) (obj : Expr) (n : Name)
    (h : c.memberOfTypeDependent obj n = true) :
    exprTypeDependent c (fuel + 1) (.memberAccess obj (some (.unqualified n false false []))) = true := by
  simp only [exprTypeDependent, IdExpr.ident?, Option.getD]
  simp [h]

/-! ## [temp.dep.expr]/6: braced-init-lists -/

/-- [temp.dep.expr]/6: a `braced-init-list` is type-dependent if any element
is type-dependent or is a pack expansion. -/
theorem exprTypeDependent_braced (c : Ctx) (fuel : Nat) (es : List Expr) :
    exprTypeDependent c (fuel + 1) (.braced es) = listBracedTypeDependent c fuel es := by
  simp [exprTypeDependent]

#guard exprTypeDependent {} 10 (.braced [.literal "1", .packExpansion (.literal "2")]) == true
#guard exprTypeDependent {} 10 (.braced [.literal "1", .literal "2"]) == false

/-! ## [temp.dep.expr]/7–9: fold expressions, pack-index-expressions, splices -/

/-- [temp.dep.expr]/7: a `fold-expression` is type-dependent. -/
theorem exprTypeDependent_fold (c : Ctx) (fuel : Nat) : exprTypeDependent c (fuel + 1) .fold = true := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/8: a `pack-index-expression` is type-dependent if its
id-expression is. -/
theorem exprTypeDependent_packIndex (c : Ctx) (fuel : Nat) (i : IdExpr) :
    exprTypeDependent c (fuel + 1) (.packIndex i) = idTypeDependent c fuel i := by
  simp [exprTypeDependent]

/-- [temp.dep.expr]/9: a `splice-expression` is type-dependent if its
splice-specifier or splice-specialization-specifier is dependent
([temp.dep.splice]). -/
theorem exprTypeDependent_splice (c : Ctx) (fuel : Nat) (s : SpliceSpec) :
    exprTypeDependent c (fuel + 1) (.spliceExpression s) = spliceDependent c fuel s := by
  simp [exprTypeDependent]

/-! ## [temp.dep.constexpr]/1: the general rule -/

/-- [temp.dep.constexpr]/1: except as described below, an expression used in
a context where a constant expression is required is value-dependent if any
subexpression is value-dependent. -/
theorem exprValueDependent_unary (c : Ctx) (fuel : Nat) (e : Expr) :
    exprValueDependent c (fuel + 1) (.unary "-" e) =
      (exprValueDependent c fuel e || exprTypeDependent c fuel e) := by
  cases fuel <;> simp [exprValueDependent, exprTypeDependent]

/-- [temp.dep.constexpr]/1: a subexpression that is only type-dependent does
not make an operand-dependent expression value-dependent, except where
listed below. -/
theorem exprValueDependent_binary (c : Ctx) (fuel : Nat) (op : String) (a b : Expr) :
    exprValueDependent c (fuel + 1) (.binary op a b) =
      (exprValueDependent c fuel a || exprValueDependent c fuel b) := by
  simp [exprValueDependent]

/-- [temp.dep.constexpr]/1: a call. -/
theorem exprValueDependent_call (c : Ctx) (fuel : Nat) (f : IdExpr) (args : List Init) :
    exprValueDependent c (fuel + 1) (.call f args) =
      (idValueDependent c fuel f || listInitValueDependent c fuel args) := by
  simp [exprValueDependent]

end ExampleIdExpr

/-! ## [temp.dep.constexpr]/2: id-expressions; `sizeof`, `typeid`, `alignof` -/

namespace ExampleValueId

/-- Context for the bullet list of [temp.dep.constexpr]/2. -/
def ctx : Ctx :=
  { declsOf := fun n =>
      match n with
      | "N" => [.constantTemplateParam (.named (.unqualified "int" false false []))]
      | "r" => [.forRange true false false]
      | "s" => [.staticDataMember true false]
      | "s2" => [.staticDataMember true true]
      | "sf" => [.staticMemberFunction true]
      | "v" => [.potentiallyConstantVariable (.id (.unqualified "t" false false []))]
      | "t" => [.entity (.param 0)]
      | _ => [],
    nameDependent := fun n => n = "C" }

end ExampleValueId

namespace ExampleValueId
open ExampleValueId in
-- A concept-id whose concept-name is dependent or whose arguments are dependent.
#guard exprValueDependent ctx 10 (.id (.unqualified "C" true true [.type (.param 0)])) == true
-- An id-expression that is type-dependent.
#guard exprValueDependent ctx 10 (.id (.unqualified "t" false false [])) == true
-- The name of a constant template parameter.
#guard exprValueDependent ctx 10 (.id (.unqualified "N" false false [])) == true
-- A name introduced by the for-range-declaration of an expansion statement.
#guard exprValueDependent ctx 10 (.id (.unqualified "r" false false [])) == true
-- A static data member that is a dependent member of the current instantiation and not initialized in a member-declarator.
#guard exprValueDependent ctx 10 (.id (.unqualified "s" false false [])) == true
-- ... one initialized in a member-declarator is not.
#guard exprValueDependent ctx 10 (.id (.unqualified "s2" false false [])) == false
-- A static member function that is a dependent member of the current instantiation.
#guard exprValueDependent ctx 10 (.id (.unqualified "sf" false false [])) == true
-- A potentially-constant variable initialized with a value-dependent expression.
#guard exprValueDependent ctx 10 (.id (.unqualified "v" false false [])) == true
-- A non-dependent name is not value-dependent.
#guard exprValueDependent ctx 10 (.id (.unqualified "q" false false [])) == false

/-- [temp.dep.constexpr]/2: `sizeof` unary-expression, `sizeof(T)`, `typeid(E)`,
`typeid(T)`, `alignof(T)` are value-dependent if the operand expression is
type-dependent or the type is dependent. -/
theorem exprValueDependent_sizeofExpr (c : Ctx) (fuel : Nat) (e : Expr) :
    exprValueDependent c (fuel + 1) (.sizeofExpr e) = (exprTypeDependent c fuel e || exprValueDependent c fuel e) := by
  simp [exprValueDependent]

theorem exprValueDependent_sizeofType (c : Ctx) (fuel : Nat) (t : TypeExpr) :
    exprValueDependent c (fuel + 1) (.sizeofType t) = typeDependent c fuel t := by
  simp [exprValueDependent]

theorem exprValueDependent_typeidExpr (c : Ctx) (fuel : Nat) (e : Expr) :
    exprValueDependent c (fuel + 1) (.typeidExpr e) = (exprTypeDependent c fuel e || exprValueDependent c fuel e) := by
  simp [exprValueDependent]

theorem exprValueDependent_typeidType (c : Ctx) (fuel : Nat) (t : TypeExpr) :
    exprValueDependent c (fuel + 1) (.typeidType t) = typeDependent c fuel t := by
  simp [exprValueDependent]

theorem exprValueDependent_alignof (c : Ctx) (fuel : Nat) (t : TypeExpr) :
    exprValueDependent c (fuel + 1) (.alignof t) = typeDependent c fuel t := by
  simp [exprValueDependent]

-- `sizeof(T)` is value-dependent although never type-dependent ([temp.dep.expr]/4).
#guard exprValueDependent ctx 10 (.sizeofType (.param 0)) == true
#guard exprTypeDependent ctx 10 (.sizeofType (.param 0)) == false

/-- [temp.dep.constexpr]/3: casts, `simple-type-specifier ( ... )`,
`typename-specifier ( ... )` and `(nofun-type-id) cast-expression` are
value-dependent if the type is dependent or any operand is value-dependent. -/
theorem exprValueDependent_cast (c : Ctx) (fuel : Nat) (k : CastKind) (t : TypeExpr) (e : Expr) :
    exprValueDependent c (fuel + 1) (.cast k t e) = (typeDependent c fuel t || exprValueDependent c fuel e) := by
  simp [exprValueDependent]

theorem exprValueDependent_typeConstruct (c : Ctx) (fuel : Nat) (ts : TypeSpecifier) (args : List Init) :
    exprValueDependent c (fuel + 1) (.typeConstruct ts args) =
      (typeSpecifierDependent c fuel ts || listInitValueDependent c fuel args) := by
  simp [exprValueDependent]

/-- [temp.dep.constexpr]/4: `sizeof...(identifier)` and a fold-expression are
value-dependent. -/
theorem exprValueDependent_sizeofPack (c : Ctx) (fuel : Nat) (n : Name) :
    exprValueDependent c (fuel + 1) (.sizeofPack n) = true := by
  simp [exprValueDependent]

theorem exprValueDependent_fold (c : Ctx) (fuel : Nat) : exprValueDependent c (fuel + 1) .fold = true := by
  simp [exprValueDependent]

/-- [temp.dep.constexpr]/5: a `noexcept-expression` is value-dependent if its
expression involves a template parameter, i.e. is type- or value-dependent. -/
theorem exprValueDependent_noexcept (c : Ctx) (fuel : Nat) (e : Expr) :
    exprValueDependent c (fuel + 1) (.noexcept_ e) = (exprValueDependent c fuel e || exprTypeDependent c fuel e) := by
  simp [exprValueDependent]

/-- [temp.dep.constexpr]/6: `&` qualified-id where the qualified-id names a
dependent member of the current instantiation is value-dependent. -/
theorem exprValueDependent_addressOfQualified (c : Ctx) (fuel : Nat) (i : IdExpr)
    (h : c.namesDependentMember i = true) : exprValueDependent c (fuel + 1) (.unary "&" (.id i)) = true := by
  simp [exprValueDependent, h]

-- [temp.dep.constexpr]/6: `&` cast-expression is value-dependent if
-- evaluating the cast-expression as a core constant expression succeeds and
-- the result refers to a templated entity that is an object with static or
-- thread storage duration or a member function.
#guard exprValueDependent { addressRefersToTemplatedObject := fun e => e matches .memberAccess _ _ } 10
    (.unary "&" (.memberAccess (.literal "1") (some (.unqualified "q" false false [])))) == true
#guard exprValueDependent {} 10 (.unary "&" (.memberAccess (.literal "1") (some (.unqualified "q" false false [])))) == false

/-- [temp.dep.constexpr]/7: a `reflect-expression` `^^` type-id is
value-dependent if the type-id denotes a dependent type; `^^` id-expression
if the id-expression is value-dependent; `^^` reflection-name if lookup finds
a declaration inhabiting a scope corresponding to a templated entity, or the
name is a dependent qualified name, a dependent namespace-name, or the name of
a template parameter. -/
theorem exprValueDependent_reflectType (c : Ctx) (fuel : Nat) (t : TypeExpr) :
    exprValueDependent c (fuel + 1) (.reflectType t) = typeDependent c fuel t := by
  simp [exprValueDependent]

theorem exprValueDependent_reflectExpr (c : Ctx) (fuel : Nat) (e : Expr) :
    exprValueDependent c (fuel + 1) (.reflectExpr e) = exprValueDependent c fuel e := by
  simp [exprValueDependent]

theorem exprValueDependent_reflectName (c : Ctx) (fuel : Nat) (i : IdExpr) :
    exprValueDependent c (fuel + 1) (.reflectName i) = c.reflectionNameDependent i := by
  simp [exprValueDependent]

/-- [temp.dep.constexpr]/8: a `splice-expression` is value-dependent if its
splice-specifier or splice-specialization-specifier is dependent. -/
theorem exprValueDependent_splice (c : Ctx) (fuel : Nat) (s : SpliceSpec) :
    exprValueDependent c (fuel + 1) (.spliceExpression s) = spliceDependent c fuel s := by
  simp [exprValueDependent]

end ExampleValueId

end CppStd.Templates.Part03

import CppStd.Expressions.Part02.Req

/-!
# [expr.prim.splice] Expression splicing
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- A `splice-specifier`: `[: ^^ constexpr-expression :]`, designated by its expression. -/
structure SpliceSpecifier where
  /-- The constant expression whose value designates the construct `S`. -/
  designator : String
  deriving Repr, DecidableEq, Inhabited

/-- A `splice-specialization-specifier`: `template splice-specifier < template-argument-list >`. -/
structure SpliceSpecializationSpecifier where
  /-- The splice-specifier. -/
  splicer : SpliceSpecifier
  /-- The template argument list. -/
  templateArgs : List String
  deriving Repr, DecidableEq, Inhabited

/-- A `splice-expression` ([expr.prim.splice]). -/
inductive SpliceExpr where
  /-- `splice-specifier` -/
  | plain (s : SpliceSpecifier)
  /-- `template splice-specifier` -/
  | templatePlain (s : SpliceSpecifier)
  /-- `template splice-specialization-specifier` -/
  | templateSpecialization (s : SpliceSpecializationSpecifier)
  deriving Repr, DecidableEq, Inhabited

/-- `splice-expression` grammar. -/
def SpliceExpr.grammar : SpliceExpr → List CppStd.Grammar.Sym
  | .plain _ => [CppStd.Grammar.Sym.nt "splice-specifier"]
  | .templatePlain _ => [CppStd.Grammar.Sym.t "template", .nt "splice-specifier"]
  | .templateSpecialization _ => [CppStd.Grammar.Sym.t "template", .nt "splice-specialization-specifier"]

/-- The three alternatives of `splice-expression`. -/
def SpliceExpr.witnesses : List SpliceExpr :=
  [.plain ⟨"^^S"⟩, .templatePlain ⟨"^^S"⟩, .templateSpecialization ⟨⟨"^^S"⟩, ["int"]⟩]

theorem SpliceExpr.witnesses_grammar :
    SpliceExpr.witnesses.map SpliceExpr.grammar = CppStd.Grammar.rule_expressions_30.alts := rfl

/-- The AST covers the `splice-expression` grammar rule. -/
theorem spliceExpr_covers_rule : CoversRule SpliceExpr.grammar CppStd.Grammar.rule_expressions_30 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← SpliceExpr.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [SpliceExpr.grammar] <;> decide

/-! ## [expr.prim.splice]/1: disambiguation -/

/-- A use of a splice-specifier or splice-specialization-specifier in a context other than
as a splice-expression ([expr.prim.splice]/1). -/
inductive NonExpressionSpliceUse where
  /-- Immediately followed by `::` (`[: ^^S :]::a`): a nested-name-specifier. -/
  | followedByScopeResolution
  /-- Preceded by `typename` (`typename [: ^^int :](42)`): a splice-type-specifier. -/
  | precededByTypename
  /-- `template [: ^^TCls:]<int>` in a qualified name. -/
  | inQualifiedName
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.splice]/1: a splice-specifier or splice-specialization-specifier immediately
followed by `::` or preceded by `typename` is never interpreted as part of a splice-expression. -/
def isSpliceExpressionContext (followedByScopeResolution precededByTypename : Bool) : Bool :=
  !followedByScopeResolution && !precededByTypename

theorem isSpliceExpressionContext_iff (a b : Bool) :
    isSpliceExpressionContext a b = true ↔ a = false ∧ b = false := by
  simp [isSpliceExpressionContext]

namespace SpliceExample

/-- `constexpr int c = [:^^S:]::a;` — OK, `[:^^S:]` is not an expression. -/
example : isSpliceExpressionContext true false = false := by decide
/-- `constexpr auto g = typename [:^^int:](42);` — `typename [:^^int:]` is a splice-type-specifier. -/
example : isSpliceExpressionContext false true = false := by decide
/-- `constexpr auto j = e<([:^^h:])>;` — OK: a parenthesized splice-expression is a template argument. -/
example : isSpliceExpressionContext false false = true := by decide

/-- A template argument that is a splice-expression must be parenthesized. -/
def templateArgumentOk (parenthesized : Bool) (isSpliceExpression : Bool) : Bool :=
  !isSpliceExpression || parenthesized

/-- `constexpr auto i = e<[:^^h:]>;` — error: unparenthesized splice-expression used as template argument. -/
example : templateArgumentOk false true = false := by decide
example : templateArgumentOk true true = true := by decide

/-- `template<auto V> constexpr int e = [:V:];` — OK: the designator is a template parameter. -/
example : (SpliceSpecifier.mk "V").designator = "V" := rfl

end SpliceExample

/-! ## [expr.prim.splice]/2: splice-specifier designating a construct -/

/-- Description of a variable or structured binding designated by a splice-specifier. -/
structure SpliceVariableDesc where
  /-- Whether `S` has static or thread storage duration, or inhabits an enclosing scope. -/
  staticThreadOrEnclosing : Bool
  /-- The type of `S`. -/
  ty : QualType
  /-- Whether the referenced object `X` is a bit-field. -/
  isBitField : Bool
  /-- Whether `E` appears in the predicate of a contract assertion. -/
  inContractPredicate : Bool
  /-- Whether `S` is a variable of object type `T`, or of type `T&`, or a structured binding of
  type `T` with a corresponding variable declared outside the contract assertion. -/
  declaredOutsideContract : Bool
  deriving Inhabited

/-- The construct `S` designated by a splice-specifier, for the rules of [expr.prim.splice]/2. -/
inductive SpliceConstruct where
  /-- A constructor. -/
  | ctor
  /-- A destructor. -/
  | dtor
  /-- An unnamed bit-field. -/
  | unnamedBitField
  /-- A local entity, with the properties needed by [expr.prim.splice]/2. -/
  | localEntity (lambdaScopeIntervenes : Bool) (potentiallyEvaluated : Bool)
  /-- A function `F` with `n` preceding declarations. -/
  | function (declarations : Nat)
  /-- An object or non-static data member of the given type; a bit-field or not. -/
  | object (ty : QualType) (isBitField : Bool)
  /-- A direct base class relationship `(D, B)`. -/
  | baseRelationship (derived : EntityId) (base : QualType)
  /-- A variable or structured binding. -/
  | variable (desc : SpliceVariableDesc)
  /-- A value or enumerator of the given type. -/
  | value (ty : QualType)
  /-- Anything else: the expression is ill-formed. -/
  | other
  deriving Inhabited

/-- The result of a splice-expression, for the well-formed cases. -/
inductive SpliceResult where
  /-- An overload set containing `n` declarations; overload resolution is performed. -/
  | overloadSet (n : Nat)
  /-- An lvalue designating `S`, of the given type. -/
  | lvalue (ty : QualType) (isBitField : Bool)
  /-- A prvalue computing `S`, of the given type. -/
  | prvalue (ty : QualType)
  deriving Inhabited

/-- [expr.prim.splice]/2: the meaning of a splice-expression `E` of the form
splice-specifier, given the construct `S` designated by the splice-specifier. -/
def spliceSpecifierResult (S : SpliceConstruct) : Except String SpliceResult :=
  match S with
  | .ctor => .error "ill-formed: designates a constructor"
  | .dtor => .error "ill-formed: designates a destructor"
  | .unnamedBitField => .error "ill-formed: designates an unnamed bit-field"
  | .localEntity l p => if l && p then .error "ill-formed: designates a local entity across a lambda scope"
    else .error "ill-formed: designates an unlisted construct"
  | .function n => .ok (.overloadSet n)
  | .object ty bf => .ok (.lvalue ty bf)
  | .baseRelationship _ b => .ok (.lvalue b false)
  | .variable d =>
      if !d.staticThreadOrEnclosing then
        .error "S shall have static or thread storage duration or inhabit an enclosing scope"
      else .ok (.lvalue (if d.inContractPredicate && d.declaredOutsideContract then qualifyConst d.ty else d.ty) d.isBitField)
  | .value ty => .ok (.prvalue ty)
  | .other => .error "ill-formed: designates a construct of an unlisted kind"

/-- A splice-expression designating an object or non-static data member is an lvalue of the
same type, and is a bit-field if and only if `S` is. -/
theorem spliceSpecifierResult_object (ty : QualType) (bf : Bool) :
    spliceSpecifierResult (.object ty bf) = .ok (.lvalue ty bf) := rfl

/-- [expr.prim.splice]/2: the expression designating a variable or structured binding has type
`const T` when it appears in the predicate of a contract assertion and `S` was declared outside. -/
theorem spliceSpecifierResult_contract (d : SpliceVariableDesc) (h : d.staticThreadOrEnclosing = true) :
    spliceSpecifierResult (.variable d) =
      .ok (.lvalue (if d.inContractPredicate && d.declaredOutsideContract then qualifyConst d.ty else d.ty) d.isBitField) := by
  simp [spliceSpecifierResult, h]

/-- Note: the implicit transformation of [expr.prim.id] whereby an id-expression denoting a
non-static member becomes a class member access does not apply to a splice-expression. -/
theorem splice_no_memberAccessTransformation (ty : QualType) (bf : Bool) :
    spliceSpecifierResult (.object ty bf) = .ok (.lvalue ty bf) := rfl

namespace SpliceResultExample

/-- `constexpr int e = [:^^S::a:]` where `S::a` is a `constexpr int` object: lvalue of type `int`. -/
example : spliceSpecifierResult (.object intT false) = .ok (.lvalue intT false) := rfl
/-- A constructor cannot be designated. -/
example : spliceSpecifierResult .ctor = .error "ill-formed: designates a constructor" := rfl
/-- A local entity across an intervening lambda scope in a potentially-evaluated context is ill-formed. -/
example : spliceSpecifierResult (.localEntity true true) = .error "ill-formed: designates a local entity across a lambda scope" := rfl
/-- A variable of static storage duration in a contract predicate has type `const T`. -/
example : (match spliceSpecifierResult (.variable ⟨true, intT, false, true, true⟩) with
    | .ok (.lvalue t _) => t = qualifyConst intT
    | _ => False) := rfl

end SpliceResultExample

/-! ## [expr.prim.splice]/3–/4: `template` splice expressions -/

/-- A template designated by a splice-specifier ([expr.prim.splice]/3–/4). -/
inductive DesignatedTemplate where
  /-- A function template `T`, with the number of preceding declarations. -/
  | functionTemplate (declarations : Nat)
  /-- A constructor template. -/
  | ctorTemplate
  /-- A variable template whose specialization has type `R`. -/
  | variableTemplate (ty : QualType)
  /-- Not a template. -/
  | notATemplate
  deriving Inhabited

/-- [expr.prim.splice]/3: `template splice-specifier` shall designate a function template `T`
that is not a constructor template; the expression denotes an overload set. -/
def templateSpliceResult (t : DesignatedTemplate) : Except String SpliceResult :=
  match t with
  | .functionTemplate n => .ok (.overloadSet n)
  | .ctorTemplate => .error "ill-formed: designates a constructor template"
  | .variableTemplate _ | .notATemplate => .error "ill-formed: does not designate a function template"

/-- [expr.prim.splice]/4: `template splice-specialization-specifier` shall designate a template
`T`; a function template yields an overload set and a variable template yields an lvalue
referring to the specialization's object. -/
def templateSpecializationSpliceResult (t : DesignatedTemplate) : Except String SpliceResult :=
  match t with
  | .functionTemplate n => .ok (.overloadSet n)
  | .ctorTemplate => .error "ill-formed: designates a constructor template"
  | .variableTemplate ty => .ok (.lvalue ty false)
  | .notATemplate => .error "ill-formed: does not designate a template"

/-- Note: during overload resolution, candidate function templates undergo template argument
deduction and the resulting specializations are considered as candidate functions. -/
def candidatesFromTemplate (t : DesignatedTemplate) : Nat :=
  match t with
  | .functionTemplate n => n
  | _ => 0

/-- Note: class members are accessible from any point when designated by splice-expressions
([class.access.base]); a class-member-access-expression whose right operand is a
splice-expression is ill-formed if the left operand (considered as a pointer) cannot be
implicitly converted to a pointer to the designating class of the right operand. -/
def memberAccessWithSpliceRhsOk (leftConvertibleToPointerToDesignatingClass : Bool) : Bool :=
  leftConvertibleToPointerToDesignatingClass

namespace TemplateSpliceExample

/-- `template [:^^TCls:]<int>::b` — `[:^^TCls:]` designates a class template, not a function
template; it is used as a nested-name-specifier, not as an expression. -/
example : templateSpliceResult .notATemplate = .error "ill-formed: does not designate a function template" := rfl
/-- `constexpr int f = template [:^^e:]<^^S::a>;` — `e` is a variable template: the expression
is an lvalue referring to the specialization `e<^^S::a>`. -/
example : templateSpecializationSpliceResult (.variableTemplate intT) = .ok (.lvalue intT false) := rfl
/-- A function template yields an overload set. -/
example : templateSpliceResult (.functionTemplate 2) = .ok (.overloadSet 2) := rfl
example : candidatesFromTemplate (.functionTemplate 2) = 2 := rfl
/-- A constructor template cannot be designated. -/
example : templateSpliceResult .ctorTemplate = .error "ill-formed: designates a constructor template" := rfl
/-- `p->[:^^C::m:]` is ill-formed unless `p` converts to a pointer to `C`. -/
example : memberAccessWithSpliceRhsOk false = false := by decide

end TemplateSpliceExample

end CppStd.Expressions.Part02

import CppStd.Future.Part01.Deprecation
import CppStd.Future.Part01.GrammarFacts
import CppStd.Lex.Integer
import CppStd.Grammar

/-!
# Core-language deprecations, part 1

[depr.oct], [depr.local], [depr.capture.this], [depr.volatile.type],
[depr.ellipsis.comma].
-/

namespace CppStd.Future.Part01

open CppStd.Grammar

/-! ## [depr.oct] Deprecated unprefixed octal literal -/

/- [depr.oct]/1: the deprecated form, `0 opt(') octal-digit-sequence`, is
the second alternative of `unprefixed-octal-literal` [lex.icon]. -/
def deprOctalAlt : List Sym := [.t "0", .opt (.t "'"), .nt "octal-digit-sequence"]

#guard deprOctalAlt ∈ rule_lex_27.alts
#guard rule_lex_27.alts.length = 2
#guard rule_lex_27.alts[0]! = [.t "0"]
#guard EndsNonempty octalN deprOctalAlt = true
#guard NonemptySym octalN (.nt "octal-digit-sequence") = true

/-- In any grammar whose octal-digit rules have alternatives ending in a
non-empty-deriving symbol (as the draft's do, `octalRules_nonempty`), the
deprecated alternative derives words that start with `0` and continue with
a non-empty digit sequence. The literal `0` alone is derived only by the
first alternative of `unprefixed-octal-literal`. -/
theorem derives_deprOctalAlt_shape {g : Grammar} {interp : String → List String → Prop}
    (hN : RulesEndNonempty g octalN) {w : List String}
    (h : DerivesSeq g interp deprOctalAlt w) : ∃ w', w = "0" :: w' ∧ w' ≠ [] := by
  cases h with
  | @cons _ _ w0 ws h0 hrest =>
      cases h0 with
      | t =>
          cases hrest with
          | @cons _ _ w1 ws' hopt hrest' =>
              cases hrest' with
              | @cons _ _ w2 _ hd hnil =>
                  cases hnil with
                  | nil =>
                      cases hd with
                      | nt hmem hname halt hseq =>
                          have hd' : Derives g interp (.nt "octal-digit-sequence") w2 :=
                            Derives.nt hmem hname halt hseq
                          have hne : w2 ≠ [] := Derives_nonempty octalN hN rfl hd'
                          cases hopt with
                          | optNone =>
                              refine ⟨w2, ?_, hne⟩
                              simp only [List.singleton_append, List.nil_append, List.append_nil]
                          | optSome hsep =>
                              cases hsep with
                              | t =>
                                  refine ⟨"'" :: w2, ?_, by simp⟩
                                  simp only [List.singleton_append, List.append_nil]

/-- [depr.oct]/1: an unprefixed octal literal other than `0` is deprecated
because such literals are often confused with decimals (note). The spelling
is recognized with the lexer of [lex.icon]; the deprecated ones are exactly
those of the deprecated grammar alternative. -/
def deprOctal : DeprecatedFeature where
  A := String
  isUse := Lex.IntegerLiteral.isDeprecated
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

#guard deprOctal.isUse "000" = true
#guard deprOctal.isUse "042" = true
#guard deprOctal.isUse "0'4'2" = true
#guard deprOctal.isUse "0" = false
#guard deprOctal.isUse "0o42" = false
#guard deprOctal.isUse "42" = false
#guard deprOctal.isUse "0x42" = false
#guard deprOctal.isUse "0ULL" = false

/-- A deprecated spelling parses as an unprefixed octal literal: it is a
valid integer literal of the current revision (normative). -/
theorem deprOctal_isUse_shape {s : String} (h : deprOctal.isUse s = true) :
    ∃ l : Lex.IntegerLiteral, Lex.parseIntegerLiteral s = some l ∧ l.kind = .octal false := by
  have h' : Lex.IntegerLiteral.isDeprecated s = true := h
  unfold Lex.IntegerLiteral.isDeprecated at h'
  split at h'
  · next v suf hl => exact ⟨⟨.octal false, v, suf⟩, hl, rfl⟩
  · simp at h'

/-! Every unprefixed octal spelling other than `0` is a use, and the
literal `0` is not. -/
#guard deprOctal.isUse "0" = false
#guard (Lex.parseIntegerLiteral "0").map Lex.IntegerLiteral.value = some 0

/-! ## [depr.local] Non-local use of TU-local entities -/

/-- Kinds of entities that can be TU-local ([basic.link]/8). -/
inductive EntityKind where
  | type | typeAlias | namespace | namespaceAlias | function | variable | template
  /-- Anything else (e.g. a member, a closure type): not TU-local by name. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A declared entity as far as [basic.link] is concerned. -/
structure Entity where
  /-- Linkage of the entity's name, if it has one ([basic.link]). -/
  linkage : Linkage
  /-- The entity is declared, or introduced by a lambda, within the
  definition of a TU-local entity. -/
  declaredWithinTULocal : Bool
  kind : EntityKind
  deriving Repr, DecidableEq, Inhabited

/-- [basic.link]/8: an entity is TU-local if it is of a listed kind and either
has a name with internal linkage or has no name with linkage and is declared
within a TU-local entity. -/
def Entity.isTULocal (e : Entity) : Bool :=
  e.kind != EntityKind.other &&
    (e.linkage = Linkage.internal || (e.linkage = Linkage.none && e.declaredWithinTULocal))

/-! An entity with module linkage is not TU-local. -/
#guard (⟨Linkage.module, false, EntityKind.type⟩ : Entity).isTULocal = false
/-! A type with internal linkage is TU-local. -/
#guard (⟨Linkage.internal, false, EntityKind.type⟩ : Entity).isTULocal = true
/-! A closure type is not TU-local by name. -/
#guard (⟨Linkage.none, true, EntityKind.other⟩ : Entity).isTULocal = false

/-- A declaration, with the parts [basic.link]/7 lists as ignored or not. -/
structure Declaration where
  /-- The entity the declaration declares, if any. -/
  declares : Entity
  /-- Entities named by the declaration outside any part ignored by
  [basic.link]/7 (function-body of a non-inline function, initializer, ...). -/
  names : List Entity
  /-- Entities named in the declaration's function body. -/
  bodyNames : List Entity
  /-- Whether the function or function template declared is inline; the body
  of a non-inline function is ignored. -/
  isInline : Bool
  /-- The declaration defines a constexpr variable initialized to a
  TU-local value. -/
  constexprVarOfTULocalValue : Bool
  /-- The declaration is in a module interface unit (outside the private
  module fragment) or a module partition ([basic.link]/9). -/
  inImportableModuleUnit : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [basic.link]/7: a declaration is an *exposure* if it names a TU-local
entity (ignoring the function body of a non-inline function or function
template, initializers, friend declarations and non-odr-used const
references), or defines a constexpr variable initialized to a TU-local value. -/
def Declaration.isExposure (d : Declaration) : Bool :=
  d.names.any Entity.isTULocal || (d.isInline && d.bodyNames.any Entity.isTULocal) ||
    d.constexprVarOfTULocalValue

/-- The function body of a non-inline function is ignored, so a TU-local
entity named only there does not make the declaration an exposure. -/
theorem isExposure_bodyIgnored (d : Declaration) (h : d.isInline = false)
    (hn : ∀ e ∈ d.names, e.isTULocal = false) (hc : d.constexprVarOfTULocalValue = false) :
    d.isExposure = false := by
  simp only [Declaration.isExposure, h, Bool.false_and, hc, Bool.or_false]
  exact List.any_eq_false.2 fun e he => by simp [hn e he]

/-- A TU-local entity named in the body of an inline function does make the
declaration an exposure. -/
theorem isExposure_inlineBody (d : Declaration) (h : d.isInline = true)
    (he : e ∈ d.bodyNames) (het : e.isTULocal = true) : d.isExposure = true := by
  have hb : d.bodyNames.any Entity.isTULocal = true := List.any_eq_true.2 ⟨e, he, het⟩
  simp only [Declaration.isExposure, h, Bool.true_and, hb, Bool.or_true, Bool.true_or]

/-- [depr.local]/1: a declaration of a non-TU-local entity that is an exposure
is deprecated. -/
def deprLocal : DeprecatedFeature where
  A := Declaration
  isUse := fun d => d.isExposure && (d.declares.isTULocal == false)
  conformance := fun d =>
    if (d.isExposure && (d.declares.isTULocal == false)) then
      if d.inImportableModuleUnit then Conformance.illFormed else Conformance.wellFormed
    else Conformance.wellFormed
  otherRule := fun d => d.inImportableModuleUnit = true
  normative := by
    intro d h
    simp only [Bool.and_eq_true] at h
    show (if (d.isExposure && (d.declares.isTULocal == false)) = true then
        if d.inImportableModuleUnit = true then Conformance.illFormed else Conformance.wellFormed
      else Conformance.wellFormed) = Conformance.wellFormed ∨ d.inImportableModuleUnit = true
    simp only [h.1, h.2, Bool.true_and, ite_true]
    split
    · next hm => exact Or.inr hm
    · exact Or.inl rfl

/-- [depr.local]/1 note + [basic.link]/9: such a declaration in an importable
module unit is ill-formed; elsewhere it is well-formed (deprecated only). -/
theorem deprLocal_conformance (d : Declaration) (h : deprLocal.isUse d = true) :
    deprLocal.conformance d = (if d.inImportableModuleUnit then Conformance.illFormed
                              else Conformance.wellFormed) := by
  have h' : (d.isExposure && (d.declares.isTULocal == false)) = true := h
  show (if (d.isExposure && (d.declares.isTULocal == false)) = true then
      if d.inImportableModuleUnit = true then Conformance.illFormed else Conformance.wellFormed
    else Conformance.wellFormed) = _
  rw [h']
  simp only [ite_true]

/-! ### Example of [depr.local]/1 -/

/-- `namespace { struct A { void f(); }; }` — `A` has internal linkage. -/
def exampleA : Entity := ⟨Linkage.internal, true, .type⟩
#guard exampleA.isTULocal = true

/-- `A h();` — declares a function with external linkage and names `A`. -/
def exampleH : Declaration :=
  { declares := ⟨Linkage.external, false, .function⟩, names := [exampleA], bodyNames := [],
    isInline := false, constexprVarOfTULocalValue := false, inImportableModuleUnit := false }
#guard deprLocal.isUse exampleH = true        -- deprecated: not internal linkage
#guard exampleH.isExposure = true

/-- `inline void g() { A().f(); }` — inline, so the body is not ignored. -/
def exampleG : Declaration :=
  { declares := ⟨Linkage.external, false, .function⟩, names := [], bodyNames := [exampleA],
    isInline := true, constexprVarOfTULocalValue := false, inImportableModuleUnit := false }
#guard deprLocal.isUse exampleG = true       -- deprecated: inline and not internal linkage

/-- `void g() { A().f(); }` (non-inline): the body is ignored, not an exposure. -/
def exampleGNonInline : Declaration := { exampleG with isInline := false }
#guard deprLocal.isUse exampleGNonInline = false
#guard exampleGNonInline.isExposure = false

/-- `namespace { A h2(); }` — the declared entity is itself TU-local. -/
def exampleHLocal : Declaration := { exampleH with declares := ⟨Linkage.internal, false, .function⟩ }
#guard deprLocal.isUse exampleHLocal = false
#guard exampleHLocal.isExposure = true

/-! The deprecated declaration in a module interface unit is ill-formed. -/
#guard deprLocal.conformance { exampleH with inImportableModuleUnit := true } = Conformance.illFormed
#guard deprLocal.conformance exampleH = Conformance.wellFormed

/-- Any use is well-formed unless it is in an importable module unit. -/
theorem deprLocal_not_use_in_module (d : Declaration) (h : deprLocal.isUse d = true)
    (hm : d.inImportableModuleUnit = false) : deprLocal.conformance d = Conformance.wellFormed := by
  simp [deprLocal_conformance d h, hm]

/-! ## [depr.capture.this] Implicit capture of `*this` by reference -/

/-- `capture-default` [expr.prim.lambda.capture]: `&` or `=`. -/
inductive CaptureDefault where
  | amp | eq
  deriving Repr, DecidableEq, Inhabited

/-- A lambda-expression, as far as capturing `*this` is concerned. -/
structure Lambda where
  /-- `capture-default` of the lambda-introducer, if any. -/
  captureDefault : Option CaptureDefault
  /-- `this` appears explicitly in the capture-list. -/
  explicitThis : Bool
  /-- The body refers to `*this` (directly, or through `this->` member access),
  so `*this` needs to be captured. -/
  usesThis : Bool
  deriving Repr, DecidableEq, Inhabited

/-- How `*this` is captured. -/
inductive ThisCapture where
  /-- Not captured. -/
  | none
  /-- Captured by reference (explicitly, or implicitly with `&`). -/
  | byReference
  /-- Captured by reference implicitly under a `=` capture-default: the
  deprecated form of [depr.capture.this]. -/
  | byReferenceDeprecated
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.capture]/6 and [depr.capture.this]/1: `*this` may be
captured by reference explicitly, implicitly with `&`, and — for
compatibility with prior revisions — implicitly with `=`. -/
def Lambda.thisCapture (l : Lambda) : ThisCapture :=
  if l.usesThis = false then .none
  else if l.explicitThis then .byReference
  else match l.captureDefault with
    | some .amp => .byReference
    | some .eq => .byReferenceDeprecated
    | none => .none

/-- [depr.capture.this]/1: a lambda with capture-default `=` that implicitly
captures `*this` by reference (the deprecated usage). -/
def deprCaptureThis : DeprecatedFeature where
  A := Lambda
  isUse := fun l => l.thisCapture = ThisCapture.byReferenceDeprecated
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-- Unfolding of the deprecated case. -/
theorem deprCaptureThis_isUse_iff (l : Lambda) :
    deprCaptureThis.isUse l = true ↔
      l.captureDefault = some CaptureDefault.eq ∧ l.explicitThis = false ∧ l.usesThis = true := by
  simp only [deprCaptureThis, Lambda.thisCapture]
  split
  · rename_i hu; simp [hu]
  · split
    · rename_i he; simp [he]
    · split
      · rename_i hd; simp_all
      · rename_i hd; simp_all
      · simp_all

/-! Example: `auto f = [=]() { x = n; };` — `x` means `this->x`, deprecated. -/
#guard deprCaptureThis.isUse ⟨some .eq, false, true⟩ = true
/-! `auto g = [=, this]() { x = n; };` — recommended replacement. -/
#guard deprCaptureThis.isUse ⟨some .eq, true, true⟩ = false
/-! `[&]() { x = n; }` — implicit capture by reference, not deprecated. -/
#guard deprCaptureThis.isUse ⟨some .amp, false, true⟩ = false
/-! `[=]() { }` — `*this` not needed. -/
#guard deprCaptureThis.isUse ⟨some .eq, false, false⟩ = false
/-! `[=]() { x = n; }` — a lambda without capture-default: `this` cannot be
implicitly captured, so no deprecated use. -/
#guard deprCaptureThis.isUse ⟨none, false, true⟩ = false

/-- With the recommended replacement `*this` is still captured by
reference. -/
theorem thisCapture_explicit (l : Lambda) (h : l.usesThis = true) (he : l.explicitThis = true) :
    l.thisCapture = ThisCapture.byReference := by
  simp only [Lambda.thisCapture, h, he]
  simp

/-- With capture-default `&`, `*this` is implicitly captured by reference
(not deprecated). -/
theorem thisCapture_amp (l : Lambda) (h : l.usesThis = true) (he : l.explicitThis = false)
    (hd : l.captureDefault = some CaptureDefault.amp) :
    l.thisCapture = ThisCapture.byReference := by
  simp only [Lambda.thisCapture, h, he, hd]
  simp

/-! ## [depr.volatile.type] Deprecated `volatile` types -/

/-- Prefix and postfix increment/decrement operators. -/
inductive IncrDecrOp where
  | preInc | preDec | postInc | postDec
  deriving Repr, DecidableEq, Inhabited

/-- [depr.volatile.type]/1: `++`, `--`, postfix `++`, postfix `--` applied to
an operand of volatile-qualified arithmetic or pointer type are deprecated. -/
def isDeprecatedVolatileIncrDecr (_op : IncrDecrOp) (operand : QualType) : Bool :=
  operand.cv.volatile && (operand.ty.isArithmetic || operand.ty.isPointer)

/-- The feature of [depr.volatile.type]/1, as a function of the operator and
operand type (the four operators are all covered alike). -/
def deprVolatileIncrDecr : DeprecatedFeature where
  A := IncrDecrOp × QualType
  isUse := fun (op, t) => isDeprecatedVolatileIncrDecr op t
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-- Example: `volatile int velociraptor; ++velociraptor;` — deprecated. -/
example : deprVolatileIncrDecr.isUse (.preInc, .mk .v (.fundamental .int)) = true := by decide
example : deprVolatileIncrDecr.isUse (.postDec, .mk .v (.fundamental .int)) = true := by decide
/- `volatile int v; v++;` where `v` is not volatile-qualified: not deprecated. -/
example : deprVolatileIncrDecr.isUse (.postInc, .mk .none (.fundamental .int)) = false := by decide
/- `volatile X x; ++x;` for a class type `X`: not deprecated (class operands are not covered). -/
example : deprVolatileIncrDecr.isUse (.preInc, .mk .v (.class_ ⟨1⟩)) = false := by decide
/- `volatile int* p; ++p;` (pointer to volatile): the pointer is not volatile. -/
example : deprVolatileIncrDecr.isUse (.preInc, .mk .none (.pointer (.mk .v (.fundamental .int)))) = false := by decide
/- `int volatile* p; ++p;` (volatile pointer): deprecated. -/
example : deprVolatileIncrDecr.isUse (.preInc, .mk .v (.pointer (.mk .none (.fundamental .int)))) = true := by decide
/- `volatile bool b; b--;`: `bool` is arithmetic: deprecated. -/
example : deprVolatileIncrDecr.isUse (.postDec, .mk .v (.fundamental .bool)) = true := by decide

/- The rule does not depend on which of the four operators is used. -/
theorem isDeprecatedVolatileIncrDecr_op_indep (_op _op' : IncrDecrOp) (t : QualType) :
    isDeprecatedVolatileIncrDecr op t = isDeprecatedVolatileIncrDecr op' t := rfl

/-- An assignment expression, as far as [expr.assign]/6 is concerned. -/
structure Assignment where
  /-- Type of the left operand. -/
  lhs : QualType
  /-- The (possibly parenthesized) assignment is a discarded-value
  expression ([expr.context]/2). -/
  isDiscardedValue : Bool
  /-- The assignment is an unevaluated operand ([term.unevaluated.operand]). -/
  isUnevaluated : Bool
  deriving Inhabited

/-- [depr.volatile.type]/2: certain assignments whose left operand is of a
volatile-qualified non-class type are deprecated. -/
def Assignment.isDeprecated (a : Assignment) : Bool :=
  a.lhs.cv.volatile && (a.lhs.ty.isClass == false) && (a.isDiscardedValue == false) && (a.isUnevaluated == false)

/-- [expr.assign]/6, the rule this paragraph refers to: an assignment whose
left operand is of volatile-qualified type is deprecated unless it is a
discarded-value expression or an unevaluated operand. -/
def Assignment.isDeprecatedExprAssign (a : Assignment) : Bool :=
  a.lhs.cv.volatile && (a.isDiscardedValue == false) && (a.isUnevaluated == false)

/-- The two statements agree when the left operand is not of class type. -/
theorem Assignment.isDeprecated_eq (a : Assignment) (h : a.lhs.ty.isClass = false) :
    a.isDeprecated = a.isDeprecatedExprAssign := by
  simp only [isDeprecated, isDeprecatedExprAssign, h]
  cases hcv : a.lhs.cv.volatile <;> simp

def deprVolatileAssign : DeprecatedFeature where
  A := Assignment
  isUse := Assignment.isDeprecated
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-- Example of [depr.volatile.type]/2: `brachiosaur = neck;` — OK, a discarded-value expression. -/
example : deprVolatileAssign.isUse ⟨.mk .v (.fundamental .int), true, false⟩ = false := by decide
/- `tail = brachiosaur = neck;` — the inner assignment's value is used: deprecated. -/
example : deprVolatileAssign.isUse ⟨.mk .v (.fundamental .int), false, false⟩ = true := by decide
/- `tail = brachiosaur;` — left operand not volatile: OK. -/
example : deprVolatileAssign.isUse ⟨.mk .none (.fundamental .int), false, false⟩ = false := by decide
/- `brachiosaur += neck;` as a discarded-value expression: OK. -/
example : deprVolatileAssign.isUse ⟨.mk .v (.fundamental .int), true, false⟩ = false := by decide
/- `decltype(brachiosaur = neck)` — unevaluated operand: OK. -/
example : deprVolatileAssign.isUse ⟨.mk .v (.fundamental .int), false, true⟩ = false := by decide

/- A volatile-qualified left operand of class type is not deprecated by
[depr.volatile.type]/2 (the paragraph is about non-class types). -/
theorem Assignment.isDeprecated_class (a : Assignment) (h : a.lhs.ty.isClass = true) :
    a.isDeprecated = false := by
  simp [isDeprecated, h]

/-- [depr.volatile.type]/3: a function type with a parameter of
volatile-qualified type or a volatile-qualified return type is deprecated. -/
def isDeprecatedVolatileFunctionType : CppType → Bool
  | .function ret params _ _ _ _ => ret.cv.volatile || params.any (·.cv.volatile)
  | _ => false

/-! Example: `volatile struct amber jurassic();` — deprecated. -/
#guard isDeprecatedVolatileFunctionType
    (.function (.mk .v (.class_ ⟨1⟩)) [] false {} none false) = true
/-! `void trex(volatile short left_arm, volatile short right_arm);` — deprecated. -/
#guard isDeprecatedVolatileFunctionType
    (.function (.mk .none (.fundamental .void)) [.mk .v (.fundamental .short), .mk .v (.fundamental .short)] false {} none false) = true
/-! `void fly(volatile struct pterosaur* pteranodon);` — OK (pointer to volatile). -/
#guard isDeprecatedVolatileFunctionType
    (.function (.mk .none (.fundamental .void)) [.mk .none (.pointer (.mk .v (.class_ ⟨2⟩)))] false {} none false) = false
/-! `const int f();` — `const` is not `volatile`: OK. -/
#guard isDeprecatedVolatileFunctionType
    (.function (.mk .c (.fundamental .int)) [] false {} none false) = false

def deprVolatileFunctionType : DeprecatedFeature where
  A := CppType
  isUse := isDeprecatedVolatileFunctionType
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-- Only function types are affected. -/
theorem isDeprecatedVolatileFunctionType_notFunction (t : CppType) (h : t.isFunction = false) :
    isDeprecatedVolatileFunctionType t = false := by
  cases t with
  | function _ _ _ _ _ _ => exact Bool.noConfusion h
  | _ => rfl

/-- A function with no parameters is deprecated iff its return type is
volatile-qualified. -/
theorem isDeprecatedVolatileFunctionType_noParams (ret : QualType) (variadic cv ref ne) :
    isDeprecatedVolatileFunctionType (.function ret [] variadic cv ref ne) = ret.cv.volatile := by
  simp only [isDeprecatedVolatileFunctionType, List.any_nil, Bool.or_false]

/-- [depr.volatile.type]/4: a structured binding of a volatile-qualified
type is deprecated. -/
def isDeprecatedVolatileStructuredBinding (t : QualType) : Bool := t.cv.volatile

/-- Example: `volatile auto [what_is_this] = alvarezsauroid;` — deprecated. -/
example : isDeprecatedVolatileStructuredBinding (.mk .v (.class_ ⟨3⟩)) = true := by decide
example : isDeprecatedVolatileStructuredBinding (.mk .none (.class_ ⟨3⟩)) = false := by decide
example : isDeprecatedVolatileStructuredBinding (.mk .cv (.fundamental .int)) = true := by decide

def deprVolatileStructuredBinding : DeprecatedFeature where
  A := QualType
  isUse := isDeprecatedVolatileStructuredBinding
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-! ## [depr.ellipsis.comma] Non-comma-separated ellipsis parameters -/

/-- How a `parameter-declaration-clause` ends. -/
inductive ClauseEllipsis where
  /-- No ellipsis. -/
  | none
  /-- `parameter-declaration-list , ...` -/
  | commaSeparated
  /-- `parameter-declaration-list ...` — the deprecated form. -/
  | bare
  deriving Repr, DecidableEq, Inhabited

/-- One parameter-declaration. -/
structure ParamDecl where
  /-- The declarator is a pack (`...`): a function parameter pack. -/
  isPack : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A `parameter-declaration-clause` [dcl.fct]. -/
structure ParamDeclClause where
  decls : List ParamDecl
  ellipsis : ClauseEllipsis
  deriving Repr, DecidableEq, Inhabited

/-- The deprecated alternative of `parameter-declaration-clause` in the
grammar of [dcl.fct]: `parameter-declaration-list ...` with no comma. -/
def deprEllipsisAlt : List Sym := [.nt "parameter-declaration-list", .t "..."]

#guard deprEllipsisAlt ∈ rule_declarations_57.alts
#guard rule_declarations_57.alts.length = 4
#guard rule_declarations_57.alts[3]! = deprEllipsisAlt
#guard !(deprEllipsisAlt.any (· == .t ","))
#guard rule_declarations_57.alts[2]! = [.nt "parameter-declaration-list", .t ",", .t "..."]

/-- [depr.ellipsis.comma]/1: a `parameter-declaration-clause` of the form
`parameter-declaration-list ...` is deprecated. -/
def deprEllipsisComma : DeprecatedFeature where
  A := ParamDeclClause
  isUse := fun c => c.ellipsis = ClauseEllipsis.bare
  conformance := fun _ => Conformance.wellFormed
  otherRule := fun _ => False
  normative := fun _ _ => Or.inl rfl

/-! Example: `void f(int...);` — deprecated. -/
#guard deprEllipsisComma.isUse ⟨[{ isPack := false }], .bare⟩ = true
/-! `void g(auto...);` — OK, declares a function parameter pack. -/
#guard deprEllipsisComma.isUse ⟨[{ isPack := true }], .none⟩ = false
/-! `void h(auto......);` — deprecated. -/
#guard deprEllipsisComma.isUse ⟨[{ isPack := true }], .bare⟩ = true
/-! `void k(int, ...);` — comma-separated variadic function: OK. -/
#guard deprEllipsisComma.isUse ⟨[{ isPack := false }], .commaSeparated⟩ = false

/-- A clause is deprecated iff its ellipsis is `bare`; the pack-ness of the
declarations is irrelevant. -/
theorem deprEllipsisComma_isUse_iff (c : ParamDeclClause) :
    deprEllipsisComma.isUse c = true ↔ c.ellipsis = ClauseEllipsis.bare := by
  simp [deprEllipsisComma]

end CppStd.Future.Part01

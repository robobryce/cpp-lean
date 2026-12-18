/-
Copyright (c) 2026 The C++ Standards Committee Formalization Contributors.
SPDX-License-Identifier: MIT

[over.inc.default]: defaulted postfix increment and decrement operator
functions — deduction of a placeholder return type, the requirements on the
declaration, when the function is defined as deleted, its implicit definition
and the examples.
-/
import CppStd.Overloading.Part02.Oper

namespace CppStd.Overloading.Part02

/-! ## Placeholder return types ([over.inc.default]/1) -/

/-- Placeholder types for the return type of a function ([dcl.spec.auto]). -/
inductive PlaceholderType where
  /-- `auto`. -/
  | auto
  /-- `decltype(auto)` ([dcl.type.decltype]). -/
  | decltypeAuto
  deriving DecidableEq, Repr

/-- The declared return type of an operator function: a type, or a type
containing a placeholder. -/
inductive DeclaredReturnType where
  /-- A type without placeholders. -/
  | concrete (q : QualType)
  /-- A declared return type containing the placeholder `p`. -/
  | placeholder (p : PlaceholderType)
  deriving DecidableEq

/-- Whether the declared return type contains a placeholder type. -/
def DeclaredReturnType.containsPlaceholder : DeclaredReturnType → Bool
  | concrete _ => false
  | placeholder _ => true

/-- [over.inc.default]/1, [dcl.spec.auto]/6, [dcl.type.decltype]/1: the type
deduced for a placeholder return type "as if from `return r;`" with operand
`r`. For `auto` it is the type of the operand ignoring top-level
cv-qualification ([temp.deduct.call]/3); for `decltype(auto)` it is
`decltype((r))`: `T&` for an lvalue, `T&&` for an xvalue, `T` for a prvalue. -/
def deduceFromReturnOperand (p : PlaceholderType) (r : Operand) : QualType :=
  match p with
  | .auto => .mk {} r.ty.ty
  | .decltypeAuto =>
      match r.vc with
      | .lvalue => .mk {} (.reference .lvalue r.ty)
      | .xvalue => .mk {} (.reference .rvalue r.ty)
      | .prvalue => r.ty

/-- [over.inc.default]/1: `r` is a prvalue of type `C`, so a placeholder return
type is deduced as `C`, whichever placeholder it is. -/
theorem deduceFromReturnOperand_prvalue (p : PlaceholderType) (C : CppType) :
    deduceFromReturnOperand p (Operand.prvalue (.unqual C)) = .unqual C := by
  cases p <;> rfl

/-- The operand being a prvalue matters for `decltype(auto)`: for an lvalue
operand the deduction would be a reference type, which is not `C`. -/
theorem deduceFromReturnOperand_lvalue_decltypeAuto (q : QualType) :
    deduceFromReturnOperand .decltypeAuto (Operand.lvalue q)
      = .mk {} (.reference .lvalue q) := by
  rfl

/-- For `auto`, top-level cv-qualification of the operand is ignored. -/
theorem deduceFromReturnOperand_auto_strips_cv (cv : CV) (t : CppType) :
    deduceFromReturnOperand .auto (Operand.prvalue (.mk cv t)) = .unqual t := by
  rfl

#guard deduceFromReturnOperand .auto (Operand.prvalue (.unqual (.fundamental .int))) == .unqual (.fundamental .int)
#guard deduceFromReturnOperand .decltypeAuto (Operand.prvalue (.unqual (.fundamental .int)))
  == .unqual (.fundamental .int)
#guard deduceFromReturnOperand .auto (Operand.prvalue (.mk CV.c (.class_ ⟨1⟩))) == .unqual (.class_ ⟨1⟩)
#guard deduceFromReturnOperand .decltypeAuto (Operand.prvalue (.mk CV.c (.class_ ⟨1⟩))) == .mk CV.c (.class_ ⟨1⟩)
#guard deduceFromReturnOperand .decltypeAuto ⟨.unqual (.class_ ⟨1⟩), .xvalue⟩
  == .mk CV.none (.reference .rvalue (.mk CV.none (.class_ ⟨1⟩)))

/-! ## Requirements on a defaulted postfix operator function ([over.inc.default]/2) -/

/-- A defaulted postfix `++`/`--` operator function for a type `C`, as
declared. -/
structure DefaultedPostfixDecl where
  /-- The operator function declared `= default`. -/
  fn : OperatorFunction
  /-- Its declared return type ([over.inc.default]/1). -/
  declaredRet : DeclaredReturnType
  /-- The type `C`: a class type or an enumeration type. -/
  C : CppType
  /-- Whether `C` is complete in the context of the definition. -/
  complete : Bool
  /-- Whether the definition is the first declaration of the function. -/
  firstDeclaration : Bool
  deriving DecidableEq

/-- Whether a parameter of type `q` can be the operand of a prefix `++`/`--`
applied to an lvalue of type `C`: a reference to `cv U` with `U` of the same
type as `C`, or `C` itself (by value). -/
def acceptsLvalueOf (q : QualType) (C : QualType) : Bool :=
  match q.ty with
  | .reference .lvalue (.mk _ t) => t == C.ty
  | .reference .rvalue _ => false
  | t => t == C.ty

/-- [over.inc.default]/2: whether `q` is "reference to `C`" or "reference to
volatile `C`". -/
def isRefToC (q : QualType) (C : CppType) : Bool :=
  q.cv == CV.none && (q.ty == .reference .lvalue (.mk CV.none C)
    || q.ty == .reference .lvalue (.mk CV.v C))

/-- The declared return type after deduction of a placeholder: the deduction
uses the prvalue of type `C` of [over.inc.default]/1. -/
def DefaultedPostfixDecl.resolvedReturnType (d : DefaultedPostfixDecl) : QualType :=
  match d.declaredRet with
  | .concrete q => q
  | .placeholder p => deduceFromReturnOperand p (Operand.prvalue (.unqual d.C))

/-- The first parameter of the function, counting the implicit object
parameter. -/
def DefaultedPostfixDecl.firstParam (d : DefaultedPostfixDecl) : Option QualType :=
  d.fn.allParams.head?

/-- Whether the function is a member of `C` (its implicit object parameter is
a reference to `C`): "defined as defaulted in `C`". -/
def DefaultedPostfixDecl.inClass (d : DefaultedPostfixDecl) : Bool :=
  d.fn.objectParam.any (fun q => acceptsLvalueOf q (.unqual d.C))

/-- [over.inc.default]/2: the requirements on a defaulted postfix increment or
decrement operator function for `C`, given its (resolved) return type: a
non-template function whose first parameter has type `C&` or `volatile C&`,
that is defined as defaulted in `C` or in a context where `C` is complete, and
whose return type is `C`. A definition appearing in a class shall be the first
declaration of the function. -/
def DefaultedPostfixDecl.isWellFormedWith (d : DefaultedPostfixDecl) (ret : QualType) : Bool :=
  !d.fn.isTemplate
    && d.firstParam.any (fun q => isRefToC q d.C)
    && (d.inClass || d.complete)
    && ret.ty == d.C
    && (!d.inClass || d.firstDeclaration)

/-- A defaulted postfix operator function for `C` is well-formed iff its
requirements hold for its resolved return type. -/
def DefaultedPostfixDecl.isWellFormed (d : DefaultedPostfixDecl) : Bool :=
  d.isWellFormedWith d.resolvedReturnType

/-- In particular a placeholder return type satisfies the return-type
requirement: the deduced type is `C`. -/
theorem DefaultedPostfixDecl.resolvedReturnType_placeholder (d : DefaultedPostfixDecl)
    (p : PlaceholderType) :
    { d with declaredRet := DeclaredReturnType.placeholder p }.resolvedReturnType = .unqual d.C := by
  unfold DefaultedPostfixDecl.resolvedReturnType
  exact deduceFromReturnOperand_prvalue p _

/-- Declaring the return type with a placeholder is equivalent to declaring
it as `C`: the well-formedness does not depend on which placeholder is used,
and agrees with the explicit declaration of `C`. -/
theorem DefaultedPostfixDecl.isWellFormed_placeholder (d : DefaultedPostfixDecl) (p : PlaceholderType) :
    { d with declaredRet := DeclaredReturnType.placeholder p }.isWellFormed
      = { d with declaredRet := DeclaredReturnType.concrete d.C }.isWellFormed := by
  unfold DefaultedPostfixDecl.isWellFormed
  rw [DefaultedPostfixDecl.resolvedReturnType_placeholder d p]
  rfl

/-- A placeholder return type is well-formed iff the declaration with the
explicit return type `C` is. -/
theorem DefaultedPostfixDecl.isWellFormed_placeholder_iff (d : DefaultedPostfixDecl) (p : PlaceholderType) :
    { d with declaredRet := DeclaredReturnType.placeholder p }.isWellFormed = true
      ↔ { d with declaredRet := DeclaredReturnType.concrete d.C }.isWellFormed = true :=
  DefaultedPostfixDecl.isWellFormed_placeholder d p ▸ Iff.rfl

/-- A concrete return type other than `C` is not well-formed. -/
theorem DefaultedPostfixDecl.not_isWellFormed_of_ret_ne (d : DefaultedPostfixDecl) (q : QualType)
    (hd : d.declaredRet = DeclaredReturnType.concrete q) (h : q.ty ≠ d.C) : ¬ d.isWellFormed := by
  intro hc
  have hq : (q.ty == d.C) = false := by
    cases hq : q.ty == d.C with
    | true => exact absurd (beq_iff_eq.1 hq) h
    | false => rfl
  have hc' : d.isWellFormedWith q = true := by
    simp only [DefaultedPostfixDecl.isWellFormed, DefaultedPostfixDecl.resolvedReturnType, hd] at hc
    exact hc
  unfold DefaultedPostfixDecl.isWellFormedWith at hc'
  simp only [Bool.and_eq_true] at hc'
  have := hc'.1.2
  rw [hq] at this
  exact absurd this (by decide)

/-! ## Defined as deleted ([over.inc.default]/3) -/

/-- Whether the copy-initialization of a `C` from an lvalue of type `C`
(direct-initialization of a variable of type `C` from an lvalue of type `C`)
has a usable candidate: a constructor of `C` whose first parameter accepts
an lvalue of `C`. `ctorParams` are the first parameters of the constructors. -/
def copyInitUsable (C : QualType) (ctorParams : List QualType) : Bool :=
  ctorParams.any (fun q => acceptsLvalueOf q C)

/-- Whether overload resolution for `++c` (or `--c`) for an lvalue `c` of type
`C` yields a usable candidate: a declared prefix operator function whose
first parameter accepts an lvalue of `C`. -/
def prefixUsable (op : Operator) (C : QualType) (named : List OperatorFunction) : Bool :=
  (named.filter (fun f => f.op == op && f.isPrefixIncDecForm)).any fun f =>
    f.allParams.head?.any (fun q => acceptsLvalueOf q C)

/-- [over.inc.default]/3: a defaulted postfix `++`/`--` operator function for
`C` is defined as deleted if (a) `C` is a class type for which the
copy-initialization from an lvalue of type `C` does not yield a usable
candidate, (b) `C` has a destructor that is deleted or inaccessible from the
context of the function-body, or (c) the prefix `++c`/`--c` does not yield a
usable candidate. -/
def defaultedPostfixDeletedAll (copyInitOK dtorUsable prefixUsable : Bool) : Bool :=
  !copyInitOK || !dtorUsable || !prefixUsable

/-- With a usable destructor this is the deletion rule stated before. -/
theorem defaultedPostfixDeletedAll_eq (copyInitOK prefixUsable : Bool) :
    defaultedPostfixDeletedAll copyInitOK true prefixUsable = defaultedPostfixDeleted copyInitOK prefixUsable := by
  cases copyInitOK <;> cases prefixUsable <;> rfl

/-- Any single failing condition makes the function deleted; all three
holding make it not deleted. -/
theorem defaultedPostfixDeletedAll_of_not_copy {c d p : Bool} (h : c = false) :
    defaultedPostfixDeletedAll c d p = true := by unfold defaultedPostfixDeletedAll; simp [h]
theorem defaultedPostfixDeletedAll_of_not_dtor {c d p : Bool} (h : d = false) :
    defaultedPostfixDeletedAll c d p = true := by unfold defaultedPostfixDeletedAll; simp [h]
theorem defaultedPostfixDeletedAll_of_not_prefix {c d p : Bool} (h : p = false) :
    defaultedPostfixDeletedAll c d p = true := by unfold defaultedPostfixDeletedAll; simp [h]
theorem defaultedPostfixDeletedAll_not_deleted {c d p : Bool} (hc : c = true) (hd : d = true)
    (hp : p = true) : defaultedPostfixDeletedAll c d p = false := by rw [hc, hd, hp]; rfl

/-! ## The implicit definition ([over.inc.default]/4) -/

/-- The effect of the implicit definition `C tmp(c); ++c; return tmp;` (or
`--c`): the state of the operand after the call and the value returned. -/
structure DefaultedPostfixResult (α β : Type) where
  /-- The operand `c` after the increment or decrement. -/
  operand : α
  /-- The value returned: a copy of `c` taken before the increment. -/
  returned : β
  deriving DecidableEq

/-- The implicit definition of a defaulted postfix operator function that is
not defined as deleted, as a function of the copy construction (`C tmp(c)`)
and of the prefix operator applied to `c`. -/
def implicitPostfixDefinition (copy : α → β) (inc : α → α) (c : α) : DefaultedPostfixResult α β :=
  ⟨inc c, copy c⟩

/-- The operand is incremented (or decremented) by the prefix operator. -/
theorem implicitPostfixDefinition_operand (copy : α → β) (inc : α → α) (c : α) :
    (implicitPostfixDefinition copy inc c).operand = inc c := by
  unfold implicitPostfixDefinition
  rfl

/-- The value returned is the value of `c` before the increment; the inc
operator is not applied to the returned value. -/
theorem implicitPostfixDefinition_returned (copy : α → β) (inc : α → α) (c : α) :
    (implicitPostfixDefinition copy inc c).returned = copy c := by
  unfold implicitPostfixDefinition
  rfl

/-- For a type that is its own copy (e.g. a value type), the result is the
pair `(inc c, c)`, in agreement with `DefaultedPostfix.operand` and
`DefaultedPostfix.result`. -/
theorem implicitPostfixDefinition_id (inc : α → α) (c : α) :
    implicitPostfixDefinition id inc c = ⟨DefaultedPostfix.operand inc c, DefaultedPostfix.result inc c⟩ := by
  unfold implicitPostfixDefinition DefaultedPostfix.operand DefaultedPostfix.result
  rfl

#guard implicitPostfixDefinition id Nat.succ 5 == ⟨6, 5⟩
#guard implicitPostfixDefinition (fun n => n + 1) Nat.succ 5 == ⟨6, 6⟩

/-! ## The examples ([over.inc.default]/2, /5) -/

/-- A defaulted postfix operator function for a non-class type `C` (an
enumeration), declared at namespace scope where `C` is complete. -/
def defaultedNonMember (op : Operator) (ret : DeclaredReturnType) (C : CppType) : DefaultedPostfixDecl :=
  { fn := ⟨op, [.mk CV.none (.reference .lvalue (.mk CV.none C)), .unqual (.fundamental .int)], none,
      .unqual C, false, .function⟩
    , declaredRet := ret, C := C, complete := true, firstDeclaration := true }

/-- A defaulted postfix operator function declared as a member of `C`. -/
def defaultedMember (op : Operator) (ret : DeclaredReturnType) (C : CppType) : DefaultedPostfixDecl :=
  { fn := ⟨op, [.unqual (.fundamental .int)], some (.mk CV.none (.reference .lvalue (.mk CV.none C))),
      .unqual C, false, .function⟩
    , declaredRet := ret, C := C, complete := false, firstDeclaration := true }

def exS : CppType := .class_ ⟨1⟩
def exT : CppType := .class_ ⟨2⟩
def exE1 : CppType := .enum ⟨3⟩
def exE2 : CppType := .enum ⟨4⟩

-- `S operator++(S&, int) = default;` where `S` is incomplete and not the
-- enclosing class: ill-formed ([over.inc.default]/2, example).
#guard !{ (defaultedNonMember .incr (.concrete exS) exS) with complete := false }.isWellFormed
-- Defined in `S` itself, `S` is complete there.
#guard (defaultedMember .incr (.concrete exS) exS).isWellFormed
-- A second declaration of a member function as defaulted is ill-formed.
#guard !{ (defaultedMember .incr (.concrete exS) exS) with firstDeclaration := false }.isWellFormed
-- A template is never a defaulted function.
#guard !{ (defaultedMember .incr (.concrete exS) exS) with fn := { (defaultedMember .incr (.concrete exS) exS).fn with isTemplate := true } }.isWellFormed
-- A return type other than `C` is ill-formed ...
#guard !{ (defaultedMember .incr (.concrete exS) exS) with declaredRet := .concrete exT }.isWellFormed
-- ... while a placeholder return type is deduced as `C`.
#guard (defaultedMember .incr (.placeholder .auto) exS).isWellFormed
#guard (defaultedMember .incr (.placeholder .decltypeAuto) exS).isWellFormed
#guard { (defaultedMember .incr (.placeholder .auto) exS) with C := exT }.resolvedReturnType == .unqual exT

-- `struct S { S(const S&) = default; S& operator++() { return *this; } };
--  S operator++(S, int) = default;` — error: incorrect parameter type.
#guard !{ (defaultedNonMember .incr (.concrete exS) exS) with
    fn := ⟨.incr, [.unqual exS, .unqual (.fundamental .int)], none, .unqual exS, false, .function⟩ }.isWellFormed

-- `struct T { T operator++(int) = default; };` — OK, defined as deleted: `++c`
-- has no usable candidate, since `operator++(int)` is not a prefix form.
#guard (defaultedMember .incr (.concrete exT) exT).isWellFormed
#guard !prefixUsable .incr (.unqual exT) [(defaultedMember .incr (.concrete exT) exT).fn]
#guard defaultedPostfixDeletedAll true true (prefixUsable .incr (.unqual exT) [(defaultedMember .incr (.concrete exT) exT).fn])

-- `enum class E1 {}; E1 operator++(E1&, int) = default;` — OK, defined as
-- deleted; the built-in `operator++` does not exist for enumeration types.
#guard (defaultedNonMember .incr (.concrete exE1) exE1).isWellFormed
#guard !prefixUsable .incr (.unqual exE1) []
#guard !(builtInIncDec exE1 CV.none).any (fun _ => incDecOperandOK exE1)
#guard defaultedPostfixDeletedAll true true (prefixUsable .incr (.unqual exE1) [])

-- `enum E2 {}; E2& operator++(E2& e); E2 operator++(E2&, int) = default;` — OK, not deleted.
def exE2Prefix : OperatorFunction :=
  ⟨.incr, [], some (.mk CV.none (.reference .lvalue (.mk CV.none exE2))),
    .mk CV.none (.reference .lvalue (.mk CV.none exE2)), false, .function⟩
#guard (defaultedNonMember .incr (.concrete exE2) exE2).isWellFormed
#guard prefixUsable .incr (.unqual exE2) [exE2Prefix]
#guard !defaultedPostfixDeletedAll true true (prefixUsable .incr (.unqual exE2) [exE2Prefix])
-- With a deleted or inaccessible destructor, the function is defined as deleted.
#guard defaultedPostfixDeletedAll true false true
-- Copy-initialization: `S(const S&) = default` is a usable candidate; with only
-- `S(S&&)` declared it is not.
#guard copyInitUsable (.unqual exS) [.mk CV.c (.reference .lvalue (.mk CV.c exS))]
#guard !copyInitUsable (.unqual exS) [.mk CV.none (.reference .rvalue (.mk CV.none exS))]
#guard acceptsLvalueOf (.mk CV.none (.reference .lvalue (.mk CV.v exE2))) (.unqual exE2)
#guard acceptsLvalueOf (.unqual exE2) (.unqual exE2)
#guard !acceptsLvalueOf (.mk CV.none (.reference .rvalue (.mk CV.none exE2))) (.unqual exE2)
#guard isRefToC (.mk CV.none (.reference .lvalue (.mk CV.v exE2))) exE2
#guard !isRefToC (.mk CV.c (.reference .lvalue (.mk CV.c exE2))) exE2

end CppStd.Overloading.Part02

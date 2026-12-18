import CppStd.Core
import CppStd.Grammar
import CppStd.Exceptions.Part01.Types

/-!
# [except.spec]/1–6: exception specifications, `noexcept-specifier`s, declarations, overriding
-/

namespace CppStd.Exceptions.Part01

open CppStd.Grammar CppType QualType

/-! ## The `noexcept-specifier` ([except.spec]/2) -/

/-- `noexcept-specifier: noexcept ( constant-expression ) | noexcept`
(the grammar of [except.spec]/1–2). -/
def noexceptSpecifierRule : Rule where
  name := "noexcept-specifier"
  label := "except.spec"
  alts :=
    [[.t "noexcept", .t "(", .nt "constant-expression", .t ")"],
     [.t "noexcept"]]

example : Grammar.duplicates [noexceptSpecifierRule] = [] := by decide

/-- A `noexcept-specifier` ([except.spec]/2). -/
inductive NoexceptSpecifier where
  /-- `noexcept ( constant-expression )`, with the value of the
  constant-expression after contextual conversion to `bool`. -/
  | explicit (operand : Bool)
  /-- `noexcept` without a constant-expression. -/
  | implicit
  deriving Repr, DecidableEq, Inhabited

/-- [except.spec]/3: `noexcept` is equivalent to `noexcept(true)`. -/
def NoexceptSpecifier.value : NoexceptSpecifier → Bool
  | explicit b => b
  | implicit => true

theorem noexcept_implicit_eq_explicit_true :
    (NoexceptSpecifier.implicit : NoexceptSpecifier).value = (NoexceptSpecifier.explicit true).value := rfl

/-- The exception specification a `noexcept-specifier` defines ([except.spec]/1,
[except.spec]/3): non-throwing iff the predicate is true. -/
def NoexceptSpecifier.spec (s : NoexceptSpecifier) : ExceptionSpec := ExceptionSpec.ofBool s.value

/-- [except.spec]/3: the constant-expression shall be a contextually converted
constant expression of type `bool` ([expr.const.const]). Conversion of an
integer constant `v` to `bool` is narrowing, and hence not permitted in a
constant expression, unless `v` is `0` or `1` ([dcl.init.list]). -/
def contextuallyConvertibleToBool (v : Nat) : Bool := v == 0 || v == 1

/-- [except.spec]/3 as a translation-time rule. -/
def noexceptOperandConformance (v : Nat) : Conformance :=
  if contextuallyConvertibleToBool v then .wellFormed else .illFormed

/-- The example of [except.spec]/3: `noexcept(sizeof(char[2]))` is an error
(narrowing conversion of 2 to `bool`), `noexcept(sizeof(char))` is OK. -/
example : noexceptOperandConformance 2 = .illFormed := by decide
example : noexceptOperandConformance 1 = .wellFormed := by decide

/-- Parses `constant-expression ) rest` after `noexcept (`: the operand is a
single `true` or `false` token followed by `)`. -/
def parseNoexceptParen : List String → Option (NoexceptSpecifier × List String)
  | operand :: closer :: rest =>
      if closer == ")" && (operand == "true" || operand == "false") then
        some (.explicit (operand == "true"), rest)
      else none
  | _ => none

/-- [except.spec]/3: a `(` token that follows `noexcept` is part of the
`noexcept-specifier` and does not commence an initializer ([dcl.init]). -/
def parseNoexcept : List String → Option (NoexceptSpecifier × List String)
  | "noexcept" :: "(" :: rest => parseNoexceptParen rest
  | "noexcept" :: rest => some (.implicit, rest)
  | _ => none

/-- Consumed tokens of a specifier: four for `noexcept ( x )`, one for `noexcept`. -/
def consumedTokens (s : NoexceptSpecifier) : Nat :=
  match s with
  | .explicit _ => 4
  | .implicit => 1

/-- A `(` token that follows `noexcept` is always consumed by the specifier:
the stream is never split as `noexcept` followed by a `(` that commences
something else. -/
theorem parseNoexcept_paren_consumed (rest : List String)
    (h : parseNoexcept ("noexcept" :: "(" :: rest) = some (s, remaining)) :
    ∃ b, s = NoexceptSpecifier.explicit b := by
  simp only [parseNoexcept] at h
  cases rest with
  | nil => simp [parseNoexceptParen] at h
  | cons t ts =>
    cases ts with
    | nil => simp [parseNoexceptParen] at h
    | cons u us =>
        by_cases hu : u = ")"
        · rw [hu] at h
          simp only [parseNoexceptParen] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨_, h.1.symm⟩
          · simp at h
        · simp only [parseNoexceptParen] at h
          split at h
          · rename_i hcond
            rw [Bool.and_eq_true_iff] at hcond
            exact absurd (beq_iff_eq.mp hcond.1) hu
          · simp at h

/-- The stream after `noexcept ( true )` is what follows the closing parenthesis. -/
example : parseNoexcept ["noexcept", "(", "true", ")", "f"] = some (.explicit true, ["f"]) := by
  decide
example : parseNoexcept ["noexcept", "f", "(", "x"] = some (.implicit, ["f", "(", "x"]) := by
  decide
example : parseNoexcept ["noexcept", "(", "x", ")"] = none := by decide

/-! ## Function types ([except.spec]/4) -/

/-- [except.spec]/4: if a `noexcept-specifier` appears in a function type, the
constant-expression is the type's exception specification ([dcl.fct]). -/
def withNoexcept (s : NoexceptSpecifier) : CppType → CppType
  | function ret params variadic cv ref _ => function ret params variadic cv ref s.value
  | t => t

/-- The exception specification of the resulting function type is the
specifier's predicate. -/
theorem exceptionSpecOfType_withNoexcept (s : NoexceptSpecifier) (ret : QualType) (params : List QualType)
    (variadic : Bool) (cv : CV) (ref : RefQualifier) (isNoexcept : Bool) :
    exceptionSpecOfType (withNoexcept s (function ret params variadic cv ref isNoexcept)) =
      some (ExceptionSpec.ofBool s.value) := by
  simp only [withNoexcept, exceptionSpecOfType]
  cases s.value <;> rfl

/-- A type that is not a function type has no exception specification. -/
example : exceptionSpecOfType (withNoexcept .implicit (.fundamental Fundamental.int)) = none := by rfl

/-! ## Declarations ([except.spec]/5) -/

/-- The kinds of function declarations that [except.spec]/5 treats specially. -/
inductive FunctionCategory where
  /-- Neither a destructor nor a deallocation function. -/
  | ordinary
  /-- A destructor ([class.dtor]). -/
  | destructor
  /-- A deallocation function ([basic.stc.dynamic.deallocation]). -/
  | deallocationFunction
  deriving Repr, DecidableEq, Inhabited

/-- A declaration of a function, as far as [except.spec]/5 is concerned. -/
structure Declaration where
  /-- The `noexcept-specifier` written in the declaration, if any. -/
  explicit : Option NoexceptSpecifier
  /-- Destructor, deallocation function or ordinary function. -/
  category : FunctionCategory
  /-- Whether the declaration is defaulted on its first declaration. -/
  defaultedOnFirstDeclaration : Bool
  /-- Whether this is an explicit instantiation ([temp.explicit]). -/
  isExplicitInstantiation : Bool
  /-- The translation unit the declaration is in. -/
  tu : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Whether a declaration is one of those whose implicit exception
specification is given by [except.spec]/9–12 rather than being
potentially-throwing. -/
def Declaration.isSpecial (d : Declaration) : Bool :=
  d.category ≠ FunctionCategory.ordinary || d.defaultedOnFirstDeclaration

/-- [except.spec]/5: a declaration without a `noexcept-specifier` has a
potentially-throwing exception specification unless it is a destructor, a
deallocation function, or is defaulted on its first declaration, in which
cases its specification is the implicit one, `implicitSpec d`, specified in
[except.spec]/8–12. A declaration with a specifier has that specifier's
specification. -/
def Declaration.spec (implicitSpec : Declaration → ExceptionSpec) (d : Declaration) : ExceptionSpec :=
  d.explicit.map NoexceptSpecifier.spec
    |>.getD (if d.isSpecial then implicitSpec d else ExceptionSpec.potentiallyThrowing)

/-- [except.spec]/5, second sentence: for a destructor, a deallocation function
or a function defaulted on its first declaration declared without a
`noexcept-specifier`, no other declaration for that function shall have a
`noexcept-specifier`. -/
def Declaration.noSpecifierOnOthers (decls : List Declaration) : Bool :=
  !(decls.any fun d => d.explicit.isNone && d.isSpecial &&
    decls.any fun e => e ≠ d && e.explicit.isSome && !(e.isExplicitInstantiation))

/-- [except.spec]/5: in an explicit instantiation a `noexcept-specifier` may
be specified, but is not required; if it is specified, it shall be the same as
the exception specification of all other declarations of that function. A
diagnostic is required only if the specifications are not the same within a
single translation unit ([except.spec.mismatched.explicit.instantiation]). -/
def explicitInstantiationConformance (implicitSpec : Declaration → ExceptionSpec)
    (decls : List Declaration) : Conformance :=
  let mismatch (d e : Declaration) : Bool :=
    d ≠ e && d.isExplicitInstantiation && d.explicit.isSome &&
      d.spec implicitSpec ≠ e.spec implicitSpec
  if decls.any fun d => decls.any (mismatch d) then
    if decls.any fun d => decls.any (fun e => mismatch d e && d.tu == e.tu) then
      .illFormed
    else .illFormedNDR
  else .wellFormed

/-- Conformance of the declarations of one function ([except.spec]/5). -/
def declarationsConformance (implicitSpec : Declaration → ExceptionSpec) (decls : List Declaration) :
    Conformance :=
  if Declaration.noSpecifierOnOthers decls then
    explicitInstantiationConformance implicitSpec decls
  else .illFormed

/-- The example machinery: an ordinary function declared once, no specifier. -/
def plainDecl : Declaration where
  explicit := none
  category := .ordinary
  defaultedOnFirstDeclaration := false
  isExplicitInstantiation := false
  tu := 0

/-- Without a specifier an ordinary function is potentially-throwing. -/
example : plainDecl.spec (fun _ => .nonThrowing) = .potentiallyThrowing := by decide

/-- A destructor without a specifier gets the implicit specification of
[except.spec]/9. -/
example : ({ plainDecl with category := .destructor }).spec (fun _ => .nonThrowing) = .nonThrowing := by
  decide

/-- A function defaulted on its first declaration gets its implicit specification. -/
example : ({ plainDecl with defaultedOnFirstDeclaration := true }).spec
    (fun _ => .nonThrowing) = .nonThrowing := by decide

/-- An explicit specifier wins. -/
example : ({ plainDecl with explicit := some .implicit }).spec (fun _ => .potentiallyThrowing) = .nonThrowing := by
  decide

/-- [except.spec]/5: a destructor declared without a specifier and another
declaration of it with one: ill-formed. -/
example : declarationsConformance (fun _ => .nonThrowing)
    [{ plainDecl with category := .destructor }, { plainDecl with explicit := some .implicit }] = .illFormed := by
  decide

/-- An explicit instantiation may repeat the specification of the other declarations. -/
example : declarationsConformance (fun _ => .nonThrowing)
    [{ plainDecl with explicit := some .implicit },
      { plainDecl with explicit := some (.explicit true), isExplicitInstantiation := true, tu := 1 }] = .wellFormed := by
  decide

/-- A mismatching explicit instantiation in the same translation unit requires a diagnostic. -/
example : declarationsConformance (fun _ => .nonThrowing)
    [{ plainDecl with explicit := some .implicit },
      { plainDecl with explicit := some (.explicit false), isExplicitInstantiation := true, tu := 0 }] = .illFormed := by
  decide

/-- A mismatching explicit instantiation in another translation unit: ill-formed, no diagnostic required. -/
example : declarationsConformance (fun _ => .nonThrowing)
    [{ plainDecl with explicit := some .implicit },
      { plainDecl with explicit := some (.explicit false), isExplicitInstantiation := true, tu := 1 }] = .illFormedNDR := by
  decide

/-- An explicit instantiation without a specifier is fine. -/
example : declarationsConformance (fun _ => .nonThrowing)
    [{ plainDecl with explicit := some .implicit },
      { plainDecl with isExplicitInstantiation := true, tu := 1 }] = .wellFormed := by
  decide

/-! ## Overriding virtual functions ([except.spec]/6) -/

/-- An overriding function and the virtual function it overrides
([except.spec]/6). -/
structure VirtualOverride where
  /-- Exception specification of the virtual base class function. -/
  baseSpec : ExceptionSpec
  /-- Exception specification of a declaration (including the definition) of
  the overriding function in a derived class. -/
  derivedSpec : ExceptionSpec
  /-- Whether the overriding function is defined as deleted. -/
  derivedDeleted : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [except.spec]/6: if a virtual function has a non-throwing exception
specification, all declarations, including the definition, of any function
that overrides it shall have a non-throwing exception specification, unless
the overriding function is defined as deleted. -/
def VirtualOverride.conformance (o : VirtualOverride) : Conformance :=
  if o.baseSpec.isPotentiallyThrowing || o.derivedDeleted || o.derivedSpec == ExceptionSpec.nonThrowing then
    .wellFormed
  else .illFormed

/-- An overriding declaration is well-formed whenever the base function is
potentially-throwing. -/
theorem VirtualOverride.conformance_of_base_throwing (o : VirtualOverride)
    (h : o.baseSpec = ExceptionSpec.potentiallyThrowing) : o.conformance = .wellFormed := by
  rw [conformance, h]
  simp [ExceptionSpec.isPotentiallyThrowing, ExceptionSpec.cannotExitViaException]

/-- The example of [except.spec]/6: `B::f() noexcept`, `B::g()`, `B::h() noexcept = delete`;
`D::f()` is an error, `D::g() noexcept` and `D::h() = delete` are OK. -/
example : ({ baseSpec := .nonThrowing, derivedSpec := .potentiallyThrowing, derivedDeleted := false } :
    VirtualOverride).conformance = .illFormed := by decide
example : ({ baseSpec := .potentiallyThrowing, derivedSpec := .nonThrowing, derivedDeleted := false } :
    VirtualOverride).conformance = .wellFormed := by decide
example : ({ baseSpec := .nonThrowing, derivedSpec := .potentiallyThrowing, derivedDeleted := true } :
    VirtualOverride).conformance = .wellFormed := by decide
example : ({ baseSpec := .nonThrowing, derivedSpec := .nonThrowing, derivedDeleted := false } :
    VirtualOverride).conformance = .wellFormed := by decide

end CppStd.Exceptions.Part01

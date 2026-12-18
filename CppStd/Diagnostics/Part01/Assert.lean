import CppStd.Diagnostics.Part01.Basic

/-!
# [assertions] Assertions
-/

namespace CppStd.Diagnostics.Part01

/-! ## [assertions.general], [cassert.syn], [assertions.assert] -/

/-- [cassert.syn], [assertions.assert]/1–2: the two possible definitions of
the function-like macro `assert(...)`. -/
inductive AssertDefinition where
  /-- /1: `#define assert(...) ((void)0)`. -/
  | disabled
  /-- /2: the macro puts a diagnostic test into the program. -/
  | enabled
  deriving Repr, DecidableEq, Inhabited

/-- [assertions.general]/1, [assertions.assert]/1–2: the definition given
to `assert` by an inclusion of `<cassert>`, as a function of whether `NDEBUG`
is defined as a macro name at the point of inclusion. -/
def AssertDefinition.atInclude (ndebugDefined : Bool) : AssertDefinition :=
  if ndebugDefined then .disabled else .enabled

/-- [assertions.assert]/1: the replacement list of the disabled definition,
as preprocessing-token spellings: `((void)0)`. -/
def disabledReplacementList : List String := ["(", "(", "void", ")", "0", ")"]

/-- The events of a translation unit relevant to the state of `assert`. -/
inductive PPEvent where
  /-- `#define NDEBUG ...`. -/
  | defineNdebug
  /-- `#undef NDEBUG`. -/
  | undefNdebug
  /-- `#include <cassert>`. -/
  | includeCassert
  deriving Repr, DecidableEq

/-- Preprocessor state: whether `NDEBUG` is defined as a macro name, and the
current definition of `assert` (`none` before `<cassert>` is first
included). -/
structure PPState where
  ndebug : Bool := false
  assertDef : Option AssertDefinition := none
  deriving Repr, DecidableEq

/-- [assertions.assert]/4: `assert` is redefined according to the current
state of `NDEBUG` each time `<cassert>` is included. -/
def PPState.step (s : PPState) : PPEvent → PPState
  | .defineNdebug => { s with ndebug := true }
  | .undefNdebug => { s with ndebug := false }
  | .includeCassert => { s with assertDef := some (.atInclude s.ndebug) }

/-- State after a sequence of events. -/
def PPState.run (s : PPState) (es : List PPEvent) : PPState := es.foldl PPState.step s

/-- [assertions.assert]/4: the definition of `assert` in effect is the one
given by the most recent inclusion of `<cassert>`, whatever came before. -/
theorem PPState.run_include (s : PPState) (es : List PPEvent) :
    (s.run (es ++ [.includeCassert])).assertDef =
      some (.atInclude (s.run es).ndebug) := by
  simp [PPState.run, List.foldl_append, PPState.step]

/-- [assertions.assert]/4: changing `NDEBUG` without re-including
`<cassert>` does not change `assert`. -/
theorem PPState.step_ndebug_assertDef (s : PPState) (e : PPEvent) (h : e ≠ .includeCassert) :
    (s.step e).assertDef = s.assertDef := by
  cases e <;> simp_all [PPState.step]

#guard (({} : PPState).run [.includeCassert]).assertDef = some .enabled
#guard (({} : PPState).run [.defineNdebug, .includeCassert]).assertDef = some .disabled
#guard (({} : PPState).run [.includeCassert, .defineNdebug]).assertDef = some .enabled
#guard (({} : PPState).run
  [.defineNdebug, .includeCassert, .undefNdebug, .includeCassert]).assertDef = some .enabled
#guard (({} : PPState).run [.defineNdebug]).assertDef = none

/-- [assertions.assert]/2: the information the diagnostic is created from:
`#__VA_ARGS__` (the spelling of the macro arguments), the name of the source
file, the source line number, and the name of the enclosing function (such
as provided by `source_location::current()`). -/
structure AssertSite where
  /-- `#__VA_ARGS__`. -/
  stringizedArgs : CppString
  fileName : CppString
  line : Nat
  functionName : CppString
  deriving Repr, DecidableEq

/-- [assertions.assert]/2: the implementation-defined format of the
diagnostic created by the `assert` macro's expression. -/
structure AssertImpl where
  /-- The text written to the standard error stream (ISO C 7.23.3). -/
  diagnostic : AssertSite → CppString
  /-- The diagnostic contains `#__VA_ARGS__`. -/
  contains_args : ∀ site, site.stringizedArgs <:+: diagnostic site
  /-- The diagnostic contains information on the name of the source file. -/
  contains_file : ∀ site, site.fileName <:+: diagnostic site
  /-- The diagnostic contains information on the source line number. -/
  contains_line : ∀ site, decimal site.line <:+: diagnostic site
  /-- The diagnostic contains information on the name of the enclosing
  function. -/
  contains_function : ∀ site, site.functionName <:+: diagnostic site

/-- The effects of evaluating an `assert(...)` expression (an expression of
type `void`). -/
structure AssertEffect where
  /-- Whether `__VA_ARGS__` was evaluated (and contextually converted to
  `bool`). -/
  argsEvaluated : Bool
  /-- Text written to the standard error stream. -/
  stderrOutput : CppString
  /-- Whether `abort()` is called ([support.start.term]). -/
  callsAbort : Bool
  deriving Repr, DecidableEq

/-- [assertions.assert]/1–2: the effects of evaluating `assert(E)`.
`value` is the result of evaluating `__VA_ARGS__` contextually converted to
`bool`; it is consulted only when the macro is enabled.

* disabled: the expression is `((void)0)`; the arguments are not evaluated;
* enabled, `true`: no further effects;
* enabled, `false`: creates a diagnostic on the standard error stream and
  calls `abort()`. -/
def assertEffect (I : AssertImpl) (d : AssertDefinition) (site : AssertSite) (value : Bool) :
    AssertEffect :=
  match d with
  | .disabled => ⟨false, [], false⟩
  | .enabled =>
    if value then ⟨true, [], false⟩ else ⟨true, I.diagnostic site, true⟩

/-- [assertions.assert]/1: with `NDEBUG` defined the arguments are never
evaluated and nothing happens. -/
theorem assertEffect_disabled (I : AssertImpl) (site : AssertSite) (v : Bool) :
    assertEffect I .disabled site v = ⟨false, [], false⟩ := rfl

/-- [assertions.assert]/2: an enabled `assert` aborts exactly when the
condition is `false`. -/
theorem assertEffect_callsAbort (I : AssertImpl) (site : AssertSite) (v : Bool) :
    (assertEffect I .enabled site v).callsAbort = !v := by
  cases v <;> rfl

/-- [assertions.assert]/2: when an enabled `assert` fails, the diagnostic on
the standard error stream contains `#__VA_ARGS__`. -/
theorem assertEffect_diagnostic_contains_args (I : AssertImpl) (site : AssertSite) :
    site.stringizedArgs <:+: (assertEffect I .enabled site false).stderrOutput :=
  I.contains_args site

/-- A format satisfying [assertions.assert]/2, of the common shape
`file:line: function: Assertion 'args' failed.` -/
def AssertImpl.reference : AssertImpl where
  diagnostic site :=
    site.fileName ++ (lit ":" ++ (decimal site.line ++ (lit ": " ++ (site.functionName ++
      (lit ": Assertion '" ++ (site.stringizedArgs ++ lit "' failed.\n"))))))
  contains_args site :=
    ⟨site.fileName ++ (lit ":" ++ (decimal site.line ++ (lit ": " ++ (site.functionName ++
      lit ": Assertion '")))), lit "' failed.\n", by simp [List.append_assoc]⟩
  contains_file site := ⟨[], lit ":" ++ (decimal site.line ++ (lit ": " ++ (site.functionName ++
      (lit ": Assertion '" ++ (site.stringizedArgs ++ lit "' failed.\n"))))), by simp⟩
  contains_line site := ⟨site.fileName ++ lit ":", lit ": " ++ (site.functionName ++
      (lit ": Assertion '" ++ (site.stringizedArgs ++ lit "' failed.\n"))), by
    simp [List.append_assoc]⟩
  contains_function site :=
    ⟨site.fileName ++ (lit ":" ++ (decimal site.line ++ lit ": ")),
      lit ": Assertion '" ++ (site.stringizedArgs ++ lit "' failed.\n"), by
      simp [List.append_assoc]⟩

#guard (assertEffect .reference .enabled ⟨lit "x > 0", lit "a.cpp", 7, lit "f"⟩ false).stderrOutput
  = lit "a.cpp:7: f: Assertion 'x > 0' failed.\n"
#guard (assertEffect .reference .enabled ⟨lit "x > 0", lit "a.cpp", 7, lit "f"⟩ true)
  = ⟨true, [], false⟩

/-- [assertions.assert]/3: the syntactic and semantic status of what
`__VA_ARGS__` expands to. The classification itself is owned by
[expr.assign] and [expr.context]. -/
structure AssertArgument where
  /-- `__VA_ARGS__` expands to a well-formed *assignment-expression*. -/
  wellFormedAssignmentExpression : Bool
  /-- That *assignment-expression* is well-formed when treated as an
  unevaluated operand ([expr.await], [expr.yield]). -/
  wellFormedAsUnevaluatedOperand : Bool
  deriving Repr, DecidableEq

/-- [assertions.assert]/3: if `__VA_ARGS__` does not expand to a well-formed
*assignment-expression*, the program is ill-formed; if such an
*assignment-expression* is ill-formed when treated as an unevaluated
operand, the program is ill-formed, no diagnostic required. The rule does
not depend on `NDEBUG`. -/
def AssertArgument.conformance (a : AssertArgument) : Conformance :=
  if !a.wellFormedAssignmentExpression then .illFormed
  else if !a.wellFormedAsUnevaluatedOperand then .illFormedNDR
  else .wellFormed

/-- [assertions.assert]/3 as a `Requirement`. -/
def AssertArgument.requirement (a : AssertArgument) : Requirement where
  holds := a.wellFormedAssignmentExpression = true
  onViolation := .illFormed

/-- [assertions.assert]/3: a use of `assert` is well-formed exactly when
both conditions hold. -/
theorem AssertArgument.conformance_wellFormed_iff (a : AssertArgument) :
    a.conformance = .wellFormed ↔
      a.wellFormedAssignmentExpression = true ∧ a.wellFormedAsUnevaluatedOperand = true := by
  cases a with
  | mk x y => cases x <;> cases y <;> decide

/-- [assertions.assert]/5: the status of `E` contextually converted to
`bool` ([conv]): `some v` if it is a constant subexpression
([defns.const.subexpr]) evaluating to `v`, `none` if it is not a constant
subexpression. -/
abbrev ConstantCondition := Option Bool

/-- [assertions.assert]/5: `assert(E)` is a constant subexpression if
`NDEBUG` is defined at the point where `assert` is last defined or
redefined, or `E` contextually converted to `bool` is a constant
subexpression that evaluates to `true`. -/
def assertIsConstantSubexpression (d : AssertDefinition) (e : ConstantCondition) : Bool :=
  d == .disabled || e == some true

/-- [assertions.assert]/5 in terms of the preprocessor history: "the point
where `assert` is last defined or redefined" is the last inclusion of
`<cassert>`. -/
def assertIsConstantSubexpressionAfter (history : List PPEvent) (e : ConstantCondition) :
    Option Bool :=
  (({} : PPState).run history).assertDef.map (assertIsConstantSubexpression · e)

/-- [assertions.assert]/5 is consistent with /2: an `assert(E)` that is a
constant subexpression never writes a diagnostic nor calls `abort()`. -/
theorem assert_constant_no_abort (I : AssertImpl) (d : AssertDefinition) (site : AssertSite)
    (v : Bool) (h : assertIsConstantSubexpression d (some v) = true) :
    (assertEffect I d site v).callsAbort = false ∧
    (assertEffect I d site v).stderrOutput = [] := by
  cases d <;> cases v <;> simp_all [assertIsConstantSubexpression, assertEffect]

#guard assertIsConstantSubexpression .disabled none
#guard assertIsConstantSubexpression .enabled (some true)
#guard !assertIsConstantSubexpression .enabled (some false)
#guard !assertIsConstantSubexpression .enabled none
#guard assertIsConstantSubexpressionAfter [.defineNdebug, .includeCassert] none = some true

end CppStd.Diagnostics.Part01

import CppStd.Declarations.Part02.FctDefault

/-!
# [dcl.fct]: deprecations and the `std::void_t` example

A diagnostic model for the three deprecated function declarations this
subclause points at ([depr.volatile.type]/3 for volatile-qualified parameter
and return types of [dcl.fct]/3 and /16, [depr.ellipsis.comma] for the
comma-less ellipsis of [dcl.fct]/4), and the two-class `std::void_t` example of
[dcl.fct]/3.
-/

namespace CppStd.Declarations.Part02

/-! ## Deprecation model ([depr.general]/2, [depr.volatile.type]/3, [depr.ellipsis.comma]) -/

/-- Deprecated features of function declarations that [dcl.fct] points at. -/
inductive Deprecation where
  /-- [depr.volatile.type]/3: a function type with a parameter of
  volatile-qualified type (the index is the parameter's position). -/
  | volatileParameter (index : Nat)
  /-- [depr.volatile.type]/3: a function type with a volatile-qualified return
  type ([dcl.fct]/16). -/
  | volatileReturnType
  /-- [depr.ellipsis.comma]: a parameter-declaration-clause of the form
  `parameter-declaration-list ...` without a comma ([dcl.fct]/4). -/
  | nonCommaSeparatedEllipsis
  deriving Repr, DecidableEq, Inhabited

/-- What Annex D says of every deprecated feature ([depr.general]/2). -/
structure DeprecationStatus where
  /-- Normative for the current revision of C++. -/
  normative : Bool
  /-- Identified as a candidate for removal from future revisions. -/
  candidateForRemoval : Bool
  /-- A diagnostic is permitted (typically a warning) but none is required. -/
  diagnosticRequired : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The status of every deprecated feature in Annex D. -/
def deprecationStatus (_d : Deprecation) : DeprecationStatus :=
  ⟨true, true, false⟩

/-- Every deprecated feature of [dcl.fct] is normative, a candidate for removal
and does not require a diagnostic. -/
theorem deprecationStatus_uniform (d : Deprecation) :
    deprecationStatus d = ⟨true, true, false⟩ := rfl

/-- The outcome of translating a program: errors make it ill-formed;
deprecation warnings do not. -/
structure TranslationReport where
  /-- Diagnostics for violated rules. -/
  errors : List String
  /-- Warnings for uses of deprecated features. -/
  deprecationWarnings : List Deprecation
  deriving Repr, DecidableEq, Inhabited

/-- Conformance of a program from its translation report ([intro.compliance]). -/
def TranslationReport.conformance (r : TranslationReport) : Conformance :=
  if r.errors.isEmpty then .wellFormed else .illFormed

/-- Membership in `withIndex`: the pair `(a, i)` occurs exactly when `a` is the
element at position `i`. -/
theorem mem_withIndex_iff {α : Type _} (l : List α) (a : α) (i : Nat) :
    (a, i) ∈ withIndex l ↔ l[i]? = some a := by
  simp only [withIndex, List.mem_iff_getElem?, List.getElem?_zip_eq_some]
  constructor
  · rintro ⟨j, h₁, h₂⟩
    have hj : j < l.length := by
      by_cases h' : j < l.length
      · exact h'
      · have hnone : (List.range l.length)[j]? = none :=
          (List.getElem?_eq_none_iff).mpr (by rw [List.length_range]; exact Nat.not_lt.mp h')
        rw [hnone] at h₂
        simp at h₂
    rw [List.getElem?_range hj] at h₂
    cases h₂
    exact h₁
  · intro h
    exact ⟨i, h, List.getElem?_range (List.getElem?_eq_some_iff.mp h).1⟩

/-- The volatile-qualified parameters of a clause, reported by position. -/
def volatileParameterDeprecations (c : ParameterClause) : List Deprecation :=
  (withIndex c.parameters).filterMap (fun x =>
    if x.1.type.cv.volatile then some (.volatileParameter x.2) else none)

/-- The volatile-qualified return type of [dcl.fct]/16, if any. -/
def returnTypeDeprecation (U : QualType) : List Deprecation :=
  if U.cv.volatile then [Deprecation.volatileReturnType] else []

/-- The comma-less ellipsis of [dcl.fct]/4, if present. -/
def ellipsisDeprecation (c : ParameterClause) : List Deprecation :=
  if ellipsisCommaDeprecated c then [Deprecation.nonCommaSeparatedEllipsis] else []

/-- The deprecated features of a function declared with parameter-declaration-clause
`c` and return type `U`: volatile-qualified parameters in order of position,
then a volatile-qualified return type, then a comma-less ellipsis. -/
def deprecationsOf (c : ParameterClause) (U : QualType) : List Deprecation :=
  volatileParameterDeprecations c ++ returnTypeDeprecation U ++ ellipsisDeprecation c

/-- The translation report of a function declaration that violates no rule:
errors are empty; deprecations are warnings only. -/
def deprecationWarningsOf (c : ParameterClause) (U : QualType) : TranslationReport :=
  ⟨[], deprecationsOf c U⟩

/-- [depr.general]/2: using a deprecated feature is normative; it never makes a
program ill-formed. -/
theorem deprecations_are_wellFormed (c : ParameterClause) (U : QualType) :
    (deprecationWarningsOf c U).conformance = .wellFormed := by
  simp [deprecationWarningsOf, TranslationReport.conformance]

/-- A program's conformance depends on its errors only: adding deprecation
warnings to a report leaves its conformance unchanged. -/
theorem conformance_independent_of_deprecation_warnings (r : TranslationReport)
    (ds : List Deprecation) :
    ({ r with deprecationWarnings := r.deprecationWarnings ++ ds } : TranslationReport).conformance =
      r.conformance := by
  simp [TranslationReport.conformance]

/-- No deprecated feature of a function declaration requires a diagnostic:
a translator that reports them may still accept the program. -/
theorem deprecationsOf_require_no_diagnostic (c : ParameterClause) (U : QualType) :
    (deprecationsOf c U).all (fun d => (deprecationStatus d).diagnosticRequired = false) := by
  simp [deprecationStatus]

/-- A volatile-qualified parameter is in the deprecated part only of the
parameter list. -/
theorem mem_deprecationsOf_iff (c : ParameterClause) (U : QualType) (d : Deprecation) :
    d ∈ deprecationsOf c U ↔
      d ∈ volatileParameterDeprecations c ∨ d ∈ returnTypeDeprecation U ∨ d ∈ ellipsisDeprecation c := by
  simp [deprecationsOf, List.mem_append]

theorem volatileParameter_in (c : ParameterClause) (U : QualType) (i : Nat) :
    Deprecation.volatileParameter i ∈ deprecationsOf c U ↔
      Deprecation.volatileParameter i ∈ volatileParameterDeprecations c := by
  rw [mem_deprecationsOf_iff]
  by_cases hret : U.cv.volatile = true <;> by_cases hell : ellipsisCommaDeprecated c = true <;>
    simp [returnTypeDeprecation, ellipsisDeprecation, hret, hell]

/-- [depr.volatile.type]/3: the parameter at position `i` is reported as deprecated
exactly when it exists and has volatile-qualified type. -/
theorem volatileParameter_mem_iff (c : ParameterClause) (i : Nat) :
    Deprecation.volatileParameter i ∈ volatileParameterDeprecations c ↔
      ∃ p, c.parameters[i]? = some p ∧ p.type.cv.volatile = true := by
  simp only [volatileParameterDeprecations, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rw [mem_withIndex_iff] at hx
    cases hv : x.1.type.cv.volatile with
    | true =>
        rw [hv] at hx'
        cases hx'
        exact ⟨x.1, hx, hv⟩
    | false =>
        rw [hv] at hx'
        simp at hx'
  · rintro ⟨p, hp, hv⟩
    exact ⟨(p, i), (mem_withIndex_iff _ _ _).mpr hp, by simp [hv]⟩

/-- A parameter with volatile-qualified type is deprecated: the `Bool` flag of
[dcl.fct]/3 holds exactly when the parameter's position is reported. -/
theorem volatileParameterDeprecated_iff (c : ParameterClause) (U : QualType) (p : Parameter)
    (i : Nat) (h : c.parameters[i]? = some p) :
    volatileParameterDeprecated p = true ↔ Deprecation.volatileParameter i ∈ deprecationsOf c U := by
  rw [volatileParameter_in, volatileParameter_mem_iff, volatileParameterDeprecated]
  constructor
  · intro hm; exact ⟨p, h, hm⟩
  · rintro ⟨q, hq, hv⟩
    rw [h] at hq
    cases Option.some.inj hq
    exact hv

/-- [dcl.fct]/16: a volatile-qualified return type is reported exactly when the
`Bool` flag holds. -/
theorem volatileReturnDeprecated_iff (c : ParameterClause) (U : QualType) :
    volatileReturnDeprecated U = true ↔ Deprecation.volatileReturnType ∈ deprecationsOf c U := by
  simp only [volatileReturnDeprecated]
  rw [mem_deprecationsOf_iff]
  by_cases h : U.cv.volatile = true
  · simp [returnTypeDeprecation, h]
  · simp_all [returnTypeDeprecation, volatileParameterDeprecations, ellipsisDeprecation, List.mem_filterMap]

/-- [dcl.fct]/4: a comma-less ellipsis is reported exactly when the clause is of
the deprecated form. -/
theorem ellipsisCommaDeprecated_iff (c : ParameterClause) (U : QualType) :
    ellipsisCommaDeprecated c = true ↔
      Deprecation.nonCommaSeparatedEllipsis ∈ deprecationsOf c U := by
  rw [mem_deprecationsOf_iff]
  by_cases h : ellipsisCommaDeprecated c = true
  · simp [ellipsisDeprecation, h]
  · simp_all [ellipsisDeprecation, volatileParameterDeprecations, returnTypeDeprecation, List.mem_filterMap]

/-- A clause none of whose parameters has volatile-qualified type reports no
parameter deprecation. -/
theorem volatileParameterDeprecations_eq_nil (c : ParameterClause)
    (hparams : ∀ p ∈ c.parameters, p.type.cv.volatile = false) :
    volatileParameterDeprecations c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro d hd
  rcases List.mem_filterMap.mp hd with ⟨x, hx, hx'⟩
  rw [mem_withIndex_iff] at hx
  cases hv : x.1.type.cv.volatile with
  | true =>
      have hm : x.1 ∈ c.parameters := List.mem_iff_getElem?.mpr ⟨x.2, hx⟩
      rw [hparams x.1 hm] at hv
      simp at hv
  | false => rw [hv] at hx'; simp at hx'

/-- A declaration with no volatile-qualified parameter, no volatile-qualified
return type and a comma before its ellipsis (or none) uses nothing deprecated. -/
theorem deprecationsOf_eq_nil (c : ParameterClause) (U : QualType)
    (hparams : ∀ p ∈ c.parameters, p.type.cv.volatile = false)
    (hret : U.cv.volatile = false) (hell : ellipsisCommaDeprecated c = false) :
    deprecationsOf c U = [] := by
  simp [deprecationsOf, returnTypeDeprecation, ellipsisDeprecation, hret, hell,
    volatileParameterDeprecations_eq_nil c hparams]

namespace Ex

/-- `volatile struct amber` -/
def amber : QualType := .mk CV.v (.class_ ⟨1⟩)
/-- `volatile short` -/
def vshort : QualType := .mk CV.v (.fundamental .short)
/-- `volatile struct pterosaur *` -/
def pterosaurP : QualType := .unqual (.pointer (.mk CV.v (.class_ ⟨2⟩)))

/-- `volatile struct amber jurassic();` : deprecated because of the return type. -/
example : deprecationsOf .empty amber = [Deprecation.volatileReturnType] := by decide

/-- `void trex(volatile short left_arm, volatile short right_arm);` : deprecated
because of both parameters. -/
example : deprecationsOf (.params [{ type := vshort }, { type := vshort }]) (.unqual (.fundamental .void)) =
    [Deprecation.volatileParameter 0, Deprecation.volatileParameter 1] := by decide

/-- `void fly(volatile struct pterosaur* pteranodon);` : OK; the parameter has
pointer type, the volatile qualification is on the pointee. -/
example : deprecationsOf (.params [{ type := pterosaurP }]) (.unqual (.fundamental .void)) = [] := by decide

/-- `void f(int...)` : deprecated ([depr.ellipsis.comma]). -/
example : deprecationsOf (.paramsEllipsis [{ type := .unqual (.fundamental .int) }] true)
    (.unqual (.fundamental .void)) = [Deprecation.nonCommaSeparatedEllipsis] := by decide

/-- `void g(auto...)` : OK, declares a function parameter pack. -/
example : deprecationsOf (.params [{ type := .unqual (.fundamental .int), placeholder := some .auto, pack := true }])
    (.unqual (.fundamental .void)) = [] := by decide

/-- `void h(auto......)` : deprecated: the pack parameter followed by an
ellipsis without a comma. -/
example : deprecationsOf (.paramsEllipsis [{ type := .unqual (.fundamental .int), placeholder := some .auto, pack := true }] true)
    (.unqual (.fundamental .void)) = [Deprecation.nonCommaSeparatedEllipsis] := by decide

/-- `void f(int...)` is still a well-formed declaration: it is deprecated, not
ill-formed. -/
example : (deprecationWarningsOf (.paramsEllipsis [{ type := .unqual (.fundamental .int) }] true)
    (.unqual (.fundamental .void))).conformance = .wellFormed := by decide

end Ex

/-! ## [dcl.fct]/3: the `std::void_t` example -/

/-- A parameter type inside a template, together with the template parameters
it depends on. `void_t<T*>` is an alias for `void` whichever argument it is
given; what differs between the two classes of the example is whether that is
known at the point of definition. -/
structure DependentType where
  /-- The type once every `std::void_t` argument is substituted. -/
  resolved : QualType
  /-- Template parameters the type depends on. -/
  dependsOn : List String := []
  deriving Repr, Inhabited

/-- `std::void_t<Arg>` where `Arg` mentions the template parameters listed in
`mentions`. -/
def voidT' (mentions : List String) : DependentType :=
  ⟨.unqual (.fundamental .void), mentions⟩

/-- A parameter-declaration-clause inside a class template, each parameter
carrying the dependency of its type. -/
structure TemplateParameterClause where
  /-- The parameter-declaration-clause as written. -/
  clause : ParameterClause
  /-- For each parameter, the dependencies of its type. -/
  deps : List (List String)
  deriving Repr, Inhabited

/-- Whether the type of parameter `i` depends on a template parameter. -/
def typeIsDependent (d : TemplateParameterClause) (i : Nat) : Bool :=
  (d.deps[i]?).map (fun l => !l.isEmpty) |>.getD false

/-- [dcl.fct]/3 with [temp.over.link]: a parameter list consisting of a single
unnamed non-object parameter whose type is *the same as* `void` is interpreted
as an empty parameter list. At the point of definition, this holds only if the
parameter's type is `void` and does not depend on a template parameter. -/
def interpretedAsEmptyAtDefinition (d : TemplateParameterClause) : Bool :=
  isEmptyParameterList d.clause && !typeIsDependent d 0

/-- After substitution every dependent type is resolved; the parameters have
the resolved types. -/
def instantiatedParameters (d : TemplateParameterClause) (resolve : List String → QualType) :
    List Parameter :=
  (withIndex d.clause.parameters).map fun x =>
    { x.1 with type := resolve (d.deps[x.2]?.getD []) }

/-- [dcl.fct]/3: in the specialization, a parameter shall not have type
`cv void` unless the list was interpreted as empty at the point of definition. -/
def specialization_wf (d : TemplateParameterClause) : Bool :=
  interpretedAsEmptyAtDefinition d ||
    !(instantiatedParameters d (fun _ => .unqual (.fundamental .void))).any (fun p => p.type.ty.isVoid)

namespace Ex

/-- `template<class T> struct S { void f(std::void_t<T*>); };` : the type of
`#1` depends on `T`. -/
def S1 : TemplateParameterClause :=
  ⟨.params [{ type := (voidT' ["T"]).resolved }], [["T"]]⟩

/-- `template<class T> struct S2 { void f(std::void_t<int*>); };` : the type of
`#2` does not depend on `T`. -/
def S2 : TemplateParameterClause :=
  ⟨.params [{ type := (voidT' []).resolved }], [[]]⟩

/-- `S<int> x;` : error, `#1` has a parameter of type `void`. At the point of
definition the dependent type was not known to be `void`, so the list was not
interpreted as empty; after substitution it is `void`. -/
example : interpretedAsEmptyAtDefinition S1 = false ∧ specialization_wf S1 = false ∧
    typeIsDependent S1 0 = true ∧
    (instantiatedParameters S1 (fun _ => .unqual (.fundamental .void))).map (·.type.ty.isVoid) = [true] := by
  decide

/-- `S2<int> y;` : OK, `#2` is a zero-parameter function. -/
example : interpretedAsEmptyAtDefinition S2 = true ∧ specialization_wf S2 = true ∧
    typeIsDependent S2 0 = false ∧ (effectiveParameters S2.clause).length = 0 := by decide

/-- `#2` being a zero-parameter function, `y.f()` takes no arguments. -/
example : callWithDefaultArguments_wf S2.clause 0 = true ∧
    callWithDefaultArguments_wf S2.clause 1 = false := by decide

end Ex

end CppStd.Declarations.Part02

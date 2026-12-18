/-
Formalization of [temp.fct.general] (Function templates), [temp.over.link]
(Function template overloading) and [temp.func.order] (Partial ordering of
function templates).
-/
import CppStd.Templates.Part02.Type

namespace CppStd.Templates.Part02

/-! ## [temp.fct.general] General -/

/-- Instantiate a type pattern with template arguments ([temp.fct.general]/1). -/
def TypePattern.instantiate (args : List TemplateArgument) : TypePattern → Option QualType
  | .param i => match args[i]? with
    | some (.type t) => some t
    | _ => none
  | .concrete t => some t
  | .ptr p => (p.instantiate args).map fun t => QualType.mk {} (.pointer t)
  | .const_ p => (p.instantiate args).map fun t => t.addCV CV.c
  | .lref p => (p.instantiate args).map fun t => QualType.mk {} (.reference .lvalue t)
  | .rref p => (p.instantiate args).map fun t => QualType.mk {} (.reference .rvalue t)
  | .classSpec n _ => some (QualType.mk {} (.class_ ⟨n.length⟩))

/-- [temp.fct.general]/1: a function template defines an unbounded set of related
functions: one for each template argument list its `template-head` accepts. -/
def FunctionTemplate.specialization (f : FunctionTemplate) (args : List TemplateArgument) :
    Option FunctionSignature :=
  if args.length = f.head.params.length then
    match f.retType.instantiate args, f.paramTypes.mapM (TypePattern.instantiate args) with
    | some ret, some params => some ⟨ret, params⟩
    | _, _ => none
  else none

/-- `template<class T> void sort(Array<T>&)` -/
def sortTemplate : FunctionTemplate :=
  { name := "sort", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.lref (.classSpec "Array" [.type (.param 0)])], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

/-- `sort(Array<int>&)` is one of the functions defined by the template. -/
example : (sortTemplate.specialization [.type (QualType.unqual (.fundamental .int))]).isSome := by
  unfold FunctionTemplate.specialization sortTemplate
  decide

/-- [temp.fct.general]/2: a non-template function is not related to a function template,
even with the same name and type as a potentially generated specialization. -/
def nonTemplateSort : NonTemplateFunction :=
  { name := "sort", ftype := .function (QualType.unqual (.fundamental .void))
      [QualType.mk {} (.reference .lvalue (QualType.unqual (.class_ ⟨4⟩)))] false {} none false }

/-- It is never considered a specialization of `sort`. -/
example : nonTemplateSort.isSpecializationOf sortTemplate = (False : Prop) := rfl

/-! ## [temp.over.link] Function template overloading -/

/-- `template<class T> void f(T*)` -/
def fPtr : FunctionTemplate :=
  { name := "f", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.ptr (.param 0)], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

/-- `template<class T> void f(T)` -/
def fVal : FunctionTemplate :=
  { name := "f", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.param 0], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

/-- [temp.over.link]/1: two different function template specializations can have the same
type: `f<int>(int*)` and `f<int*>(int*)`. -/
example :
    fPtr.specialization [.type (QualType.unqual (.fundamental .int))] =
      fVal.specialization [.type (QualType.unqual (.pointer (QualType.unqual (.fundamental .int))))] := by
  unfold FunctionTemplate.specialization fPtr fVal TypePattern.instantiate
  decide

/-- [temp.over.link]/2: such specializations are distinct functions: they are
specializations of different templates. -/
example : fPtr ≠ fVal := by
  intro h
  have := congrArg FunctionTemplate.paramTypes h
  exact absurd this (by decide)

/-- [temp.over.link]/3: the signature of a function template: the kinds of its template
parameters, its function parameter types and return type. The names of the
template parameters are significant only for establishing the relationship
between the parameters and the rest of the signature; with positional
parameters, renaming does not change the signature. -/
def FunctionTemplate.signatureKinds (f : FunctionTemplate) : List TemplateKind :=
  f.head.params.map fun
    | .type_ _ _ _ => .class_
    | .constant _ _ _ => .variable
    | .tt _ _ _ _ => .alias

/-- `template<class T> void f()` and `template<int I> void f()` overload each other. -/
def fTy : FunctionTemplate :=
  { name := "f", head := ⟨[.type_ none false false], none⟩, paramTypes := [],
    retType := .concrete (QualType.unqual (.fundamental .void)), hasDefault := fun _ => false, variadic := false }

def fInt : FunctionTemplate :=
  { name := "f", head := ⟨[.constant (QualType.unqual (.fundamental .int)) false false], none⟩, paramTypes := [],
    retType := .concrete (QualType.unqual (.fundamental .void)), hasDefault := fun _ => false, variadic := false }

example : fTy.signatureKinds ≠ fInt.signatureKinds := by decide

/-- [temp.over.link]/4: expressions referencing template parameters in the function
parameter list or return type are part of the signature; two such expressions
are the same when equivalent ([temp.over.link]/5). -/
def signatureExprs (ret : Expr) (params : List Expr) : List Expr := ret :: params

/-- `A<I+J> f(A<I>, A<J>)`, `A<K+L> f(A<K>, A<L>)` and `A<I-J> f(A<I>, A<J>)`. -/
def sig1 : List Expr := signatureExprs (.add (.param 0) (.param 1)) [.param 0, .param 1]
def sig2 : List Expr := signatureExprs (.add (.param 0) (.param 1)) [.param 0, .param 1]
def sig3 : List Expr := signatureExprs (.sub (.param 0) (.param 1)) [.param 0, .param 1]

/-- The first two declarations are the same; the third is different. -/
example : sig1 = sig2 := rfl

example : ¬ sig1 = sig3 := by decide

/-- [temp.over.link]/5: two potentially evaluated expressions involving template
parameters that are not equivalent are *functionally equivalent* if, for any
given set of template arguments, they evaluate to the same value. -/
def Expr.functionallyEquivalent (a b : Expr) : Prop :=
  ∀ args : List Int, a.eval args = b.eval args

/-- Equivalent expressions are functionally equivalent. -/
theorem Expr.equivalent_functionallyEquivalent {a b : Expr} (h : a.equivalent b = true) :
    a.functionallyEquivalent b := by
  obtain ⟨rfl, _⟩ := (Expr.equivalent_eq a b).mp h
  exact fun _ => rfl

/-- `I+10` and `I+1+2+3+4` are functionally equivalent … -/
theorem add10_functionallyEquivalent :
    (Expr.add (.param 0) (.intLit 10)).functionallyEquivalent
      (Expr.add (Expr.add (Expr.add (Expr.add (.param 0) (.intLit 1)) (.intLit 2)) (.intLit 3)) (.intLit 4)) := by
  intro args
  simp only [Expr.eval]
  omega

/-- … but not equivalent ([temp.over.link]/8). -/
example :
    (Expr.add (.param 0) (.intLit 10)).equivalent
      (Expr.add (Expr.add (Expr.add (Expr.add (.param 0) (.intLit 1)) (.intLit 2)) (.intLit 3)) (.intLit 4)) = false := by
  simp [Expr.equivalent, Expr.hasLambda]

/-- `I+10` and `I+11` are neither equivalent nor functionally equivalent. -/
example : ¬ (Expr.add (.param 0) (.intLit 10)).functionallyEquivalent (Expr.add (.param 0) (.intLit 11)) := by
  intro h
  have := h []
  simp only [Expr.eval, List.getD_nil] at this
  omega

/-- Two `lambda-expression`s are never equivalent, not even with themselves. -/
example : (Expr.lambda 1).equivalent (Expr.lambda 1) = false := by simp [Expr.equivalent, Expr.hasLambda]

/-- The constraint `C<42>` of a concept `C` defined as `true` is functionally
equivalent to `true` (`#1` and the declaration with `requires true` are
different functions since they are not equivalent). -/
def trueSat : String → Bool := fun _ => true

example : Constraint.evalC trueSat (.atom "C" "42") = Constraint.evalC trueSat .tt := by decide

/-- [temp.over.link]/6: two `template-parameter`s are equivalent if they declare
parameters of the same kind, if either declares a pack they both do, if they
declare constant template parameters their types are equivalent, and if they
declare template template parameters their `template-head`s are equivalent.
Type-constraints are compared separately. -/
def TemplateParam.equivalentIgnoringConstraints : TemplateParam → TemplateParam → Bool
  | .type_ _ p _, .type_ _ q _ => p = q
  | .constant t p _, .constant t' q _ => p = q ∧ decide (t = t') = true
  | .tt ps r p _, .tt ps' r' q _ =>
      p = q ∧ decide (ps = ps') = true ∧ decide (r = r') = true
  | _, _ => false

/-- The `type-constraint` of a template parameter. -/
def TemplateParam.typeConstraint : TemplateParam → Option Constraint
  | .type_ c _ _ => c
  | _ => none

/-- The `type-constraint`s of two type parameters are equivalent if either has one,
then both do and they are equivalent. -/
def constraintsEquivalent (a b : Option Constraint) : Bool :=
  match a, b with
  | none, none => true
  | some c, some c' => decide (c = c') = true
  | _, _ => false

/-- The `requires-clause`s of two heads are equivalent if either has one, then
both do and the `constraint-expression`s are equivalent. -/
def requiresEquivalent (a b : Option Expr) : Bool :=
  match a, b with
  | none, none => true
  | some e, some e' => e.equivalent e'
  | _, _ => false

/-- [temp.over.link]/6: corresponding `template-parameter`s are equivalent and carry
equivalent `type-constraint`s if either does; the lists have the same length. -/
def paramsEquivalent : List TemplateParam → List TemplateParam → Bool
  | [], [] => true
  | p :: ps, q :: qs =>
      p.equivalentIgnoringConstraints q && constraintsEquivalent p.typeConstraint q.typeConstraint &&
        paramsEquivalent ps qs
  | _, _ => false

/-- [temp.over.link]/6: two `template-head`s are equivalent if their
`template-parameter-list`s have the same length, corresponding parameters are
equivalent and carry equivalent `type-constraint`s (if either does), and if
either has a `requires-clause` both do with equivalent `constraint-expression`s. -/
def TemplateHead.equivalentHeads (a b : TemplateHead) : Bool :=
  paramsEquivalent a.params b.params && requiresEquivalent a.requires b.requires

theorem TemplateParam.equivalentIgnoringConstraints_refl (p : TemplateParam) :
    p.equivalentIgnoringConstraints p = true := by
  cases p <;> simp [TemplateParam.equivalentIgnoringConstraints]

theorem constraintsEquivalent_refl (c : Option Constraint) : constraintsEquivalent c c = true := by
  cases c <;> simp [constraintsEquivalent]

theorem paramsEquivalent_refl : ∀ ps : List TemplateParam, paramsEquivalent ps ps = true
  | [] => rfl
  | p :: ps => by
      rw [paramsEquivalent, TemplateParam.equivalentIgnoringConstraints_refl p, constraintsEquivalent_refl,
        Bool.true_and, Bool.true_and]
      exact paramsEquivalent_refl ps

theorem TemplateHead.equivalentHeads_refl (h : TemplateHead) (hl : h.hasLambda = false) :
    h.equivalentHeads h = true := by
  simp only [TemplateHead.equivalentHeads, requiresEquivalent, paramsEquivalent_refl, Bool.true_and]
  cases hr : h.requires with
  | none => rfl
  | some e =>
      simp only [TemplateHead.hasLambda, hr, Option.map_some, Option.getD_some] at hl
      exact Expr.equivalent_self e hl

/-- Whether a `template-head` accepts and is satisfied by an argument list: the
right number of arguments and the constraints satisfied. -/
def acceptsArgs (sat : String → Bool) (h : TemplateHead) (args : List TemplateArgument) : Bool :=
  args.length = h.params.length && h.params.all (fun p => match p.typeConstraint with
    | some c => c.satisfies sat
    | none => true)

/-- [temp.over.link]/6: two `template-head`s are *functionally equivalent* if they
accept and are satisfied by the same set of template argument lists. -/
def TemplateHead.functionallyEquivalentHeads (sat : String → Bool) (a b : TemplateHead) : Prop :=
  ∀ args, acceptsArgs sat a args ↔ acceptsArgs sat b args

/-- `<C T>` -/
def headC1 : TemplateHead := ⟨[.type_ (some (.atom "C" "p0")) false false], none⟩
/-- `<typename T>` -/
def headT1 : TemplateHead := ⟨[.type_ none false false], none⟩

/-- The membership of an argument list is decided by the length alone when no
parameter carries a `type-constraint`. -/
theorem acceptsArgs_length (sat : String → Bool) (h : TemplateHead)
    (hl : ∀ p ∈ h.params, p.typeConstraint.isNone = true) :
    ∀ args, acceptsArgs sat h args = (args.length = h.params.length) := by
  intro args
  simp only [acceptsArgs]
  have hall : h.params.all (fun p => match p.typeConstraint with
      | some c => c.satisfies sat
      | none => true) = true := by
    rw [List.all_eq_true]
    intro p hp
    have hp' := hl p hp
    cases hc : p.typeConstraint with
    | none => rfl
    | some c => rw [hc] at hp'; simp at hp'
  rw [hall, Bool.and_true, decide_eq_true_eq]

/-- `C<T>` vs `<typename T>` is equivalent to `<typename T>` (both accept every list of
the right length) — but not *equivalent*. -/
theorem headC1_functionallyEquivalent_headT1 : headC1.functionallyEquivalentHeads trueSat headT1 := by
  intro args
  simp only [acceptsArgs, headC1, headT1, Constraint.satisfies, TemplateParam.typeConstraint, Constraint.evalC,
    trueSat, List.all_cons, List.all_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Bool.and_true]
  rfl

/-- [temp.over.link]/7: if the validity of a program depends on whether two constructs
are equivalent, and they are functionally equivalent but not equivalent, the
program is ill-formed, no diagnostic required. -/
def functionalNotEquivalentRequirement (dependsOnEquivalence : Bool)
    (functionallyEquivalent notEquivalent : Prop) : Requirement :=
  ⟨dependsOnEquivalence = false ∨ ¬(functionallyEquivalent ∧ notEquivalent), .illFormedNDR⟩

/-- [temp.over.link]/7: two declarations `A` and `B` of function templates that
introduce the same name, have corresponding signatures, would declare the same
entity and accept the same set of template argument lists, but do not
correspond, make the program ill-formed, no diagnostic required. -/
def nonCorrespondingDeclarationsRequirement (sameName correspondingSignatures sameEntity sameAcceptedSets
    correspond : Prop) : Requirement :=
  ⟨¬(sameName ∧ correspondingSignatures ∧ sameEntity ∧ sameAcceptedSets ∧ ¬correspond), .illFormedNDR⟩

/-- The note's example: `f(A<I>, A<I+10>)` declared twice is fine (the
declarations correspond), but `I+10` vs `I+1+2+3+4` is ill-formed, no
diagnostic required. -/
example : (Expr.add (.param 0) (.intLit 10)).equivalent (Expr.add (.param 0) (.intLit 10)) = true := by
  simp [Expr.equivalent, Expr.hasLambda]

/-! ## [temp.func.order] Partial ordering of function templates -/

/-- [temp.func.order]/1: the contexts in which partial ordering is used. -/
inductive OrderingContext where
  /-- Overload resolution for a call to a function template specialization. -/
  | overloadResolution
  /-- The address of a function template specialization is taken. -/
  | addressOfSpecialization
  /-- A placement deallocation function template specialization is selected
  to match a placement allocation function. -/
  | placementDeallocation
  /-- A friend declaration, explicit instantiation or explicit specialization
  refers to a function template specialization. -/
  | friendInstantiationSpecialization
  deriving Repr, DecidableEq, Inhabited

/-- Shift the parameter indices of a type pattern by `offset`: the
"synthesized" unique type/value for parameter `i` is written as `param (i + offset)`
so that it is distinct from the other template's parameters. -/
def TypePattern.shift (offset : Nat) : TypePattern → TypePattern
  | .param i => .param (i + offset)
  | .concrete t => .concrete t
  | .ptr p => .ptr (p.shift offset)
  | .const_ p => .const_ (p.shift offset)
  | .lref p => .lref (p.shift offset)
  | .rref p => .rref (p.shift offset)
  | .classSpec n as => .classSpec n as

/-- [temp.func.order]/3, /4: the transformed template: each template parameter is
replaced by a unique synthesized type, value, class template or concept in the
function type. -/
def FunctionTemplate.transform (f : FunctionTemplate) (offset : Nat) : FunctionTemplate :=
  { f with paramTypes := f.paramTypes.map (TypePattern.shift offset), retType := f.retType.shift offset }

/-- [temp.deduct.partial]/5: before partial ordering, a reference type `P` or `A` is
replaced by the type referred to. -/
def TypePattern.stripRef : TypePattern → TypePattern
  | .lref p => p
  | .rref p => p
  | p => p

/-- [temp.deduct.partial]: deduce the parameter template `g` (patterns) from the
argument template `f` (its transformed types); every function parameter of
`g` must have a corresponding argument. -/
def deducesFrom (g f : FunctionTemplate) : Bool :=
  g.paramTypes.length = f.paramTypes.length ∧
    (deduceArgs [] (g.paramTypes.map fun p => ArgPattern.type p.stripRef)
      (f.paramTypes.map fun p => ArgPattern.type p.stripRef)).isSome

/-- [temp.func.order]/2, [temp.deduct.partial]: `f` is at least as specialized as
`g` if deduction of `g`'s types from `f`'s transformed types succeeds. -/
def atLeastAsSpecialized (f g : FunctionTemplate) : Bool :=
  deducesFrom g (f.transform 100)

/-- `f` is more specialized than `g` if `f` is at least as specialized as `g`
and `g` is not at least as specialized as `f`. -/
def moreSpecialized (f g : FunctionTemplate) : Bool :=
  atLeastAsSpecialized f g && !atLeastAsSpecialized g f

/-- `template<class T> void f(const T*)` -/
def fCPtr : FunctionTemplate :=
  { name := "f", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.ptr (.const_ (.param 0))], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

/-- [temp.func.order]/8 (example): `f(const T*)` is more specialized than `f(T)` and `f(T*)`. -/
example : moreSpecialized fCPtr fPtr := by decide
example : moreSpecialized fCPtr fVal := by decide

/-- `template<class T> void g(T)` and `template<class T> void g(T&)`: ambiguous. -/
def gVal : FunctionTemplate :=
  { name := "g", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.param 0], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

def gRef : FunctionTemplate :=
  { name := "g", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.lref (.param 0)], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

example : !moreSpecialized gVal gRef && !moreSpecialized gRef gVal := by decide

/-- [temp.func.order]/8 (example): `f(T)` vs `f(T*, int = 1)`: in a call context only the
parameters with call arguments are used, so `#2` is more specialized. -/
def fPtrDefault : FunctionTemplate :=
  { name := "f", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.ptr (.param 0), .concrete (QualType.unqual (.fundamental .int))],
    retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun i => i = 1, variadic := false }

/-- The parameters with explicit call arguments (`hasCallArgument`). -/
def deducesFromCall (callArgs : List Bool) (g f : FunctionTemplate) : Bool :=
  (deduceArgs [] ((g.paramTypes.zip callArgs).filterMap (fun (p, b) => if b then some (ArgPattern.type p.stripRef) else none))
    ((f.paramTypes.zip callArgs).filterMap (fun (p, b) => if b then some (ArgPattern.type (p.shift 100).stripRef) else none))).isSome

/-- With one call argument, `f(T*, int = 1)` is more specialized than `f(T)`. -/
example :
    deducesFromCall [true] fVal fPtrDefault && !(deducesFromCall [true] fPtrDefault fVal) := by
  decide

/-- [temp.func.order]/9: once deduction succeeds for both transformed templates, the
tie-break rules. -/
inductive OrderingOutcome where
  /-- The first template is more specialized. -/
  | first
  /-- The second template is more specialized. -/
  | second
  /-- Neither template is more specialized than the other. -/
  | neither
  deriving Repr, DecidableEq, Inhabited

/-- [temp.func.order]/9 -/
def constraintTiebreak (paramsLengthsDiffer : Bool) (reversed : Bool) (paramsNotDeducible : Bool)
    (positionalParamsDiffer : Bool) (paramsNotEquivalent : Bool) (conversionCall : Bool)
    (returnTypesDiffer : Bool) (firstMoreConstrained : Bool) (secondMoreConstrained : Bool) :
    OrderingOutcome :=
  if paramsLengthsDiffer then .neither
  else if reversed && paramsNotDeducible then .neither
  else if reversed && positionalParamsDiffer then .neither
  else if paramsNotEquivalent || positionalParamsDiffer then .neither
  else if conversionCall && returnTypesDiffer then .neither
  else if firstMoreConstrained then .first
  else if secondMoreConstrained then .second
  else .neither

/-- Different template parameter list lengths: neither is more specialized. -/
example : constraintTiebreak true false false false false false false false false = .neither := by decide

/-- Otherwise the more constrained template is more specialized ([temp.constr.order]). -/
example : constraintTiebreak false false false false false false false false true = .second := by decide

/-- Equal constraints: neither. -/
example : constraintTiebreak false false false false false false false false false = .neither := by decide

/-- [temp.func.order]/6: each function template that is a member function is considered
to have a new first parameter of type `X(M)`: "rvalue reference to cv A" if the
optional `ref-qualifier` of `M` is `&&` or if `M` has no `ref-qualifier` and the
positionally-corresponding parameter of the other transformed template has
rvalue reference type; otherwise "lvalue reference to cv A". -/
def implicitObjectParameter (refQualifierRvalue : Bool) (otherIsRvalueRef : Bool) (cv : CV) (cls : EntityId) : TypePattern :=
  if refQualifierRvalue || otherIsRvalueRef then .rref (.concrete (QualType.mk cv (.class_ cls)))
  else .lref (.concrete (QualType.mk cv (.class_ cls)))

/-- [temp.func.order]/6 (example): `B<A>::operator*(R&)` ordered against `operator*(T&, R&)`:
the member gets an implicit object parameter, so it is ordered as if it were
`operator*(B<A>&, R&)`, which is more specialized. -/
example : implicitObjectParameter false false {} ⟨7⟩ = .lref (.concrete (QualType.unqual (.class_ ⟨7⟩))) := by decide

/-- A member with `&&` ref-qualifier gets an rvalue reference object parameter. -/
example : implicitObjectParameter true false CV.c ⟨7⟩ = .rref (.concrete (QualType.mk CV.c (.class_ ⟨7⟩))) := by decide

/-- [temp.func.order]/7: using the transformed function template's function type, perform
type deduction against the other template. -/
def partialOrderByDeduction (f g : FunctionTemplate) : OrderingOutcome :=
  match atLeastAsSpecialized f g, atLeastAsSpecialized g f with
  | true, false => .first
  | false, true => .second
  | _, _ => .neither

example : partialOrderByDeduction fCPtr fPtr = .first := by decide

example : partialOrderByDeduction gVal gRef = .neither := by decide

/-- [temp.func.order]/4: a synthesized template has the same `template-head` as its
corresponding template template parameter. -/
def synthesizedTemplateHead (p : TemplateParam) : Option TemplateHead :=
  match p with
  | .tt ps r _ _ => some ⟨ps, r⟩
  | _ => none

/-- The synthesized template for a template template parameter keeps the head. -/
example : synthesizedTemplateHead (.tt [.type_ none false false] none false false) =
    some ⟨[.type_ none false false], none⟩ := by decide

/-- [temp.func.order]/6: if exactly one of the function templates was considered by
overload resolution via a rewritten candidate with a reversed order of parameters,
the order of the function parameters in its transformed template is reversed. -/
def FunctionTemplate.reverseIfRewrittenCandidate (rewritten : Bool) (f : FunctionTemplate) : FunctionTemplate :=
  if rewritten then { f with paramTypes := f.paramTypes.reverse } else f

/-- Not a rewritten candidate: unchanged. -/
example : (fPtrDefault.reverseIfRewrittenCandidate false).paramTypes = fPtrDefault.paramTypes := by decide

/-- A rewritten candidate: the parameters are reversed. -/
example : (fPtrDefault.reverseIfRewrittenCandidate true).paramTypes =
    [.concrete (QualType.unqual (.fundamental .int)), .ptr (.param 0)] := by decide

/-- `template<class T> void h(const T&)` and `template<class T> void h(A<T>&)`. -/
def hConstRef : FunctionTemplate :=
  { name := "h", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.lref (.const_ (.param 0))], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

def hARef : FunctionTemplate :=
  { name := "h", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.lref (.classSpec "A" [.type (.param 0)])], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

/-- Neither `h(A<T>&)` nor `h(const T&)` is more specialized: `A<U>` does not match
the `const` pattern, and `const U` does not match the class template `A<U>`. Overload
resolution (not partial ordering) selects `h(A<T>&)` for an `A<int>` argument, since
binding `A<T>&` needs no qualification conversion, and `h(const T&)` for `const A<int>`. -/
example : !atLeastAsSpecialized hARef hConstRef && !atLeastAsSpecialized hConstRef hARef := by
  decide

/-- `h(T**)` is more specialized than `h(T)`. -/
def hPtrPtr : FunctionTemplate :=
  { name := "h", head := ⟨[.type_ none false false], none⟩,
    paramTypes := [.ptr (.ptr (.param 0))], retType := .concrete (QualType.unqual (.fundamental .void)),
    hasDefault := fun _ => false, variadic := false }

example : moreSpecialized hPtrPtr fVal := by decide

end CppStd.Templates.Part02

/-
Copyright (c) 2026 The C++ Standards Committee Formalization Contributors.
SPDX-License-Identifier: MIT

Formalization of [over.ics.ref] (reference binding), [over.ics.list]
(list-initialization sequence) and [over.match.best] (best viable function)
of overloading.tex.
-/
import CppStd.Overloading.Part02.Rank

namespace CppStd.Overloading.Part02

/-! # Reference binding [over.ics.ref] -/

/-- The rank a direct reference binding contributes to the implicit conversion
sequence ([over.ics.ref]/1). -/
inductive RefBindKind where
  /-- The argument is of a class derived from the referenced class: a
  derived-to-base conversion. -/
  | derivedToBase (d b : EntityId)
  /-- The argument is (possibly cv-qualified) `T`, or `T` is an array of
  unknown bound and the argument an array of known bound with the same
  (possibly cv-qualified) element type: the identity conversion. -/
  | identity
  /-- `T` is a function type: a function pointer conversion. -/
  | functionPointer
  /-- Otherwise: a qualification conversion. -/
  | qualification
  deriving DecidableEq, Inhabited

/-- The rank of the conversion of a direct binding ([over.ics.ref]/1, Table
[over.ics.scs]). -/
def RefBindKind.rank : RefBindKind → Rank
  | derivedToBase _ _ => .conversion
  | identity => .exactMatch
  | functionPointer => .exactMatch
  | qualification => .exactMatch

/-- The Promotion/Conversion of a direct binding. -/
def RefBindKind.pc : RefBindKind → Option PromoConv
  | derivedToBase _ b => some (.derivedToBase b)
  | _ => none

/-- The Qualification Adjustment of a direct binding. -/
def RefBindKind.qa (t : QualType) : RefBindKind → Option QualAdjust
  | functionPointer => some .functionPointer
  | qualification => some (.qualification t.cv)
  | _ => none

/-- [over.ics.ref]/1: when a parameter of type "reference to cv T" binds
directly to an argument expression, the implicit conversion sequence is
determined by the kind of binding. -/
def RefBindKind.of (h : ClassHierarchy) (t : QualType) (arg : Operand) : RefBindKind :=
  match arg.ty.ty, t.ty with
  | .class_ d, .class_ b => if h.derivedFrom d b then .derivedToBase d b else .identity
  | .array a _, .array u none => if a.ty == u.ty then .identity else .qualification
  | _, .function _ _ _ _ _ _ => if arg.ty.ty == t.ty then .identity else .functionPointer
  | _, _ => if arg.ty.ty == t.ty then .identity else .qualification

/-- The implicit conversion sequence of a direct binding of a parameter of type
"reference to cv T" of kind `rk` to `arg`, with the given ref-qualifier
context (`implicitObjNoRefQual`: the parameter is the implicit object
parameter of a non-static member function declared without a
ref-qualifier). -/
def directBindingICS (rk : RefBindKind) (kind : RefKind) (t : QualType) (arg : Operand)
    (implicitObjNoRefQual : Bool := false) : ICS :=
  .standard ⟨none, rk.pc, rk.qa t,
    some ⟨kind, t.ty, t.cv, true, rk.rank, arg, implicitObjNoRefQual⟩, false⟩

/-- [over.ics.ref]/1: the sequence for a direct binding. -/
def refBindingICS (h : ClassHierarchy) (kind : RefKind) (t : QualType) (arg : Operand) : ICS :=
  directBindingICS (RefBindKind.of h t arg) kind t arg

/-- The second standard conversion sequence of a sequence ([over.ics.user]/1);
for a standard sequence, the sequence itself, and for the other forms the
identity conversion. -/
def ICS.secondSCS : ICS → StdConvSeq
  | .standard s => s
  | .userDefined _ _ s2 => s2
  | _ => .identity

/-- [over.ics.ref]/1: the sequence for a direct binding to the result of a
conversion function is a user-defined conversion sequence whose second
standard conversion sequence is determined by the rules for direct binding. -/
def refBindingUserDefinedICS (h : ClassHierarchy) (kind : RefKind) (t : QualType)
    (arg : Operand) (s1 : StdConvSeq) (u : UserConv) : ICS :=
  .userDefined s1 u (refBindingICS h kind t arg).secondSCS

/-! ## Indirect binding -/

/-- [over.ics.ref]/2: when a parameter of reference type is not bound directly,
the conversion sequence is the one required to convert the argument to the
referenced type (conceptually, copy-initializing a temporary). `convTo` is
the conversion-finding procedure of [over.best.ics] supplied by the caller. -/
def indirectBindingICS (convTo : Operand → QualType → Option ICS) (arg : Operand)
    (kind : RefKind) (t : QualType) : Option ICS := convTo arg t

/-- Whether two types differ only in top-level cv-qualification. -/
def topCVDiffer (a b : QualType) : Bool := a.ty == b.ty

/-- [over.ics.ref]/2: any difference in top-level cv-qualification between the
argument and the referenced type is subsumed by the initialization itself and
does not constitute a conversion: a final qualification conversion that only
changes top-level cv-qualification is dropped. -/
def StdConvSeq.subsumeTopCV (t : QualType) (s : StdConvSeq) : StdConvSeq :=
  match s.qa with
  | some (.qualification _) => ⟨s.lt, s.pc, none, s.ref, s.staticObj⟩
  | _ => s

theorem StdConvSeq.subsumeTopCV_idem (t : QualType) (s : StdConvSeq) :
    (s.subsumeTopCV t).subsumeTopCV t = s.subsumeTopCV t := by
  rcases s with ⟨lt, pc, qa, ref, so⟩
  cases qa with
  | none => rfl
  | some q => cases q with
    | qualification _ => rfl
    | functionPointer => rfl

/-! ## Formation of sequences involving reference binding -/

/-- [over.ics.ref]/3: an implicit conversion sequence cannot be formed if it
requires binding an lvalue reference other than "reference to non-volatile
const" to an rvalue, or binding an rvalue reference to an lvalue of object
type; the implicit object parameter is exempt ([over.match.funcs]). -/
def RefBinding.formable (r : RefBinding) : Bool :=
  let objParam := r.implicitObjNoRefQual
  !(r.kind == RefKind.lvalue && r.source.vc != ValueCategory.lvalue
      && !(r.cv.const && !r.cv.volatile))
    && !(r.kind == RefKind.rvalue && r.source.vc == ValueCategory.lvalue
      && !r.referent.isFunction)
    || objParam

/-- [over.ics.ref]/4: other restrictions on binding a reference to an argument
that are not based on the types of the reference and the argument (e.g., that
the argument is a bit-field) do not affect the formation of an implicit
conversion sequence. -/
def RefBinding.formableWith (r : RefBinding) (isBitField : Bool) : Bool := r.formable

theorem RefBinding.formableWith_bitfield_independent (r : RefBinding) (b : Bool) :
    r.formableWith b = r.formable := by simp [RefBinding.formableWith]

-- The example of [over.ics.ref]/4: `int i; int f(int&); f(i)` where `i` is
-- a bit-field: `f` is viable (Exact Match), although the call would be
-- ill-formed if selected.
#guard (RefBinding.formableWith ⟨.lvalue, .fundamental .int, CV.none, true, .exactMatch,
  Operand.lvalue (.unqual (.fundamental .int)), false⟩ true)

/-! ## List-initialization sequences [over.ics.list] -/

/-- An initializer-list argument as seen by overload resolution: for each
element, the implicit conversion sequence to the relevant element type (or
`none` if the element cannot be converted), whether the list is a
designated-initializer-list, and the conversion of a single element to the
parameter type when that is what the rules call for. -/
structure InitList where
  /-- Elements of the list, each with its conversion to the element type
  being considered (`none` if not convertible). -/
  elements : List (Option ICS)
  /-- Whether the list is a designated-initializer-list. -/
  designated : Bool
  /-- Whether the (single) element is a string literal. -/
  stringLiteral : Bool
  /-- Whether the (single) element is itself an initializer list. -/
  nestedList : Bool
  /-- Whether the (single) element has class type `cv U` with `U` the
  given class or a class derived from it. -/
  elementClass : Option (EntityId × Bool)
  /-- The conversion of the single element to the parameter type. -/
  singleTo : Option ICS
  deriving DecidableEq

/-- A constructor of no class in particular, standing in for "some constructor"
in the sequences of [over.ics.list] whose identity is immaterial. -/
def dummyCtor : UserConv := ⟨0, true, false, default, ⟨0⟩, none⟩

/-- The empty initializer list `{}`. -/
def InitList.empty : InitList := ⟨[], false, false, false, none, none⟩

/-- Facts about a parameter type relevant to [over.ics.list]. -/
structure ParamFacts where
  /-- The parameter is `std::initializer_list<X>` with element type `X`. -/
  initList : Option QualType
  /-- The parameter is an array of `n` elements (unknown bound if `none`) of
  type `X`. -/
  array : Option (QualType × Option Nat)
  /-- The parameter is a (reference to) character array. -/
  charArray : Bool
  /-- The parameter is a class `X` and whether it is an aggregate. -/
  cls : Option (EntityId × Bool)
  /-- The constructor of `X` chosen by [over.match.list] for the initializer
  list, if overload resolution chooses a single best constructor. -/
  bestCtor : Option UserConv
  /-- Whether the chosen constructor is an initializer-list constructor. -/
  ctorIsInitList : Bool
  /-- The parameter is a reference; its sequence per [over.ics.ref]. -/
  refICS : Option ICS
  /-- The parameter is not of class type. -/
  nonClass : Bool
  deriving DecidableEq

/-- The worst conversion of a list of sequences ([over.ics.list]/5, /6): one
that is not better than any other in the list; the ambiguous conversion
sequence if the list has no such element. -/
def ICS.worst (I : Implementation) (F : Facts) (src : Operand) (tgt : QualType) (l : List ICS) : ICS :=
  match l.find? (fun w => l.all (fun x => !w.better I F src tgt tgt x)) with
  | some w => w
  | none => .ambiguous

/-- The implicit conversion sequence of a list-initialization sequence that
converts to `std::initializer_list<X>`, or to an array of `n` (unknown if
`none`) elements of type `elem`. -/
def ICS.listOf (t : ListTarget) (i : ICS) : ICS := .list t i

/-- [over.ics.list]/2–10: the implicit conversion sequence for an
initializer-list argument and a parameter with the given facts (`none` if no
conversion is possible). -/
def listICS (I : Implementation) (F : Facts) (src : Operand) (il : InitList) (p : ParamFacts)
    (tgt : QualType) : Option ICS :=
  if il.designated then
    -- /2 designated-initializer-list and non-reference parameter: aggregate only.
    match p.cls with
    | some (_, true) => if p.refICS.isNone then some (.userDefined .identity dummyCtor .identity)
      else none
    | _ => none
  else if match p.cls, il.elementClass with
    -- /3 aggregate class X and a single element of type cv U, U being X or derived from X.
    | some (x, true), some (u, derived) => u == x || derived
    | _, _ => false
    then il.singleTo
  -- /4 character array and a single string literal.
  else if p.charArray ∧ il.stringLiteral then some (.standard .identity)
  -- /5 std::initializer_list<X>: the worst element conversion (identity if empty).
  else if p.initList.isSome then
    if il.elements.any (·.isNone) then none
    else if il.elements.isEmpty then some (.standard .identity)
    else some (ICS.listOf .initList (ICS.worst I F src tgt (il.elements.map (·.getD .ambiguous))))
  -- /6 array of N X (or unknown bound): the worst element conversion.
  else if p.array.isSome then
    if il.elements.any (·.isNone) then none
    else if il.elements.isEmpty then some (.standard .identity)
    else some (ICS.listOf (.array ((p.array.map (·.1)).getD default) (p.array.bind (·.2)))
      (ICS.worst I F src tgt (il.elements.map (·.getD .ambiguous))))
  else match p.cls, p.bestCtor with -- /7 non-aggregate class X with a single best constructor C.
  | some (x, false), some c =>
      if !p.ctorIsInitList && (match il.elementClass with
            | some (u, derived) => u == x || derived
            | _ => false)
      then match il.elementClass with -- single element of type cv U with U = X: Exact Match rank
        | some (_, false) => some (ICS.listOf .other (.standard ⟨none, none, none, none, false⟩))
        -- U derived from X: Conversion rank.
        | _ => some (ICS.listOf .other (.standard ⟨none, some (.derivedToBase x), none, none, false⟩))
      else some (.userDefined .identity ⟨c.fn, true, false, default, x, none⟩ .identity)
  | some (_, false), none => some .ambiguous -- multiple viable ctors, none better: ambiguous
  | _, _ =>
  -- /8 aggregate type: user-defined conversion with identity second sequence.
  if match p.cls with | some (_, true) => true | _ => false then
    some (.userDefined .identity dummyCtor .identity)
  -- /9 reference parameter: see [over.ics.ref].
  else if p.refICS.isSome then p.refICS
  -- /10 non-class parameter: single element's conversion, or identity if empty.
  else if p.nonClass then
    if il.elements.length == 1 && !il.nestedList then il.elements[0]?.join
    else if il.elements.isEmpty then some (.standard .identity)
    else none
  -- /11 otherwise no conversion is possible.
  else none

/-! ## Best viable function [over.match.best] -/

/-- The context of an overload resolution, which selects the applicable
tie-breakers of [over.match.best.general]/1. -/
inductive Context where
  /-- A function call, operator expression, etc. -/
  | call
  /-- An initialization by user-defined conversion ([dcl.init], [over.match.conv],
  [over.match.ref]) to the destination type; whether the destination is a
  reference to function type bound directly. -/
  | userDefinedConv (dest : QualType) (directRefToFunction : Bool)
  /-- Class template argument deduction for class `d` ([over.match.class.deduct]). -/
  | deduction (d : EntityId)
  deriving DecidableEq

/-- A candidate in the comparison of [over.match.best.general]: a viable
function with the implicit conversion sequence `ICS^i(F)` for each argument
and the properties the tie-breakers refer to. -/
structure Viable where
  /-- Identity of the function. -/
  fn : Nat
  /-- `ICS^i(F)`: the implicit conversion sequence converting the `i`th
  argument to the type of the `i`th parameter. -/
  ics : List ICS
  /-- Types of the explicit parameters. -/
  params : List QualType
  /-- Result type of the function (`none` for constructors). -/
  result : Option QualType
  /-- Whether the result type is a reference and of which kind. -/
  resultRef : Option RefKind
  /-- Whether `F` is a function template specialization, and the template. -/
  isTemplateSpec : Bool
  template : Option Nat
  /-- Class whose constructor `F` is, if any. -/
  ctorOf : Option EntityId
  /-- Whether `F` is a rewritten candidate ([over.match.oper]). -/
  rewritten : Bool
  /-- Whether `F` is a synthesized candidate with reversed order of parameters. -/
  synthesizedReversed : Bool
  /-- Whether `F` is generated from class template argument deduction, and
  for which class (`none` if not generated from deduction). -/
  deductedFor : Option EntityId
  /-- Whether `F` is generated from inheriting constructors. -/
  inheritedCtor : Bool
  /-- Whether `F` is generated from a deduction-guide. -/
  deductionGuide : Bool
  /-- Whether `F` is the copy deduction candidate. -/
  copyDeduction : Bool
  /-- Whether `F` is generated from a constructor template (`false`: from a
  non-template constructor, or not a constructor). -/
  fromCtorTemplate : Bool
  /-- Identity of the trailing subsumption constraint, if any. -/
  constraint : Option Nat
  deriving DecidableEq

/-- Facts about the program used by the tie-breakers: the ordering of
templates ([temp.func.order]), the subsumption ordering of constraints
([temp.constr.order]), and the class hierarchy. -/
structure OrderFacts extends Facts where
  /-- `moreSpecialized t1 t2`: the template `t1` is more specialized than `t2`. -/
  moreSpecialized : Nat → Nat → Bool
  moreSpecialized_irrefl : ∀ t, moreSpecialized t t = false
  /-- `moreConstrained c1 c2`: `c1` is more subsumption-constrained than `c2`. -/
  moreConstrained : Nat → Nat → Bool
  moreConstrained_irrefl : ∀ c, moreConstrained c c = false

/-- `ICS^i(F)`: the conversion sequence for the `i`th argument. -/
def Viable.icsAt (F : Viable) (i : Nat) : Option ICS := F.ics[i]?

/-- [over.match.best.general]/1: for all arguments, `ICS^i(F1)` is not a worse
conversion sequence than `ICS^i(F2)`, and for some argument it is better. The
two candidates have the same number of arguments (`sameArity`). -/
def Viable.notWorse (I : Implementation) (F : Facts) (src : Operand) (tgt : QualType)
    (f1 f2 : Viable) : Bool :=
  f1.ics.length == f2.ics.length
    && (f1.ics.zip f2.ics).all (fun (a, b) => !b.better I F src tgt tgt a)

/-- Whether for some argument, `ICS^i(F1)` is a better conversion sequence than `ICS^i(F2)`. -/
def Viable.someBetter (I : Implementation) (F : Facts) (src : Operand) (tgt : QualType)
    (f1 f2 : Viable) : Bool :=
  (f1.ics.zip f2.ics).any (fun (a, b) => a.better I F src tgt tgt b)

theorem List.zip_self_all {α : Type} (p : α × α → Bool) (h : ∀ a, p (a, a) = true)
    (l : List α) : (l.zip l).all p = true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a, ih]

theorem List.zip_self_any {α : Type} (p : α × α → Bool) (h : ∀ a, p (a, a) = false)
    (l : List α) : (l.zip l).any p = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a, ih]

/-- No function is better than itself on all arguments ([over.match.best.general]/1). -/
theorem Viable.notWorse_irrefl (I : Implementation) (F : Facts) (src : Operand) (tgt : QualType)
    (f : Viable) : f.notWorse I F src tgt f = true := by
  simp only [Viable.notWorse, beq_self_eq_true]
  rw [List.zip_self_all (fun x : ICS × ICS => !x.2.better I F src tgt tgt x.1)
    (fun a => by simp [ICS.better_irrefl I F src tgt a])]
  rfl

/-- Tie-breaker of [over.match.best.general]/1 for an initialization by
user-defined conversion: the standard conversion sequence from the result of
`F1` to the destination type is better than that from the result of `F2`.
`scsFrom` computes the standard conversion sequence from a type to the
destination type (`none` if there is none). -/
def Viable.resultBetter (I : Implementation) (F : Facts) (dest : QualType)
    (scsFrom : QualType → QualType → Option StdConvSeq) (f1 f2 : Viable) : Bool :=
  match f1.result, f2.result, scsFrom (f1.result.getD dest) dest, scsFrom (f2.result.getD dest) dest with
  | some _, some _, some s1, some s2 =>
      s1.better I F (Operand.prvalue dest) (Operand.prvalue dest) dest dest s2
  | _, _, _, _ => false

/-- Tie-breaker for direct reference binding of a reference to function type:
the return type of `F1` is the same kind of reference as the reference being
initialized, and that of `F2` is not. -/
def Viable.refKindBetter (dest : RefKind) (f1 f2 : Viable) : Bool :=
  f1.resultRef == some dest && f2.resultRef != some dest

/-- Tie-breaker: `F1` is not a function template specialization and `F2` is. -/
def Viable.nonTemplatePreferred (f1 f2 : Viable) : Bool := !f1.isTemplateSpec && f2.isTemplateSpec

/-- Tie-breaker: both are template specializations and `F1`'s template is
more specialized than `F2`'s. -/
def Viable.moreSpecialized (o : OrderFacts) (f1 f2 : Viable) : Bool :=
  match f1.template, f2.template with
  | some t1, some t2 => f1.isTemplateSpec && f2.isTemplateSpec && o.moreSpecialized t1 t2
  | _, _ => false

/-- Tie-breaker: both are non-template functions and `F1` is more
subsumption-constrained than `F2`. -/
def Viable.moreConstrained (o : OrderFacts) (f1 f2 : Viable) : Bool :=
  match f1.constraint, f2.constraint with
  | some c1, some c2 => !f1.isTemplateSpec && !f2.isTemplateSpec && o.moreConstrained c1 c2
  | _, _ => false

/-- Tie-breaker: `F1` is a constructor for a class `D`, `F2` is a constructor
for a base class `B` of `D`, and for all arguments the corresponding
parameters have the same type. -/
def Viable.ctorOfDerivedBetter (F : Facts) (f1 f2 : Viable) : Bool :=
  match f1.ctorOf, f2.ctorOf with
  | some d, some b => F.derivedFrom d b && f1.params == f2.params
  | _, _ => false

/-- Tie-breaker: `F2` is a rewritten candidate and `F1` is not. -/
def Viable.notRewrittenPreferred (f1 f2 : Viable) : Bool := !f1.rewritten && f2.rewritten

/-- Tie-breaker: both are rewritten candidates and `F2` is a synthesized
candidate with reversed order of parameters and `F1` is not. -/
def Viable.notReversedPreferred (f1 f2 : Viable) : Bool :=
  f1.rewritten && f2.rewritten && !f1.synthesizedReversed && f2.synthesizedReversed

/-- Tie-breaker: both are generated from class template argument deduction
for a class `D`, and `F2` is generated from inheriting constructors from a
base class of `D` while `F1` is not, and for each explicit function argument
the corresponding parameters are either both ellipses or have the same type
(`sameEllipsis` is given per argument). -/
def Viable.notInheritedPreferred (F : Facts) (f1 f2 : Viable) (sameEllipsis : Bool) : Bool :=
  match f1.deductedFor, f2.deductedFor with
  | some d, some d' => d == d' && !f1.inheritedCtor && f2.inheritedCtor
      && f2.ctorOf.isSome && F.derivedFrom d (f2.ctorOf.getD d) && sameEllipsis
  | _, _ => false

/-- Tie-breaker: `F1` is generated from a deduction-guide and `F2` is not. -/
def Viable.deductionGuidePreferred (f1 f2 : Viable) : Bool := f1.deductionGuide && !f2.deductionGuide

/-- Tie-breaker: `F1` is the copy deduction candidate and `F2` is not. -/
def Viable.copyDeductionPreferred (f1 f2 : Viable) : Bool := f1.copyDeduction && !f2.copyDeduction

/-- Tie-breaker: `F1` is generated from a non-template constructor and `F2`
is generated from a constructor template. -/
def Viable.nonTemplateCtorPreferred (f1 f2 : Viable) : Bool := !f1.fromCtorTemplate && f2.fromCtorTemplate

/-- [over.match.best.general]/1: `f1` is a better function than `f2` if for
all arguments `ICS^i(f1)` is not worse than `ICS^i(f2)`, and then one of the
tie-breakers applies. -/
def Viable.better (I : Implementation) (F : OrderFacts) (ctx : Context) (src : Operand)
    (tgt : QualType) (scsFrom : QualType → QualType → Option StdConvSeq)
    (sameEllipsis : Bool) (f1 f2 : Viable) : Bool :=
  f1.notWorse I F.toFacts src tgt f2 &&
    (f1.someBetter I F.toFacts src tgt f2
      || (match ctx with
        | Context.userDefinedConv dest _ => f1.resultBetter I F.toFacts dest scsFrom f2
        | Context.deduction _ => (f1.ctorOfDerivedBetter F.toFacts f2 || f1.notInheritedPreferred F.toFacts f2 sameEllipsis)
        | Context.call => false)
      || (match ctx with
        | Context.userDefinedConv dest true => (match dest.ty with
            | .reference k _ => f1.refKindBetter k f2
            | _ => false)
        | _ => false)
      || f1.nonTemplatePreferred f2
      || f1.moreSpecialized F f2
      || f1.moreConstrained F f2
      || f1.ctorOfDerivedBetter F.toFacts f2
      || f1.notRewrittenPreferred f2
      || f1.notReversedPreferred f2
      || f1.deductionGuidePreferred f2
      || f1.copyDeductionPreferred f2
      || f1.nonTemplateCtorPreferred f2)

/-- No viable function is a better function than itself. -/
theorem Viable.resultBetter_irrefl (I : Implementation) (F : Facts) (dest : QualType)
    (scsFrom : QualType → QualType → Option StdConvSeq) (f : Viable) :
    f.resultBetter I F dest scsFrom f = false := by
  simp only [Viable.resultBetter]
  cases f.result with
  | none => rfl
  | some r =>
      simp only [Option.getD_some]
      cases h : scsFrom r dest with
      | none => rfl
      | some s => exact StdConvSeq.better_irrefl I F (Operand.prvalue dest) dest s

theorem Viable.refKindBetter_irrefl (dest : RefKind) (f : Viable) : f.refKindBetter dest f = false := by
  simp [Viable.refKindBetter]

theorem Viable.nonTemplatePreferred_irrefl (f : Viable) : f.nonTemplatePreferred f = false := by
  simp [Viable.nonTemplatePreferred]

theorem Viable.moreSpecialized_irrefl (o : OrderFacts) (f : Viable) : f.moreSpecialized o f = false := by
  simp only [Viable.moreSpecialized]
  cases f.template with
  | none => rfl
  | some t => simp [o.moreSpecialized_irrefl]

theorem Viable.moreConstrained_irrefl (o : OrderFacts) (f : Viable) : f.moreConstrained o f = false := by
  simp only [Viable.moreConstrained]
  cases f.constraint with
  | none => rfl
  | some c => simp [o.moreConstrained_irrefl]

theorem Viable.ctorOfDerivedBetter_irrefl (F : Facts) (f : Viable) : f.ctorOfDerivedBetter F f = false := by
  simp only [Viable.ctorOfDerivedBetter]
  cases f.ctorOf with
  | none => rfl
  | some d => simp [F.derivedFrom_irrefl]

theorem Viable.notRewrittenPreferred_irrefl (f : Viable) : f.notRewrittenPreferred f = false := by
  simp [Viable.notRewrittenPreferred]

theorem Viable.notReversedPreferred_irrefl (f : Viable) : f.notReversedPreferred f = false := by
  simp [Viable.notReversedPreferred]

theorem Viable.notInheritedPreferred_irrefl (F : Facts) (f : Viable) (sameEllipsis : Bool) :
    f.notInheritedPreferred F f sameEllipsis = false := by
  simp only [Viable.notInheritedPreferred]
  cases f.deductedFor with
  | none => rfl
  | some d => cases f.inheritedCtor <;> simp

theorem Viable.deductionGuidePreferred_irrefl (f : Viable) : f.deductionGuidePreferred f = false := by
  simp [Viable.deductionGuidePreferred]

theorem Viable.copyDeductionPreferred_irrefl (f : Viable) : f.copyDeductionPreferred f = false := by
  simp [Viable.copyDeductionPreferred]

theorem Viable.nonTemplateCtorPreferred_irrefl (f : Viable) : f.nonTemplateCtorPreferred f = false := by
  simp [Viable.nonTemplateCtorPreferred]

/-- No viable function is a better function than itself. -/
theorem Viable.better_irrefl (I : Implementation) (F : OrderFacts) (ctx : Context) (src : Operand)
    (tgt : QualType) (scsFrom : QualType → QualType → Option StdConvSeq) (sameEllipsis : Bool)
    (f : Viable) : f.better I F ctx src tgt scsFrom sameEllipsis f = false := by
  simp only [Viable.better, f.notWorse_irrefl I F.toFacts src tgt, Viable.someBetter,
    List.zip_self_any (fun x : ICS × ICS => x.1.better I F.toFacts src tgt tgt x.2)
      (fun a => ICS.better_irrefl I F.toFacts src tgt a), Bool.true_and, Bool.false_or,
    f.resultBetter_irrefl I F.toFacts, f.refKindBetter_irrefl, f.nonTemplatePreferred_irrefl,
    f.moreSpecialized_irrefl F, f.moreConstrained_irrefl F, f.ctorOfDerivedBetter_irrefl F.toFacts,
    f.notRewrittenPreferred_irrefl, f.notReversedPreferred_irrefl, f.notInheritedPreferred_irrefl F.toFacts,
    f.deductionGuidePreferred_irrefl, f.copyDeductionPreferred_irrefl, f.nonTemplateCtorPreferred_irrefl]
  cases ctx with
  | userDefinedConv dest b =>
      cases b <;> rcases dest with ⟨_, ty⟩ <;> cases ty <;> simp only [QualType.ty] <;> simp
  | deduction d => rfl
  | call => rfl

/-- [over.match.best.general]/1: the best viable function of a set of viable
functions: one that is a better function than every other member of the set. -/
def best (I : Implementation) (F : OrderFacts) (ctx : Context) (src : Operand) (tgt : QualType)
    (scsFrom : QualType → QualType → Option StdConvSeq) (sameEllipsis : Bool) :
    List Viable → Option Viable :=
  fun l => l.find? (fun f => l.all (fun g => g == f || f.better I F ctx src tgt scsFrom sameEllipsis g))

/-- The best viable function, if any, is a member of the set and is a better
function than every other member. -/
theorem best_spec (I : Implementation) (F : OrderFacts) (ctx : Context) (src : Operand)
    (tgt : QualType) (scsFrom : QualType → QualType → Option StdConvSeq) (sameEllipsis : Bool)
    (l : List Viable) (f : Viable) (h : best I F ctx src tgt scsFrom sameEllipsis l = some f) :
    f ∈ l ∧ ∀ g ∈ l, g == f || f.better I F ctx src tgt scsFrom sameEllipsis g := by
  have hmem : f ∈ l := List.mem_of_find?_eq_some h
  have hall := List.find?_some h
  refine ⟨hmem, fun g hg => by
    have : (l.all fun g => g == f || f.better I F ctx src tgt scsFrom sameEllipsis g) = true := by
      simpa using hall
    exact List.all_eq_true.1 this g hg⟩

/-- If a best viable function exists, no other member of the set is a better
function than it, provided the "better function" relation is antisymmetric on
the set (which holds for the tie-breakers, which are strict orders). -/
theorem best_not_worse (I : Implementation) (F : OrderFacts) (ctx : Context) (src : Operand)
    (tgt : QualType) (scsFrom : QualType → QualType → Option StdConvSeq) (sameEllipsis : Bool)
    (l : List Viable) (f : Viable) (h : best I F ctx src tgt scsFrom sameEllipsis l = some f)
    (antisymm : ∀ a b, a ∈ l → b ∈ l → a.better I F ctx src tgt scsFrom sameEllipsis b = true →
      b.better I F ctx src tgt scsFrom sameEllipsis a = false) (g : Viable) (hg : g ∈ l) :
    g.better I F ctx src tgt scsFrom sameEllipsis f = false := by
  rcases best_spec I F ctx src tgt scsFrom sameEllipsis l f h with ⟨hf, hbetter⟩
  by_cases hgf : g = f
  · subst hgf
    exact Viable.better_irrefl I F ctx src tgt scsFrom sameEllipsis g
  · have hb := hbetter g hg
    rw [beq_false_of_ne hgf, Bool.false_or] at hb
    exact antisymm f g hf hg hb

/-! ## Examples -/

/-- The hierarchy `A ← B` of the examples. -/
def exHierarchy : ClassHierarchy := ClassHierarchy.pair ⟨2⟩ ⟨1⟩

-- `struct A {}; struct B : public A {} b; int f(A&); int f(B&); f(b);` calls
-- `f(B&)`: an exact match, rather than `f(A&)`, a conversion.
#guard (refBindingICS exHierarchy .lvalue (.unqual (.class_ ⟨2⟩))
  (Operand.lvalue (.unqual (.class_ ⟨2⟩)))).secondSCS.pc == none
#guard (refBindingICS exHierarchy .lvalue (.unqual (.class_ ⟨1⟩))
  (Operand.lvalue (.unqual (.class_ ⟨2⟩)))).secondSCS.pc == some (.derivedToBase ⟨1⟩)
#guard (refBindingICS exHierarchy .lvalue (.unqual (.class_ ⟨2⟩))
  (Operand.lvalue (.unqual (.class_ ⟨2⟩)))).better exImpl exFacts
  (Operand.lvalue (.unqual (.class_ ⟨2⟩))) (.unqual (.reference .lvalue (.unqual (.class_ ⟨2⟩))))
  (.unqual (.reference .lvalue (.unqual (.class_ ⟨2⟩))))
  (refBindingICS exHierarchy .lvalue (.unqual (.class_ ⟨1⟩)) (Operand.lvalue (.unqual (.class_ ⟨2⟩))))

-- `void g() noexcept; int h(void (&)() noexcept); int h(void (&)()); h(g);` calls
-- the first: an exact match with no conversion, rather than a function pointer
-- conversion (also of Exact Match rank, but the identity is a proper subsequence).
def exFnType (noexcept : Bool) : CppType :=
  .function (.unqual (.fundamental .void)) [] false CV.none none noexcept
#guard RefBindKind.of exHierarchy (.unqual (exFnType false)) (Operand.lvalue (.unqual (exFnType true)))
  == .functionPointer
#guard RefBindKind.of exHierarchy (.unqual (exFnType true)) (Operand.lvalue (.unqual (exFnType true)))
  == .identity
#guard (refBindingICS exHierarchy .lvalue (.unqual (exFnType true))
  (Operand.lvalue (.unqual (exFnType true)))).better exImpl exFacts
  (Operand.lvalue (.unqual (exFnType true))) (.unqual (.reference .lvalue (.unqual (exFnType true))))
  (.unqual (.reference .lvalue (.unqual (exFnType false))))
  (refBindingICS exHierarchy .lvalue (.unqual (exFnType false)) (Operand.lvalue (.unqual (exFnType true))))

-- A binding of a non-const lvalue reference to an rvalue cannot be formed.
#guard !RefBinding.formable ⟨.lvalue, .fundamental .int, CV.none, true, .exactMatch,
  Operand.prvalue (.unqual (.fundamental .int)), false⟩
-- ... but a reference to non-volatile const can bind to an rvalue.
#guard RefBinding.formable ⟨.lvalue, .fundamental .int, CV.c, true, .exactMatch,
  Operand.prvalue (.unqual (.fundamental .int)), false⟩
-- ... and an rvalue reference cannot bind to an lvalue of object type.
#guard !RefBinding.formable ⟨.rvalue, .fundamental .int, CV.none, true, .exactMatch,
  Operand.lvalue (.unqual (.fundamental .int)), false⟩
-- ... nor a non-const lvalue reference to an xvalue.
#guard !RefBinding.formable ⟨.lvalue, .fundamental .int, CV.none, true, .exactMatch,
  ⟨.unqual (.fundamental .int), .xvalue⟩, false⟩

-- `f( {'a', 'b'} )` for `f(std::initializer_list<int>)`: the worst element
-- conversion is an integral promotion.
#guard listICS exImpl exFacts (Operand.prvalue default)
  ⟨[some (ICS.standard { pc := some .integralPromotion }),
    some (ICS.standard { pc := some .integralPromotion })], false, false, false, none, none⟩
  ⟨some (.unqual (.fundamental .int)), none, false, none, none, false, none, false⟩ default
  == some (ICS.list .initList (ICS.standard { pc := some .integralPromotion }))
-- `f( { } )`: the identity conversion.
#guard listICS exImpl exFacts (Operand.prvalue default) InitList.empty
  ⟨some (.unqual (.fundamental .int)), none, false, none, none, false, none, false⟩ default
  == some (ICS.standard .identity)
-- `f( {'a'} )` for `void f(int)`: same conversion as `char` to `int`.
#guard listICS exImpl exFacts (Operand.prvalue default)
  ⟨[some (ICS.standard { pc := some .integralPromotion })], false, false, false, none, none⟩
  ⟨none, none, false, none, none, false, none, true⟩ default
  == some (ICS.standard { pc := some .integralPromotion })
-- A designated-initializer-list for a non-aggregate class: no conversion.
#guard (listICS exImpl exFacts (Operand.prvalue default)
  ⟨[], true, false, false, none, none⟩
  ⟨none, none, false, some (⟨7⟩, false), some dummyCtor, false, none, false⟩ default).isNone

/-- Ordering facts for the examples: templates and constraints are ordered by index. -/
def exOrderFacts : OrderFacts :=
  { toFacts := exFacts
  , moreSpecialized := fun a b => b < a, moreSpecialized_irrefl := fun t => by simp [Nat.lt_irrefl]
  , moreConstrained := fun a b => b < a, moreConstrained_irrefl := fun c => by simp [Nat.lt_irrefl] }

-- A candidate that is not a template specialization is preferred over one that is.
def exViable (ics : List ICS) (tmpl : Bool) : Viable :=
  ⟨0, ics, [], none, none, tmpl, if tmpl then some 1 else none, none, false, false, none, false,
    false, false, false, none⟩
#guard (exViable [ICS.standard .identity] false).better exImpl exOrderFacts Context.call
  (Operand.prvalue default) default (fun _ _ => none) false (exViable [ICS.standard .identity] true)
#guard !(exViable [ICS.standard .identity] true).better exImpl exOrderFacts Context.call
  (Operand.prvalue default) default (fun _ _ => none) false (exViable [ICS.standard .identity] false)
-- `bool b = S() < S();` calls `operator<` rather than the rewritten `operator<=>`.
def exCmp (rewritten : Bool) : Viable :=
  ⟨0, [ICS.standard .identity, ICS.standard .identity], [], none, none, false, none, none, rewritten,
    false, none, false, false, false, false, none⟩
#guard (exCmp false).better exImpl exOrderFacts Context.call (Operand.prvalue default) default
  (fun _ _ => none) false (exCmp true)
-- `B b;` calls `B::B()`, a constructor of `B`, rather than `A::A(int = 0)`, a
-- constructor of a base class (same parameter types).
def exCtor (cls : Nat) : Viable :=
  ⟨0, [], [], none, none, false, none, some ⟨cls⟩, false, false, none, false, false, false, false, none⟩
#guard (exCtor 2).better exImpl exOrderFacts Context.call (Operand.prvalue default) default
  (fun _ _ => none) false (exCtor 1)
#guard !(exCtor 1).better exImpl exOrderFacts Context.call (Operand.prvalue default) default
  (fun _ _ => none) false (exCtor 2)
-- The best function is found among the candidates.
#guard (best exImpl exOrderFacts Context.call (Operand.prvalue default) default (fun _ _ => none) false
  [exCmp true, exCmp false]).map (·.rewritten) == some false

end CppStd.Overloading.Part02

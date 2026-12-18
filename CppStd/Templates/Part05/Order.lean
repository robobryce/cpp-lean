import CppStd.Templates.Part05.Call

/-!
# Partial ordering, deduction from a function declaration, and overload resolution

[temp.deduct.partial], [temp.deduct.decl] and [temp.over].
-/

namespace CppStd.Templates.Part05

/-! ## Deducing template arguments during partial ordering [temp.deduct.partial] -/

/-- The context in which partial ordering is done, determining the types used
([temp.deduct.partial]/4). -/
inductive OrderContext where
  /-- Function call with `n` arguments. -/
  | call (nargs : Nat)
  /-- Call to a conversion function. -/
  | conversion
  /-- Any other context ([temp.func.order]). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [temp.deduct.partial]/4: the function parameter types for which the call
has arguments, the return types of conversion function templates, or the
function type. -/
def typesForOrdering (c : OrderContext) (f : Ty) : List Ty :=
  match c, f with
  | .call n, Ty.fn _ ps _ _ => ps.take n
  | .conversion, Ty.fn r _ _ _ => [r]
  | _, _ => [f]

/-- [temp.deduct.partial]/3 and [temp.func.order]/2, /3: the transformed
function type of the template used as argument template, whose template
parameters are synthesized unique types (modelled by renumbering the
parameters beyond those of the parameter template); a template parameter pack
stays a pack expansion of synthesized types. -/
def transformedFor (paramCount : Nat) (g : Ty) : Ty := Ty.shift paramCount g

/-- [temp.deduct.partial]/5, /7: references are replaced by the type referred
to, then top-level cv-qualifiers are removed. -/
def stripForOrdering (t : Ty) : Ty := t.referent.withoutTopCV

/-- Whether `a` is strictly more cv-qualified than `b` ([temp.deduct.partial]/6). -/
def moreCVThan (a b : Ty) : Bool :=
  CV.subsetOf b.referent.topCV a.referent.topCV && !CV.subsetOf a.referent.topCV b.referent.topCV

/-- [temp.deduct.partial]/8, /9: whether the type `a` from the argument
template is at least as specialized as the type `p` from the parameter
template: deduction of `p` against `a` must succeed; if the types are
identical after the transformations and both were references, an lvalue
reference or a more cv-qualified `a` makes `p` not at least as specialized
as `a`, so the ordering does not hold in this direction. -/
def atLeastAsSpecializedType (ctx : DedCtx) (p a : Ty) : Bool :=
  if !((matchList ctx { isPartial := true } [stripForOrdering p] [stripForOrdering a]).toBool) then
    false
  else if stripForOrdering p != stripForOrdering a then true
  else if p.isRef && a.isRef then
    if a.refKind? == some .lvalue && p.refKind? != some .lvalue then false
    else !moreCVThan a p
  else true

/-- [temp.deduct.partial]/8: the types `ps` of the parameter template are
deduced against the types `as` of the (transformed) argument template. A
function parameter pack of the parameter template takes each remaining type
of the argument template; a type transformed from a parameter pack of the
argument template against a non-pack `p` fails; a parameter pack of the
parameter template that is not trailing is never deduced. -/
def orderingOK (ctx : DedCtx) (ps as : List Ty) : Bool :=
  match ps, as with
  | [], [] => true
  | [Ty.pack p], _ => as.all (fun a => atLeastAsSpecializedType ctx (Ty.pack p) a)
  | Ty.pack _ :: ps', _ => orderingOK ctx ps' as
  | _ :: _, [] => false
  | [], _ :: _ => true
  | p :: ps', Ty.pack X :: as' => false
  | p :: ps', a :: as' => atLeastAsSpecializedType ctx p a && orderingOK ctx ps' as'
  termination_by ps.length

/-- The number of template parameters of a function template type. -/
def Ty.paramCount (f : Ty) : Nat :=
  (f.params.foldl max 0) + 1

/-- [temp.deduct.partial]/3, /8, /9: `F` is at least as specialized as `G`
if, for each pair of types used, the type from the transformed `F` (the
argument template) is at least as specialized as the type from `G` (the
parameter template). -/
def atLeastAsSpecialized (isPackF isPackG : Nat → Bool) (c : OrderContext) (F G : Ty) : Bool :=
  let ps := typesForOrdering c G
  let as := typesForOrdering c (transformedFor G.paramCount F)
  let nG := G.paramCount
  let ctx : DedCtx :=
    { isPack := fun i => if i < nG then isPackG i else isPackF (i - nG)
      constParamType := fun _ => Ty.fund .int
      bases := fun _ => []
      qualConv := fun _ _ => false
      fnPtrConv := fun _ _ => false
      satisfies := fun _ => true
      convertible := fun _ _ => true }
  orderingOK ctx ps as

/-- Whether a function type ends with a function parameter pack. -/
def hasTrailingPack (f : Ty) : Bool :=
  match f with
  | Ty.fn _ ps _ _ => match ps.getLast? with | some p => p.isPack | none => false
  | _ => false

/-- [temp.deduct.partial]/10, /11: `F` is more specialized than `G` if `F` is at
least as specialized as `G` and not conversely; if each is at least as
specialized as the other, `F` is more specialized when `G` has a trailing
function parameter pack for which `F` has no corresponding parameter and `F`
has no trailing pack. -/
def moreSpecializedThan (isPackF isPackG : Nat → Bool) (c : OrderContext) (F G : Ty) : Bool :=
  let fab := atLeastAsSpecialized isPackF isPackG c F G
  let fba := atLeastAsSpecialized isPackG isPackF c G F
  fab && (!fba || (hasTrailingPack G && !hasTrailingPack F))

namespace PartialOrderingExamples

open MatchExamples Ty

/-- Whether template parameter `i` is a pack for a template with `n` type
parameters and a trailing pack. -/
def packsOfPack (n : Nat) : Nat → Bool := fun i => i == n

/-- `#1: template<class ... Args> void f(Args... args)` and
`#2: template<class T1, class ... Args> void f(T1 a1, Args... args)`:
`#2` is more specialized than `#1`. -/
def f1 : Ty := fn (fund .void) [pack (tparam 0)] false (.lit 0)
def f2 : Ty := fn (fund .void) [tparam 0, pack (tparam 1)] false (.lit 0)
def f3 : Ty := fn (fund .void) [tparam 0, tparam 1] false (.lit 0)

#guard moreSpecializedThan (packsOfPack 1) (packsOfPack 0) (.call 2) f2 f1
#guard !moreSpecializedThan (packsOfPack 0) (packsOfPack 1) (.call 2) f1 f2

/- `#3: template<class T1, class T2> void f(T1 a1, T2 a2)` is more specialized
than `#2` for a call with two arguments. -/
#guard moreSpecializedThan ((fun _ => false)) (packsOfPack 1) (.call 2) f3 f2
#guard !moreSpecializedThan (packsOfPack 1) (fun _ => false) (.call 2) f2 f3

/- `#1` is more specialized than nothing for `f()`: no types, so both
directions hold and neither has a trailing pack the other lacks. -/
#guard !moreSpecializedThan (packsOfPack 0) (packsOfPack 1) (.call 0) f1 f2

/- [temp.deduct.partial]/9: `template<class T> T f(int)` is more specialized
than `template<class T, class U> T f(U)`. -/
#guard moreSpecializedThan (fun _ => false) (fun _ => false) .other
  (fn (tparam 0) [fund .int] false (.lit 0)) (fn (tparam 0) [tparam 1] false (.lit 0))

/- Reference rules: `f(T&)` is more specialized than `f(T)`. -/
#guard moreSpecializedThan (fun _ => false) (fun _ => false) .other
  (fn (fund .void) [ref .lvalue (tparam 0)] false (.lit 0)) (fn (fund .void) [tparam 0] false (.lit 0))
/- `f(const T&)` is more specialized than `f(T&)`. -/
#guard moreSpecializedThan (fun _ => false) (fun _ => false) .other
  (fn (fund .void) [ref .lvalue (cv CV.c (tparam 0))] false (.lit 0))
  (fn (fund .void) [ref .lvalue (tparam 0)] false (.lit 0))

end PartialOrderingExamples

/-! ## Deducing template arguments from a function declaration [temp.deduct.decl] -/

/-- [temp.deduct.decl]/1: the function templates whose type `P` deduces to the
declared function type `A`. -/
def declarationMatches (ctx : DedCtx) (_isPack : Nat → Bool) (cands : List Ty) (A : Ty) :
    List Ty :=
  cands.filter fun P => (deduceFuncAddr ctx P (some A)).toBool

/-- [temp.deduct.decl]/2: exactly one match, or the one that is more
specialized than every other match; otherwise deduction fails. -/
def deduceDecl (ctx : DedCtx) (isPack : Nat → Bool) (cands : List Ty) (A : Ty) :
    Except Fail Ty :=
  let ms := declarationMatches ctx isPack cands A
  match ms with
  | [] => .error (Fail.notDeduced 0)
  | [P] => pure P
  | _ =>
    let best := ms.filter fun P => ms.all fun Q => P == Q || moreSpecializedThan isPack isPack .other P Q
    match best with
    | [P] => pure P
    | _ => .error (Fail.ambiguousOverloadSet A)

namespace DeclExamples

open MatchExamples Ty

/- An explicit specialization `template<> void f<int>(int)` selects the
template. -/
#guard (deduceDecl exCtx (fun _ => false) [fn (fund .void) [tparam 0] false (.lit 0)]
  (fn (fund .void) [fund .int] false (.lit 0))).toOption == some (fn (fund .void) [tparam 0] false (.lit 0))

/- No match: the declared type is not a specialization. -/
#guard !(deduceDecl exCtx (fun _ => false) [fn (fund .void) [ref .lvalue (tparam 0)] false (.lit 0)]
  (fn (fund .void) [fund .int] false (.lit 0))).toBool

end DeclExamples

/-! ## Overload resolution [temp.over] -/

/-- Whether every template parameter of a function type has a deduced value
([temp.deduct.general]/1). -/
def complete (isPack : Nat → Bool) (f : Ty) (b : Bindings) : Bool :=
  f.params.all fun i => (b.get isPack i) != []

/-- [temp.over]/1: synthesize the function template specialization for a call,
if deduction succeeds and every parameter has a value. -/
def synthesize (ctx : DedCtx) (f : Ty) (args : List Arg) : Option Ty :=
  match f with
  | Ty.fn r ps v nx =>
    match deduceCall ctx ps args with
    | .ok b =>
      match Ty.subst (numericValidity Examples.impl) ctx.isPack b (Ty.fn r ps v nx) with
      | .ok g => if g.params.isEmpty then some g else none
      | .error _ => none
    | .error _ => none
  | _ => none

/-- [temp.over]/5: only the signature of a function template specialization is
needed for it to enter the candidate set: the specialization is entered as its
function type (return type, parameter types, variadicness, noexcept), without
the template it was formed from. -/
def signatureOf (ctx : DedCtx) (ft : FunctionTemplate) (args : List Arg) : Option Ty :=
  (synthesize ctx ft.type args).map fun g =>
    match g with
    | Ty.fn r ps v nx => Ty.fn r ps v nx
    | t => t

/-- [temp.over]/1: the candidate functions: the synthesized specializations and
the non-template functions. -/
def candidates (ctx : DedCtx) (templates : List Ty) (nonTemplates : List Ty) (args : List Arg) :
    List Ty :=
  templates.filterMap (fun f => synthesize ctx f args) ++ nonTemplates

namespace OverloadExamples

open MatchExamples Ty

/-- `template<class T> T max(T a, T b)`. -/
def maxT : Ty := fn (tparam 0) [tparam 0, tparam 0] false (.lit 0)

/- `max(a, b)` with two `int`s: `max(int a, int b)`. -/
#guard (synthesize exCtx maxT [.value true int, .value true int]).isSome
/- `max(a, c)` with `int` and `char`: nothing is synthesized. -/
#guard (synthesize exCtx maxT [.value true int, .value true char]).isNone
/- With the non-template `int max(int, int)` added, it is the only candidate
for `(a, c)`. -/
#guard candidates exCtx [maxT] [fn int [int, int] false (.lit 0)] [.value true int, .value true char]
  == [fn int [int, int] false (.lit 0)]
/- `template<class T> void f(T*)`, `template<class T> void f(T, char)`;
`f(i, c)` synthesizes only `#2` with `T` as `int`. -/
#guard (candidates exCtx [fn (fund .void) [tparam 0, fund .char] false (.lit 0)]
  [] [.value true int, .value true char]).length == 1
/- `f(pi, i)` with `template<class T> void f(T*, int)`: `T` is `int`. -/
#guard (synthesize exCtx (fn (fund .void) [ptr (tparam 0), fund .int] false (.lit 0))
  [.value true (ptr int), .value true int]).isSome
/- `f(i, i)` does not synthesize `#1`. -/
#guard (synthesize exCtx (fn (fund .void) [ptr (tparam 0), fund .int] false (.lit 0))
  [.value true int, .value true int]).isNone

end OverloadExamples

end CppStd.Templates.Part05

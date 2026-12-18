import CppStd.Templates.Part05.Types

/-!
# Matching a parameter type `P` against an argument type `A`

The heart of [temp.deduct.type]: the forms of /13 that allow deduction,
the comparison of template argument lists (/9) and parameter-type-lists
(/10), and the combination of deductions from several pairs (/2).
-/

namespace CppStd.Templates.Part05

/-- Why template argument deduction fails ([temp.deduct.type]/2, /5, /12,
[temp.deduct.call]/1, /6). -/
inductive Fail where
  /-- `P` and `A` do not have the same form ([temp.deduct.type]/13). -/
  | formMismatch (P A : Ty)
  /-- A template parameter is deduced with two different values. -/
  | inconsistent (i : Nat) (a b : Ty)
  /-- A pack expansion that is not the last template argument makes the
  whole list a non-deduced context ([temp.deduct.type]/9). -/
  | packNotLast
  /-- Partial ordering: `A` was transformed from a pack but `P` is not a
  pack expansion ([temp.deduct.type]/9, /10, [temp.deduct.partial]/8). -/
  | transformedPack (A : Ty)
  /-- An argument of overload-set form gives ambiguous or no deductions
  ([temp.deduct.call]/6, [temp.deduct.type]/5). -/
  | ambiguousOverloadSet (P : Ty)
  /-- A constant template parameter has the wrong type for its use as an
  array bound or `noexcept` operand ([temp.deduct.type]/21). -/
  | nonIntegralBound (i : Nat)
  | nonBoolNoexcept (i : Nat)
  /-- Substitution produced an invalid type or expression
  ([temp.deduct.general]/8). -/
  | invalid (e : Invalid)
  /-- The associated constraints are not satisfied ([temp.deduct.general]/5). -/
  | constraintsNotSatisfied
  /-- An argument cannot be implicitly converted to a non-dependent
  parameter type ([temp.deduct.general]/5). -/
  | notConvertible (P A : Ty)
  /-- A template argument is neither deduced nor explicitly specified nor
  defaulted ([temp.deduct.general]/1, [temp.deduct.type]/2). -/
  | notDeduced (i : Nat)
  /-- More explicit arguments than parameters ([temp.arg.explicit]/6). -/
  | tooManyExplicit
  deriving Repr, DecidableEq, Inhabited

/-- Facts about the template and the class hierarchy that deduction needs and
that other subclauses own. -/
structure DedCtx where
  /-- Whether template parameter `i` is a template parameter pack. -/
  isPack : Nat → Bool
  /-- Declared type of the constant template parameter `i` ([temp.param.type]). -/
  constParamType : Nat → Ty
  /-- Direct and indirect base classes of a class type ([class.derived]). -/
  bases : Ty → List Ty
  /-- Whether `from` converts to `to` by a qualification conversion
  ([conv.qual]); used only when deduction would otherwise fail
  ([temp.deduct.call]/4). -/
  qualConv : Ty → Ty → Bool
  /-- Whether `from` converts to `to` by a function pointer conversion
  ([conv.fctptr]). -/
  fnPtrConv : Ty → Ty → Bool
  /-- Whether the constraints of a function template are satisfied by the
  template arguments ([temp.constr.constr]). -/
  satisfies : List Ty → Bool
  /-- Whether a value of type `from` implicitly converts to `to`
  ([conv], [over.match.best]); used for non-dependent parameter types. -/
  convertible : Ty → Ty → Bool

/-- Options of a single comparison. -/
structure MatchOpts where
  /-- Partial ordering: `A` may contain pack expansions that were
  transformed from function parameter packs ([temp.deduct.partial]). -/
  isPartial : Bool := false
  /-- The deduced `A'` may be more cv-qualified than `A` ([temp.deduct.call]/4,
  first bullet, and the qualification-conversion retry). -/
  allowMoreCV : Bool := false
  /-- Ignore the exception specification ([temp.deduct.conv]/5, [temp.deduct.call]/4
  function pointer conversion retry). -/
  ignoreNoexcept : Bool := false
  /-- Bound on the nesting of comparisons: a deduction from the dependent
  type of a constant template parameter starts a fresh comparison, which is
  not a sub-comparison, so the depth bounds the recursion. -/
  depth : Nat := 64

/-- One step less depth. -/
def MatchOpts.decr (o : MatchOpts) : MatchOpts := { o with depth := o.depth - 1 }

/-! ## Combining deductions -/

/-- `q` is a subset of `qa`: every qualifier of `q` is also in `qa`. -/
def CV.subsetOf (q qa : CV) : Bool := (q.const → qa.const) && (q.volatile → qa.volatile)

/-- Add a deduction `i ↦ as` to bindings. Pack parameters accumulate
(`append = true`) or must agree (`append = false`); non-pack parameters must
agree ([temp.deduct.type]/2). -/
def Bindings.add (isPack : Nat → Bool) (append : Bool) (b : Bindings) (i : Nat) (as : List Ty) :
    Except Fail Bindings :=
  match b.lookup i with
  | none => pure (b ++ [(i, as)])
  | some bs =>
    if isPack i then
      if append then pure (b.map fun (j, xs) => if j == i then (j, xs ++ as) else (j, xs))
      else if bs == as then pure b
      else .error (Fail.inconsistent i (bs.head?.getD (.fund .void)) (as.head?.getD (.fund .void)))
    else
      if bs == as then pure b
      else .error (Fail.inconsistent i (bs.head?.getD (.fund .void)) (as.head?.getD (.fund .void)))

/-- Combine the deductions of two comparisons ([temp.deduct.type]/2). -/
def mergeBindings (isPack : Nat → Bool) (append : Bool) (b₁ b₂ : Bindings) :
    Except Fail Bindings :=
  b₂.foldl (fun acc (i, as) => do
    let acc' ← acc
    Bindings.add isPack append acc' i as) (pure b₁)

/-- A pack expansion matched against no remaining arguments deduces the
packs it expands as empty sequences ([temp.deduct.type]/26 note,
[temp.arg.explicit]/4 note). -/
def bindEmptyPacks (isPack : Nat → Bool) (pat : Ty) (b : Bindings) : Bindings :=
  (pat.params.filter isPack).foldl (fun b i => if (b.lookup i).isNone then b ++ [(i, [])] else b) b

mutual
  /-- Deduce the constant template parameter `i` from a literal value of type `t`,
  which must be the declared type's kind ([temp.deduct.type]/13, /21): an array
  bound or `noexcept` operand deduced into an integral or `bool` parameter keeps
  the parameter's type; a parameter of any other type must agree with the
  argument's type. -/
  def deduceValue (ctx : DedCtx) (opts : MatchOpts) (i : Nat) (v : Int) (t : Ty) : Except Fail Bindings :=
    let declared := ctx.constParamType i
    if declared.params.isEmpty then
      if declared.isFundamental || declared.withoutTopCV == t.withoutTopCV then
        pure [(i, [Ty.valArg (.lit v) declared])]
      else .error (Fail.inconsistent i declared t)
    else if opts.depth == 0 then .error (Fail.formMismatch declared t)
    else do
      let b ← matchTy ctx opts.decr declared t
      mergeBindings ctx.isPack false [(i, [Ty.valArg (.lit v) t])] b
    termination_by (opts.depth, 0)
    decreasing_by apply Prod.Lex.left; simp [MatchOpts.decr]; rename_i h; simp at h; omega

  /-- Deduce template arguments from an expression of `P` and the corresponding
  expression of `A` ([temp.deduct.type]/5, /13): a constant template parameter
  is deduced from a constant; other expressions are non-deduced contexts. -/
  def matchExpr (ctx : DedCtx) (opts : MatchOpts) (P A : Expr) : Except Fail Bindings :=
    match P, A with
    | Expr.cparam i, Expr.lit v =>
      if opts.depth == 0 then .error (Fail.formMismatch (.fund .void) (.fund .void))
      else deduceValue ctx opts.decr i v (ctx.constParamType i)
    | Expr.cparam _, _ => pure []
    | Expr.lit v, Expr.lit w => if v == w then pure [] else .error (Fail.formMismatch (.fund .void) (.fund .void))
    | Expr.lit _, _ => .error (Fail.formMismatch (.fund .void) (.fund .void))
    | Expr.other _, _ => pure []
    termination_by (opts.depth, 0)
    decreasing_by
      all_goals apply Prod.Lex.left
      all_goals simp [MatchOpts.decr]
      all_goals rename_i h
      all_goals simp at h
      all_goals omega

  /-- Compare two expressions in `noexcept(E)` position: the operand of a
  deduced `noexcept(B)` has type `bool` ([temp.deduct.type]/15). -/
  def matchNoexcept (ctx : DedCtx) (opts : MatchOpts) (P A : Expr) : Except Fail Bindings :=
    if opts.ignoreNoexcept then pure []
    else match P, A with
      | Expr.cparam i, Expr.lit v =>
        if ctx.constParamType i == Expr.typeOfNoexcept then pure [(i, [.valArg (.lit v) Expr.typeOfNoexcept])]
        else .error (Fail.nonBoolNoexcept i)
      | Expr.cparam _, _ => pure []
      | Expr.lit v, Expr.lit w => if v == w then pure [] else .error (Fail.formMismatch (.fund .void) (.fund .void))
      | Expr.other _, _ => pure []
      | Expr.lit _, _ => .error (Fail.formMismatch (.fund .void) (.fund .void))

  /-- Compare an array bound of `P` with the bound of `A` ([temp.deduct.type]/13,
  /21): a constant template parameter used as bound must have integral type. -/
  def matchBound (ctx : DedCtx) (opts : MatchOpts) (P A : Expr) : Except Fail Bindings :=
    match P, A with
    | Expr.cparam i, Expr.lit v =>
      match ctx.constParamType i with
      | Ty.fund g => if g.isIntegral then pure [(i, [Ty.valArg (.lit v) Expr.typeOfBound])] else .error (Fail.nonIntegralBound i)
      | _ => .error (Fail.nonIntegralBound i)
    | Expr.cparam _, _ => pure []
    | Expr.lit v, Expr.lit w => if v == w then pure [] else .error (Fail.formMismatch (.fund .void) (.fund .void))
    | Expr.other _, _ => pure []
    | Expr.lit _, _ => .error (Fail.formMismatch (.fund .void) (.fund .void))

  /-- The comparison of a parameter type `P` with an argument type `A`
  ([temp.deduct.type]/13): structurally, where a template parameter of `P`
  is deduced to the corresponding part of `A`. -/
  def matchTy (ctx : DedCtx) (opts : MatchOpts) (P A : Ty) : Except Fail Bindings :=
    match P, A with
    | Ty.tparam i, Ty.pack X => if ctx.isPack i then pure [(i, [X])] else .error (Fail.transformedPack X)
    | Ty.tparam i, a => if a.isPack then .error (Fail.transformedPack a) else pure [(i, [a])]
    | Ty.fund f, Ty.fund g => if f == g then pure [] else .error (Fail.formMismatch P A)
    | Ty.cv q p', a =>
      if CV.subsetOf q a.topCV then
        matchTy ctx opts p' (Ty.requalify (Ty.cvRem a.topCV q) a.withoutTopCV)
      else if opts.allowMoreCV then matchTy ctx opts p' a.withoutTopCV
      else .error (Fail.formMismatch P A)
    | Ty.ptr p', Ty.ptr a' => matchTy ctx opts p' a'
    | Ty.ref k p', Ty.ref l a' => if k == l then matchTy ctx opts p' a' else .error (Fail.formMismatch P A)
    | Ty.arr p' n, Ty.arr a' m => do
      let b₁ ← matchTy ctx opts p' a'
      let b₂ ← matchBound ctx opts n m
      mergeBindings ctx.isPack false b₁ b₂
    | Ty.fn r ps v nx, Ty.fn r' ps' v' nx' =>
      if v != v' then .error (Fail.formMismatch P A)
      else do
        let b₁ ← matchTy ctx opts r r'
        let b₂ ← matchList ctx opts ps ps'
        let b₃ ← matchNoexcept ctx opts nx nx'
        let b₂₃ ← mergeBindings ctx.isPack false b₂ b₃
        mergeBindings ctx.isPack false b₁ b₂₃
    | Ty.memptr c m, Ty.memptr c' m' => do
      let b₁ ← matchTy ctx opts c c'
      let b₂ ← matchTy ctx opts m m'
      mergeBindings ctx.isPack false b₁ b₂
    | Ty.spec n args, Ty.spec m args' =>
      if n != m then .error (Fail.formMismatch P A)
      else matchList ctx opts args args'
    | Ty.valArg e t, Ty.valArg e' t' => do
      let b₁ ← matchExpr ctx opts e e'
      let b₂ ← matchTy ctx opts t t'
      mergeBindings ctx.isPack false b₁ b₂
    | Ty.tmArg (TName.tparam i), Ty.tmArg m => pure [(i, [.tmArg m])]
    | Ty.tmArg n, Ty.tmArg m => if n == m then pure [] else .error (Fail.formMismatch P A)
    | Ty.initList p', Ty.initList a' => matchTy ctx opts p' a'
    | Ty.nonded k, Ty.nonded l => if k == l then pure [] else .error (Fail.formMismatch P A)
    | Ty.pack pat, a => matchTy ctx opts pat (Ty.withoutPack a)
    | _, _ => .error (Fail.formMismatch P A)
    termination_by (opts.depth, P.size)
    decreasing_by
      all_goals first
        | refine Prod.Lex.right _ ?_
        | refine Prod.Lex.left _ _ ?_
      all_goals try simp only [MatchOpts.decr]
      all_goals try simp only [Bool.not_eq_true, beq_iff_eq] at *
      all_goals try simp only [Ty.size, List.map_cons, List.sum_cons]
      all_goals omega



  /-- Compare a template argument list or parameter-type-list of `P` with that
  of `A` ([temp.deduct.type]/9, /10): pairwise, with a trailing pack
  expansion of `P` matched against every remaining element of `A`. -/
  def matchList (ctx : DedCtx) (opts : MatchOpts) (ps as : List Ty) : Except Fail Bindings :=
    match ps, as with
    | [], [] => pure []
    | [], Ty.pack _ :: _ => if opts.isPartial then pure [] else .error (Fail.formMismatch (.fund .void) (.fund .void))
    | [], _ :: _ => .error (Fail.formMismatch (.fund .void) (.fund .void))
    | Ty.pack pat :: ps, [] => do
      let b ← matchList ctx opts ps []
      pure (bindEmptyPacks ctx.isPack pat b)
    | _ :: _, [] => .error (Fail.formMismatch (.fund .void) (.fund .void))
    | Ty.pack pat :: ps, a :: as =>
      if Ty.isPack a then do
        let b₁ ← matchTy ctx opts pat a.withoutPack
        let b₂ ← matchList ctx opts ps as
        mergeBindings ctx.isPack false b₁ b₂
      else if opts.depth == 0 then .error (Fail.formMismatch pat a)
      else do
        let b₁ ← matchTy ctx opts pat a
        let b₂ ← matchList ctx opts.decr (Ty.pack pat :: ps) as
        mergeBindings ctx.isPack true b₁ b₂
    | p :: ps, Ty.pack X :: as =>
      if opts.isPartial then .error (Fail.transformedPack X) else .error (Fail.formMismatch p X)
    | p :: ps, a :: as => do
      let b₁ ← matchTy ctx opts p a
      let b₂ ← matchList ctx opts ps as
      mergeBindings ctx.isPack false b₂ b₁

    termination_by (opts.depth, (ps.map Ty.size).sum + 1)
    decreasing_by
      all_goals first
        | refine Prod.Lex.right _ ?_
        | refine Prod.Lex.left _ _ ?_
      all_goals try simp only [MatchOpts.decr]
      all_goals try simp only [Bool.not_eq_true, beq_iff_eq] at *
      all_goals try simp only [Ty.size, List.map_cons, List.sum_cons]
      all_goals first
        | (generalize h : Ty.size p = np; have hpos : 0 < np := h ▸ Ty.size_pos p)
        | (generalize h : Ty.size pat = nq; have hpos : 0 < nq := h ▸ Ty.size_pos pat)
        | skip
      all_goals omega

end

/-! ## Allowed differences ([temp.deduct.call]/4) -/

/-- Whether `P` has the form `simple-template-id` or pointer to such a class,
for which the transformed `A` may be a derived class ([temp.deduct.call]/4). -/
def derivedCandidates (ctx : DedCtx) (P A : Ty) : List Ty :=
  match P, A with
  | Ty.spec _ _, _ => A :: ctx.bases A
  | Ty.ptr (Ty.spec _ _), Ty.ptr X => (Ty.ptr X) :: (ctx.bases X).map Ty.ptr
  | _, _ => []

/-- The exclusion of [temp.deduct.call]/4: a candidate `B` that is a base of
a class `C` that is itself a base of `A` cannot be the deduced `A'` when `C`
would also be a valid deduced `A'`. -/
def excludedBases (ctx : DedCtx) (A : Ty) (valid : Ty → Bool) : List Ty :=
  (ctx.bases A).flatMap (fun C => (ctx.bases C).filter valid)

/-- Whether matching `P` against `c` succeeds. -/
def matchSucceeds (ctx : DedCtx) (opts : MatchOpts) (P c : Ty) : Bool :=
  (matchTy ctx opts P c).toBool

/-- Attempt deduction with each allowed difference in turn: identity, then a
derived class of `A` ([temp.deduct.call]/4, third bullet). Only considered if
identity fails ([temp.deduct.call]/5). -/
def matchWithDerived (ctx : DedCtx) (opts : MatchOpts) (P A : Ty) : Except Fail Bindings :=
  match matchTy ctx opts P A with
  | .ok b => pure b
  | .error e =>
    let cands := derivedCandidates ctx P A
    let excluded := excludedBases ctx A (fun c' => matchSucceeds ctx opts P c')
    let results := cands.filterMap fun c =>
      if excluded.any (· == c) then none
      else match matchTy ctx opts P c with
        | .ok b => some b
        | .error _ => none
    match results with
    | [] => .error e
    | b :: rest => if rest.any (· != b) then .error (Fail.formMismatch P A) else pure b

/-- [temp.deduct.type]/10: in the funcaddr and declaration contexts, a
forwarding reference `T&&` matched against an lvalue reference `X&` is
adjusted to `T`, so that `T` is deduced as `X&`. -/
def adjustForwardingFor (P A : Ty) : Ty :=
  match P, A with
  | Ty.ref .rvalue (Ty.tparam _), Ty.ref .lvalue _ => P.adjustedForwarding
  | _, _ => P

/-! ## Checks from the examples of [temp.deduct.type] -/

namespace MatchExamples

open Ty

/-- `int`, `float`, `char`, `bool`. -/
abbrev int : Ty := fund .int
abbrev float : Ty := fund .float
abbrev char : Ty := fund .char
abbrev bool : Ty := fund .bool

/-- `void (*)(...)`: a function pointer with return type `r`, parameters `ps`
and `noexcept` operand `nx`. -/
def fnp (r : Ty) (ps : List Ty) (nx : Expr) : Ty := ptr (fn r ps false nx)

/-- Class `D : X<int>` and `E : X<>, X<int>` of [temp.deduct.call]/4. -/
def exCtx : DedCtx :=
  { isPack := fun i => i == 1 || i == 2
    constParamType := fun _ => int
    bases := fun t =>
      match t with
      | Ty.nonded 1 => [Ty.spec (.named 0) [int]]
      | Ty.nonded 2 => [Ty.spec (.named 0) [], Ty.spec (.named 0) [int]]
      | Ty.nonded 3 => [Ty.spec (.named 1) [int]]
      | _ => []
    qualConv := fun _ _ => false
    fnPtrConv := fun _ _ => false
    satisfies := fun _ => true
    convertible := fun _ _ => true }

def dflt : MatchOpts := {}

/-- The failure produced, for checking. -/
def errOf (x : Except Fail Bindings) : Option Fail :=
  match x with
  | Except.ok _ => none
  | Except.error e => some e

/-- The bindings produced, as a list, for checking. -/
def result (x : Except Fail Bindings) : Option Bindings :=
  match x with
  | Except.ok b => some b
  | Except.error _ => none

/- [temp.deduct.type]/7: `f(T x, T y)` with `(A a, B b)` deduces `T`
inconsistently; with `(a, a)` it deduces `A`. -/
#guard (mergeBindings exCtx.isPack false [(0, [nonded 3])] ((matchTy exCtx dflt (tparam 0) (nonded 4)).toOption.getD [])).toBool == false
#guard result (matchTy exCtx dflt (tparam 0) (nonded 3)) == some [(0, [nonded 3])]

/- [temp.deduct.type]/7: `f(T (*)(T, U, U))` with `g1 : int(int, float, float)`
deduces `T = int`, `U = float`; `g2` gives conflicting `T`; `g3` conflicting `U`. -/
def fTUU : Ty := fnp (tparam 0) [tparam 0, tparam 1, tparam 1] (Expr.lit 0)
#guard result (matchTy exCtx dflt fTUU (fnp int [int, float, float] (Expr.lit 0))) == some [(0, [int]), (1, [float])]
#guard errOf (matchTy exCtx dflt fTUU (fnp char [int, float, float] (Expr.lit 0))) == some (Fail.inconsistent 0 char int)
#guard errOf (matchTy exCtx dflt fTUU (fnp int [int, char, float] (Expr.lit 0))) == some (Fail.inconsistent 1 float char)

/- [temp.deduct.type]/7: the exception specification is deduced: `E` is `false`
for a potentially-throwing function and `true` for a `noexcept` one. -/
def boolCtx : DedCtx := { exCtx with constParamType := fun _ => bool }
#guard result (matchTy boolCtx dflt (fnp (fund .void) [] (Expr.cparam 0)) (fnp (fund .void) [] (Expr.lit 0))) == some [(0, [valArg (Expr.lit 0) bool])]
#guard result (matchTy boolCtx dflt (fnp (fund .void) [] (Expr.cparam 0)) (fnp (fund .void) [] (Expr.lit 1))) == some [(0, [valArg (Expr.lit 1) bool])]
#guard errOf (matchTy exCtx dflt (fnp (fund .void) [] (Expr.cparam 0)) (fnp (fund .void) [] (Expr.lit 1))) == some (Fail.nonBoolNoexcept 0)

/- [temp.deduct.type]/7: `f(const T*)` with `int* p` needs the qualification
conversion relaxation to deduce `T = int`; strict deduction fails. -/
#guard (matchTy exCtx dflt (ptr (cv CV.c (tparam 0))) (ptr int)).toBool == false
#guard result (matchTy exCtx { dflt with allowMoreCV := true } (ptr (cv CV.c (tparam 0))) (ptr int)) == some [(0, [int])]

/- [temp.deduct.type]/7: `f(B<T>&)` with `D<int>` and `D2` (both deriving from
`B<int>`) deduces `T = int`. -/
#guard result (matchWithDerived exCtx dflt (spec (.named 1) [tparam 0]) (nonded 3)) == some [(0, [int])]

/- [temp.deduct.type]/9: `S<T1, const Z&...>` with `S<int, const int&>`
deduces `T1 = int`, `Z = [int]`; `A<T1, T2*, U...>` with `A<int, int*>`
deduces `U` as empty. -/
#guard result (matchTy exCtx dflt (spec (.named 2) [tparam 0, pack (ref .lvalue (cv CV.c (tparam 1)))]) (spec (.named 2) [int, ref .lvalue (cv CV.c int)])) == some [(1, [int]), (0, [int])]
#guard result (matchTy exCtx dflt (spec (.named 3) [tparam 0, ptr (tparam 2), pack (tparam 1)]) (spec (.named 3) [int, ptr int])) == some [(1, []), (2, [int]), (0, [int])]

/- [temp.deduct.type]/10: with the forwarding-reference adjustment, `T&&`
matched against `int&` deduces `T = int&`; against `int&&`, `T = int`. -/
#guard result (matchTy exCtx dflt (adjustForwardingFor (ref .rvalue (tparam 0)) (ref .lvalue int)) (ref .lvalue int)) == some [(0, [ref .lvalue int])]
#guard result (matchTy exCtx dflt (adjustForwardingFor (ref .rvalue (tparam 0)) (ref .rvalue int)) (ref .rvalue int)) == some [(0, [int])]

/- [temp.deduct.type]/13: `A<n>` with `n : T` matched against `A<2>` (where
`2` has type `long`) deduces `T = long` and `n = 2`. -/
#guard result (matchTy exCtx dflt (spec (.named 4) [valArg (Expr.cparam 1) (tparam 0)]) (spec (.named 4) [valArg (Expr.lit 2) (fund .long)])) == some [(1, [valArg (Expr.lit 2) int]), (0, [fund .long])]

/- [temp.deduct.type]/14: `int[n]` with `int[42]` deduces `n` as `std::size_t`. -/
#guard result (matchTy exCtx dflt (arr int (Expr.cparam 0)) (arr int (Expr.lit 42))) == some [(0, [valArg (Expr.lit 42) (fund .unsignedLongLong)])]

/- [temp.deduct.type]/21: `A<s>` with `short s` cannot deduce from `A<1>`
(whose argument has type `int`); `B<cs>` with `const short cs` deduces `cs = 1`. -/
def shortCtx : DedCtx := { exCtx with constParamType := fun i => if i == 0 then fund .short else int }
#guard (matchTy shortCtx dflt (spec (.named 5) [valArg (Expr.cparam 0) (fund .short)]) (spec (.named 5) [valArg (Expr.lit 1) (fund .int)])).toBool == false
#guard (matchTy shortCtx dflt (spec (.named 5) [valArg (Expr.cparam 0) (fund .short)]) (spec (.named 5) [valArg (Expr.lit 1) (fund .short)])).toBool

/- [temp.deduct.type]/25: the template template argument `X` is deduced as `B`. -/
#guard result (matchTy exCtx dflt (spec (.named 6) [tmArg (TName.tparam 0)]) (spec (.named 6) [tmArg (TName.named 7)])) == some [(0, [tmArg (TName.named 7)])]

/- [temp.deduct.type]/5: an expression such as `i+1` is a non-deduced context:
matching succeeds without deducing `i`. -/
#guard result (matchTy exCtx dflt (spec (.named 8) [valArg (Expr.other 9) int]) (spec (.named 8) [valArg (Expr.lit 1) int])) == some []

/- [temp.deduct.type]/8: `A<T1, Types...>` with `A<int>`: `Types` is empty. -/
#guard result (matchTy exCtx dflt (spec (.named 10) [tparam 0, pack (tparam 1)]) (spec (.named 10) [int])) == some [(1, []), (0, [int])]

end MatchExamples

/-- Whether an `Except` succeeded. -/
def Except.toBool (x : Except ε α) : Bool :=
  match x with
  | .ok _ => true
  | .error _ => false

end CppStd.Templates.Part05

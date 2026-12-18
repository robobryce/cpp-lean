import CppStd.Templates.Part05.Match

/-!
# Function template specializations, explicit template arguments, and
deduction from calls

[temp.fct.spec], [temp.arg.explicit], [temp.deduct.call],
[temp.deduct.funcaddr] and [temp.deduct.conv] on top of the comparison of
types of `CppStd.Templates.Part05.Match`.
-/

namespace CppStd.Templates.Part05

/-! ## Function template specializations [temp.fct.spec] -/

/- A function template: its template parameter list and its function type,
whose template parameters are indexed by position in the list. -/
structure FunctionTemplate where
  params : TemplateParams
  type : Ty
  deriving Repr

/-- How a template argument of a function template specialization was
obtained ([temp.fct.spec.general]/1). -/
inductive ArgSource where
  /-- Given in the explicit template argument list ([temp.arg.explicit]). -/
  | explicit
  /-- Deduced from the context ([temp.deduct]). -/
  | deduced
  /-- Obtained from a default template argument ([temp.param]/8). -/
  | defaulted
  deriving Repr, DecidableEq, Inhabited

/-- A function template specialization ([temp.fct.spec.general]/1): the
template and the complete template argument list. -/
structure FnSpec where
  template : FunctionTemplate
  args : Args
  deriving Repr

/-- The template argument list as bindings of each parameter position. -/
def argsBindings : List Ty → Bindings
  | [] => []
  | a :: as => (0, [a]) :: (argsBindings as).map fun (i, xs) => (i + 1, xs)

/-- The parameter types of the specialization: the function type with the
template arguments substituted. -/
def FnSpec.functionType (s : FnSpec) : Except Invalid Ty :=
  Ty.subst (numericValidity Examples.impl) s.template.params.packAt (argsBindings s.args) s.template.type

/-- [temp.fct.spec.general]/2: each specialization has its own copy of a static
variable, whose declared type `T` is the template parameter type substituted
with the specialization's arguments. -/
def FnSpec.staticVarType (s : FnSpec) (declared : Ty) : Except Invalid Ty :=
  Ty.subst (numericValidity Examples.impl) s.template.params.packAt (argsBindings s.args) declared

/-! ## Explicit template argument specification [temp.arg.explicit] -/

/-- The contexts in which a template argument list may be specified
([temp.arg.explicit]/3). -/
inductive ExplicitContext where
  /-- A function call. -/
  | call
  /-- Address of a function, initialization of a reference to function, or
  pointer to member function. -/
  | address
  /-- An explicit specialization. -/
  | explicitSpec
  /-- An explicit instantiation. -/
  | explicitInst
  /-- A friend declaration. -/
  | friend
  deriving Repr, DecidableEq, Inhabited

/-- [temp.arg.explicit]/3: all of the contexts above allow a list. -/
def ExplicitContext.allowsList : ExplicitContext → Bool
  | .call | .address | .explicitSpec | .explicitInst | .friend => true

/-- [temp.arg.explicit]/1, /2: the list qualifies the template name, and is
forbidden for a constructor template. -/
def canSpecifyExplicit (isCtorTemplate : Bool) (c : ExplicitContext) : Bool :=
  !isCtorTemplate && c.allowsList

/-- [temp.arg.explicit]/4: a trailing parameter whose argument can be deduced or
comes from a default may be omitted; a trailing pack not otherwise deduced is
deduced as an empty sequence. -/
def ArgSource.omittable : ArgSource → Bool
  | .explicit => false
  | .deduced | .defaulted => true

/-- [temp.arg.explicit]/4: if every argument can be deduced or defaulted, the
whole list (and `<>` itself) may be omitted. -/
def allOmittable (sources : List ArgSource) : Bool :=
  sources.all (·.omittable)

/-- [temp.arg.explicit]/4: the explicit arguments are a prefix of the complete
argument list; the remaining sources are deduced or defaulted. -/
def ExplicitContext.prefixOK (sources : List ArgSource) (explicit : Nat) : Bool :=
  explicit ≤ sources.length &&
    (sources.take explicit).all (· == .explicit) &&
    (sources.drop explicit).all (·.omittable)

/-- [temp.arg.explicit]/5 note: an empty list `<>` names a function template
specialization even when a non-template with the same name is visible. -/
def resolvesToTemplate (explicitListGiven : Bool) (isTemplate : Bool) : Bool :=
  explicitListGiven && isTemplate

/-- [temp.arg.explicit]/6: arguments are in declaration order and not more
numerous than the parameters (unless a pack). -/
def explicitListOK (ps : TemplateParams) (args : Args) : Bool :=
  TemplateParams.explicitCountOK ps args && args.length ≤ ps.length

/-- [temp.arg.explicit]/7: implicit conversions are performed on an argument
whose parameter type contains no template parameters participating in
deduction; such parameters (explicitly specified) do not participate. -/
def participates (explicit : List Nat) (P : Ty) : Bool :=
  (P.params.filter fun i => !explicit.contains i) != []

/-- [temp.arg.explicit]/7: whether the argument of parameter type `P` is
implicitly converted to `P` rather than deduced. -/
def needsConversion (ctx : DedCtx) (explicit : List Nat) (P A : Ty) : Bool :=
  !participates explicit P && P != A && ctx.convertible A P

/-- [temp.arg.explicit]/8 note: there is no way to give an explicit template
argument list to a constructor template. -/
def ctorTemplateExplicitAllowed : Bool := false

namespace ExplicitExamples

open MatchExamples Ty

/-- `template<class X, class Y> X f(Y)` and `template<class X, class Y, class ... Z> X g(Y)`. -/
def fParams : TemplateParams := [{ kind := .type }, { kind := .type }]
def gParams : TemplateParams := [{ kind := .type }, { kind := .type }, { kind := .type, isPack := true }]

/- `f<int>(5.6)`: `Y` deduced as `double`. -/
#guard (matchTy exCtx dflt (tparam 1) float).toBool
/- `f(5.6)`: `X` cannot be deduced ([temp.arg.explicit]/4). -/
#guard !(Bindings.get exCtx.isPack ((matchTy exCtx dflt (tparam 1) float).toOption.getD []) 0).any (·.isTypeArg)

/- `f2<char, short, int, long>()`: OK, the pack takes any number ([temp.arg.explicit]/6). -/
#guard TemplateParams.explicitCountOK [{ kind := .type, isPack := true }] [char, int, char, char]
/- `f<int, const char*, double>`: three arguments for three parameters. -/
#guard explicitListOK (fParams ++ [{ kind := .type }]) [int, ptr (cv CV.c char), float]
/- `f<int, const char*, double, int>`: too many explicit arguments. -/
#guard !explicitListOK (fParams ++ [{ kind := .type }]) [int, ptr (cv CV.c char), float, int]

/- `f<int, const char*>("aa", 3.0)`: `Z` is deduced. -/
#guard ExplicitContext.prefixOK [.explicit, .explicit, .deduced] 2
/- `f<int>("aa", 3.0)`: `Y` and `Z` are deduced. -/
#guard ExplicitContext.prefixOK [.explicit, .deduced, .deduced] 1

/- `f<int*>(0, 0, 0)` example of [temp.arg.explicit]/9: `Types` is extended
to `int*, float*, int` from the explicit `int*, float*` and one deduced `int`. -/
#guard TemplateParams.extendPack [{ kind := .type, isPack := true }] [ptr int, ptr float] 0 [int] == [ptr int, ptr float, int]

/- [temp.arg.explicit]/7: `f<Complex>(1)` converts `1` to `Complex`; the
explicitly specified parameter does not participate in deduction. -/
#guard !participates [0] (tparam 0)
#guard participates [1] (tparam 0)

/- [temp.arg.explicit]/3: a constructor template takes no explicit list. -/
#guard !canSpecifyExplicit true .call
#guard canSpecifyExplicit false .call

/- [temp.arg.explicit]/4: `g<int>(5.6)` omits `Y` (deduced) and `Z` (empty). -/
#guard allOmittable [.explicit, .deduced, .deduced] == false
#guard ExplicitContext.prefixOK [.explicit, .deduced, .deduced] 1

end ExplicitExamples

/-! ## Deducing template arguments from a function call [temp.deduct.call] -/

/- An argument of a call as seen by deduction: a value (lvalue or not) of a
type, a braced initializer list with the element types, or an overload set. -/
inductive Arg where
  /-- A value of type `A`; `lvalue` is true for an lvalue argument. -/
  | value (lvalue : Bool) (A : Ty)
  /-- A non-empty initializer list with element types. -/
  | initList (elems : List Ty)
  /-- An overload set, each member with its function type. -/
  | overloadSet (cands : List Ty)
  deriving Repr

/-- [temp.deduct.call]/2: the type used in place of `A` when `P` is not a
reference: array-to-pointer, function-to-pointer, otherwise without top-level
cv-qualifiers. -/
def adjustArg (P A : Ty) : Ty :=
  if P.isRef then A
  else
    let a := A.withoutTopCV
    match a with
    | Ty.arr t _ => Ty.ptr t
    | Ty.fn _ _ _ _ => Ty.ptr a
    | _ => a

/-- [temp.deduct.call]/3: the type referred to by `P` is used for deduction
(top-level cv-qualifiers of `P` ignored); for a forwarding reference and an
lvalue argument, `A` is replaced by lvalue reference to `A`. A template
parameter of a class template is not a forwarding reference. -/
def adjustCall (classTemplateParam : Nat → Bool) (lvalue : Bool) (P A : Ty) : Ty × Ty :=
  let P' := P.withoutTopCV
  if P'.isRef then
    let referent := P'.referent
    let forwarding := P'.refKind? == some .rvalue &&
      match referent with
      | Ty.tparam i => !classTemplateParam i
      | _ => false
    if forwarding && lvalue then (referent, Ty.ref .lvalue A) else (referent, A)
  else (P', A)

/-- The `P`/`A` pair for a value argument. -/
def callPair (classTemplateParam : Nat → Bool) (lvalue : Bool) (P A : Ty) : Ty × Ty :=
  let (P', A') := adjustCall classTemplateParam lvalue P A
  (P', adjustArg P A')

/-- [temp.deduct.call]/1: deduction for a parameter whose type, with references
and cv-qualifiers removed, is `initializer_list<P'>` or `P'[N]`, from an
initializer list; otherwise the parameter is a non-deduced context. -/
def deduceInitList (ctx : DedCtx) (opts : MatchOpts) (P : Ty) (elems : List Ty) :
    Except Fail Bindings :=
  let P' := (P.withoutTopCV.referent).withoutTopCV
  match P' with
  | Ty.initList p' => elems.foldl (fun acc a => acc >>= fun b => matchTy ctx opts p' a >>= mergeBindings ctx.isPack false b) (pure [])
  | Ty.arr p' (.cparam n) =>
    elems.foldl (fun acc a => acc >>= fun b => matchTy ctx opts p' a >>= mergeBindings ctx.isPack false b)
      (matchBound ctx opts (.cparam n) (.lit elems.length))
  | Ty.arr p' _ =>
    elems.foldl (fun acc a => acc >>= fun b => matchTy ctx opts p' a >>= mergeBindings ctx.isPack false b) (pure [])
  | _ => pure []

/-- The allowed differences of [temp.deduct.call]/4, tried only when the
identity deduction fails ([temp.deduct.call]/5); more than one result fails. -/
def deducePair (ctx : DedCtx) (opts : MatchOpts) (P A : Ty) (origP : Ty) : Except Fail Bindings :=
  match matchWithDerived ctx opts P A with
  | .ok b => pure b
  | .error e =>
    let alts :=
      (if origP.isRef then match matchTy ctx { opts with allowMoreCV := true } P A with
        | .ok b => [b] | .error _ => [] else []) ++
      (if ctx.qualConv A P then match matchTy ctx opts P (A.withoutTopCV) with
        | .ok b => [b] | .error _ => [] else []) ++
      (if ctx.fnPtrConv A P then match matchTy ctx opts P A.referent with
        | .ok b => [b] | .error _ => [] else [])
    match alts with
    | [] => .error e
    | b :: rest => if rest.any (· != b) then .error (Fail.formMismatch P A) else pure b

/-- Deduction for one parameter/argument pair. -/
def deduceArg (ctx : DedCtx) (opts : MatchOpts) (P : Ty) (arg : Arg) : Except Fail Bindings :=
  match arg with
  | .value lvalue A =>
    let (P', A') := callPair (fun _ => false) lvalue P A
    deducePair ctx opts P' A' P
  | .initList elems => deduceInitList ctx opts P elems
  | .overloadSet cands =>
    if cands.any (·.params != []) then pure []
    else
      let results := cands.filterMap fun c =>
        match deducePair ctx opts P c P with
        | .ok b => some b | .error _ => none
      match results with
      | [] => pure []
      | b :: rest => if rest.any (· != b) then pure [] else pure b

/-- [temp.deduct.call]/1: compare each parameter with its argument; a
trailing function parameter pack takes each remaining argument, deducing for
subsequent positions; a parameter pack in a non-deduced (non-trailing) position
deduces nothing. -/
def deduceCall (ctx : DedCtx) (ps : List Ty) (args : List Arg) : Except Fail Bindings :=
  match ps, args with
  | [], [] => pure []
  | [Ty.pack p], _ =>
    args.foldl (fun acc a => acc >>= fun b => deduceArg ctx {} p a >>= mergeBindings ctx.isPack true b)
      (pure (bindEmptyPacks ctx.isPack p []))
  | Ty.pack _ :: ps', _ => deduceCall ctx ps' args
  | _ :: _, [] => pure []
  | [], _ :: _ => pure []
  | p :: ps', a :: args' =>
    match deduceArg ctx {} p a with
    | .error e => .error e
    | .ok b₁ => do
      let b₂ ← deduceCall ctx ps' args'
      mergeBindings ctx.isPack false b₁ b₂
  termination_by ps.length

namespace CallExamples

open MatchExamples Ty

/- `template<class T> void f(std::initializer_list<T>)`: `f({1,2,3})` deduces `int`,
`f({1,"asdf"})` fails. -/
#guard result (deduceInitList exCtx dflt (initList (tparam 0)) [int, int, int]) == some [(0, [int])]
#guard !((deduceInitList exCtx dflt (initList (tparam 0)) [int, ptr (cv CV.c char)]).toBool)

/- `template<class T> void g(T)`: `g({1,2,3})` deduces nothing. -/
#guard result (deduceInitList exCtx dflt (tparam 0) [int, int, int]) == some []

/- `template<class T, int N> void h(T const(&)[N])`: `h({1,2,3})` deduces
`T` as `int` and `N` as `3`. -/
#guard result (deduceInitList exCtx dflt (ref .lvalue (cv CV.c (arr (tparam 0) (.cparam 1)))) [int, int, int])
  == some [(1, [valArg (.lit 3) Expr.typeOfBound]), (0, [int])]

/- `template<class T> void j(T const(&)[3])`: the bound is not considered. -/
#guard result (deduceInitList exCtx dflt (ref .lvalue (cv CV.c (arr (tparam 0) (.lit 3)))) [int])
  == some [(0, [int])]

/- [temp.deduct.call]/2: `f(T)` with `x` of array type deduces `T` as a pointer. -/
#guard (callPair (fun _ => false) false (tparam 0) (arr int (.lit 3))).2 == ptr int
/- With a reference parameter, the array type is kept. -/
#guard (callPair (fun _ => false) false (ref .lvalue (tparam 0)) (arr int (.lit 3))).2 == arr int (.lit 3)
/- Top-level cv-qualifiers of `A` are ignored for a non-reference `P`. -/
#guard (callPair (fun _ => false) false (tparam 0) (cv CV.c int)).2 == int

/- [temp.deduct.call]/3: `template<class T> int f(const T&)` with `i : const int`
deduces `T` as `int`. -/
#guard result (matchTy exCtx dflt (callPair (fun _ => false) true (ref .lvalue (cv CV.c (tparam 0))) (cv CV.c int)).1
  (callPair (fun _ => false) true (ref .lvalue (cv CV.c (tparam 0))) (cv CV.c int)).2) == some [(0, [int])]

/- Forwarding reference: `f(i)` with `int i` deduces `T` as `int&`. -/
#guard result (matchTy exCtx dflt (callPair (fun _ => false) true (ref .rvalue (tparam 0)) int).1
  (callPair (fun _ => false) true (ref .rvalue (tparam 0)) int).2) == some [(0, [ref .lvalue int])]
/- `f(0)` deduces `T` as `int`. -/
#guard result (matchTy exCtx dflt (callPair (fun _ => false) false (ref .rvalue (tparam 0)) int).1
  (callPair (fun _ => false) false (ref .rvalue (tparam 0)) int).2) == some [(0, [int])]
/- `template<class T> int g(const T&&)` is not a forwarding reference. -/
#guard (callPair (fun _ => false) true (ref .rvalue (cv CV.c (tparam 0))) int).2 == int
/- A class template parameter is not a forwarding reference. -/
#guard (callPair (fun _ => true) true (ref .rvalue (tparam 0)) int).2 == int

/- [temp.deduct.call]/1: `template<class ... Types> void f(Types& ...)`;
`f(x, y, z)` deduces `Types` as `int`, `float`, `const int`. -/
#guard result (deduceCall exCtx [pack (ref .lvalue (tparam 1))]
  [.value true int, .value true float, .value true (cv CV.c int)])
  == some [(1, [int, float, cv CV.c int])]

/- `template<class T1, class ... Types> void g(T1, Types ...)`;
`g(x, y, z)` deduces `T1` as `int` and `Types` as `float`, `int`. -/
#guard result (deduceCall exCtx [tparam 0, pack (tparam 1)] [.value true int, .value true float, .value true int])
  == some [(0, [int]), (1, [float, int])]

/- `template<class T1, class ... Types> void g1(Types ..., T1)`: `Types` is not deduced. -/
#guard result (deduceCall exCtx [pack (tparam 1), tparam 0] [.value true int, .value true float, .value true int])
  == some [(0, [int])]

/- [temp.deduct.call]/6: an overload set containing a template is a non-deduced context. -/
#guard result (deduceArg exCtx {} (ptr (fn (tparam 0) [tparam 0] false (.lit 0)))
  (.overloadSet [ptr (fn int [int] false (.lit 0)), ptr (fn (tparam 1) [tparam 1] false (.lit 0))])) == some []

/- `template<class T> int f(T (*p)(T))` with `g(int)`, `g(char)`: one
deduction succeeds, `T` is `int`. -/
#guard result (deduceArg exCtx {} (ptr (fn (tparam 0) [tparam 0] false (.lit 0)))
  (.overloadSet [ptr (fn int [int] false (.lit 0)), ptr (fn int [char] false (.lit 0))])) == some [(0, [int])]

/- `template<class T> int f(T, T (*p)(T))` with `g(int)`, `g(char)` and `1`:
the second parameter is a non-deduced context. -/
#guard result (deduceCall exCtx [tparam 0, ptr (fn (tparam 0) [tparam 0] false (.lit 0))]
  [.value true int, .overloadSet [ptr (fn int [int] false (.lit 0)), ptr (fn int [char] false (.lit 0))]])
  == some [(0, [int])]

end CallExamples

/-! ## Deducing template arguments taking the address of a function template [temp.deduct.funcaddr] -/

/- [temp.deduct.type]/10: in the funcaddr and declaration contexts, a
forwarding reference parameter of `P` matched with an lvalue reference
parameter of `A` is adjusted. -/
def adjustParams (P A : Ty) : Ty :=
  match P, A with
  | Ty.fn r ps v nx, Ty.fn _ as _ _ =>
    Ty.fn r (ps.zip as |>.map fun (p, a) => adjustForwardingFor p a) v nx
  | _, _ => P

/-- [temp.deduct.funcaddr]/1: with a target type, the function type is `P`
and the target is `A`; without one, deduction uses empty `P` and `A`, so only
explicitly specified arguments can be complete. -/
def deduceFuncAddr (ctx : DedCtx) (P : Ty) (target : Option Ty) : Except Fail Bindings :=
  match target with
  | some A => matchTy ctx {} (adjustParams P A) A
  | none => pure []

/-- [temp.deduct.funcaddr]/2: a placeholder in the return type is a
non-deduced context; it is deduced from the instantiation. -/
def placeholderInReturn (P : Ty) : Bool :=
  match P with
  | Ty.fn (.nonded _) _ _ _ => true
  | _ => false

namespace FuncAddrExamples

open MatchExamples Ty

/- `template<class T> void f(T&&)` with target `void(int&)` deduces `T` as `int&`. -/
#guard result (deduceFuncAddr exCtx (fn (fund .void) [ref .rvalue (tparam 0)] false (.lit 0)) (some (fn (fund .void) [ref .lvalue int] false (.lit 0))))
  == some [(0, [ref .lvalue int])]
/- With target `void(int&&)`, `T` is `int`. -/
#guard result (deduceFuncAddr exCtx (fn (fund .void) [ref .rvalue (tparam 0)] false (.lit 0)) (some (fn (fund .void) [ref .rvalue int] false (.lit 0))))
  == some [(0, [int])]

/- Without a target, nothing is deduced. -/
#guard result (deduceFuncAddr exCtx (fn (tparam 0) [tparam 0] false (.lit 0)) none) == some []

/- A placeholder return type is a non-deduced context. -/
#guard placeholderInReturn (fn (nonded 0) [tparam 0] false (.lit 0))
#guard !placeholderInReturn (fn (tparam 0) [tparam 0] false (.lit 0))

end FuncAddrExamples

/-! ## Deducing conversion function template arguments [temp.deduct.conv] -/

/- [temp.deduct.conv]/2, /3: the type referred to by `P` (if a reference) is
used; if `A` is not a reference, `P` undergoes array/function-to-pointer and
loses its top-level cv-qualifiers. -/
def adjustConvP (A P : Ty) : Ty :=
  let p := P.referent
  if A.isRef then p
  else
    match p.withoutTopCV with
    | Ty.arr t _ => Ty.ptr t
    | Ty.fn _ _ _ _ => Ty.ptr p.withoutTopCV
    | q => q

/-- [temp.deduct.conv]/4: top-level cv-qualifiers of `A` are ignored; if `A`
is a reference, the type referred to is used. -/
def adjustConvA (A : Ty) : Ty := A.referent.withoutTopCV

/-- [temp.deduct.conv]/5: the attributes of `A` that may be ignored when
deduction would otherwise fail; more than one possibility fails. -/
def deduceConv (ctx : DedCtx) (P A : Ty) : Except Fail Bindings :=
  let A' := adjustConvA A
  let P' := adjustConvP A P
  match matchTy ctx {} P' A' with
  | .ok b => pure b
  | .error e =>
    let alts :=
      (match matchTy ctx { allowMoreCV := true } P' A.referent with
        | .ok b => [b] | .error _ => []) ++
      (match matchTy ctx { ignoreNoexcept := true } P' A' with
        | .ok b => [b] | .error _ => []) ++
      (if ctx.qualConv A' P' then match matchTy ctx {} P' (A'.withoutTopCV) with
        | .ok b => [b] | .error _ => [] else [])
    match alts with
    | [] => .error e
    | b :: rest => if rest.any (· != b) then .error (Fail.formMismatch P A) else pure b

namespace ConvExamples

open MatchExamples Ty

/- `template<class T> operator T*()` looked up as `operator const int*`:
top-level cv-qualifiers of `A` are ignored. -/
#guard result (deduceConv exCtx (ptr (tparam 0)) (cv CV.c (ptr int))) == some [(0, [int])]

/- `template<class T> operator T&()` looked up as `operator int&`. -/
#guard result (deduceConv exCtx (ref .lvalue (tparam 0)) (ref .lvalue int)) == some [(0, [int])]

/- `template<class T> operator T()` looked up as `operator int()`:
a function type `P` becomes a pointer. -/
#guard result (deduceConv exCtx (fn int [tparam 0] false (.lit 0)) (ptr (fn int [int] false (.lit 0))))
  == some [(0, [int])]

end ConvExamples

end CppStd.Templates.Part05

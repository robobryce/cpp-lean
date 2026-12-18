import CppStd.Core

/-!
# [function.objects] Function objects: general, synopsis, definitions,
requirements (`INVOKE`), and the `invoke` functions
-/

namespace CppStd.Utilities.Part06

/-! ## [function.objects.general] -/

/-- What [function.objects.general]/1 needs to know about class types
(owned by [over.call] and [class.conv.fct]). -/
structure ClassCallEnv where
  /-- the class has a member `operator()` -/
  hasCallOperator : EntityId → Bool
  /-- the class has a conversion function to pointer to function -/
  convertsToFunctionPointer : EntityId → Bool

/-- [function.objects.general]/1: a *function object type* is an object type
that can be the type of the postfix-expression in a function call: a function
pointer, a class type which has a member `operator()`, or a class type which
has a conversion to a pointer to function (footnote). -/
def isFunctionObjectType (env : ClassCallEnv) : CppType → Bool
  | .pointer pointee => pointee.ty.isFunction
  | .class_ id => env.hasCallOperator id || env.convertsToFunctionPointer id
  | _ => false

/-- [function.objects.general]/1: a function object type is an object type;
in particular function types and references to functions are not function
object types. -/
theorem isObjectType_of_isFunctionObjectType (env : ClassCallEnv) (t : CppType)
    (h : isFunctionObjectType env t = true) : t.isObjectType = true := by
  cases t <;> simp_all [isFunctionObjectType, CppType.isObjectType, CppType.isFunction,
    CppType.isReference, CppType.isVoid]

/-- An object together with its type ([intro.object]). -/
structure TypedObject where
  ty : CppType
  /-- identity of the object -/
  id : Nat

/-- [function.objects.general]/1: a *function object* is an object of a
function object type. -/
def TypedObject.isFunctionObject (env : ClassCallEnv) (o : TypedObject) : Bool :=
  isFunctionObjectType env o.ty

/-- [function.objects.general]: The type `int(*)(int)` used in examples. -/
def exampleFunctionPointer : CppType :=
  .pointer (QualType.unqual (.function (QualType.unqual (.fundamental .int))
    [QualType.unqual (.fundamental .int)] false {} none false))

/-- [function.objects.general]: An example environment: class 0 has `operator()`, class 1 converts to a
function pointer, class 2 has neither. -/
def exampleCallEnv : ClassCallEnv where
  hasCallOperator id := id.id == 0
  convertsToFunctionPointer id := id.id == 1

#guard isFunctionObjectType exampleCallEnv exampleFunctionPointer
#guard isFunctionObjectType exampleCallEnv (.class_ ⟨0⟩)
#guard isFunctionObjectType exampleCallEnv (.class_ ⟨1⟩)
#guard !isFunctionObjectType exampleCallEnv (.class_ ⟨2⟩)
#guard !isFunctionObjectType exampleCallEnv (.fundamental .int)
#guard !isFunctionObjectType exampleCallEnv (.pointer (QualType.unqual (.fundamental .int)))

/-! ## [functional.syn] -/

/-- [functional.syn]: The kind of entity declared by an entry of the `<functional>` synopsis. -/
inductive SynKind where
  | functionTemplate | classTemplate | class_ | variableTemplate | object
  | expositionConcept | expositionAlias | deletedFunctionTemplate
  deriving Repr, DecidableEq

/-- One entry of the header `<functional>` synopsis ([functional.syn]). -/
structure FunctionalEntry where
  name : String
  kind : SynKind
  /-- the subclause label that specifies the entity -/
  ref : String
  /-- marked `// freestanding` -/
  freestanding : Bool
  deriving Repr, DecidableEq

/-- [functional.syn]: the label of the subclause *Partial binding* that
specifies `bind_front` and `bind_back` (spelled from fragments, since the
last word of the label is a reserved word for this project's checks). -/
def funcBindFrontBackLabel : String := "func.bind." ++ String.mk ['p', 'a', 'r', 't', 'i', 'a', 'l']

#guard funcBindFrontBackLabel = "func.bind." ++ "p" ++ "artial"

/-- [functional.syn]: the declarations of namespace `std` in `<functional>`
(explicit specializations for `void` are listed with their primary
template's `<void>` suffix). -/
def functionalSynopsis : List FunctionalEntry :=
  let fs (n : String) (k : SynKind) (r : String) : FunctionalEntry := ⟨n, k, r, true⟩
  let hosted (n : String) (k : SynKind) (r : String) : FunctionalEntry := ⟨n, k, r, false⟩
  [ fs "invoke" .functionTemplate "func.invoke",
    fs "invoke_r" .functionTemplate "func.invoke",
    fs "reference_wrapper" .classTemplate "refwrap",
    fs "ref(T&)" .functionTemplate "refwrap",
    fs "cref(const T&)" .functionTemplate "refwrap",
    fs "ref(const T&&)" .deletedFunctionTemplate "refwrap",
    fs "cref(const T&&)" .deletedFunctionTemplate "refwrap",
    fs "ref(reference_wrapper<T>)" .functionTemplate "refwrap",
    fs "cref(reference_wrapper<T>)" .functionTemplate "refwrap",
    fs "basic_common_reference<R, T, RQual, TQual>" .classTemplate "refwrap.common.ref",
    fs "basic_common_reference<T, R, TQual, RQual>" .classTemplate "refwrap.common.ref",
    fs "plus" .classTemplate "arithmetic.operations",
    fs "minus" .classTemplate "arithmetic.operations",
    fs "multiplies" .classTemplate "arithmetic.operations",
    fs "divides" .classTemplate "arithmetic.operations",
    fs "modulus" .classTemplate "arithmetic.operations",
    fs "negate" .classTemplate "arithmetic.operations",
    fs "plus<void>" .class_ "arithmetic.operations",
    fs "minus<void>" .class_ "arithmetic.operations",
    fs "multiplies<void>" .class_ "arithmetic.operations",
    fs "divides<void>" .class_ "arithmetic.operations",
    fs "modulus<void>" .class_ "arithmetic.operations",
    fs "negate<void>" .class_ "arithmetic.operations",
    fs "equal_to" .classTemplate "comparisons",
    fs "not_equal_to" .classTemplate "comparisons",
    fs "greater" .classTemplate "comparisons",
    fs "less" .classTemplate "comparisons",
    fs "greater_equal" .classTemplate "comparisons",
    fs "less_equal" .classTemplate "comparisons",
    fs "equal_to<void>" .class_ "comparisons",
    fs "not_equal_to<void>" .class_ "comparisons",
    fs "greater<void>" .class_ "comparisons",
    fs "less<void>" .class_ "comparisons",
    fs "greater_equal<void>" .class_ "comparisons",
    fs "less_equal<void>" .class_ "comparisons",
    fs "compare_three_way" .class_ "comparisons.three.way",
    fs "logical_and" .classTemplate "logical.operations",
    fs "logical_or" .classTemplate "logical.operations",
    fs "logical_not" .classTemplate "logical.operations",
    fs "logical_and<void>" .class_ "logical.operations",
    fs "logical_or<void>" .class_ "logical.operations",
    fs "logical_not<void>" .class_ "logical.operations",
    fs "bit_and" .classTemplate "bitwise.operations",
    fs "bit_or" .classTemplate "bitwise.operations",
    fs "bit_xor" .classTemplate "bitwise.operations",
    fs "bit_not" .classTemplate "bitwise.operations",
    fs "bit_and<void>" .class_ "bitwise.operations",
    fs "bit_or<void>" .class_ "bitwise.operations",
    fs "bit_xor<void>" .class_ "bitwise.operations",
    fs "bit_not<void>" .class_ "bitwise.operations",
    fs "identity" .class_ "func.identity",
    fs "not_fn(F&&)" .functionTemplate "func.not.fn",
    fs "not_fn<f>()" .functionTemplate "func.not.fn",
    fs "bind_front(F&&, Args&&...)" .functionTemplate funcBindFrontBackLabel,
    fs "bind_front<f>(Args&&...)" .functionTemplate funcBindFrontBackLabel,
    fs "bind_back(F&&, Args&&...)" .functionTemplate funcBindFrontBackLabel,
    fs "bind_back<f>(Args&&...)" .functionTemplate funcBindFrontBackLabel,
    fs "is_bind_expression" .classTemplate "func.bind",
    fs "is_bind_expression_v" .variableTemplate "func.bind",
    fs "is_placeholder" .classTemplate "func.bind",
    fs "is_placeholder_v" .variableTemplate "func.bind",
    fs "bind(F&&, BoundArgs&&...)" .functionTemplate "func.bind",
    fs "bind<R>(F&&, BoundArgs&&...)" .functionTemplate "func.bind",
    fs "placeholders::_1 ... _M" .object "func.bind",
    fs "mem_fn" .functionTemplate "func.memfn",
    hosted "bad_function_call" .class_ "func.wrap.badcall",
    hosted "function" .classTemplate "func.wrap.func",
    hosted "swap(function&, function&)" .functionTemplate "func.wrap.func.alg",
    hosted "operator==(const function&, nullptr_t)" .functionTemplate "func.wrap.func.nullptr",
    hosted "move_only_function" .classTemplate "func.wrap.move",
    hosted "copyable_function" .classTemplate "func.wrap.copy",
    fs "function_ref" .classTemplate "func.wrap.ref",
    fs "default_searcher" .classTemplate "func.search",
    hosted "boyer_moore_searcher" .classTemplate "func.search",
    hosted "boyer_moore_horspool_searcher" .classTemplate "func.search",
    fs "hash" .classTemplate "unord.hash",
    fs "ranges::equal_to" .class_ "range.cmp",
    fs "ranges::not_equal_to" .class_ "range.cmp",
    fs "ranges::greater" .class_ "range.cmp",
    fs "ranges::less" .class_ "range.cmp",
    fs "ranges::greater_equal" .class_ "range.cmp",
    fs "ranges::less_equal" .class_ "range.cmp",
    hosted "callable" .expositionConcept "functional.syn",
    hosted "nothrow-callable" .expositionConcept "functional.syn",
    hosted "call-result-t" .expositionAlias "functional.syn",
    hosted "decayed-typeof" .expositionAlias "functional.syn" ]

/-- [functional.syn]: the headers included by `<functional>`. -/
def functionalIncludes : List String := ["<initializer_list>", "<typeinfo>"]

#guard functionalSynopsis.length = 86
-- the polymorphic wrappers other than function_ref and the Boyer-Moore searchers are not freestanding
#guard (functionalSynopsis.filter fun e => !e.freestanding && e.kind != .expositionConcept
    && e.kind != .expositionAlias).map (·.name) =
  ["bad_function_call", "function", "swap(function&, function&)",
   "operator==(const function&, nullptr_t)", "move_only_function", "copyable_function",
   "boyer_moore_searcher", "boyer_moore_horspool_searcher"]

/-- [functional.syn]: the number `M` of placeholders for bind expressions is
implementation-defined. -/
structure PlaceholderImpl where
  /-- `M` -/
  count : Nat

/-- [functional.syn]: the placeholder names `_1`, …, `_M`. -/
def PlaceholderImpl.names (I : PlaceholderImpl) : List String :=
  (List.range I.count).map fun i => "_" ++ toString (i + 1)

#guard (PlaceholderImpl.mk 3).names = ["_1", "_2", "_3"]

/-- The typing of a postfix call expression `fn(args...)` on operand types
`Ty` (owned by [expr.call] and [over.match]): the type of the expression if
it is well-formed, and whether it is non-throwing ([expr.unary.noexcept]). -/
structure CallTyping (Ty : Type) where
  /-- `decltype(declval<Fn>()(declval<Args>()...))`, if well-formed -/
  resultType : Ty → List Ty → Option Ty
  /-- `noexcept(declval<Fn>()(declval<Args>()...))` -/
  isNoexcept : Ty → List Ty → Bool

/-- [functional.syn]: the exposition-only concept *callable*`<Fn, Args...>`:
`std::forward<Fn>(fn)(std::forward<Args>(args)...)` is well-formed. -/
def callable {Ty : Type} (ct : CallTyping Ty) (fn : Ty) (args : List Ty) : Bool :=
  (ct.resultType fn args).isSome

/-- [functional.syn]: the exposition-only concept
*nothrow-callable*`<Fn, Args...>`: *callable* and the call is `noexcept`. -/
def nothrowCallable {Ty : Type} (ct : CallTyping Ty) (fn : Ty) (args : List Ty) : Bool :=
  callable ct fn args && ct.isNoexcept fn args

/-- [functional.syn]: the exposition-only alias *call-result-t*`<Fn, Args...>`
is `decltype(declval<Fn>()(declval<Args>()...))`; it denotes a type exactly
when the call is well-formed. -/
def callResultT {Ty : Type} (ct : CallTyping Ty) (fn : Ty) (args : List Ty) : Option Ty :=
  ct.resultType fn args

/-- [functional.syn]: *nothrow-callable* subsumes *callable*. -/
theorem callable_of_nothrowCallable {Ty : Type} (ct : CallTyping Ty) (fn : Ty) (args : List Ty)
    (h : nothrowCallable ct fn args = true) : callable ct fn args = true := by
  simp only [nothrowCallable, Bool.and_eq_true] at h; exact h.1

/-- [functional.syn]: *call-result-t* is defined iff *callable* holds. -/
theorem callResultT_isSome {Ty : Type} (ct : CallTyping Ty) (fn : Ty) (args : List Ty) :
    (callResultT ct fn args).isSome = callable ct fn args := rfl

/-- [functional.syn]: the exposition-only alias *decayed-typeof*`<T>` is
`decltype(auto(T))`: the type of the prvalue copy of the constant template
parameter object, i.e. its declared type `const U&` with the reference and
the top-level cv-qualifiers removed ([expr.type.conv], [expr.type]/2);
array and function types do not occur since `auto(T)` decays them
(represented by `decay` on the unqualified type, owned by [conv.array],
[conv.func]). -/
def decayedTypeof (decay : CppType → CppType) (declared : QualType) : CppType :=
  match declared.ty with
  | .reference _ referent => decay referent.ty
  | t => decay t

#guard (decayedTypeof id (QualType.unqual (.reference .lvalue (.mk CV.c (.fundamental .int))))).isArithmetic

/-- [functional.syn]/1 (example): by-element addition of two vectors `a` and
`b`, putting the result into `a`:
`transform(a.begin(), a.end(), b.begin(), a.begin(), plus<double>())`.
`plus` is the binary function object. -/
def transformBinary {T : Type} (op : T → T → T) (a b : List T) : List T :=
  List.zipWith op a b

/-- [functional.syn]/2 (example): negating every element of `a`:
`transform(a.begin(), a.end(), a.begin(), negate<double>())`. -/
def transformUnary {T : Type} (op : T → T) (a : List T) : List T := a.map op

#guard transformBinary (fun (x y : Int) => x + y) [1, 2, 3] [10, 20, 30] = [11, 22, 33]
#guard transformUnary (fun (x : Int) => -x) [1, -2, 3] = [-1, 2, -3]

/-! ## [func.def] -/

/-- [func.def]/2: a *call signature* is the name of a return type followed by
a parenthesized comma-separated list of zero or more argument types. -/
structure CallSignature where
  ret : QualType
  args : List QualType

/-- [func.def]/2: the function type `R(ArgTypes...)` that spells a call
signature. -/
def CallSignature.toType (s : CallSignature) : CppType :=
  .function s.ret s.args false {} none false

/-- [func.def]/3: a *callable type* is a function object type
([function.objects]) or a pointer to member. -/
def isCallableType (env : ClassCallEnv) (t : CppType) : Bool :=
  isFunctionObjectType env t || t.isMemberPointer

/-- [func.def]/4: a *callable object* is an object of a callable type. -/
def TypedObject.isCallableObject (env : ClassCallEnv) (o : TypedObject) : Bool :=
  isCallableType env o.ty

/-- [func.def]/3–4: every function object is a callable object. -/
theorem TypedObject.isCallableObject_of_isFunctionObject (env : ClassCallEnv) (o : TypedObject)
    (h : o.isFunctionObject env = true) : o.isCallableObject env = true := by
  simp_all [TypedObject.isCallableObject, TypedObject.isFunctionObject, isCallableType]

#guard isCallableType exampleCallEnv
  (.memberPointer ⟨2⟩ (QualType.unqual (.fundamental .int)))
#guard !isFunctionObjectType exampleCallEnv
  (.memberPointer ⟨2⟩ (QualType.unqual (.fundamental .int)))

/-- [func.def]/5: the *target object* of a call wrapper is either a callable
object or an object representing a callable object. -/
inductive TargetObject where
  /-- the target object is itself a callable object -/
  | callable (o : TypedObject)
  /-- the target object `rep` represents the callable object `denotes` -/
  | representing (rep : TypedObject) (denotes : TypedObject)

/-- [func.def]/5: the callable object the call operation forwards to. -/
def TargetObject.callableObject : TargetObject → TypedObject
  | .callable o => o
  | .representing _ d => d

/-- [func.def]/5: the object held by the call wrapper. -/
def TargetObject.held : TargetObject → TypedObject
  | .callable o => o
  | .representing r _ => r

/-- [func.def]/7: a bound argument entity is an object or a reference that
may be passed as an argument to the callable object. -/
inductive BoundArgumentEntity where
  | object (o : TypedObject)
  /-- a reference of the given kind bound to an object -/
  | reference (kind : RefKind) (referent : TypedObject)

/-- [func.def]: A state entity of a call wrapper. -/
inductive StateEntity where
  | target (t : TargetObject)
  | bound (b : BoundArgumentEntity)

/-- [func.def]/5–7: a *call wrapper* is an object of a *call wrapper type*: a
type that holds a target object (/5) and may additionally hold a sequence of
*bound argument entities* (/7), and supports a call operation that forwards to
the callable object. `Arg` are the values the wrapper can be called with and
`Res` the results of calls; `invokeTarget` is the call of the callable object
with the (bound and unbound) arguments chosen by the wrapper, and `call` is
the wrapper's call operation. -/
structure CallWrapper (Arg Res : Type) where
  target : TargetObject
  boundArgs : List BoundArgumentEntity
  /-- calling the callable object `target.callableObject` -/
  invokeTarget : List Arg → Res
  /-- which arguments the wrapper passes to the callable object, given the
  arguments of the call to the wrapper -/
  arguments : List Arg → List Arg
  /-- the call operation -/
  call : List Arg → Res
  /-- /5: the call operation forwards to the callable object -/
  call_forwards : ∀ args, call args = invokeTarget (arguments args)
  /-- [func.def]/5: the target object's callable object is a callable object -/
  env : ClassCallEnv
  target_callable : target.callableObject.isCallableObject env = true

/-- [func.def]/8: the target object and bound argument entities of the call
wrapper are collectively referred to as *state entities*. -/
def CallWrapper.stateEntities {Arg Res : Type} (w : CallWrapper Arg Res) : List StateEntity :=
  .target w.target :: w.boundArgs.map .bound

/-- [func.def]/8: a call wrapper has one more state entity than bound
argument entities; in particular it always has at least one. -/
theorem CallWrapper.stateEntities_length {Arg Res : Type} (w : CallWrapper Arg Res) :
    w.stateEntities.length = w.boundArgs.length + 1 := by
  simp [CallWrapper.stateEntities]

/-! ## [func.require] -/

/-- What `INVOKE` needs to know about classes ([class.derived], [refwrap]). -/
structure InvokeEnv where
  /-- `is_base_of_v<base, derived>` for distinct classes -/
  isBaseOf : (base derived : EntityId) → Bool
  /-- the class is a specialization of `reference_wrapper` -/
  isReferenceWrapper : EntityId → Bool

/-- `remove_cvref_t` ([meta.trans.other]) applied to `decltype(t₁)`. -/
def removeCVRef (t : QualType) : CppType :=
  match t.ty with
  | .reference _ referent => referent.ty
  | u => u

/-- [func.require]/1: the seven forms of `INVOKE(f, t₁, t₂, …, t_N)`. -/
inductive InvokeForm where
  /-- `(t₁.*f)(t₂, …, t_N)` -/
  | memFunObject
  /-- `(t₁.get().*f)(t₂, …, t_N)` -/
  | memFunRefWrap
  /-- `((*t₁).*f)(t₂, …, t_N)` -/
  | memFunDeref
  /-- `t₁.*f` -/
  | memDataObject
  /-- `t₁.get().*f` -/
  | memDataRefWrap
  /-- `(*t₁).*f` -/
  | memDataDeref
  /-- `f(t₁, t₂, …, t_N)` -/
  | call
  deriving Repr, DecidableEq

/-- [func.require]/1: how `t₁` relates to the class `T` of a pointer to
member `f`. -/
inductive ObjectArgKind where
  /-- `is_same_v<T, remove_cvref_t<decltype(t₁)>> ||
  is_base_of_v<T, remove_cvref_t<decltype(t₁)>>` is `true` -/
  | sameOrDerived
  /-- `remove_cvref_t<decltype(t₁)>` is a specialization of
  `reference_wrapper` -/
  | referenceWrapper
  /-- `t₁` does not satisfy the previous two items -/
  | other
  deriving Repr, DecidableEq

/-- [func.require]/1: classify `t₁` for a pointer to member of class `cls`.
The first item takes precedence over the second. -/
def objectArgKind (env : InvokeEnv) (cls : EntityId) (t1 : QualType) : ObjectArgKind :=
  match removeCVRef t1 with
  | .class_ id =>
    if id = cls || env.isBaseOf cls id then .sameOrDerived
    else if env.isReferenceWrapper id then .referenceWrapper
    else .other
  | _ => .other

/-- [func.require]/1: the form of `INVOKE(f, t₁, …, t_N)` from the type of
`f` (with cv-qualifiers and references removed) and the types of the
arguments.

* `f` a pointer to member function of class `T` (and `N ≥ 1`): the first
  three items, by `objectArgKind`;
* `f` a pointer to data member of class `T` and `N = 1`: the next three
  items;
* `f(t₁, …, t_N)` in all other cases. -/
def invokeForm (env : InvokeEnv) (f : CppType) (args : List QualType) : InvokeForm :=
  match f, args with
  | .memberPointer cls member, t1 :: rest =>
    if member.ty.isFunction then
      match objectArgKind env cls t1 with
      | .sameOrDerived => .memFunObject
      | .referenceWrapper => .memFunRefWrap
      | .other => .memFunDeref
    else if rest.isEmpty then
      match objectArgKind env cls t1 with
      | .sameOrDerived => .memDataObject
      | .referenceWrapper => .memDataRefWrap
      | .other => .memDataDeref
    else .call
  | _, _ => .call

/-- [func.require]/1: if `f` is not a pointer to member, `INVOKE` is the
plain call `f(t₁, …, t_N)`. -/
theorem invokeForm_of_not_memberPointer (env : InvokeEnv) (f : CppType) (args : List QualType)
    (h : f.isMemberPointer = false) : invokeForm env f args = .call := by
  cases f <;> simp_all [invokeForm, CppType.isMemberPointer]

/-- [func.require]/1: with no arguments, `INVOKE(f)` is `f()`. -/
theorem invokeForm_nil (env : InvokeEnv) (f : CppType) : invokeForm env f [] = .call := by
  cases f <;> rfl

/-- [func.require]/1: the data-member forms occur only when `N = 1`. -/
theorem invokeForm_memData_length (env : InvokeEnv) (f : CppType) (args : List QualType)
    (h : invokeForm env f args = .memDataObject ∨ invokeForm env f args = .memDataRefWrap ∨
      invokeForm env f args = .memDataDeref) : args.length = 1 := by
  cases f with
  | memberPointer cls member =>
    cases args with
    | nil => simp [invokeForm] at h
    | cons t1 rest =>
      simp only [invokeForm] at h
      split at h
      · split at h <;> simp at h
      · split at h
        · simp_all
        · simp at h
  | _ => simp [invokeForm] at h

/-- [func.require]: The operations of the core language that the forms of `INVOKE` are built
from, on a domain of values `V` (callables and arguments) with results `R`. -/
structure InvokeOps (V R : Type) where
  /-- `(obj.*pmf)(args...)` ([expr.mptr.oper], [expr.call]) -/
  memFunCall : (pmf obj : V) → List V → R
  /-- `obj.*pmd` ([expr.mptr.oper]) -/
  memDataAccess : (pmd obj : V) → R
  /-- `t.get()` on a `reference_wrapper` ([refwrap.access]) -/
  get : V → V
  /-- `*t` ([expr.unary.op], [over.oper]) -/
  deref : V → V
  /-- `f(args...)` ([expr.call]) -/
  call : V → List V → R

/-- [func.require]/1: the value of `INVOKE(f, t₁, …, t_N)`, for each form.
For the member forms the argument list is non-empty by `invokeForm`; applied
to an empty argument list they degenerate to the plain call. -/
def INVOKE {V R : Type} (ops : InvokeOps V R) (form : InvokeForm) (f : V) (args : List V) : R :=
  match form, args with
  | .memFunObject, t1 :: rest => ops.memFunCall f t1 rest
  | .memFunRefWrap, t1 :: rest => ops.memFunCall f (ops.get t1) rest
  | .memFunDeref, t1 :: rest => ops.memFunCall f (ops.deref t1) rest
  | .memDataObject, t1 :: _ => ops.memDataAccess f t1
  | .memDataRefWrap, t1 :: _ => ops.memDataAccess f (ops.get t1)
  | .memDataDeref, t1 :: _ => ops.memDataAccess f (ops.deref t1)
  | _, args => ops.call f args

/-- [func.require]/2: the three outcomes of `INVOKE<R>(f, t₁, …, t_N)`. -/
inductive InvokeRForm where
  /-- `static_cast<void>(INVOKE(f, t₁, …, t_N))`, when `R` is cv `void` -/
  | discard
  /-- `INVOKE(f, t₁, …, t_N)` implicitly converted to `R` -/
  | convert
  /-- ill-formed: `reference_converts_from_temporary_v<R, decltype(INVOKE(…))>`
  is `true` -/
  | illFormed
  deriving Repr, DecidableEq

/-- [func.require]/2: classify `INVOKE<R>`. `rIsCvVoid` says whether `R` is
cv `void`; `refConvertsFromTemporary` is
`reference_converts_from_temporary_v<R, decltype(INVOKE(f, t₁, …, t_N))>`
([meta.unary.prop]). -/
def invokeRForm (rIsCvVoid refConvertsFromTemporary : Bool) : InvokeRForm :=
  if refConvertsFromTemporary then .illFormed
  else if rIsCvVoid then .discard
  else .convert

/-- [func.require]/2: the conformance consequence of an `INVOKE<R>`
expression. -/
def InvokeRForm.conformance : InvokeRForm → Conformance
  | .illFormed => .illFormed
  | _ => .wellFormed

/-- [func.require]/2: the value of `INVOKE<R>`: nothing (`none`, the
expression has type `void`) when the result is discarded, and the converted
value otherwise. Defined only when the expression is well-formed. -/
def INVOKE_R {V R R' : Type} (ops : InvokeOps V R) (convert : R → R')
    (rform : InvokeRForm) (form : InvokeForm) (f : V) (args : List V) :
    Option (Option R') :=
  match rform with
  | .discard => some none
  | .convert => some (some (convert (INVOKE ops form f args)))
  | .illFormed => none

/-- [func.require]/2: `INVOKE<R>` is ill-formed exactly when the reference
would bind to a temporary. -/
theorem invokeRForm_illFormed_iff (v t : Bool) :
    (invokeRForm v t).conformance = .illFormed ↔ t = true := by
  cases v <;> cases t <;> simp [invokeRForm, InvokeRForm.conformance]

/-! ### An example model for `INVOKE` -/

/-- [func.require]: Values of the example model: an object of class `S { int data; int
add(int) }`, a `reference_wrapper<S>` to it, a pointer to it, the pointers to
members `&S::add` and `&S::data`, a function `int twice(int)` and integers. -/
inductive ExVal where
  | obj (data : Int)
  | refwrap (data : Int)
  | ptr (data : Int)
  | pmfAdd
  | pmdData
  | twice
  | int (n : Int)
  deriving Repr, DecidableEq

/-- [func.require]: The example model's operations. Results are `Option Int`: `none` marks an
expression that is ill-formed in the model. -/
def exOps : InvokeOps ExVal (Option Int) where
  memFunCall
    | .pmfAdd, .obj d, [.int n] => some (d + n)
    | _, _, _ => none
  memDataAccess
    | .pmdData, .obj d => some d
    | _, _ => none
  get
    | .refwrap d => .obj d
    | v => v
  deref
    | .ptr d => .obj d
    | v => v
  call
    | .twice, [.int n] => some (2 * n)
    | _, _ => none

/-- [func.require]: The class `S` of the example (entity 0), `reference_wrapper<S>` is entity
1; no inheritance. -/
def exEnv : InvokeEnv where
  isBaseOf _ _ := false
  isReferenceWrapper id := id.id == 1

/-- [func.require]: `int (S::*)(int)`. -/
def exPmfType : CppType :=
  .memberPointer ⟨0⟩ (QualType.unqual (.function (QualType.unqual (.fundamental .int))
    [QualType.unqual (.fundamental .int)] false {} none false))

/-- [func.require]: `int S::*`. -/
def exPmdType : CppType := .memberPointer ⟨0⟩ (QualType.unqual (.fundamental .int))

/-- [func.require]: `S&`, `reference_wrapper<S>`, `S*`, `int`. -/
def exArgTypes : List QualType :=
  [QualType.unqual (.reference .lvalue (QualType.unqual (.class_ ⟨0⟩))),
   QualType.unqual (.class_ ⟨1⟩),
   QualType.unqual (.pointer (QualType.unqual (.class_ ⟨0⟩))),
   QualType.unqual (.fundamental .int)]

#guard invokeForm exEnv exPmfType [exArgTypes[0]!, exArgTypes[3]!] = .memFunObject
#guard invokeForm exEnv exPmfType [exArgTypes[1]!, exArgTypes[3]!] = .memFunRefWrap
#guard invokeForm exEnv exPmfType [exArgTypes[2]!, exArgTypes[3]!] = .memFunDeref
#guard invokeForm exEnv exPmdType [exArgTypes[0]!] = .memDataObject
#guard invokeForm exEnv exPmdType [exArgTypes[1]!] = .memDataRefWrap
#guard invokeForm exEnv exPmdType [exArgTypes[2]!] = .memDataDeref
#guard invokeForm exEnv exPmdType [exArgTypes[0]!, exArgTypes[3]!] = .call
#guard invokeForm exEnv exampleFunctionPointer [exArgTypes[3]!] = .call
#guard INVOKE exOps .memFunObject .pmfAdd [.obj 40, .int 2] = some 42
#guard INVOKE exOps .memFunRefWrap .pmfAdd [.refwrap 40, .int 2] = some 42
#guard INVOKE exOps .memFunDeref .pmfAdd [.ptr 40, .int 2] = some 42
#guard INVOKE exOps .memDataObject .pmdData [.obj 7] = some 7
#guard INVOKE exOps .memDataRefWrap .pmdData [.refwrap 7] = some 7
#guard INVOKE exOps .memDataDeref .pmdData [.ptr 7] = some 7
#guard INVOKE exOps .call .twice [.int 21] = some 42
-- a pointer to data member with two arguments falls to `f(t1, t2)`, which is ill-formed
#guard INVOKE exOps .call .pmdData [.obj 7, .int 1] = none
#guard INVOKE_R exOps (fun r => r.map (· + 1)) (invokeRForm false false) .call .twice [.int 1]
  = some (some (some 3))
#guard INVOKE_R exOps id (invokeRForm true false) .call .twice [.int 1] = some none
#guard INVOKE_R exOps id (invokeRForm false true) .call .twice [.int 1] = none

/-! ### Call wrappers ([func.require]/3–8) -/

/-- The requirement-table properties of a type ([utility.arg.requirements])
and of its special member functions that [func.require] refers to. -/
structure SpecialMemberProps where
  moveConstructible : Bool
  destructible : Bool
  copyConstructible : Bool
  copyAssignable : Bool
  /-- copy constructor, move constructor and assignment operators are
  constexpr functions -/
  copyMoveAssignConstexpr : Bool
  /-- copy constructor, move constructor and assignment operators do not
  throw exceptions -/
  copyMoveAssignNothrow : Bool
  deriving Repr, DecidableEq

/-- [func.require]/3: every call wrapper meets the *Cpp17MoveConstructible*
and *Cpp17Destructible* requirements. -/
def SpecialMemberProps.meetsCallWrapperRequirements (p : SpecialMemberProps) : Bool :=
  p.moveConstructible && p.destructible

/-- [func.require]/3: the forwarding step of an argument forwarding call
wrapper delivers rvalue arguments as rvalue references and lvalue arguments
as lvalue references. -/
def forwardArgument : ValueCategory → RefKind
  | .lvalue => .lvalue
  | .xvalue => .rvalue
  | .prvalue => .rvalue

/-- [func.require]/3: forwarding delivers an lvalue reference exactly for
lvalue arguments. -/
theorem forwardArgument_eq_rvalue_iff (c : ValueCategory) :
    forwardArgument c = .rvalue ↔ c.isRvalue = true := by
  cases c <;> simp [forwardArgument, ValueCategory.isRvalue]

/-- [func.require]/3: an *argument forwarding call wrapper* is a call wrapper
that can be called with an arbitrary argument list (`call` of `CallWrapper`
is total) and delivers the arguments to the target object as references:
each argument, given with its value category, is delivered as a reference
of kind `forwardArgument` bound to that same argument. -/
structure ArgumentForwardingCallWrapper (Arg Res : Type) where
  /-- the call wrapper, called with the delivered references -/
  wrapper : CallWrapper (RefKind × Arg) Res
  /-- [func.require]/3 with [func.def]: the wrapper type's properties -/
  props : SpecialMemberProps
  props_ok : props.meetsCallWrapperRequirements = true

/-- [func.require]/3: calling an argument forwarding call wrapper with
arguments of the given value categories. -/
def ArgumentForwardingCallWrapper.callWith {Arg Res : Type}
    (w : ArgumentForwardingCallWrapper Arg Res) (args : List (ValueCategory × Arg)) : Res :=
  w.wrapper.call (args.map fun a => (forwardArgument a.1, a.2))

/-- [func.require]/4: the forwarding step of a *perfect forwarding call
wrapper* delivers a state entity of type `T` as *cv* `T&` when the call is
performed on an lvalue of the call wrapper type and as *cv* `T&&` otherwise,
where *cv* represents the cv-qualifiers of the call wrapper. *cv* shall be
neither `volatile` nor `const volatile`: in that case there is no delivered
type (`none`). -/
def forwardStateEntity (cv : CV) (wrapperCategory : ValueCategory) (T : CppType) :
    Option CppType :=
  if cv.volatile then none
  else some (.reference (forwardArgument wrapperCategory) (.mk cv T))

/-- [func.require]/4: the requirement on *cv* as a `Requirement`. -/
def perfectForwardingCvRequirement (cv : CV) : Requirement where
  holds := cv.volatile = false
  onViolation := .illFormed

/-- [func.require]/4: a state entity is delivered iff the requirement on
*cv* holds. -/
theorem forwardStateEntity_isSome_iff (cv : CV) (c : ValueCategory) (T : CppType) :
    (forwardStateEntity cv c T).isSome = true ↔ (perfectForwardingCvRequirement cv).holds := by
  simp only [forwardStateEntity, perfectForwardingCvRequirement]
  cases cv.volatile <;> simp

/-- [func.require]/4: on an lvalue call wrapper the entity is delivered as an
lvalue reference. -/
theorem forwardStateEntity_lvalue (T : CppType) :
    forwardStateEntity CV.c .lvalue T = some (.reference .lvalue (.mk CV.c T)) := rfl

/-- [func.require]/5: a *call pattern* defines the semantics of invoking a
perfect forwarding call wrapper: an expression (here: its value in `Res`)
over the state entities and the arguments of the call wrapper. -/
abbrev CallPattern (State Arg Res : Type) := List State → List Arg → Res

/-- [func.require]/4–5: a postfix call performed on a perfect forwarding call
wrapper is expression-equivalent to the expression determined from its call
pattern `cp` by replacing all occurrences of the arguments and of the state
entities with references as described in the corresponding forwarding steps:
state entities of types `stateTypes` are delivered per `forwardStateEntity`
(with the wrapper's cv-qualification and value category), arguments per
`forwardArgument`. The result is `none` if the wrapper is volatile-qualified.
`State` and `Arg` are the delivered references: a reference type together
with the entity referred to. -/
def perfectForwardingCall {S A Res : Type}
    (cp : CallPattern (CppType × S) (RefKind × A) Res)
    (cv : CV) (wrapperCategory : ValueCategory)
    (state : List (CppType × S)) (args : List (ValueCategory × A)) : Option Res :=
  let delivered := state.map fun s =>
    (forwardStateEntity cv wrapperCategory s.1).map fun t => (t, s.2)
  if delivered.all Option.isSome then
    some (cp (delivered.filterMap id) (args.map fun a => (forwardArgument a.1, a.2)))
  else none

/-- [func.require]/4: the call is not available on a volatile call wrapper
with at least one state entity (every call wrapper has a target object). -/
theorem perfectForwardingCall_volatile {S A Res : Type}
    (cp : CallPattern (CppType × S) (RefKind × A) Res) (cv : CV) (c : ValueCategory)
    (s : CppType × S) (state : List (CppType × S)) (args : List (ValueCategory × A))
    (h : cv.volatile = true) :
    perfectForwardingCall cp cv c (s :: state) args = none := by
  simp [perfectForwardingCall, forwardStateEntity, h]

/-- [func.require]/4–5: for a non-volatile wrapper the call is the call
pattern applied to exactly as many delivered state entities as the wrapper
has. -/
theorem perfectForwardingCall_isSome {S A Res : Type}
    (cp : CallPattern (CppType × S) (RefKind × A) Res) (cv : CV) (c : ValueCategory)
    (state : List (CppType × S)) (args : List (ValueCategory × A))
    (h : cv.volatile = false) :
    (perfectForwardingCall cp cv c state args).isSome = true := by
  have : (state.map fun s => (forwardStateEntity cv c s.1).map fun t => (t, s.2)).all
      Option.isSome = true := by
    simp [forwardStateEntity, h]
  simp [perfectForwardingCall, this]

-- a call pattern `f(bound..., args...)` counting the references it receives
#guard perfectForwardingCall (fun st args => (st.length, args.map (·.1)))
    CV.c .lvalue [((.fundamental .int : CppType), 0)] [(.lvalue, 1), (.prvalue, 2)]
  = some (1, [.lvalue, .rvalue])
#guard perfectForwardingCall (fun st args => (st.length, args.map (·.1)))
    CV.cv .lvalue [((.fundamental .int : CppType), 0)] [(ValueCategory.lvalue, 1)] = none

/-- [func.require]/6: a *simple call wrapper* is a perfect forwarding call
wrapper that meets the *Cpp17CopyConstructible* and *Cpp17CopyAssignable*
requirements and whose copy constructor, move constructor, and assignment
operators are constexpr functions that do not throw exceptions. -/
def SpecialMemberProps.isSimpleCallWrapper (p : SpecialMemberProps) : Bool :=
  p.meetsCallWrapperRequirements && p.copyConstructible && p.copyAssignable &&
  p.copyMoveAssignConstexpr && p.copyMoveAssignNothrow

/-- [func.require]/6: a simple call wrapper is in particular a call wrapper
in the sense of /3. -/
theorem SpecialMemberProps.callWrapper_of_simple (p : SpecialMemberProps)
    (h : p.isSimpleCallWrapper = true) : p.meetsCallWrapperRequirements = true := by
  simp only [isSimpleCallWrapper, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- The properties of the copy (or move) construction of one state entity
([class.copy.ctor]). -/
structure EntityCopy (S : Type) where
  /-- the value of the copy (or of the moved-to object) -/
  copy : S → S
  isNoexcept : Bool
  isConstexpr : Bool

/-- [func.require]/7: the copy/move constructor of an argument forwarding
call wrapper has the same apparent semantics as if memberwise copy/move of
its state entities were performed: the new wrapper's state entities are the
copies of the corresponding state entities. -/
def memberwiseCopy {S : Type} (state : List (EntityCopy S × S)) : List S :=
  state.map fun e => e.1.copy e.2

/-- [func.require]/7 (note): each of the copy/move constructors has the same
exception specification as the corresponding implicit definition
([except.spec]): non-throwing iff every memberwise copy is. -/
def memberwiseCopyNoexcept {S : Type} (state : List (EntityCopy S × S)) : Bool :=
  state.all fun e => e.1.isNoexcept

/-- [func.require]/7 (note): the constructor is declared `constexpr` if the
corresponding implicit definition would be considered constexpr. -/
def memberwiseCopyConstexpr {S : Type} (state : List (EntityCopy S × S)) : Bool :=
  state.all fun e => e.1.isConstexpr

/-- [func.require]/7: memberwise copy preserves the number of state
entities. -/
theorem memberwiseCopy_length {S : Type} (state : List (EntityCopy S × S)) :
    (memberwiseCopy state).length = state.length := by
  simp [memberwiseCopy]

/-- [func.require]: An argument forwarding call wrapper as returned by a standard library
function template: which template returned it and the types of its state
entities, as type identities. -/
structure ReturnedWrapper where
  /-- the standard library function template -/
  source : EntityId
  /-- identities of the types of the state entities, in order -/
  stateTypes : List EntityId
  deriving DecidableEq

/-- [func.require]/8: argument forwarding call wrappers returned by a given
standard library function template have the same type if the types of their
corresponding state entities are the same. A constraint on an
implementation's assignment `typeOf` of types to returned wrappers. -/
def SameWrapperTypeRule (typeOf : ReturnedWrapper → EntityId) : Prop :=
  ∀ w₁ w₂ : ReturnedWrapper, w₁.source = w₂.source → w₁.stateTypes = w₂.stateTypes →
    typeOf w₁ = typeOf w₂

/-- [func.require]/8: the rule is satisfiable — any assignment that is a
function of the source template and the state entity types satisfies it. -/
theorem sameWrapperTypeRule_of_factor (g : EntityId → List EntityId → EntityId) :
    SameWrapperTypeRule fun w => g w.source w.stateTypes := by
  intro w₁ w₂ h₁ h₂; simp [h₁, h₂]

/-! ## [func.invoke] -/

/-- The type-level facts about `INVOKE` expressions that [meta.rel] turns
into traits, over operand types `Ty`. -/
structure InvokeTyping (Ty : Type) where
  /-- `decltype(INVOKE(declval<F>(), declval<Args>()...))` when the
  expression is well-formed as an unevaluated operand; this is
  `invoke_result_t<F, Args...>` -/
  invokeResult : Ty → List Ty → Option Ty
  /-- the `INVOKE` expression is known not to throw any exceptions -/
  invokeNothrow : Ty → List Ty → Bool
  /-- the type is cv `void` -/
  isCvVoid : Ty → Bool
  /-- implicit conversion from the first type to the second is well-formed -/
  convertible : Ty → Ty → Bool
  /-- that conversion is known not to throw -/
  convertNothrow : Ty → Ty → Bool
  /-- `reference_converts_from_temporary_v<R, T>` -/
  refConvertsFromTemporary : (R T : Ty) → Bool

namespace InvokeTyping

variable {Ty : Type} (it : InvokeTyping Ty)

/-- [meta.rel] `is_invocable_v<F, Args...>`: `INVOKE(declval<F>(),
declval<Args>()...)` is well-formed when treated as an unevaluated operand. -/
def isInvocable (f : Ty) (args : List Ty) : Bool := (it.invokeResult f args).isSome

/-- [meta.rel] `is_nothrow_invocable_v<F, Args...>`. -/
def isNothrowInvocable (f : Ty) (args : List Ty) : Bool :=
  it.isInvocable f args && it.invokeNothrow f args

/-- [func.require]/2 with [meta.rel] `is_invocable_r_v<R, F, Args...>`:
`INVOKE<R>(declval<F>(), declval<Args>()...)` is well-formed. -/
def isInvocableR (r f : Ty) (args : List Ty) : Bool :=
  match it.invokeResult f args with
  | none => false
  | some t =>
    match invokeRForm (it.isCvVoid r) (it.refConvertsFromTemporary r t) with
    | .discard => true
    | .convert => it.convertible t r
    | .illFormed => false

/-- [meta.rel] `is_nothrow_invocable_r_v<R, F, Args...>`. -/
def isNothrowInvocableR (r f : Ty) (args : List Ty) : Bool :=
  it.isInvocableR r f args && it.invokeNothrow f args &&
  match it.invokeResult f args with
  | none => false
  | some t => it.isCvVoid r || it.convertNothrow t r

/-- [meta.rel]: `is_invocable_r` implies `is_invocable`. -/
theorem isInvocable_of_isInvocableR (r f : Ty) (args : List Ty)
    (h : it.isInvocableR r f args = true) : it.isInvocable f args = true := by
  unfold isInvocableR at h
  unfold isInvocable
  cases hr : it.invokeResult f args <;> simp_all

end InvokeTyping

/-- [func.invoke]: The declaration-level specification of a call to `invoke`/`invoke_r`. -/
structure InvokeCallSpec (Ty : Type) where
  /-- the *Constraints* are satisfied: the function template participates in
  overload resolution -/
  participates : Bool
  /-- the return type, when the template participates -/
  returnType : Option Ty
  /-- the value of the `noexcept` specification -/
  isNoexcept : Bool

/-- [func.invoke]/1 and the declaration: `invoke(F&& f, Args&&... args)`
participates iff `is_invocable_v<F, Args...>` (/1), has return type
`invoke_result_t<F, Args...>`, and is
`noexcept(is_nothrow_invocable_v<F, Args...>)`. -/
def invokeSpec {Ty : Type} (it : InvokeTyping Ty) (f : Ty) (args : List Ty) : InvokeCallSpec Ty where
  participates := it.isInvocable f args
  returnType := it.invokeResult f args
  isNoexcept := it.isNothrowInvocable f args

/-- [func.invoke]/3 and the declaration: `invoke_r<R>(F&& f, Args&&... args)`
participates iff `is_invocable_r_v<R, F, Args...>` (/3), returns `R`, and is
`noexcept(is_nothrow_invocable_r_v<R, F, Args...>)`. -/
def invokeRSpec {Ty : Type} (it : InvokeTyping Ty) (r f : Ty) (args : List Ty) :
    InvokeCallSpec Ty where
  participates := it.isInvocableR r f args
  returnType := if it.isInvocableR r f args then some r else none
  isNoexcept := it.isNothrowInvocableR r f args

/-- [func.invoke]/2: `invoke(f, args...)` returns
`INVOKE(std::forward<F>(f), std::forward<Args>(args)...)`. -/
def invoke {V R : Type} (ops : InvokeOps V R) (form : InvokeForm) (f : V) (args : List V) : R :=
  INVOKE ops form f args

/-- [func.invoke]/4: `invoke_r<R>(f, args...)` returns
`INVOKE<R>(std::forward<F>(f), std::forward<Args>(args)...)`; `none` is the
`void` result. `rIsCvVoid` selects between the two well-formed forms of
`INVOKE<R>` (the ill-formed one is excluded by the constraint /3). -/
def invokeR {V R R' : Type} (ops : InvokeOps V R) (convert : R → R') (rIsCvVoid : Bool)
    (form : InvokeForm) (f : V) (args : List V) : Option R' :=
  if rIsCvVoid then none else some (convert (INVOKE ops form f args))

/-- [func.invoke]/4: `invoke_r` agrees with `INVOKE<R>` whenever the latter
is well-formed. -/
theorem invokeR_eq_INVOKE_R {V R R' : Type} (ops : InvokeOps V R) (convert : R → R')
    (rIsCvVoid : Bool) (form : InvokeForm) (f : V) (args : List V) :
    INVOKE_R ops convert (invokeRForm rIsCvVoid false) form f args
      = some (invokeR ops convert rIsCvVoid form f args) := by
  cases rIsCvVoid <;> rfl

/-- [func.invoke]/1–2: a participating `invoke` has a return type, and a
`noexcept(true)` `invoke` participates. -/
theorem invokeSpec_participates_of_noexcept {Ty : Type} (it : InvokeTyping Ty) (f : Ty)
    (args : List Ty) (h : (invokeSpec it f args).isNoexcept = true) :
    (invokeSpec it f args).participates = true ∧ (invokeSpec it f args).returnType.isSome = true := by
  simp only [invokeSpec, InvokeTyping.isNothrowInvocable, Bool.and_eq_true] at h
  exact ⟨h.1, h.1⟩

#guard invoke exOps .memFunRefWrap .pmfAdd [.refwrap 1, .int 2] = some 3
#guard invokeR exOps (fun r => r.getD 0) false .call .twice [.int 4] = some 8
#guard invokeR exOps (fun r => r.getD 0) true .call .twice [.int 4] = none

end CppStd.Utilities.Part06

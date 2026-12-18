import CppStd.Expressions.Part03.Sub

/-!
# [expr.call] Function call
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

/-! ## Grammar and the callee ([expr.call]/1, /3) -/

#guard rules.find? "function-call-expression" ==
  some ⟨"function-call-expression", "expr.call",
    [[.nt "postfix-expression", .t "(", .opt (.nt "expression-list"), .t ")"]]⟩

/-- Why a function call is ill-formed. -/
inductive CallError where
  /-- The postfix-expression does not have function type or function pointer type. -/
  | notFunction
  /-- For a call to a non-member or static member function, `E` is neither an
  lvalue that refers to a function nor a prvalue of function pointer type. -/
  | badCalleeCategory
  /-- Name lookup found no declaration; no function is implicitly declared. -/
  | lookupFailed
  /-- A parameter has incomplete or abstract class type. -/
  | badParameterType
  /-- A non-void prvalue result type is incomplete. -/
  | incompleteResult
  /-- Recursive call to `main`. -/
  | callToMain
  deriving Repr, DecidableEq, Inhabited

/-- [expr.call]/1: the type of the function called, if `E` has function type
or function pointer type. -/
def calleeFunctionType? (E : Expr) : Option CppType := QualType.functionType? E.ty

/-- [expr.call]/1: for a call to a non-member function or to a static member
function, `E` shall be either an lvalue that refers to a function (the
function-to-pointer conversion is suppressed) or a prvalue of function pointer
type. -/
def nonMemberCalleeOk (E : Expr) : Bool :=
  (E.isLvalue && E.ty.ty.isFunction) || (E.isPrvalue && QualType.isFunctionPointer E.ty)

/-- [expr.call]/1 and /3: static checking of the callee for a non-member or
static member call named by `lookup?`. -/
def checkNonMemberCallee (lookup? : Option CppType) (E : Expr) : Except CallError CppType :=
  if lookup?.isNone then Except.error .lookupFailed
  else if nonMemberCalleeOk E then
    match calleeFunctionType? E with
    | some f => Except.ok f
    | none => Except.error .notFunction
  else Except.error .badCalleeCategory

/-- No function is implicitly declared: a call to a name that lookup does not
find is ill-formed, whatever the expression `E`. -/
example (E : Expr) : checkNonMemberCallee none E = Except.error .lookupFailed := rfl

/-- A prvalue of function pointer type naming a found function is a valid callee. -/
example : checkNonMemberCallee (some (.function (.mk {} (CppType.fundamental .void)) [] false {} none false))
    (Expr.ofType (QualType.ptrTo (.mk {} (.function (.mk {} (CppType.fundamental .int)) [] false {} none false))) .prvalue) =
  Except.ok (.function (.mk {} (CppType.fundamental .int)) [] false {} none false) := rfl

/-- An lvalue of class type is not a valid callee. -/
example (c : EntityId) : checkNonMemberCallee (some (.fundamental .void))
    (Expr.ofType (.mk {} (CppType.class_ c)) .lvalue) = Except.error .badCalleeCategory := by
  simp [checkNonMemberCallee, nonMemberCalleeOk, Expr.isLvalue, Expr.isPrvalue, Expr.ofType,
    calleeFunctionType?, QualType.functionType?, QualType.ty, CppType.isFunction]

/-! ## Which function is called ([expr.call]/2, /5) -/

/-- A function as the call rules need it. -/
structure FuncInfo where
  /-- Virtual member function ([class.virtual]). -/
  isVirtual : Bool := false
  /-- Static member function. -/
  isStaticMember : Bool := false
  /-- Return type. -/
  ret : QualType := .mk {} (CppType.fundamental .void)
  /-- Precondition assertions ([dcl.contract.func]), in order. -/
  pre : List String := []
  /-- Postcondition assertions, in order. -/
  post : List String := []
  deriving Inhabited

abbrev FuncId := Nat

/-- The facts about a call that determine which function is called. -/
structure CallTarget (funcs : FuncId → FuncInfo) where
  /-- The statically chosen function. -/
  static : FuncId
  /-- The call is through a (possibly implicit) class member access expression
  whose id-expression is not a qualified-id. -/
  memberAccess : Bool
  /-- The final overrider in the dynamic type of the object expression
  ([class.virtual]). -/
  finalOverrider : FuncId → FuncId

/-- [expr.call]/2: a *virtual function call* is a call through a member access
expression whose id-expression is not a qualified-id, to a virtual function. -/
def CallTarget.isVirtualCall (funcs : FuncId → FuncInfo) (t : CallTarget funcs) : Bool :=
  t.memberAccess && (funcs t.static).isVirtual

/-- [expr.call]/2: if the selected function is non-virtual, or if `E` is a
class-member-access-expression whose id-expression is a qualified-id, the
statically chosen function is called; otherwise its final overrider in the
dynamic type of the object expression is called. -/
def CallTarget.actual (funcs : FuncId → FuncInfo) (t : CallTarget funcs) : FuncId :=
  if t.isVirtualCall funcs then t.finalOverrider t.static else t.static

theorem CallTarget.actual_of_qualified (funcs : FuncId → FuncInfo) (t : CallTarget funcs)
    (h : t.memberAccess = false) : t.actual funcs = t.static := by
  simp [CallTarget.actual, CallTarget.isVirtualCall, h]

theorem CallTarget.actual_of_nonvirtual (funcs : FuncId → FuncInfo) (t : CallTarget funcs)
    (h : (funcs t.static).isVirtual = false) : t.actual funcs = t.static := by
  simp [CallTarget.actual, CallTarget.isVirtualCall, h]

theorem CallTarget.actual_of_virtual (funcs : FuncId → FuncInfo) (t : CallTarget funcs)
    (h : t.isVirtualCall funcs = true) : t.actual funcs = t.finalOverrider t.static := by
  simp [CallTarget.actual, h]

/-! ## Contract assertions ([expr.call]/5) -/

/-- [expr.call]/5: the precondition assertions of a function call, in order:
for a virtual member call those of the statically chosen function, then those
of the function actually called. -/
def callPreconditions (funcs : FuncId → FuncInfo) (t : CallTarget funcs) : List String :=
  (if t.isVirtualCall funcs then (funcs t.static).pre else []) ++ (funcs (t.actual funcs)).pre

/-- [expr.call]/5: the postcondition assertions, in order: those of the
function actually called, then for a virtual member call those of the
statically chosen function. -/
def callPostconditions (funcs : FuncId → FuncInfo) (t : CallTarget funcs) : List String :=
  (funcs (t.actual funcs)).post ++ (if t.isVirtualCall funcs then (funcs t.static).post else [])

/-- A non-virtual call asserts exactly the assertions of the called function. -/
theorem callPreconditions_nonvirtual (funcs : FuncId → FuncInfo) (t : CallTarget funcs)
    (h : t.isVirtualCall funcs = false) : callPreconditions funcs t = (funcs t.static).pre := by
  simp [callPreconditions, h, CallTarget.actual, h]

theorem callPostconditions_nonvirtual (funcs : FuncId → FuncInfo) (t : CallTarget funcs)
    (h : t.isVirtualCall funcs = false) : callPostconditions funcs t = (funcs t.static).post := by
  simp [callPostconditions, h, CallTarget.actual, h]

/-! ## Call-compatible types ([expr.call]/6) -/

/-- Function pointer conversion ([conv.fctptr]): "pointer to noexcept F" converts
to "pointer to F" with the exception specification dropped. -/
def FunctionPointerConvertible (F G : CppType) : Prop :=
  ∃ ret ps va cv rf, F = .function ret ps va cv rf true ∧ G = .function ret ps va cv rf false

/-- [expr.call]/6: `T_call` is *call-compatible* with `T_func` if it is the
same type or "pointer to `T_func`" converts to "pointer to `T_call`" via a
function pointer conversion. -/
def CallCompatible (Tcall Tfunc : CppType) : Prop :=
  Tcall = Tfunc ∨ FunctionPointerConvertible Tfunc Tcall

/-- The note of [expr.call]/6: the expression may have the type of a
potentially-throwing function while the called function is non-throwing. -/
theorem callCompatible_noexcept_callee (ret : QualType) (ps : List QualType) (va : Bool) (cv : CV)
    (rf : RefQualifier) :
    CallCompatible (.function ret ps va cv rf false) (.function ret ps va cv rf true) :=
  Or.inr ⟨ret, ps, va, cv, rf, rfl, rfl⟩

/-- Calling through the same type is call-compatible. -/
theorem callCompatible_self (T : CppType) : CallCompatible T T := Or.inl rfl

/-- A function whose type differs in its parameter list is not call-compatible
with the definition's type. -/
theorem callCompatible_params (ret : QualType) (p q : List QualType) :
    p.length ≠ q.length →
    ¬ CallCompatible (.function ret p false {} none false) (.function ret q false {} none false) := by
  intro hn h
  rcases h with h | ⟨_, _, _, _, _, hF, _⟩
  · injection h with _ hp _ _ _ _; exact hn (congrArg List.length hp)
  · injection hF with _ _ _ _ _ h6; exact Bool.noConfusion h6

/-- The exception specification is the only thing a function pointer
conversion may change: a non-throwing definition is reached through a
potentially-throwing type with the same components, or through its own type. -/
theorem callCompatible_noexcept_same_shape {ret ret' ps ps' va va' cv cv' rf rf' n}
    (h : CallCompatible (.function ret' ps' va' cv' rf' n) (.function ret ps va cv rf true)) :
    (n = false ∧ ret = ret' ∧ ps = ps' ∧ va = va' ∧ cv = cv' ∧ rf = rf') ∨
      (n = true ∧ ret = ret' ∧ ps = ps' ∧ va = va' ∧ cv = cv' ∧ rf = rf') := by
  rcases h with h | ⟨r, p, v, c, q, hF, hG⟩
  · injection h with h1 h2 h3 h4 h5 h6; exact Or.inr ⟨h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  · injection hF with f1 f2 f3 f4 f5 _
    injection hG with g1 g2 g3 g4 g5 g6
    exact Or.inl ⟨g6, f1.trans g1.symm, f2.trans g2.symm, f3.trans g3.symm, f4.trans g4.symm, f5.trans g5.symm⟩

/-- [expr.call]/6: calling a function through an expression whose function
type is not call-compatible with the type of the definition has undefined
behavior ([expr.call.different.type]). -/
def callThroughIncompatibleType (Tcall Tfunc : CppType) (h : ¬ CallCompatible Tcall Tfunc) : BehaviorClass :=
  .undefined

/-- A call through a call-compatible type is not undefined by this rule. -/
theorem callCompatible_not_undefined (Tcall Tfunc : CppType) (h : CallCompatible Tcall Tfunc) :
    ∀ h', callThroughIncompatibleType Tcall Tfunc h' = .defined := fun h' => absurd h h'

/-! ## Initialization of parameters ([expr.call]/7) -/

/-- How parameter `i` is initialized. -/
inductive ParamInit where
  /-- From the corresponding argument (after prepending the implied object
  argument, if any). -/
  | fromArg (i : Nat)
  /-- From its default argument. -/
  | defaultArg
  /-- No corresponding argument and no default argument: ill-formed. -/
  | missing
  deriving Repr, DecidableEq, Inhabited

/-- [expr.call]/7: each parameter is initialized with its corresponding
argument, or with its default argument if there is none. For an explicit
object member function with an implied object argument, the implied object
argument is prepended to the arguments. `defaults` lists the parameters that
have a default argument. -/
def initParams (nParams : Nat) (defaults : List Nat) (impliedObject : Bool) (args : List Expr) :
    List ParamInit :=
  let nArgs := args.length + (if impliedObject = true then 1 else 0)
  (List.range nParams).map fun i =>
    if i < nArgs then .fromArg i else if i ∈ defaults then .defaultArg else .missing

theorem initParams_length (n : Nat) (defaults : List Nat) (b : Bool) (args : List Expr) :
    (initParams n defaults b args).length = n := by
  simp [initParams]

/-- The example of [expr.call]/7: `template<typename ...T> int f(int n = 0, T ...t);`
called as `f<int>()` has a parameter (the pack element) without an argument
and without a default argument: error. -/
example : initParams 2 [0] false [] = [.defaultArg, .missing] := rfl

/-- Every parameter before the last argument is initialized from an argument. -/
theorem initParams_fromArg (n : Nat) (defaults : List Nat) (b : Bool) (args : List Expr) (i : Nat)
    (hin : i < n) (hi : i < args.length + (if b = true then 1 else 0)) :
    (initParams n defaults b args)[i]? = some (.fromArg i) := by
  rw [initParams, List.getElem?_map, List.getElem?_range hin, Option.map_some, if_pos hi]

/-- A parameter beyond the arguments that has a default argument is
initialized from it. -/
theorem initParams_default (n : Nat) (defaults : List Nat) (b : Bool) (args : List Expr) (i : Nat)
    (hin : i < n) (hn : ¬ i < args.length + (if b = true then 1 else 0)) (hd : i ∈ defaults) :
    (initParams n defaults b args)[i]? = some .defaultArg := by
  rw [initParams, List.getElem?_map, List.getElem?_range hin, Option.map_some, if_neg hn, if_pos hd]

/-- A parameter beyond the arguments without a default argument is missing. -/
theorem initParams_missing (n : Nat) (defaults : List Nat) (b : Bool) (args : List Expr) (i : Nat)
    (hin : i < n) (hn : ¬ i < args.length + (if b = true then 1 else 0)) (hd : i ∉ defaults) :
    (initParams n defaults b args)[i]? = some .missing := by
  rw [initParams, List.getElem?_map, List.getElem?_range hin, Option.map_some, if_neg hn, if_neg hd]

/-- A parameter beyond the arguments without a default argument makes the
call ill-formed. -/
theorem initParams_missing_illFormed (n : Nat) (defaults : List Nat) (b : Bool) (args : List Expr)
    (i : Nat) (hin : i < n) (hn : ¬ i < args.length + (if b = true then 1 else 0)) (hd : i ∉ defaults) :
    Conformance.illFormed = Conformance.illFormed ∧ (initParams n defaults b args)[i]? = some .missing :=
  ⟨rfl, initParams_missing n defaults b args i hin hn hd⟩

theorem initParams_out_of_range (n : Nat) (defaults : List Nat) (b : Bool) (args : List Expr) (i : Nat)
    (hi : ¬ i < n) : (initParams n defaults b args)[i]? = none := by
  rw [initParams, List.getElem?_map, List.getElem?_eq_none (by simp; omega), Option.map_none]

/-- With an implied object argument, every parameter has an argument when the
argument count plus one reaches the parameter count. -/
theorem initParams_implied (n : Nat) (args : List Expr) (h : args.length + 1 = n) (i : Nat) (hi : i < n) :
    (initParams n [] true args)[i]? = some (.fromArg i) :=
  initParams_fromArg n [] true args i hi (by simp; omega)

/-- [expr.call]/7: the type of a parameter shall not be a class type that is
incomplete or abstract (pointers and references to such types are fine). -/
def parameterTypeOk (E : Env) (t : QualType) : Bool :=
  match t.ty with
  | .class_ c => E.graph.isComplete c && !(E.graph.info c).abstract
  | _ => true

/-- [expr.call]/7: parameters are always destroyed in the reverse order of
their construction; the implementation chooses whether that happens when the
function exits or at the end of the enclosing full-expression. -/
inductive ParamDestruction where
  | atFunctionExit
  | atEndOfFullExpression
  deriving Repr, DecidableEq, Inhabited

/-- Destruction order: the reverse of construction order. -/
def destructionOrder (params : List Nat) : List Nat := params.reverse

theorem destructionOrder_reverse (params : List Nat) : destructionOrder (destructionOrder params) = params := by
  simp [destructionOrder, List.reverse_reverse]

/-! ## Sequencing ([expr.call]/8, /10) -/

/-- Evaluation events of a function call. -/
inductive CallEvent where
  /-- Evaluation of the postfix-expression. -/
  | postfix
  /-- Initialization from the `i`-th initializer-clause. -/
  | argInit (i : Nat)
  /-- Evaluation of the default argument for parameter `i`. -/
  | defaultArg (i : Nat)
  /-- Initialization of parameter `i` (or of a temporary holding its value). -/
  | paramInit (i : Nat)
  /-- Evaluation of the `k`-th precondition assertion. -/
  | pre (k : Nat)
  /-- Evaluation of the `k`-th postcondition assertion (on normal exit). -/
  | post (k : Nat)
  /-- Destruction of parameter `i`. -/
  | paramDestroy (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.call]/8 and /10: the sequencing of a function call. -/
structure CallSequencing extends SeqOrder CallEvent where
  /-- The postfix-expression is sequenced before each initializer-clause ... -/
  postfix_before_arg : ∀ i, before .postfix (.argInit i)
  /-- ... and any default argument. -/
  postfix_before_default : ∀ i, before .postfix (.defaultArg i)
  /-- Parameter initializations are indeterminately sequenced with respect
  to each other. -/
  params_indet : ∀ i j, i ≠ j → SeqOrder.indet toSeqOrder (.paramInit i) (.paramInit j)
  /-- These evaluations are sequenced before the precondition assertions. -/
  init_before_pre : ∀ i k, before (CallEvent.paramInit i) (CallEvent.pre k)
  /-- ... which are evaluated in sequence. -/
  pre_seq : ∀ k, before (CallEvent.pre k) (CallEvent.pre (k + 1))
  /-- On normal exit the postcondition assertions are evaluated in sequence. -/
  post_seq : ∀ k, before (CallEvent.post k) (CallEvent.post (k + 1))
  /-- They are sequenced before the destruction of any parameter. -/
  post_before_destroy : ∀ k i, before (CallEvent.post k) (CallEvent.paramDestroy i)

namespace CallSequencing

variable (S : CallSequencing)

/-- Every argument initialization is sequenced after the postfix-expression. -/
theorem arg_after_postfix (i : Nat) : S.before .postfix (.argInit i) := S.postfix_before_arg i

/-- No precondition assertion is evaluated before the parameters are
initialized. -/
theorem pre_not_before_init (i k : Nat) : ¬ S.before (CallEvent.pre k) (CallEvent.paramInit i) :=
  S.asymm (S.init_before_pre i k)

/-- The first precondition assertion is sequenced before the last one. -/
theorem pre_first_before_last (n : Nat) (h : 0 < n) : S.before (CallEvent.pre 0) (CallEvent.pre n) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; exact S.pre_seq 0
    · exact S.trans _ _ _ (ih (Nat.pos_of_ne_zero hn)) (S.pre_seq n)

/-- Every postcondition assertion is sequenced before every parameter is
destroyed. -/
theorem post_before_paramDestroy (k i : Nat) : S.before (CallEvent.post k) (CallEvent.paramDestroy i) :=
  S.post_before_destroy k i

end CallSequencing

/-- The example of [expr.call]/8: with operator notation the operands of `<<`
are sequenced, so `i` is 2 after the initializations; with function-call
notation the order of `j = 1` and `j = 2` is unspecified. A state maps the two
variables to their values. -/
abbrev EvalState := Int × Int

/-- Evaluate `i = v`. -/
def assignI (v : Int) : EvalState → EvalState := fun s => (v, s.2)
/-- Evaluate `j = v`. -/
def assignJ (v : Int) : EvalState → EvalState := fun s => (s.1, v)

/-- With operator notation the operands of `<<` are sequenced (left before
right), so `S(i=1)` is evaluated before `(i=2)` and the value of `i` after the
initializations is 2 ([expr.shift]). -/
example : (assignI 2 <| assignI 1 <| (0, 0)).1 = 2 := rfl

/-- With function-call notation the order is unspecified: evaluating `(j=2)`
first leaves `j` equal to 1. -/
example : (assignJ 1 <| assignJ 2 <| (0, 0)).2 = 1 := rfl

/-- ... and evaluating `(j=1)` first leaves `j` equal to 2: whether `j` is 1 or
2 is unspecified. -/
example : (assignJ 2 <| assignJ 1 <| (0, 0)).2 = 2 := rfl

/-- Under the fixed order of the operator, `i` is 2; the reverse order, which
would leave `i` equal to 1, is excluded by the sequencing. -/
example : (assignI 1 <| assignI 2 <| (0, 0)).1 = 1 := rfl

/-- The two possible orders are distinct outcomes for `j`. -/
theorem j_orders_differ :
    (assignJ 2 <| assignJ 1 <| (0, 0)).2 ≠ (assignJ 1 <| assignJ 2 <| (0, 0)).2 := by decide

/-- The outcome for `i` under the sequenced order is the value assigned last. -/
theorem i_sequenced_value : (assignI 2 <| assignI 1 <| (0, 0)).1 = 2 := rfl

/-- The example of [expr.call]/8 with `std::string::replace`
(`s.replace(0, 4, "").replace(s.find("even"), 4, "only").replace(...)`)
relies on exactly `arg_after_postfix`: the call `s.replace(0, 4, "")` is the
postfix-expression of the next call and is therefore sequenced before the
argument `s.find("even")`. -/
example (S : CallSequencing) (i : Nat) : S.before .postfix (CallEvent.argInit i) := S.arg_after_postfix i

/-! ## Result ([expr.call]/4, /9, /15) -/

/-- [expr.call]/4: the type of the function call expression is `void` if the
postfix-expression names a destructor or pseudo-destructor, otherwise the
return type of the statically chosen function. -/
def callResultType (namesDestructor : Bool) (staticRet : QualType) : QualType :=
  if namesDestructor then .mk {} (CppType.fundamental .void) else staticRet

/-- [expr.call]/9: the result of a function call is the result of the
`return` statement that transferred control out of the called function; in a
virtual call whose final overrider has a different return type, the value is
converted to the return type of the statically chosen function. -/
def callResultValue [Inhabited α] (returned : Option α) (differs : Bool) (convert : α → α) : Option α :=
  returned.map (fun v => if differs then convert v else v)

theorem callResultValue_convert [Inhabited α] (v : α) (convert : α → α) (d : Bool) :
    callResultValue (some v) d convert = some (if d then convert v else v) := by
  simp only [callResultValue, Option.map_some]

/-- [expr.call]/15: the value category of a function call. -/
def callValueCategory (ret : QualType) : ValueCategory := valueCategoryFor ret

/-- [expr.call]/15: if it is a non-void prvalue, the type of the function call
expression shall be complete. -/
def callResultWellFormed (E : Env) (ret : QualType) : Bool :=
  valueCategoryFor ret != .prvalue || ret.ty.isVoid || isCompleteObjectType E ret

/-- [expr.call]/12: a function can be declared to accept fewer arguments (default
arguments) or more arguments (ellipsis or parameter pack) than parameters. -/
inductive ArgCount where
  /-- A parameter is available for each argument. -/
  | matched
  /-- Fewer arguments than parameters: default arguments are used. -/
  | fewer
  /-- More arguments than parameters: passed through `...` or a parameter pack. -/
  | more (pack : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.call]/12: except where the ellipsis or a parameter pack is used, a
parameter is available for each argument. -/
def classifyArgs (ellipsis : Bool) (pack : Bool) (defaults : Nat) (nParams nArgs : Nat) : ArgCount :=
  if nArgs ≤ nParams then
    if nParams - nArgs ≤ defaults then .matched else .fewer
  else if ellipsis || pack then .more pack else .fewer

/-! ## Default argument promotions ([expr.call]/13) -/

/-- Integral promotions ([conv.prom]) need the underlying types of the
character types ([basic.fundamental]/7). -/
structure Promotions (I : Implementation) where
  /-- Underlying type of each character type. -/
  underlying : Fundamental → Fundamental
  underlying_integral : ∀ t, (underlying t).isIntegral = true
  /-- `bool` promotes to `int`. -/
  bool_int : I.width .int ≥ 1

/-- [conv.prom]/1: whether `int` can represent all the values of an integral
type of width `w` and signedness `s`. -/
def intRepresents (I : Implementation) (w : Nat) (s : Bool) : Bool :=
  I.width .int > w || (I.width .int = w && s)

/-- [conv.prom]/1 (the part determined by widths): a prvalue of an integer
type other than `bool` whose integer conversion rank is less than the rank of
`int` can be converted to `int` if `int` can represent all the values of the
source type; otherwise to `unsigned int`; `bool` converts to `int`. Types of
rank at least that of `int` are unchanged. -/
def integralPromotion (P : Promotions I) (t : Fundamental) : Fundamental :=
  match t with
  | .bool => .int
  | .char => intPromote (P.underlying .char)
  | .wcharT => intPromote (P.underlying .wcharT)
  | .char8T => intPromote (P.underlying .char8T)
  | .char16T => intPromote (P.underlying .char16T)
  | .char32T => intPromote (P.underlying .char32T)
  | .signedChar => intPromote .signedChar
  | .unsignedChar => intPromote .unsignedChar
  | .short => intPromote .short
  | .unsignedShort => intPromote .unsignedShort
  | t => t
where
  /-- Promote a type narrower than `int`. -/
  intPromote (u : Fundamental) : Fundamental :=
    if intRepresents I (I.width u) (Implementation.isSigned I u) then .int else .unsignedInt

/-- An implementation with 32-bit standard integer types (used by examples). -/
def exampleImpl : Implementation where
  charBit := 8
  charBit_ge := by omega
  width := fun t => match t with
    | .longLong | .unsignedLongLong => 64
    | _ => 32
  charIsSigned := true
  wcharIsSigned := true
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide

  width_mono := ⟨by decide, by decide, by decide, by decide⟩
  width_unsigned := fun t => by cases t <;> rfl

/-- Promotions for `exampleImpl`: every character type has underlying type `int`. -/
def examplePromotions : Promotions exampleImpl where
  underlying := fun _ => .int
  underlying_integral := fun _ => by decide
  bool_int := by decide

/-! `bool` promotes to `int` ([conv.prom]/1); types no wider than `int`
promote to `int`; `double` is unchanged. -/
#guard integralPromotion examplePromotions .bool == .int
#guard integralPromotion examplePromotions .short == .int
#guard integralPromotion examplePromotions .unsignedShort == .unsignedInt
#guard integralPromotion examplePromotions .double == .double

/-- [conv.fpprom]: a prvalue of type `float` can be converted to `double`. -/
def floatingPointPromotion (t : Fundamental) : Fundamental :=
  match t with
  | .float => .double
  | t => t

/-- Why passing an argument through `...` is not possible. -/
inductive EllipsisError where
  /-- The argument has type `void` after the standard conversions. -/
  | voidArg
  deriving Repr, DecidableEq, Inhabited

/-- [expr.call]/13: the *default argument promotions* applied to an argument
with no corresponding parameter: the lvalue-to-rvalue, array-to-pointer and
function-to-pointer conversions (which change the value category, not the
type of a prvalue), then `std::nullptr_t` converts to "pointer to `void`";
a `void` argument is ill-formed; integral and floating-point types are
promoted. A scoped enumeration or class type argument is conditionally
supported. -/
def defaultArgPromotion (I : Implementation) (P : Promotions I) (E : Env) (t : QualType) :
    Except EllipsisError (QualType × BehaviorClass) :=
  match t.ty with
  | .fundamental .void => throw .voidArg
  | .fundamental .nullptrT => return (QualType.ptrTo (.mk {} (CppType.fundamental .void)), .defined)
  | .fundamental .float => return (.mk {} (CppType.fundamental (floatingPointPromotion .float)), .defined)
  | .fundamental f => return (.mk {} (CppType.fundamental (integralPromotion P f)), .defined)
  | .enum id => return (t, if (E.enumInfo id).isScoped then .conditionallySupported else .defined)
  | .class_ _ => return (t, .conditionallySupported)
  | _ => return (t, .defined)

/-- An argument of type `void` cannot be passed through `...`. -/
example (E : Env) :
    defaultArgPromotion exampleImpl examplePromotions E (.mk {} (CppType.fundamental .void)) = Except.error .voidArg := rfl

/-- A `std::nullptr_t` argument becomes a `void*`. -/
example (E : Env) :
    defaultArgPromotion exampleImpl examplePromotions E (.mk {} (CppType.fundamental .nullptrT)) =
      Except.ok (QualType.ptrTo (.mk {} (CppType.fundamental .void)), .defined) := rfl

/-- `float` is promoted to `double`; `int` is unchanged. -/
example (E : Env) :
    defaultArgPromotion exampleImpl examplePromotions E (.mk {} (CppType.fundamental .float)) =
      Except.ok (.mk {} (CppType.fundamental .double), .defined) := rfl

/-- A class-type or scoped-enumeration argument is conditionally supported
with implementation-defined semantics. -/
example (P : Promotions exampleImpl) :
    defaultArgPromotion exampleImpl P { graph := default, enumInfo := fun _ => { isScoped := true } }
      (.mk {} (CppType.enum 3)) = Except.ok ((.mk {} (CppType.enum 3)), .conditionallySupported) := rfl

/-! ## Recursion ([expr.call]/14) -/

/-- [expr.call]/14: recursive calls are permitted, except to `main`. -/
structure CallGraph where
  /-- The functions called by each function. -/
  calls : FuncId → List FuncId
  /-- The `main` function. -/
  main : FuncId
  /-- No call to `main`. -/
  no_call_to_main : ∀ f, main ∉ calls f

/-- Recursion is permitted: a function may call itself. -/
def CallGraph.recursive (G : CallGraph) (f : FuncId) : Bool := f ∈ G.calls f

theorem CallGraph.recursive_permitted (G : CallGraph) (f : FuncId) (h : G.recursive f) : f ≠ G.main := by
  intro e
  rw [e] at h
  unfold CallGraph.recursive at h
  exact G.no_call_to_main _ (of_decide_eq_true h)

/-- [expr.call]/11 (note): a function can change the values of its non-const
parameters, but these changes cannot affect the values of the arguments except
where a parameter is of reference type; `const_cast` is needed to modify an
argument bound to a reference to const. -/
inductive PassMode where
  /-- Call by value: changes to the parameter are not changes to the argument. -/
  | byValue
  /-- Reference to non-const: the parameter designates the argument. -/
  | byReference
  /-- Pointer to non-const: the argument's object can be modified through it. -/
  | byPointer
  /-- Reference to const: the argument can only be modified through a
  `const_cast`. -/
  | byConstReference
  deriving Repr, DecidableEq, Inhabited

/-- Whether a function can change the value of an argument. -/
def canChangeArgument : PassMode → Bool
  | .byValue => false
  | .byConstReference => false
  | .byReference => true
  | .byPointer => true

/-- Call by value never changes the argument ([expr.call]/11). -/
example : canChangeArgument .byValue = false := rfl

/-! The example of [expr.call]/5: `X1::f` (`pre(a) post(b)`), `X2::f`
(`pre(c) post(d)`), `Y::f` (`pre(e) post(f)`, overrides `X1::f`) and `Z::f`
(`pre(g) post(h)`, overrides `Y::f` and `X2::f`), all virtual. -/

/-- The functions of the example, by id. -/
def exampleFuncs : FuncId → FuncInfo := fun i =>
  match i with
  | 1 => { isVirtual := true, pre := ["a"], post := ["b"] }
  | 2 => { isVirtual := true, pre := ["c"], post := ["d"] }
  | 3 => { isVirtual := true, pre := ["e"], post := ["f"] }
  | 4 => { isVirtual := true, pre := ["g"], post := ["h"] }
  | _ => {}

/-- In an object of dynamic type `Z`, every virtual `f` is finally overridden
by `Z::f`. -/
def exampleTarget (static : FuncId) (memberAccess : Bool) : CallTarget exampleFuncs where
  static := static
  memberAccess := memberAccess
  finalOverrider := fun _ => 4

/-- `x1ref.X1::f()`: a qualified-id, so no virtual dispatch: asserts `a`, `b`. -/
example : callPreconditions exampleFuncs (exampleTarget 1 false) = ["a"] := rfl
example : callPostconditions exampleFuncs (exampleTarget 1 false) = ["b"] := rfl

/-- `z.f()`: the statically chosen function is also the one called; the example
lists each assertion once. -/
example : callPreconditions exampleFuncs (exampleTarget 4 true) = ["g", "g"] := rfl
example : callPostconditions exampleFuncs (exampleTarget 4 true) = ["h", "h"] := rfl
example : (callPreconditions exampleFuncs (exampleTarget 4 true)).eraseDups = ["g"] := rfl
example : (callPostconditions exampleFuncs (exampleTarget 4 true)).eraseDups = ["h"] := rfl

/-- `static_cast<Y*>(&z)->f()`: asserts `e`, `g`, then `h`, `f`. -/
example : callPreconditions exampleFuncs (exampleTarget 3 true) = ["e", "g"] := rfl
example : callPostconditions exampleFuncs (exampleTarget 3 true) = ["h", "f"] := rfl

/-- `x1ref.f()`: asserts `a`, `g`, then `h`, `b`; `x2ref.f()`: asserts `c`, `g`,
then `h`, `d`; `x1ref.[:^^X1::f:]()` is a virtual call as well. -/
example : callPreconditions exampleFuncs (exampleTarget 1 true) = ["a", "g"] := rfl
example : callPostconditions exampleFuncs (exampleTarget 1 true) = ["h", "b"] := rfl
example : callPreconditions exampleFuncs (exampleTarget 2 true) = ["c", "g"] := rfl
example : callPostconditions exampleFuncs (exampleTarget 2 true) = ["h", "d"] := rfl

/-- `(x1ref.*pmf)()` where `pmf = &X1::f`: not a class member access
expression, so no virtual dispatch through this rule; only the assertions of
the function actually called are asserted: `g`, `h`. -/
example : callPreconditions exampleFuncs (exampleTarget 4 false) = ["g"] := rfl
example : callPostconditions exampleFuncs (exampleTarget 4 false) = ["h"] := rfl

/-- Virtual dispatch through a member access picks the final overrider. -/
example : (exampleTarget 1 true).actual exampleFuncs = 4 := rfl

end CppStd.Expressions.Part03

import CppStd.Expressions.Part03.Ref

/-!
# [expr.call] Name lookup, overload resolution, the implicit object parameter
and the standard conversions of the operand

The notes and clauses of [expr.call] that refer to other subclauses are
modelled here with minimal local definitions: name lookup ([basic.lookup]),
overload resolution ([over.match]), the implicit object parameter
([over.match.funcs], [dcl.init.ref]) and the lvalue-to-rvalue,
array-to-pointer and function-to-pointer conversions ([conv.lval],
[conv.array], [conv.func]).
-/

namespace CppStd.Expressions.Part03

/-! ## Name lookup and implicit declarations ([expr.call]/1 note, /3 note) -/

/- What a translation unit does, in order: declares a function with a name,
or calls a function by name. -/
inductive DeclEvent where
  /- A function `f` is declared with name `n`. -/
  | decl (name : String) (f : FuncId)
  /-- A call of a function named `n` with the given arguments. -/
  | call (name : String) (args : List Expr)
  deriving Inhabited

/-- The functions declared with name `n` among the events `events`
(unqualified name lookup, [basic.lookup.unqual], restricted to functions). -/
def declaredAs (events : List DeclEvent) (n : String) : List FuncId :=
  events.filterMap fun e =>
    match e with
    | .decl m f => if m == n then some f else none
    | .call _ _ => none

/-- Lookup over a concatenation is the concatenation of the lookups. -/
theorem declaredAs_append (p q : List DeclEvent) (n : String) :
    declaredAs (p ++ q) n = declaredAs p n ++ declaredAs q n := by
  simp only [declaredAs, List.filterMap_append]

/-- [expr.call]/3 note: if a function name is used and name lookup does not
find a declaration of that name, the program is ill-formed. -/
def lookupStatus (events : List DeclEvent) (n : String) : Conformance :=
  if (declaredAs events n).isEmpty then .illFormed else .wellFormed

/-- An undeclared name makes the call ill-formed. -/
theorem lookupStatus_illFormed_of_not_declared (events : List DeclEvent) (n : String)
    (h : declaredAs events n = []) : lookupStatus events n = Conformance.illFormed := by
  simp only [lookupStatus, h, List.isEmpty_nil, reduceIte]

/-- A declared name makes the call well-formed as far as lookup is concerned. -/
theorem lookupStatus_wellFormed_of_declared (events : List DeclEvent) (n : String) (f : FuncId)
    (h : f ∈ declaredAs events n) : lookupStatus events n = Conformance.wellFormed := by
  simp only [lookupStatus]
  refine if_neg (fun hn => ?_)
  have h' := List.isEmpty_iff.mp hn
  rw [h'] at h
  exact absurd h (by simp)

/-- A call adds no declaration: no function is implicitly declared by a call
([expr.call]/3 note). -/
theorem call_declares_nothing (n : String) (args : List Expr) (m : String) :
    declaredAs [DeclEvent.call n args] m = [] := by
  simp only [declaredAs, List.filterMap_cons]
  rfl

/-- In any sequence of events, the declarations of a name are exactly those
of the declaration events; calls contribute nothing. -/
theorem declaredAs_calls_only (events : List DeclEvent)
    (h : ∀ e ∈ events, ∃ n args, e = DeclEvent.call n args) (n : String) :
    declaredAs events n = [] := by
  induction events with
  | nil => simp only [declaredAs, List.filterMap_nil]
  | cons e es ih =>
    obtain ⟨m, args, rfl⟩ := h e (List.mem_cons_self ..)
    simp only [declaredAs, List.filterMap_cons, call_declares_nothing, List.append_nil]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- A call of a name that no preceding event declares is ill-formed, and the
call itself does not change that: there is no implicit declaration. -/
theorem lookupStatus_call_of_undeclared (pre : List DeclEvent) (n : String) (args : List Expr)
    (h : declaredAs pre n = []) :
    lookupStatus (pre ++ [DeclEvent.call n args]) n = Conformance.illFormed := by
  unfold lookupStatus
  rw [declaredAs_append, h, call_declares_nothing, List.append_nil]
  rfl

/- `f();` with no declaration of `f` anywhere: ill-formed. -/
#guard lookupStatus [DeclEvent.call "f" []] "f" == Conformance.illFormed

/- `int f(); f();`: the declaration precedes the call: well-formed. -/
#guard lookupStatus [DeclEvent.decl "f" 1, DeclEvent.call "f" []] "f" == Conformance.wellFormed

/- `void g(); g(); f();`: a declaration of another name does not help `f`. -/
#guard lookupStatus [DeclEvent.decl "g" 2, DeclEvent.call "g" [], DeclEvent.call "f" []] "f" ==
  Conformance.illFormed

/-! ## Overload resolution ([expr.call]/1 note, [over.match]) -/

/- Overload resolution as the call rules need it: the viable functions for
an argument list ([over.match.viable]) and the better-than relation
([over.match.best]), `none` when two viable functions are indistinguishable. -/
structure OverloadResolution (funcs : FuncId → FuncInfo) where
  /- Viable functions among the candidates. -/
  viable : List FuncId → List Expr → List FuncId
  /-- `some true`: the first function is better; `some false`: the second;
  `none`: neither. -/
  better : FuncId → FuncId → List Expr → Option Bool
  /-- Every viable function is a candidate. -/
  viable_subset : ∀ cands args f, f ∈ viable cands args → f ∈ cands
  /-- Better-than is asymmetric. -/
  better_asymm : ∀ f g args, better f g args = some true → better g f args = some false

/-- The viable functions that are better than every other viable function
([over.match.best]). -/
def bestOf (funcs : FuncId → FuncInfo) (R : OverloadResolution funcs) (cands : List FuncId)
    (args : List Expr) : List FuncId :=
  (R.viable cands args).filter fun f =>
    (R.viable cands args).all fun g => g == f || R.better f g args == some true

/-- Outcome of overload resolution. -/
inductive ResolveOutcome where
  /-- A unique best viable function is selected. -/
  | resolved (f : FuncId)
  /-- No viable function ([over.match.viable]): the call is ill-formed. -/
  | noMatch
  /-- No best viable function, or more than one ([over.match.best]): the call
  is ill-formed. -/
  | ambiguous
  deriving Repr, DecidableEq, Inhabited

/-- [expr.call]/1 note: the appropriate function and the validity of the call
are determined by overload resolution: among the candidates, the viable ones,
and among those the unique best. -/
def resolveOverload (funcs : FuncId → FuncInfo) (R : OverloadResolution funcs)
    (cands : List FuncId) (args : List Expr) : ResolveOutcome :=
  if (R.viable cands args).isEmpty then .noMatch
  else match bestOf funcs R cands args with
    | [f] => .resolved f
    | _ => .ambiguous

/-- No viable function: no match. -/
theorem resolveOverload_noMatch (funcs : FuncId → FuncInfo) (R : OverloadResolution funcs)
    (cands : List FuncId) (args : List Expr) (h : R.viable cands args = []) :
    resolveOverload funcs R cands args = .noMatch := by
  simp only [resolveOverload, h, List.isEmpty_cons, List.isEmpty_nil, reduceIte]

/-- With at least one viable function, the outcome is decided by the list of
best viable functions. -/
theorem resolveOverload_nonempty (funcs : FuncId → FuncInfo) (R : OverloadResolution funcs)
    (cands : List FuncId) (args : List Expr) (h : ¬ (R.viable cands args).isEmpty) :
    resolveOverload funcs R cands args =
      (match bestOf funcs R cands args with
      | [f] => .resolved f
      | _ => .ambiguous) := by
  simp only [resolveOverload]
  exact if_neg h

/-- A single viable function is selected. -/
theorem resolveOverload_unique (funcs : FuncId → FuncInfo) (R : OverloadResolution funcs)
    (cands : List FuncId) (args : List Expr) (f : FuncId) (h : R.viable cands args = [f]) :
    resolveOverload funcs R cands args = .resolved f := by
  rw [resolveOverload_nonempty funcs R cands args (by simp [h])]
  have hb : bestOf funcs R cands args = [f] := by
    simp only [bestOf, h, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil, beq_self_eq_true,
      Bool.and_true]
    rw [if_pos (Bool.true_or _)]
  rw [hb]

/-- Every resolved function is viable and better than every other viable
function. -/
theorem resolveOverload_resolved (funcs : FuncId → FuncInfo) (R : OverloadResolution funcs)
    (cands : List FuncId) (args : List Expr) (f : FuncId)
    (h : resolveOverload funcs R cands args = .resolved f) :
    f ∈ R.viable cands args ∧ ∀ g ∈ R.viable cands args, g = f ∨ R.better f g args = some true := by
  have hne : ¬ (R.viable cands args).isEmpty := fun he =>
    absurd (resolveOverload_noMatch funcs R cands args (List.isEmpty_iff.mp he)) (by rw [h]; simp)
  rw [resolveOverload_nonempty funcs R cands args hne] at h
  cases hb : bestOf funcs R cands args with
  | nil => rw [hb] at h; exact absurd h (by simp)
  | cons f' l =>
    cases l with
    | nil =>
      rw [hb] at h
      simp only [ResolveOutcome.resolved.injEq] at h
      subst h
      have hf : f' ∈ bestOf funcs R cands args := by rw [hb]; exact List.mem_cons_self
      obtain ⟨hv, hall⟩ := List.mem_filter.mp hf
      refine ⟨hv, fun g hg => ?_⟩
      have := (List.all_eq_true.mp hall) g hg
      simpa only [beq_iff_eq, Bool.or_eq_true, Option.some.injEq] using this
    | cons _ _ => rw [hb] at h; simp at h

/-- The best viable function is unique: by asymmetry of better-than, two
distinct viable functions cannot both be best. -/
theorem OverloadResolution.best_unique (R : OverloadResolution funcs) (args : List Expr)
    (f g : FuncId) (hf : f ∈ R.viable cands args) (hg : g ∈ R.viable cands args)
    (bf : ∀ h ∈ R.viable cands args, h = f ∨ R.better f h args = some true)
    (bg : ∀ h ∈ R.viable cands args, h = g ∨ R.better g h args = some true) : f = g := by
  by_cases hfg : f = g
  · exact hfg
  · have hb1 : R.better f g args = some true := by
      rcases bf g hg with h | h
      · exact absurd h.symm hfg
      · exact h
    have hb2 : R.better g f args = some true := by
      rcases bg f hf with h' | h'
      · exact absurd h' hfg
      · exact h'
    rw [R.better_asymm g f args hb2] at hb1
    simp at hb1

/-- Two candidates `f` (taking an `int`) and `g` (taking a `double`) with one
argument: overload resolution as an environment fact. -/
def exFuncs : FuncId → FuncInfo := fun i =>
  match i with
  | 1 => { ret := intT }
  | 2 => { ret := voidFn }
  | _ => {}

/-- Better-than of the example: `f` is better than `g`, `g` worse than `f`,
anything else indistinguishable. -/
def exBetter : FuncId → FuncId → List Expr → Option Bool := fun f g _ =>
  if f == 1 && g == 2 then some true else if f == 2 && g == 1 then some false else none

/-- Overload resolution of the example: `f` (1) and `g` (2) are viable
whenever they are candidates. -/
def exResolution : OverloadResolution exFuncs where
  viable := fun cands _ => cands.filter fun f => f == 1 || f == 2
  better := exBetter
  viable_subset := by
    intro cands args f hf
    exact (List.mem_filter.mp hf).1
  better_asymm := by
    intro f g args hb
    simp only [exBetter] at hb
    split at hb
    · rename_i h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp [exBetter]
    · split at hb
      · rename_i h1
        simp at h1 hb
      · simp at hb

/- Both viable, `f` better: resolved to `f`. --/
#guard resolveOverload exFuncs exResolution [1, 2] [] == ResolveOutcome.resolved 1

/- Only `g` viable: resolved to `g`. -/
#guard resolveOverload exFuncs exResolution [2] [] == ResolveOutcome.resolved 2

/- Nothing viable: no match. -/
#guard resolveOverload exFuncs exResolution [3] [] == ResolveOutcome.noMatch

/-! ## The implicit object parameter ([expr.call]/7, [over.match.funcs], [dcl.init.ref]) -/

/- Why the implicit object parameter cannot be initialized. -/
inductive ImplicitObjectError where
  /-- The object expression is not a glvalue ([expr.call]/7). -/
  | notGlvalue
  /-- The operand is not of class type, or the parameter is not a reference
  to class type. -/
  | notClass
  /-- The object expression's class is neither the parameter's class nor
  derived from it. -/
  | unrelated (object : EntityId) (param : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- The implicit object parameter of a non-static member function of `C`
([over.match.funcs]/5): lvalue reference to `cv C`, or rvalue reference for
an `&&`-qualified member function. -/
def implicitObjectParamType (refq : RefQualifier) (cv : CV) (C : EntityId) : QualType :=
  .mk {} (.reference (match refq with | some .rvalue => .rvalue | _ => .lvalue) (.mk cv (.class_ C)))

/-- [expr.call]/7: for an implicit object member function, the object
expression shall be a glvalue and the implicit object parameter is
initialized with that glvalue converted as if by an explicit type conversion
([expr.cast]); no access or ambiguity checking is done on that conversion. -/
inductive ImplicitObjectInit where
  /-- The object's class is the parameter's class: the reference binds
  directly ([dcl.init.ref]/4). -/
  | direct
  /-- The object's class is derived from the parameter's class: the
  reference binds to the base class subobject ([dcl.init.ref]/5). -/
  | toBase (base : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.call]/7: initialization of the implicit object parameter from the
object expression `obj`. The cv-qualification of the parameter is not
checked against the object's: the conversion is an explicit type conversion
to the parameter's own type. -/
def initImplicitObject (E : Env) (param : QualType) (obj : Expr) :
    Except ImplicitObjectError ImplicitObjectInit :=
  if !obj.isGlvalue then throw .notGlvalue
  else match param.ty with
    | .reference _ r =>
      match CppType.classId? r.ty, CppType.classId? obj.ty.ty with
      | some C, some D =>
        if D == C then return .direct
        else if E.graph.isBase C D then return .toBase C
        else throw (.unrelated D C)
      | _, _ => throw .notClass
    | _ => throw .notClass

/-- A prvalue object expression (e.g. a call of a non-static member function
on a class prvalue through an implicit object parameter) is ill-formed. -/
theorem initImplicitObject_notGlvalue (E : Env) (param : QualType) (obj : Expr)
    (h : obj.isGlvalue = false) : initImplicitObject E param obj = Except.error .notGlvalue := by
  simp only [initImplicitObject, h, Bool.not_false, eq_self, if_true]
  rfl

/-- An object of the parameter's own class binds directly. -/
theorem initImplicitObject_direct (E : Env) (refq : RefQualifier) (cv : CV) (C : EntityId) (obj : Expr)
    (hg : obj.isGlvalue = true) (h : obj.ty = .mk {} (CppType.class_ C)) :
    initImplicitObject E (implicitObjectParamType refq cv C) obj = Except.ok .direct := by
  simp only [initImplicitObject, implicitObjectParamType, hg, Bool.not_true, if_false, QualType.ty,
    CppType.classId?, h, beq_self_eq_true, eq_self, if_true, Bool.false_eq_true, if_false]
  rfl

/-- An object of a derived class binds to the base class subobject. -/
theorem initImplicitObject_toBase (E : Env) (refq : RefQualifier) (cv : CV) (C D : EntityId) (obj : Expr)
    (hg : obj.isGlvalue = true) (hC : D ≠ C) (hb : E.graph.isBase C D = true)
    (h : obj.ty = .mk {} (CppType.class_ D)) :
    initImplicitObject E (implicitObjectParamType refq cv C) obj = Except.ok (.toBase C) := by
  simp only [initImplicitObject, implicitObjectParamType, hg, Bool.not_true, if_false, QualType.ty,
    CppType.classId?, h, beq_iff_eq, hC, if_false, hb, if_true, Bool.false_eq_true, if_false]
  rfl

/-- An object of an unrelated class cannot initialize the parameter. -/
theorem initImplicitObject_unrelated (E : Env) (refq : RefQualifier) (cv : CV) (C D : EntityId) (obj : Expr)
    (hg : obj.isGlvalue = true) (hC : D ≠ C) (hb : E.graph.isBase C D = false)
    (h : obj.ty = .mk {} (CppType.class_ D)) :
    initImplicitObject E (implicitObjectParamType refq cv C) obj = Except.error (.unrelated D C) := by
  simp only [initImplicitObject, implicitObjectParamType, hg, Bool.not_true, if_false, QualType.ty,
    CppType.classId?, h, beq_iff_eq, hC, if_false, hb, if_true, Bool.false_eq_true, if_false]
  rfl

/-- The access of the base class is not checked on this conversion
([expr.call]/7 note): the outcome depends on the class graph only through
the base-class relation, which holds in any environment with the same
`isBase` on these classes. -/
theorem initImplicitObject_access_independent (E₁ E₂ : Env) (param : QualType) (obj : Expr)
    (h : ∀ B D, E₁.graph.isBase B D = E₂.graph.isBase B D) :
    initImplicitObject E₁ param obj = initImplicitObject E₂ param obj := by
  simp only [initImplicitObject, h]

/- In the example graph, `c.f()` with `f` a member of `B`: the object `c`
is of class `C` derived from `B`, so the implicit object parameter of `B::f`
is initialized from the `B` base subobject of `c`. --/
#guard result? (initImplicitObject exampleRefEnv (implicitObjectParamType none {} (cls 2))
  (Expr.ofType (.mk {} (CppType.class_ 1)) .lvalue)) == some (.toBase (cls 2))

/- A prvalue `C{}` as object expression: ill-formed. -/
#guard err? (initImplicitObject exampleRefEnv (implicitObjectParamType none {} (cls 2))
  (Expr.ofType (.mk {} (CppType.class_ 1)) .prvalue)) == some ImplicitObjectError.notGlvalue

/- An object of class `V` (3) is unrelated to `B` (2): ill-formed. -/
#guard err? (initImplicitObject exampleRefEnv (implicitObjectParamType none {} (cls 2))
  (Expr.ofType (.mk {} (CppType.class_ 3)) .lvalue)) == some (ImplicitObjectError.unrelated (cls 3) (cls 2))

/-! ## The standard conversions of an operand ([expr.call]/13, [conv.lval],
[conv.array], [conv.func]) -/

/-- The lvalue-to-rvalue, array-to-pointer and function-to-pointer
conversions applied to an expression: an lvalue or xvalue of array type
becomes a prvalue of pointer to its element type, of function type becomes a
prvalue of pointer to function type, any other glvalue becomes a prvalue of
its type; a prvalue is unchanged. -/
def stdConvOperand (e : Expr) : Expr :=
  match e.ty, e.cat with
  | .mk _ (.array elem _), _ => ⟨QualType.ptrTo elem, .prvalue⟩
  | .mk _ (.function ..), _ => ⟨QualType.ptrTo e.ty, .prvalue⟩
  | _, .lvalue => ⟨e.ty, .prvalue⟩
  | _, .xvalue => ⟨e.ty, .prvalue⟩
  | _, .prvalue => e

/-- An array operand becomes a pointer to its element type. -/
theorem stdConvOperand_array (e : Expr) (elem : QualType) (n : Option Nat) (h : e.ty = .mk {} (.array elem n)) :
    (stdConvOperand e).ty = QualType.ptrTo elem ∧ (stdConvOperand e).cat = .prvalue := by
  obtain ⟨⟨cv, t⟩, cat⟩ := e
  simp only [h, QualType.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- A function operand becomes a function pointer. -/
theorem stdConvOperand_function (e : Expr) (h : e.ty.ty.isFunction = true) :
    (stdConvOperand e).ty = QualType.ptrTo e.ty ∧ (stdConvOperand e).cat = .prvalue := by
  obtain ⟨⟨cv, t⟩, cat⟩ := e
  have hty : (QualType.mk cv t).ty = t := rfl
  rw [hty] at h
  cases h' : t with
  | function ret params variadic fcv ref isNoexcept =>
    simp [stdConvOperand, h']
  | fundamental _ => rw [h'] at h; simp_all [CppType.isFunction]
  | pointer _ => rw [h'] at h; simp_all [CppType.isFunction]
  | reference _ _ => rw [h'] at h; simp_all [CppType.isFunction]
  | array _ _ => rw [h'] at h; simp_all [CppType.isFunction]
  | class_ _ => rw [h'] at h; simp_all [CppType.isFunction]
  | enum _ => rw [h'] at h; simp_all [CppType.isFunction]
  | memberPointer _ _ => rw [h'] at h; simp_all [CppType.isFunction]

/-- For an operand whose type is neither array nor function type, the result
has the operand's type and is a prvalue, whether the operand is a glvalue
(lvalue-to-rvalue conversion) or already a prvalue. -/
theorem stdConvOperand_other (cv : CV) (t : CppType) (cat : ValueCategory)
    (h : t.isArray = false ∧ t.isFunction = false) :
    (stdConvOperand ⟨.mk cv t, cat⟩).ty = .mk cv t ∧ (stdConvOperand ⟨.mk cv t, cat⟩).cat = .prvalue := by
  cases t with
  | array _ _ => simp_all [CppType.isArray]
  | function ret params variadic fcv ref isNoexcept => simp_all [CppType.isFunction]
  | fundamental _ | pointer _ | reference _ _ | class_ _ | enum _ | memberPointer _ _ =>
    cases cat with
    | lvalue | xvalue | prvalue => simp [stdConvOperand]

/-- Lvalue-to-rvalue conversion: a glvalue of any other type becomes a prvalue
of the same type. -/
theorem stdConvOperand_lvalue (e : Expr) (_hg : e.isGlvalue = true)
    (h : e.ty.ty.isArray = false ∧ e.ty.ty.isFunction = false) :
    (stdConvOperand e).ty = e.ty ∧ (stdConvOperand e).cat = .prvalue := by
  obtain ⟨⟨cv, t⟩, cat⟩ := e
  have hty : (QualType.mk cv t).ty = t := rfl
  rw [hty] at h
  exact stdConvOperand_other cv t cat h

/-- A prvalue of a type that is neither array nor function type is
unchanged. -/
theorem stdConvOperand_prvalue (e : Expr) (h : e.cat = .prvalue)
    (hn : e.ty.ty.isArray = false ∧ e.ty.ty.isFunction = false) : stdConvOperand e = e := by
  obtain ⟨⟨cv, t⟩, cat⟩ := e
  subst h
  have hty : (QualType.mk cv t).ty = t := rfl
  rw [hty] at hn
  cases t with
  | array _ _ => simp_all [CppType.isArray]
  | function ret params variadic fcv ref isNoexcept => simp_all [CppType.isFunction]
  | fundamental _ | pointer _ | reference _ _ | class_ _ | enum _ | memberPointer _ _ => rfl

/-- [expr.call]/13: the default argument promotions applied to an argument
with no corresponding parameter: first the standard conversions, then the
promotions of `defaultArgPromotion`. The result is a prvalue. -/
def varargOperand (I : Implementation) (P : Promotions I) (E : Env) (e : Expr) :
    Except EllipsisError (Expr × BehaviorClass) :=
  match defaultArgPromotion I P E (stdConvOperand e).ty with
  | .error err => throw err
  | .ok (t, b) => return (⟨t, .prvalue⟩, b)

/-- An lvalue of type `int` is promoted as a prvalue of type `int`. -/
example (E : Env) :
    varargOperand exampleImpl examplePromotions E (Expr.ofType (.mk {} (CppType.fundamental .int)) .lvalue) =
      Except.ok ((Expr.ofType (.mk {} (CppType.fundamental .int)) .prvalue), .defined) := rfl

/-- An xvalue of type `float` is converted to a prvalue of `double`
(floating-point promotion). -/
example (E : Env) :
    varargOperand exampleImpl examplePromotions E (Expr.ofType (.mk {} (CppType.fundamental .float)) .xvalue) =
      Except.ok ((Expr.ofType (.mk {} (CppType.fundamental .double)) .prvalue), .defined) := rfl

/-- An lvalue of type `int[3]` is converted to a prvalue of pointer to `int`. -/
example (E : Env) :
    varargOperand exampleImpl examplePromotions E
      (Expr.ofType (.mk {} (.array (.mk {} (CppType.fundamental .int)) (some 3))) .lvalue) =
      Except.ok ((Expr.ofType (QualType.ptrTo (.mk {} (CppType.fundamental .int))) .prvalue), .defined) := rfl

/-- An lvalue of function type is converted to a function pointer. -/
example (E : Env) :
    varargOperand exampleImpl examplePromotions E (Expr.ofType voidFn .lvalue) =
      Except.ok ((Expr.ofType (QualType.ptrTo voidFn) .prvalue), .defined) := rfl

/-- An lvalue of type `void` cannot be passed through `...`. -/
example (E : Env) (e : Expr) (h : e.isGlvalue = true) (ht : e.ty.ty.isVoid = true) :
    varargOperand exampleImpl examplePromotions E e = Except.error .voidArg := by
  obtain ⟨⟨cv, t⟩, cat⟩ := e
  have hty : (QualType.mk cv t).ty = t := rfl
  rw [hty] at ht
  have main : ∀ cat, varargOperand exampleImpl examplePromotions E ⟨.mk cv t, cat⟩ =
      Except.error .voidArg := by
    intro cat
    cases t with
    | fundamental f =>
      cases f with
      | void => cases cat <;> rfl
      | _ => simp only [CppType.isVoid] at ht; exact absurd ht (by simp)
    | _ => simp only [CppType.isVoid] at ht; exact absurd ht (by simp)
  exact main cat

/-- An xvalue of type `float` is converted to a prvalue of `double`
(floating-point promotion). -/
example (E : Env) :
    varargOperand exampleImpl examplePromotions E (Expr.ofType (.mk {} (CppType.fundamental .float)) .xvalue) =
      Except.ok ((Expr.ofType (.mk {} (CppType.fundamental .double)) .prvalue), .defined) := rfl

/-- An lvalue of type `int[3]` is converted to a prvalue of pointer to `int`. -/
example (E : Env) :
    varargOperand exampleImpl examplePromotions E
      (Expr.ofType (.mk {} (.array (.mk {} (CppType.fundamental .int)) (some 3))) .lvalue) =
      Except.ok ((Expr.ofType (QualType.ptrTo (.mk {} (CppType.fundamental .int))) .prvalue), .defined) := rfl

/-- An lvalue of function type is converted to a function pointer. -/
example (E : Env) :
    varargOperand exampleImpl examplePromotions E (Expr.ofType voidFn .lvalue) =
      Except.ok ((Expr.ofType (QualType.ptrTo voidFn) .prvalue), .defined) := rfl

/-- The conversions change only the type and the value category. -/
theorem varargOperand_prvalue (I : Implementation) (P : Promotions I) (E : Env) (e : Expr)
    (b : BehaviorClass) (x : Expr) (h : varargOperand I P E e = Except.ok (x, b)) : x.cat = .prvalue := by
  simp only [varargOperand] at h
  split at h
  · cases h
  · injection h with h
    obtain ⟨ rfl, _ ⟩ := h
    rfl

/-- [expr.call]/13 note: the paragraph does not apply to arguments passed to a
function parameter pack: such arguments have a corresponding parameter, so no
default argument promotions are applied to them. -/
def defaultArgPromotionsApply (hasCorrespondingParameter : Bool) : Bool := !hasCorrespondingParameter

theorem defaultArgPromotionsApply_no_parameter : defaultArgPromotionsApply false = true := by
  simp only [defaultArgPromotionsApply, Bool.not_false]

theorem defaultArgPromotionsApply_with_parameter : defaultArgPromotionsApply true = false := by
  simp only [defaultArgPromotionsApply, Bool.not_true]

/-- An argument passed through `...` (`classifyArgs` gives `.more` with
`pack = false`) has no corresponding parameter. -/
theorem promotions_of_ellipsis_args (ellipsis : Bool) (nParams nArgs : Nat)
    (h : classifyArgs ellipsis false 0 nParams nArgs = .more false) : nParams < nArgs := by
  simp only [classifyArgs] at h
  split at h
  · split at h <;> simp at h
  · split at h
    · omega
    · simp at h

end CppStd.Expressions.Part03

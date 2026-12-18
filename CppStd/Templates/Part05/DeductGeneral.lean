import CppStd.Templates.Part05.Call

/-!
# The function type used for deduction ([temp.deduct.general]/3, /6)

The parameter-type adjustment performed after substitution, and the two
phases of substitution (explicit arguments first, then deduced or defaulted
arguments).
-/

namespace CppStd.Templates.Part05

/-! ## Parameter type adjustment [temp.deduct.general]/3 -/

/-- All top-level cv-qualifiers are removed (an unspecified number of
`cv-qualifier-seq`s, as in the grammar). -/
def stripTopCV : Ty → Ty
  | Ty.cv _ t => stripTopCV t
  | Ty.fund f => Ty.fund f
  | Ty.tparam i => Ty.tparam i
  | Ty.ptr t => Ty.ptr t
  | Ty.ref k t => Ty.ref k t
  | Ty.arr t n => Ty.arr t n
  | Ty.fn r ps v nx => Ty.fn r ps v nx
  | Ty.memptr c m => Ty.memptr c m
  | Ty.spec n args => Ty.spec n args
  | Ty.initList t => Ty.initList t
  | Ty.nonded k => Ty.nonded k
  | Ty.pack t => Ty.pack t
  | Ty.valArg e t => Ty.valArg e t
  | Ty.tmArg n => Ty.tmArg n

/-- The stripped form of an unqualified type is the type itself. -/
@[simp] theorem stripTopCV_fund (f : Fundamental) : stripTopCV (Ty.fund f) = Ty.fund f := rfl
@[simp] theorem stripTopCV_tparam (i : Nat) : stripTopCV (Ty.tparam i) = Ty.tparam i := rfl
@[simp] theorem stripTopCV_ptr (t : Ty) : stripTopCV (Ty.ptr t) = Ty.ptr t := rfl
@[simp] theorem stripTopCV_ref (k : RefKind) (t : Ty) : stripTopCV (Ty.ref k t) = Ty.ref k t := rfl
@[simp] theorem stripTopCV_arr (t : Ty) (n : Expr) : stripTopCV (Ty.arr t n) = Ty.arr t n := rfl
@[simp] theorem stripTopCV_fn (r : Ty) (ps : List Ty) (v : Bool) (nx : Expr) :
    stripTopCV (Ty.fn r ps v nx) = Ty.fn r ps v nx := rfl
@[simp] theorem stripTopCV_memptr (c m : Ty) : stripTopCV (Ty.memptr c m) = Ty.memptr c m := rfl
@[simp] theorem stripTopCV_spec (n : TName) (args : List Ty) : stripTopCV (Ty.spec n args) = Ty.spec n args := rfl
@[simp] theorem stripTopCV_initList (t : Ty) : stripTopCV (Ty.initList t) = Ty.initList t := rfl
@[simp] theorem stripTopCV_nonded (k : Nat) : stripTopCV (Ty.nonded k) = Ty.nonded k := rfl
@[simp] theorem stripTopCV_pack (t : Ty) : stripTopCV (Ty.pack t) = Ty.pack t := rfl
@[simp] theorem stripTopCV_valArg (e : Expr) (t : Ty) : stripTopCV (Ty.valArg e t) = Ty.valArg e t := rfl
@[simp] theorem stripTopCV_tmArg (n : TName) : stripTopCV (Ty.tmArg n) = Ty.tmArg n := rfl

/-- Stripping never produces a cv-qualified type. -/
theorem stripTopCV_ne_cv (t : Ty) : ∀ (q : CV) (u : Ty), stripTopCV t ≠ Ty.cv q u := by
  cases t with
  | cv q u => exact stripTopCV_ne_cv u
  | _ => intro q u h; simp at h
termination_by t.size
decreasing_by
  all_goals simp only [Ty.size]
  all_goals omega

/-- Removing top-level cv-qualifiers twice is the same as once. -/
@[simp] theorem stripTopCV_idem (t : Ty) : stripTopCV (stripTopCV t) = stripTopCV t := by
  cases t with
  | cv q u => exact stripTopCV_idem u
  | _ => rfl
termination_by t.size
decreasing_by
  all_goals simp only [Ty.size]
  all_goals omega

/-- [temp.deduct.general]/3 with [dcl.fct]/4: after substitution, a
parameter type is adjusted as a parameter of a function type: top-level
cv-qualifiers are dropped, an array type becomes a pointer to its element
type and a function type becomes a pointer to function. -/
def adjustParamType (p : Ty) : Ty :=
  match stripTopCV p with
  | Ty.arr t _ => Ty.ptr t
  | Ty.fn _ _ _ _ => Ty.ptr (stripTopCV p)
  | q => q

/-- [temp.deduct.general]/3: the function type with each parameter type
adjusted; the return type is not adjusted. -/
def adjustParamTypes : Ty → Ty
  | Ty.fn r ps v nx => Ty.fn r (ps.map adjustParamType) v nx
  | t => t

namespace GeneralExamples

open MatchExamples Ty

/- [temp.deduct.general]/3 example: `void(const int, int[5])` becomes
`void(int, int*)`. -/
#guard adjustParamTypes (fn (fund .void) [cv CV.c int, arr int (Expr.lit 5)] false (Expr.lit 0))
  = fn (fund .void) [int, ptr int] false (Expr.lit 0)
/- A function parameter of function type becomes a pointer to function. -/
#guard adjustParamTypes (fn int [fn int [] false (Expr.lit 0)] false (Expr.lit 0))
  = fn int [ptr (fn int [] false (Expr.lit 0))] false (Expr.lit 0)
/- References and pointers are not adjusted. -/
#guard adjustParamTypes (fn int [ref .lvalue int, ptr int] false (Expr.lit 0))
  = fn int [ref .lvalue int, ptr int] false (Expr.lit 0)

/- [temp.deduct.type]/17: `template<int i> void f1(int a[10][i])` has
the parameter type `int (*)[i]` after adjustment, so `i` is deduced as `20`
from `int v[10][20]`. -/
#guard adjustParamTypes (fn (fund .void) [arr (arr int (Expr.cparam 0)) (Expr.lit 10)] false (Expr.lit 0))
  = fn (fund .void) [ptr (arr int (Expr.cparam 0))] false (Expr.lit 0)
#guard result (matchTy exCtx dflt (adjustParamType (arr (arr int (Expr.cparam 0)) (Expr.lit 10)))
  (adjustArg (fund .void) (arr (arr int (Expr.lit 20)) (Expr.lit 10))))
  == some [(0, [valArg (Expr.lit 20) Expr.typeOfBound])]
/- `template<int i> void f2(int a[i][20])` has the parameter type `int (*)[20]`:
`i` is not deduced. -/
#guard result (matchTy exCtx dflt (adjustParamType (arr (arr int (Expr.lit 20)) (Expr.cparam 0)))
  (adjustArg (fund .void) (arr (arr int (Expr.lit 20)) (Expr.lit 10)))) == some []
/- `template<int i> void f3(int (&a)[i][20])`: `i` is deduced as `10`. -/
#guard result (matchTy exCtx dflt (ref .lvalue (arr (arr int (Expr.lit 20)) (Expr.cparam 0)))
  (ref .lvalue (arr (arr int (Expr.lit 20)) (Expr.lit 10)))) == some [(0, [valArg (Expr.lit 10) Expr.typeOfBound])]

/- [temp.deduct.type]/22 example: `template<class T> void f(T, int = T())`:
with a call `f(1)`, nothing is deduced from the default argument `T()` and
`T` is deduced as `int` from the first argument only. -/
#guard (deduceCall exCtx [tparam 0, fund .int] [.value false int]).toOption
  == some [(0, [fund .int])]

end GeneralExamples

/-- An adjusted parameter type has no top-level cv-qualifiers left. -/
theorem stripTopCV_adjustParamType (p : Ty) : stripTopCV (adjustParamType p) = adjustParamType p := by
  cases h : stripTopCV p with
  | arr t n => simp [adjustParamType, h]
  | fn r ps v nx => simp [adjustParamType, h]
  | cv q u => exact absurd h (stripTopCV_ne_cv p q u)
  | fund _ | tparam _ | ptr _ | ref _ _ | memptr _ _ | spec _ _ | initList _ | nonded _ | pack _ | valArg _ _ | tmArg _ =>
    simp only [adjustParamType, h]
    rw [← h]
    exact stripTopCV_idem p

/-- The adjustment is the same as the array/function-to-pointer adjustment of
an argument type with a non-reference parameter ([temp.deduct.call]/2),
when the parameter type has no nested cv-qualifiers. -/
theorem adjustParamType_eq_adjustArg (p : Ty) (h : stripTopCV p = p.withoutTopCV) :
    adjustParamType p = adjustArg (Ty.fund .void) p := by
  cases p with
  | cv q t =>
    have h' : stripTopCV t = t := h
    simp only [adjustParamType, adjustArg, Ty.withoutTopCV, Ty.isRef]
    rw [show stripTopCV (Ty.cv q t) = stripTopCV t from rfl, h']
    cases t <;> rfl
  | _ => simp [adjustParamType, adjustArg, Ty.withoutTopCV, Ty.isRef, h]

/-- Adjusting an adjusted parameter type changes nothing. -/
theorem adjustParamType_idem (p : Ty) : adjustParamType (adjustParamType p) = adjustParamType p := by
  simp only [adjustParamType]
  cases h : stripTopCV p with
  | cv q u => exact absurd h (stripTopCV_ne_cv p q u)
  | _ => rfl

/-- The adjustment of a function type is idempotent. -/
theorem adjustParamTypes_idem (f : Ty) : adjustParamTypes (adjustParamTypes f) = adjustParamTypes f := by
  cases f with
  | fn r ps v nx => simp [adjustParamTypes, adjustParamType_idem]
  | _ => rfl

/-! ## Function declarations and default arguments -/

/-- The parameter types of a function type; empty for other types. -/
def Ty.paramTypes : Ty → List Ty
  | Ty.fn _ ps _ _ => ps
  | _ => []

/-- A function declaration as written: its function type and, for each
parameter, the type of its default argument if any ([dcl.fct.default]). -/
structure FnDecl where
  /-- The function type; its parameters are in declaration order. -/
  type : Ty
  /-- Default argument type for the parameter at the same position. -/
  defaults : List (Option Ty)
  /-- One entry per parameter. -/
  lengthOK : defaults.length = type.paramTypes.length
  deriving Repr

/-- [temp.deduct.general]/6, [temp.deduct.type]/22: the function type used for
deduction is the declared function type with the default arguments dropped. -/
def FnDecl.forDeduction (d : FnDecl) : Ty := d.type

/-- [temp.deduct.type]/22: a template type-parameter cannot be deduced from
the type of a function default argument: two declarations with the same
function type and different default arguments give the same deductions. -/
theorem deduceCall_indep_of_defaults (ctx : DedCtx) (d₁ d₂ : FnDecl)
    (h : d₁.type = d₂.type) (args : List Arg) :
    deduceCall ctx d₁.forDeduction.paramTypes args = deduceCall ctx d₂.forDeduction.paramTypes args := by
  simp only [FnDecl.forDeduction, h]

/-- [temp.deduct.call]/1: a call with no arguments deduces nothing from a
parameter list without pack expansions. -/
theorem deduceCall_nil (ctx : DedCtx) : ∀ (qs : List Ty), qs.all (fun p => !p.isPack) →
    deduceCall ctx qs [] = pure [] := by
  intro qs
  induction qs with
  | nil => intro _; exact deduceCall.eq_1 ctx
  | cons q qs' ih =>
    intro h
    have hq : (!q.isPack) = true := (List.all_eq_true).1 h q (by simp)
    have hnp : ∀ u, q = Ty.pack u → False := fun u hu => by
      rw [hu] at hq
      have h1 : (Ty.pack u).isPack = true := rfl
      rw [h1] at hq
      simp at hq
    exact deduceCall.eq_4 ctx q qs' (fun u hu _ => hnp u hu) hnp

/-- [temp.deduct.call]/1 with [temp.deduct.type]/22: parameters without a
corresponding argument (parameters whose default arguments are used in the
call) deduce nothing: appending such parameters to a parameter list without
pack expansions leaves the deduction unchanged. -/
theorem deduceCall_unused_params (ctx : DedCtx) (qs : List Ty)
    (hq : qs.all fun p => !p.isPack) :
    ∀ (ps : List Ty) (args : List Arg), ps.all (fun p => !p.isPack) → args.length ≤ ps.length →
      deduceCall ctx (ps ++ qs) args = deduceCall ctx ps args := by
  intro ps
  induction ps with
  | nil =>
    intro args _ hlen
    have : args = [] := by
      match args with
      | [] => rfl
      | a :: args' => simp at hlen
    rw [this, List.nil_append, deduceCall_nil ctx qs hq, deduceCall.eq_1 ctx]
  | cons p ps' ih =>
    intro args hps hlen
    have hpq : (!p.isPack) = true := (List.all_eq_true).1 hps p (by simp)
    have hp : ∀ u, p ≠ Ty.pack u := fun u hu => by
      rw [hu] at hpq
      have h1 : (Ty.pack u).isPack = true := rfl
      rw [h1] at hpq
      simp at hpq
    have e4 : ∀ l, deduceCall ctx (p :: l) [] = pure [] := fun l => deduceCall.eq_4 ctx p l (fun u hu _ => hp u hu) hp
    have e6 : ∀ l a as, deduceCall ctx (p :: l) (a :: as) =
        (match deduceArg ctx {} p a with
        | Except.error e => Except.error e
        | Except.ok b₁ => do
          let b₂ ← deduceCall ctx l as
          mergeBindings ctx.isPack false b₁ b₂) :=
      fun l a as => deduceCall.eq_6 ctx p l a as (fun u hu _ => hp u hu) hp
    simp only [List.cons_append]
    cases args with
    | nil => rw [e4 (ps' ++ qs), e4 ps']
    | cons a args' =>
      rw [e6 (ps' ++ qs) a args', e6 ps' a args']
      have hps' := hps
      simp only [List.all_cons, Bool.and_eq_true] at hps'
      have ih' := ih args' hps'.2
        (by simp only [List.length_cons] at hlen ⊢; omega)
      cases hdd : deduceArg ctx {} p a with
      | error e => rfl
      | ok b₁ => rw [ih']

namespace GeneralExamples

open MatchExamples Ty

/- The declaration `template<class T> void f(T, int = T())`: the default
argument mentions `T`, which is not deduced from it. -/
def fDecl : FnDecl :=
  ⟨fn (fund .void) [tparam 0, fund .int] false (Expr.lit 0),
    [none, some (valArg (Expr.other 0) (tparam 0))], by decide⟩

#guard (deduceCall exCtx fDecl.forDeduction.paramTypes [.value false int]).toOption
  == some [(0, [fund .int])]
/- Deduction is the same when the default argument is replaced. -/
def fDeclNoDef : FnDecl := { fDecl with defaults := [none, none] }

example : deduceCall exCtx fDecl.forDeduction.paramTypes [.value false int]
  = deduceCall exCtx fDeclNoDef.forDeduction.paramTypes [.value false int] := rfl

end GeneralExamples

/-! ## The two phases of substitution [temp.deduct.general]/6 -/

/-- A template argument that mentions no template parameter of the template
being specialized (an explicit argument may only mention parameters of an
enclosing template). -/
def closedArg : Ty → Bool
  | Ty.valArg e _ => e.params.isEmpty
  | _ => true

/-- Whether every binding in `b` is a single closed argument. -/
def closedBindings (b : Bindings) : Bool := b.all fun (_, as) => as.length = 1 && as.all closedArg

/-- No key of `b` is a key of `b'`. -/
def Bindings.disjoint (b b' : Bindings) : Bool :=
  b.all fun (i, _) => (b'.lookup i).isNone

/-- The bindings of `explicit` (phase 1) and of `deduced` (phase 2) of
[temp.deduct.general]/6. -/
structure Phases where
  /-- Explicitly specified template arguments. -/
  explicit : Bindings
  /-- Deduced or defaulted template arguments, for the remaining parameters. -/
  deduced : Bindings
  deriving Repr

/-- The complete bindings after phase 2. -/
def Phases.complete (p : Phases) : Bindings := p.explicit ++ p.deduced

/-- Phase 1: the function type used for deduction, with the explicitly
specified arguments substituted. -/
def Phases.deductionType (V : Validity) (isPack : Nat → Bool) (p : Phases) (f : Ty) :
    Except Invalid Ty := Ty.subst V isPack p.explicit f

/-- Phase 2: the function type of the specialization, with the deduced and
defaulted arguments substituted into the result of phase 1. -/
def Phases.specializationType (V : Validity) (isPack : Nat → Bool) (p : Phases) (f : Ty) :
    Except Invalid Ty := do
  let f₁ ← p.deductionType V isPack f
  Ty.subst V isPack p.deduced f₁

/-- The type substituted with the complete argument list. -/
def Phases.completeType (V : Validity) (isPack : Nat → Bool) (p : Phases) (f : Ty) :
    Except Invalid Ty := Ty.subst V isPack p.complete f

namespace GeneralExamples

open MatchExamples Ty

/-- `template<class T, class U> void f(T, U)` with `f<int>(0, 1)`: phase 1
gives `void(int, U)`, phase 2 gives `void(int, int)`, the same as the complete
substitution. -/
def exPhases : Phases := ⟨[(0, [int])], [(1, [char])]⟩

#guard (exPhases.deductionType (numericValidity Examples.impl) (fun _ => false)
  (fn (fund .void) [tparam 0, tparam 1] false (Expr.lit 0))).toOption
  == some (fn (fund .void) [int, tparam 1] false (Expr.lit 0))
#guard (exPhases.specializationType (numericValidity Examples.impl) (fun _ => false)
  (fn (fund .void) [tparam 0, tparam 1] false (Expr.lit 0))).toOption
  == some (fn (fund .void) [int, char] false (Expr.lit 0))
#guard (exPhases.completeType (numericValidity Examples.impl) (fun _ => false)
  (fn (fund .void) [tparam 0, tparam 1] false (Expr.lit 0))).toOption
  == some (fn (fund .void) [int, char] false (Expr.lit 0))

end GeneralExamples

/-- Substitution leaves a closed expression unchanged. -/
theorem Expr.subst_closed (isPack : Nat → Bool) (b : Bindings) {e : Expr} (h : e.params = []) :
    Expr.subst isPack b e = pure e := by
  cases e with
  | lit _ | other _ => rfl
  | cparam _ => simp [Expr.params] at h

/-- A closed constant argument has a closed expression. -/
theorem closedArg_params {e : Expr} {t : Ty} (h : closedArg (Ty.valArg e t) = true) : e.params = [] := by
  simpa [closedArg] using h

/-- `Bindings.get` depends only on the lookup of the key. -/
theorem Bindings.get_congr (isPack : Nat → Bool) {b b' : Bindings} {i : Nat}
    (h : b.lookup i = b'.lookup i) : b.get isPack i = b'.get isPack i := by
  simp only [Bindings.get, h]

/-- The lookup of a key not in `b` through `b ++ b'` is the lookup in `b'`. -/
theorem Bindings.lookup_append_right {b b' : Bindings} {i : Nat} (h : (b.lookup i).isNone) :
    List.lookup i (b ++ b') = List.lookup i b' := by
  rw [List.lookup_append, Option.or_eq_right_of_none (by simpa using h)]

/-- The lookup of a key of `b` through `b ++ b'` is the lookup in `b`. -/
theorem Bindings.lookup_append_left {b b' : Bindings} {i : Nat} (h : (b.lookup i).isSome) :
    List.lookup i (b ++ b') = List.lookup i b := by
  rw [List.lookup_append, Option.or_eq_left_of_isSome (by simpa using h)]

theorem Bindings.get_of_lookup (isPack : Nat → Bool) {b : Bindings} {i : Nat} {as : List Ty}
    (h : b.lookup i = some as) : b.get isPack i = if isPack i then as else as.take 1 := by
  simp only [Bindings.get, h]

/-- Substituting into a constant template parameter that is not bound to a
value leaves it. -/
theorem Expr.subst_cparam_none (isPack : Nat → Bool) (b : Bindings) {i : Nat}
    (h : b.get isPack i = []) : Expr.subst isPack b (Expr.cparam i) = pure (Expr.cparam i) := by
  simp only [Expr.subst]
  rw [show ((b.get isPack i : List Ty)) = [] from h]

/-- Substituting into a constant template parameter bound to a value gives the value. -/
theorem Expr.subst_cparam_valArg (isPack : Nat → Bool) (b : Bindings) {i : Nat} {e : Expr} {t : Ty}
    (h : b.get isPack i = [Ty.valArg e t]) : Expr.subst isPack b (Expr.cparam i) = pure e := by
  simp only [Expr.subst]
  rw [show ((b.get isPack i : List Ty)) = [Ty.valArg e t] from h]

/-- Substituting into a constant template parameter bound to a single type or
template argument leaves it. -/
theorem Expr.subst_cparam_other (isPack : Nat → Bool) (b : Bindings) {i : Nat} {a : Ty}
    (h : b.get isPack i = [a]) (hv : a.valArg? = none) : Expr.subst isPack b (Expr.cparam i) = pure (Expr.cparam i) := by
  simp only [Expr.subst]
  rw [show ((b.get isPack i : List Ty)) = [a] from h]
  cases a with
  | valArg e t =>
    simp only [Ty.valArg?] at hv
    simp at hv
  | _ => rfl

/-- [temp.deduct.general]/6: substituting the explicitly specified arguments
(phase 1) and then the deduced arguments (phase 2) into a constant expression
is the same as substituting the complete argument list at once, provided the
explicit arguments mention no template parameter and are for other parameters
than the deduced ones. -/
theorem Expr.subst_subst (isPack : Nat → Bool) (b₁ b₂ : Bindings)
    (hc : closedBindings b₁) (hd : b₁.disjoint b₂) (e : Expr) :
    (Expr.subst isPack b₁ e) >>= Expr.subst isPack b₂ = Expr.subst isPack (b₁ ++ b₂) e := by
  have hmem : ∀ j as, b₁.lookup j = some as → (j, as) ∈ b₁ := by
    intro j as h
    rw [List.lookup_eq_some_iff] at h
    obtain ⟨l₁, l₂, rfl, _⟩ := h
    simp
  induction e with
  | lit _ | other _ => rfl
  | cparam i =>
    cases hl : b₁.lookup i with
    | none =>
      have h1 : b₁.get isPack i = [] := by simp [Bindings.get, hl]
      have hg : (b₁ ++ b₂).get isPack i = b₂.get isPack i :=
        Bindings.get_congr isPack (Bindings.lookup_append_right (h := by simpa using hl))
      simp only [Expr.subst]
      rw [h1, show pure (Expr.cparam i) >>= Expr.subst isPack b₂ = Expr.subst isPack b₂ (Expr.cparam i) from rfl]
      simp only [Expr.subst]
      rw [hg]
    | some as =>
      have hlen : as.length = 1 && as.all closedArg := (List.all_eq_true).1 hc (i, as) (hmem i as hl)
      have h2 : (b₂.lookup i).isNone := by
        have := (List.all_eq_true).1 hd (i, as) (hmem i as hl)
        simpa [Bindings.disjoint] using this
      have h2' : b₂.lookup i = none := by simpa using h2
      have h3 : b₂.get isPack i = [] := by simp only [Bindings.get, h2']
      have hgc : (b₁ ++ b₂).get isPack i = b₁.get isPack i :=
        Bindings.get_congr isPack (Bindings.lookup_append_left (h := by simp [hl]))
      have hbind : ∀ e' : Expr, (Except.ok e' >>= Expr.subst isPack b₂) = Expr.subst isPack b₂ e' := fun _ => rfl
      simp only [Expr.subst]
      rw [hgc]
      -- The single explicit argument bound at `i`.
      have hsingle : ∃ a, b₁.get isPack i = [a] ∧ closedArg a := by
        cases hb : isPack i with
        | false =>
          rw [show b₁.get isPack i = as.take 1 from by rw [Bindings.get_of_lookup isPack hl]; simp [hb]]
          cases as with
          | nil => simp at hlen
          | cons a l =>
            cases l with
            | cons _ _ => simp at hlen
            | nil => exact ⟨a, rfl, by simpa using hlen⟩
        | true =>
          rw [show b₁.get isPack i = as from by rw [Bindings.get_of_lookup isPack hl]; simp [hb]]
          cases as with
          | nil => simp at hlen
          | cons a l =>
            cases l with
            | cons _ _ => simp at hlen
            | nil => exact ⟨a, rfl, by simpa using hlen⟩
      obtain ⟨a, ha, hca⟩ := hsingle
      rw [ha]
      cases a with
      | valArg e' t' =>
        rw [show pure e' >>= Expr.subst isPack b₂ = Expr.subst isPack b₂ e' from rfl,
          Expr.subst_closed isPack b₂ (closedArg_params hca)]
      | _ =>
        rw [show pure (Expr.cparam i) >>= Expr.subst isPack b₂ = Expr.subst isPack b₂ (Expr.cparam i) from rfl,
          show Expr.subst isPack b₂ (Expr.cparam i) = pure (Expr.cparam i) from by
          simp only [Expr.subst, h3]]

end CppStd.Templates.Part05

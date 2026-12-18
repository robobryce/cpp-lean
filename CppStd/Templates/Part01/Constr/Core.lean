import CppStd.Templates.Part01.Basic

/-!
# Normalization and satisfaction ([temp.constr.normal], [temp.constr.constr.general],
[temp.constr.op], [temp.constr.atomic], [temp.constr.concept], [temp.constr.fold])
-/

namespace CppStd.Templates.Part01

/-- A concept definition: its template parameters (with a flag telling whether
each is a concept template parameter pack) and its constraint-expression. -/
structure ConceptDef where
  params : List (ParamId × Bool)
  expr : CExpr
  deriving Repr, DecidableEq, Inhabited

/-- Declared concepts, keyed by the identifier of their `named` id. -/
abbrev ConceptEnv := List (Nat × ConceptDef)

/-- The template parameters mentioned by a concept-id. -/
def ConceptId_.params (ci : ConceptId_) : List ParamId :=
  ci.args.flatMap TArg.params ++ (match ci.c with | .param p => [p] | .named _ => [])

/-- An argument is valid if every member type `A::type` it names is the member
type of a template parameter or concept ([temp.constr.decl]/4 example). -/
def TArg.validArg : TArg → Bool
  | param _ | concept _ | base _ | elem _ _ => true
  | memberType a => a.isName
  | ptr a | ref a => a.validArg

/-- The identity mapping on the given parameters. -/
def identityMapping (ps : List ParamId) : ParamMapping := ps.map fun p => (p, .param p)

theorem identityMapping_apply (ps : List ParamId) (p : ParamId) :
    mappingApply (identityMapping ps) p = .param p := by
  induction ps with
  | nil => rfl
  | cons q t ih =>
    simp only [identityMapping, List.map_cons, mappingApply_cons]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h]; exact ih

/-- Size of an expression, used as the recursion fuel of substitution. -/
def CExpr.size : CExpr → Nat
  | lit _ | atom _ _ => 1
  | paren e => e.size + 1
  | conj a b | disj a b => a.size + b.size + 1
  | conceptId _ => 1
  | fold _ _ e => e.size + 1

/-- Size of a constraint. -/
def Constraint.size : Constraint → Nat
  | conj a b | disj a b => a.size + b.size + 1
  | atomic _ _ | conceptDep _ _ => 1
  | fold _ c => c.size + 1

/-- All parameters appearing in the targets of the mappings of a constraint. -/
def Constraint.targets : Constraint → List ParamId
  | conj a b | disj a b => a.targets ++ b.targets
  | atomic _ m | conceptDep _ m => mappingTargets m
  | fold _ c => c.targets

/-! ### Substitution into concept-ids -/

/-- Substitute a concept-name (a concept template parameter) and the
arguments of a concept-id [temp.constr.normal]/1. A concept template parameter
with several arguments cannot be substituted here; that happens only when a
fold is expanded. -/
def substConceptId (σ : ParamId → List TArg) (ci : ConceptId_) : Option ConceptId_ :=
  let args := ci.args.mapM (substTArg σ)
  -- forming `int::type` (a member type of a non-class argument) is invalid
  let args := match args with
    | some as => if as.all TArg.validArg then some as else none
    | none => none
  match ci.c with
  | .named n => (fun args => ⟨.named n, args⟩) <$> args
  | .param p => match σ p with
    | [] => (fun args => ⟨.param p, args⟩) <$> args
    | [.concept c] => (fun args => ⟨c, args⟩) <$> args
    | [.param q] => (fun args => ⟨.param q, args⟩) <$> args
    | _ => none

theorem mapM_some_id {α : Type} (f : α → Option α) (h : ∀ a, f a = some a) (l : List α) :
    l.mapM f = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.mapM_cons, h a, ih]; rfl

theorem substConceptId_id (σ : ParamId → List TArg) (h : ∀ p, σ p = [])
    (ci : ConceptId_) (hv : ci.args.all TArg.validArg = true) :
    substConceptId σ ci = some ci := by
  have hm := mapM_some_id _ (substTArg_id σ h) ci.args
  cases ci with
  | mk c args =>
    cases c with
    | named n => simp [substConceptId, hm, hv]
    | param p => simp [substConceptId, hm, h p, hv]

/-- The substitution mapping each of a concept's parameters to the corresponding
argument of a concept-id ([temp.constr.normal]/1). -/
def argsFor : List (ParamId × Bool) → List TArg → ParamId → List TArg
  | [], _, _ => []
  | _, [], _ => []
  | (p, _) :: ps, a :: as, q => if p = q then [a] else argsFor ps as q

/-! ### Substitution into expressions -/

/--
The chain `E₀ op … op E_{n−1}` produced when a fold over packs with `n`
arguments is expanded ([temp.constr.normal]/1); for `n = 0` it is the
identity element of `op`.
-/
def foldChainE (op : FoldOp) (eᵢ : Nat → CExpr) : Nat → CExpr
  | 0 => if op == .and then .lit true else .lit false
  | i + 1 =>
      if op == .and then .conj (foldChainE op eᵢ i) (eᵢ i) else .disj (foldChainE op eᵢ i) (eᵢ i)

/--
Substitute template arguments into a constraint-expression
[temp.constr.normal]/1: used when a concept-id `C<A₁,…,Aₙ>` is normalized and
the arguments are substituted into the constraint-expression of `C`.
Atomic expressions are not changed (their parameters are recorded in the
parameter mapping). For a fold whose packs receive `N ≠ 1` arguments each, the
fold becomes the chain `E₀ op … op E_{N−1}`; packs receiving different numbers
of arguments make the substitution fail. `substExprFuel fuel` recurses at most
`fuel` levels deep.
-/
def substExprFuel : Nat → (ParamId → List TArg) → CExpr → Option CExpr
  | _, _, .lit b => some (.lit b)
  | _, _, .atom i ps => some (.atom i ps)
  | fuel + 1, σ, .paren e => .paren <$> substExprFuel fuel σ e
  | fuel + 1, σ, .conj a b => .conj <$> substExprFuel fuel σ a <*> substExprFuel fuel σ b
  | fuel + 1, σ, .disj a b => .disj <$> substExprFuel fuel σ a <*> substExprFuel fuel σ b
  | _ + 1, σ, .conceptId ci => .conceptId <$> substConceptId σ ci
  | fuel + 1, σ, .fold op packs e =>
      let sizes := packs.map fun (p, _) => (σ p).length
      if sizes.all (· = 1) then
        .fold op packs <$> substExprFuel fuel σ e
      else if sizes.all (· = sizes.head?.getD 0) then
        let n := sizes.head?.getD 0
        let σᵢ : Nat → ParamId → List TArg := fun i q =>
          match packs.find? (·.1 == q) with
          | some _ => match σ q with
            | a :: as => (as.take i |>.head?.getD a) :: []
            | [] => []
          | none => σ q
        let eᵢ : Nat → CExpr := fun i => (substExprFuel fuel (σᵢ i) e).getD (.lit false)
        some (foldChainE op eᵢ n)
      else none
  | 0, _, _ => none
  decreasing_by all_goals simp_wf <;> simp [CExpr.size] <;> omega

/-- Substitution into a constraint-expression with enough fuel. -/
def substExpr (σ : ParamId → List TArg) (e : CExpr) : Option CExpr :=
  substExprFuel e.size σ e

/-! ### Substitution into normal forms -/

/-- Parameters among `ps` that are substituted with two or more arguments. -/
def multiImages (σ : ParamId → List TArg) (ps : List ParamId) : List Nat :=
  (ps.filter fun p => 2 ≤ (σ p).length).map fun p => (σ p).length

/-- The constraint chain `C₀ op … op C_{n−1}`. -/
def foldChainC (op : FoldOp) (cᵢ : Nat → Constraint) : Nat → Constraint
  | 0 => .atomic (.lit (op == .and)) []
  | i + 1 =>
      if op == .and then .conj (foldChainC op cᵢ i) (cᵢ i) else .disj (foldChainC op cᵢ i) (cᵢ i)

/--
Substitute arguments into the parameter mappings of a normal form
[temp.constr.normal]/1 ("the result of substituting, in the normal form `N`
of `CE`, appearances of `C`'s template parameters in the parameter mappings
of the atomic constraints in `N` with their respective arguments from `CI`").
For a fold expanded constraint whose inner constraint mentions a pack with
`N ≥ 2` arguments, the fold becomes the chain over the `N` elements
([temp.constr.fold]/2–3); the numbers must agree, otherwise the substitution
fails (the pack expansion is invalid, [temp.constr.fold]/4 note).
-/
def substMapping (σ : ParamId → List TArg) : Constraint → Option Constraint
  | .conj a b => .conj <$> substMapping σ a <*> substMapping σ b
  | .disj a b => .disj <$> substMapping σ a <*> substMapping σ b
  | .atomic e m => .atomic e <$> mappingCompose σ m
  | .conceptDep ci m => .conceptDep <$> substConceptId σ ci <*> mappingCompose σ m
  | .fold op c =>
      let sizes := multiImages σ c.targets
      if sizes.isEmpty then
        .fold op <$> substMapping σ c
      else if sizes.all (· = sizes.head?.getD 0) then
        let n := sizes.head?.getD 0
        let σᵢ : Nat → ParamId → List TArg := fun i q =>
          if (σ q).length = n then
            match σ q with
            | a :: as => (as.take i |>.head?.getD a) :: []
            | [] => []
          else σ q
        let cᵢ : Nat → Option Constraint := fun i => substMapping (σᵢ i) c
        some (foldChainC op (fun i => (cᵢ i).getD (.atomic (.lit (op == .and)) [])) n)
      else none
  termination_by c => c.size
  decreasing_by all_goals simp_wf <;> (try simp [Constraint.size]) <;> omega

/-! ### Normalization [temp.constr.normal] -/

/--
The normal form of an expression [temp.constr.normal]/1, in a concept
environment. `none` means normalization fails: the program is ill-formed, no
diagnostic required ([temp.constr.normal]/1).
-/
def normalFormF : Nat → ConceptEnv → CExpr → Option Constraint
  | _, _, .lit b => some (.atomic (.lit b) [])
  | _, _, .atom i ps => some (.atomic (.atom i ps) (identityMapping ps))
  | 0, _, _ => none
  | fuel + 1, env, .paren e => normalFormF fuel env e
  | fuel + 1, env, .conj a b => .conj <$> normalFormF fuel env a <*> normalFormF fuel env b
  | fuel + 1, env, .disj a b => .disj <$> normalFormF fuel env a <*> normalFormF fuel env b
  | fuel + 1, env, .conceptId ci =>
      match ci.c with
      | .param _ => some (.conceptDep ci (identityMapping ci.params))
      | .named n =>
          match env.lookup n with
          | none => none
          | some d =>
              let σ := argsFor d.params ci.args
              match substExpr σ d.expr with
              | none => none
              | some ce =>
                  match normalFormF fuel env ce with
                  | none => none
                  | some nf => substMapping σ nf
  | fuel + 1, env, .fold op _ e => .fold op <$> normalFormF fuel env e
  decreasing_by all_goals simp_wf <;> omega

/-! ### Satisfaction -/

/--
The data needed to check satisfaction. `concepts` is the concept environment,
`args` the template arguments of the constrained entity's template parameters
(a pack has zero or more arguments), `packs` tells which template parameters
are packs, and `atomic` gives the result of substituting a resolved parameter
mapping into an atomic expression and evaluating it: `none` if substitution
fails in the immediate context or the expression is not a constant expression
of type `bool`, [temp.constr.atomic]/3.
-/
structure SatEnv where
  concepts : ConceptEnv
  args : ParamId → List TArg
  packs : ParamId → Bool
  atomic : CExpr → ParamMapping → Option Bool

/-- Resolve a parameter mapping with the template arguments: each target is
substituted. Fails if a target mentions a pack with several arguments. -/
def resolveMapping (env : SatEnv) (m : ParamMapping) : Option ParamMapping :=
  mappingCompose env.args m

/-- The number of elements of a fold expanded constraint: the sizes of the packs
mentioned in the inner constraint ([temp.constr.fold]/1); invalid if they
differ or no pack is mentioned. -/
def foldSize (env : SatEnv) (c : Constraint) : Option Nat :=
  let sizes := (c.targets.filter env.packs).map fun p => (env.args p).length
  match sizes with
  | [] => none
  | n :: ns => if ns.all (· = n) then some n else none

/-- A resolved mapping as a single-valued substitution. -/
def singleOf (m : ParamMapping) : ParamId → List TArg := fun p => [mappingApply m p]

mutual

/-- Satisfaction of the inner constraint of a fold with each pack expansion
parameter replaced by its `i`th element ([temp.constr.fold]/2–3). -/
def satisfiesElement (fuel : Nat) (env : SatEnv) (c : Constraint) (i : Nat) : Bool :=
  let σ : ParamId → List TArg := fun q =>
    if env.packs q then
      [match env.args q with
      | a :: as => as.take i |>.head?.getD a
      | [] => .elem q i]
    else []
  match substMapping σ c with
  | some c' => satisfiedF fuel env c'
  | none => false

/--
Satisfaction of a constraint by template arguments
[temp.constr.constr.general]/2, [temp.constr.op]/2–3, [temp.constr.atomic]/3,
[temp.constr.concept]/2–4, [temp.constr.fold]/2–3. `satisfiedF fuel env c`
recurses at most `fuel` levels through concept-dependent constraints.
-/
def satisfiedF : Nat → SatEnv → Constraint → Bool
  | 0, _, _ => false
  | fuel + 1, env, .conj a b => if satisfiedF fuel env a then satisfiedF fuel env b else false
  | fuel + 1, env, .disj a b => if satisfiedF fuel env a then true else satisfiedF fuel env b
  | _ + 1, env, .atomic e m =>
      match resolveMapping env m with
      | some m' => env.atomic e m' |>.getD false
      | none => false
  | fuel + 1, env, .conceptDep ci m =>
      match resolveMapping env m with
      | none => false
      | some m' =>
          -- substitute the resolved parameter mapping into the concept-id
          match substConceptId (singleOf m') ci,
                ci.args.mapM (substTArg (singleOf m')) with
          | some ci₁, some args₁ =>
              let ci₂ : ConceptId_ := ⟨ci₁.c, args₁⟩
              match ci₂.c with
              | .param _ => satisfiedF fuel env (.conceptDep ci₂ (identityMapping ci₂.params))
              | .named n =>
                  match env.concepts.lookup n with
                  | none => false
                  | some d =>
                      let σ := argsFor d.params ci₂.args
                      match substExpr σ d.expr with
                      | none => false
                      | some ce =>
                          match normalFormF fuel env.concepts ce with
                          | none => false
                          | some nf =>
                              -- further substitute the resolved mapping of CD into CI''
                              let σ' : ParamId → List TArg := fun p =>
                                if (d.params.map Prod.fst).contains p then σ p
                                else [mappingApply m' p]
                              match substMapping σ' nf with
                              | some ci'' => satisfiedF fuel env ci''
                              | none => false
          | _, _ => false
  | fuel + 1, env, .fold op c =>
      match foldSize env c with
      | none => false
      | some n =>
          if op == .and then
            (List.range n).all fun i => satisfiesElement fuel env c i
          else n > 0 && (List.range n).any fun i => satisfiesElement fuel env c i
  decreasing_by all_goals simp_wf <;> omega

end

/-- Normalization with ample recursion fuel. -/
def normalForm (env : ConceptEnv) (e : CExpr) : Option Constraint := normalFormF 64 env e

/-- Satisfaction with ample recursion fuel. -/
def satisfied (env : SatEnv) (c : Constraint) : Bool := satisfiedF 64 env c

end CppStd.Templates.Part01

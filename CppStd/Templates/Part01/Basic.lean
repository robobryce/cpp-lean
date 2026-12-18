import CppStd.Core

/-!
# Shared vocabulary for [temp.pre]–[temp.constr.order]

Template parameters, template arguments (as they appear inside parameter
mappings), constraint expressions and the abstract constraint syntax of
[temp.constr.constr]/1.
-/

namespace CppStd.Templates.Part01

/-! ## Template parameters and arguments -/

/-- A template parameter, identified by its identifier. -/
abbrev ParamId := String

/-- A concept: a declared concept (`named`) or a concept template parameter
(`param`), which is a *dependent concept* [temp.constr.concept]. -/
inductive ConceptId where
  | named (id : Nat)
  | param (p : ParamId)
  deriving Repr, DecidableEq, Inhabited

/--
A template argument as it appears inside a parameter mapping or a
concept-id. Only the structure that [temp.constr.normal] needs to substitute
is modelled: an id-expression denoting a template parameter, a concept, and
compound arguments built from others (pointer/reference to, or an
application such as `U*` or `V&`). `base` is any other argument
(a type-id, a constant) that does not mention a template parameter.
-/
inductive TArg where
  | param (p : ParamId)
  | concept (c : ConceptId)
  | ptr (a : TArg)
  | ref (a : TArg)
  | base (id : Nat)
  /-- The `i`th element of the pack expansion parameter `p` ([temp.constr.fold]/2). -/
  | elem (p : ParamId) (i : Nat)
  /-- A dependent argument of the form `A::type` (a member type of a
  template argument); substituting a non-class argument for the parameter
  forms an invalid expression. -/
  | memberType (a : TArg)
  deriving Repr, DecidableEq, Inhabited

/-- A concept-id `C<A₁, …, Aₙ>`: concept-name and template arguments. -/
structure ConceptId_ where
  c : ConceptId
  args : List TArg
  deriving Repr, DecidableEq, Inhabited

namespace TArg

/-- Template parameters mentioned by an argument. -/
def params : TArg → List ParamId
  | param p => [p]
  | concept (.param p) => [p]
  | concept _ => []
  | ptr a | ref a => a.params
  | base _ | elem _ _ => []
  | memberType a => a.params


end TArg

/-- A parameter mapping of an atomic constraint [temp.constr.atomic]/1:
template parameters that appear in the expression, and the template
arguments they are mapped to. A parameter without an entry maps to itself. -/
abbrev ParamMapping := List (ParamId × TArg)

/-- Lookup with identity default: a parameter without an entry denotes
itself. -/
def mappingApply (m : ParamMapping) (p : ParamId) : TArg :=
  (m.lookup p).getD (.param p)

theorem mappingApply_cons (p k : ParamId) (v : TArg) (t : ParamMapping) :
    mappingApply ((k, v) :: t) p = if p = k then v else mappingApply t p := by
  simp only [mappingApply, List.lookup_cons]
  by_cases h : p = k
  · subst h; simp
  · rw [beq_false_of_ne h, ite_eq_right h]

/-- Keys of a mapping. -/
def mappingKeys (m : ParamMapping) : List ParamId := m.map Prod.fst

theorem mem_mappingKeys_cons (p : ParamId) (k : ParamId) (v : TArg) (t : ParamMapping) :
    p ∈ mappingKeys ((k, v) :: t) ↔ (p = k ∨ p ∈ mappingKeys t) := by
  simp [mappingKeys, List.mem_cons]

theorem mappingApply_of_not_mem {m : ParamMapping} {p : ParamId} (h : p ∉ mappingKeys m) :
    mappingApply m p = .param p := by
  induction m with
  | nil => rfl
  | cons kv t ih =>
    cases kv with
    | mk k v =>
      rw [mappingApply_cons]
      have hk : p ≠ k := fun hc => h (mem_mappingKeys_cons p k v t |>.mpr (Or.inl hc))
      rw [ite_eq_right hk]
      exact ih (fun hc => h (mem_mappingKeys_cons p k v t |>.mpr (Or.inr hc)))

/-- Two mappings agree if they map every parameter to the same argument. Since
parameters without entries denote themselves, it suffices to compare the keys. -/
def MappingEquiv (m₁ m₂ : ParamMapping) : Prop :=
  ∀ p ∈ mappingKeys m₁ ++ mappingKeys m₂, mappingApply m₁ p = mappingApply m₂ p

instance (m₁ m₂ : ParamMapping) : Decidable (MappingEquiv m₁ m₂) :=
  inferInstanceAs (Decidable (∀ p ∈ mappingKeys m₁ ++ mappingKeys m₂, mappingApply m₁ p = mappingApply m₂ p))

theorem MappingEquiv.refl (m : ParamMapping) : MappingEquiv m m := fun _ _ => rfl

/-- Two mappings that agree map every parameter to the same argument. -/
theorem MappingEquiv.apply_eq {m₁ m₂ : ParamMapping} (h : MappingEquiv m₁ m₂) (p : ParamId) :
    mappingApply m₁ p = mappingApply m₂ p := by
  by_cases hp : p ∈ mappingKeys m₁ ++ mappingKeys m₂
  · exact h p hp
  · have h1 : p ∉ mappingKeys m₁ := fun hc => hp (List.mem_append.mpr (Or.inl hc))
    have h2 : p ∉ mappingKeys m₂ := fun hc => hp (List.mem_append.mpr (Or.inr hc))
    rw [mappingApply_of_not_mem h1, mappingApply_of_not_mem h2]

theorem mappingEquiv_of_apply {m₁ m₂ : ParamMapping} (h : ∀ p, mappingApply m₁ p = mappingApply m₂ p) :
    MappingEquiv m₁ m₂ := fun p _ => h p

theorem MappingEquiv.symm {m₁ m₂ : ParamMapping} (h : MappingEquiv m₁ m₂) : MappingEquiv m₂ m₁ :=
  mappingEquiv_of_apply fun p => (h.apply_eq p).symm

/-- Mapping agreement is transitive. -/
theorem MappingEquiv.trans {m₁ m₂ m₃ : ParamMapping} (h₁ : MappingEquiv m₁ m₂)
    (h₂ : MappingEquiv m₂ m₃) : MappingEquiv m₁ m₃ :=
  mappingEquiv_of_apply fun p => (h₁.apply_eq p).trans (h₂.apply_eq p)


/-! ## Substitution of arguments into arguments and mappings -/

/-- Arguments that may name a member type (`A::type`): a template parameter or a
concept (possibly itself named through a member type). -/
def TArg.isName : TArg → Bool
  | param _ | concept _ => true
  | memberType a => a.isName
  | _ => false

/-- Arguments whose member types are all well-formed under substitution. -/
def TArg.ok : TArg → Bool
  | param _ | concept _ | base _ | elem _ _ => true
  | memberType a => a.isName
  | ptr a | ref a => a.ok


/-- Single-valued substitution. A parameter without an image is left alone; a
parameter with two or more images cannot be substituted here ([temp.constr.normal]). -/
def substTArg (σ : ParamId → List TArg) : TArg → Option TArg
  | .param p => match σ p with
    | [] => some (.param p)
    | [a] => some a
    | _ => none
  | .concept (.param p) => match σ p with
    | [] => some (.concept (.param p))
    | [.concept c] => some (.concept c)
    | [a] => some a
    | _ => none
  | .concept c => some (.concept c)
  | .ptr a =>
      match substTArg σ a with
      | some a' => some (.ptr a')
      | none => none
  | .ref a =>
      match substTArg σ a with
      | some a' => some (.ref a')
      | none => none
  | .base i => some (.base i)
  | .elem p i => some (.elem p i)
  | .memberType a =>
      match substTArg σ a with
      | some a' => some (.memberType a')
      | none => none

theorem substTArg_id (σ : ParamId → List TArg) (h : ∀ p, σ p = []) (a : TArg) :
    substTArg σ a = some a := by
  induction a with
  | param p => simp [substTArg, h]
  | concept c =>
    cases c with
    | param p => simp [substTArg, h]
    | named _ => rfl
  | ptr a ih => simp [substTArg, h, ih]
  | ref a ih => simp [substTArg, h, ih]
  | base _ => rfl
  | elem _ _ => rfl
  | memberType a ih => simp [substTArg, h, ih]

/-- Parameters appearing in the targets of a mapping. -/
def mappingTargets : ParamMapping → List ParamId
  | [] => []
  | (_, v) :: t => v.params ++ mappingTargets t

theorem mem_mappingTargets_cons (p : ParamId) (k : ParamId) (v : TArg) (t : ParamMapping) :
    p ∈ mappingTargets ((k, v) :: t) ↔ (p ∈ v.params ∨ p ∈ mappingTargets t) := by
  simp [mappingTargets]

/-- Compose a mapping with a substitution: substitute in every target. Fails
(`none`) if some target mentions a parameter with several images. -/
def mappingCompose (σ : ParamId → List TArg) : ParamMapping → Option ParamMapping
  | [] => some []
  | (k, v) :: t =>
      match substTArg σ v with
      | some v' => match mappingCompose σ t with
        | some t' => some ((k, v') :: t')
        | none => none
      | none => none

theorem mappingCompose_apply (σ : ParamId → List TArg) (m : ParamMapping)
    (h : mappingCompose σ m = some m') (p : ParamId)
    (hσ : ∀ q ∈ mappingTargets m, (σ q).length ≤ 1)
    (hp : p ∉ mappingKeys m → σ p = []) :
    mappingApply m' p = (substTArg σ (mappingApply m p)).getD (.param p) := by
  revert h
  induction m generalizing m' with
  | nil =>
      intro h
      rw [mappingCompose] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [mappingApply, List.lookup_nil, Option.getD, substTArg]
      rw [show σ p = [] from hp (by simp [mappingKeys])]
  | cons kv t ih =>
      cases kv with
      | mk k v =>
        intro h
        rw [mappingCompose] at h
        cases hc : substTArg σ v with
        | none => rw [hc] at h; simp at h
        | some v' =>
          rw [hc] at h
          simp only at h
          cases h' : mappingCompose σ t with
          | none => rw [h'] at h; simp at h
          | some t' =>
            rw [h'] at h
            simp only [Option.some.injEq] at h
            rw [← h]
            have ht : ∀ q ∈ mappingTargets t, (σ q).length ≤ 1 :=
              fun q hq => hσ q (mem_mappingTargets_cons q k v t |>.mpr (Or.inr hq))
            simp only [mappingApply_cons]
            by_cases hk : p = k
            · subst hk; simp only [ite_true]
              rw [hc]; rfl
            · simp only [hk, false_iff, not_false_eq_true, if_true]
              rw [ih ht (fun hc => hp (fun hmem =>
                (mem_mappingKeys_cons p k v t |>.mp hmem).elim hk hc)) h']
              simp

/-! ## Constraint expressions -/

/-- Either logical fold operator. -/
inductive FoldOp where
  | and | or
  deriving Repr, DecidableEq, Inhabited

/--
A `constraint-expression` ([temp.constr.decl]/1) in the shape
[temp.constr.normal]/1 needs. `atom` is any expression that is not a logical
operation, a concept-id or a fold over `&&`/`||` (e.g. `sizeof(T) > 1`, a
requires-expression, `!sad<T>`); it carries the template parameters appearing
in it, so that the identity mapping can be formed. `fold op packs e` is
`( e op ... )`, where `packs` lists the unexpanded packs in `e`, each with a
flag telling whether it is a concept template parameter pack.
-/
inductive CExpr where
  | lit (b : Bool)
  | atom (id : Nat) (params : List ParamId)
  | paren (e : CExpr)
  | conj (a b : CExpr)
  | disj (a b : CExpr)
  | conceptId (ci : ConceptId_)
  | fold (op : FoldOp) (packs : List (ParamId × Bool)) (e : CExpr)
  deriving Repr, DecidableEq, Inhabited

/-- Template parameters appearing in an expression. -/
def CExpr.params : CExpr → List ParamId
  | lit _ => []
  | atom _ ps => ps
  | paren e => e.params
  | conj a b | disj a b => a.params ++ b.params
  | conceptId ci => ci.args.flatMap TArg.params ++
      (match ci.c with | .param p => [p] | .named _ => [])
  | fold _ _ e => e.params

/-! ## Constraints ([temp.constr.constr]/1) -/

/-- The abstract syntax of constraints: conjunctions, disjunctions, atomic
constraints, concept-dependent constraints and fold expanded constraints. -/
inductive Constraint where
  | conj (a b : Constraint)
  | disj (a b : Constraint)
  /-- Atomic constraint: expression and parameter mapping [temp.constr.atomic]/1. -/
  | atomic (e : CExpr) (m : ParamMapping)
  /-- Concept-dependent constraint: concept-id and parameter mapping [temp.constr.concept]/1. -/
  | conceptDep (ci : ConceptId_) (m : ParamMapping)
  /-- Fold expanded constraint [temp.constr.fold]/1. -/
  | fold (op : FoldOp) (c : Constraint)
  deriving Repr, DecidableEq, Inhabited

/-! ## Angle brackets: finding the end of a template-argument-list -/

/--
[temp.names]/7, [temp.pre]/1 (note), [temp.param]/20: scanning a
template-argument-list, the first non-nested `>` ends the list and the first
non-nested `>>` is two `>` tokens, the first of which ends the list. A `>`
is nested when inside `< … >` or `( … )`. `scanArgList acc depth paren ts`
tracks the angle-bracket nesting `depth` and the parenthesis nesting `paren`
and returns the tokens of the list and the remaining tokens, or `none` if the
list is never closed.
-/
def scanArgList (acc : List String) (depth : Nat) (paren : Nat) (ts : List String) :
    Option (List String × List String) :=
  match depth, paren, ts with
  | _, _, [] => none
  | 0, 0, ">" :: rest => some (acc.reverse, rest)
  | depth + 1, 0, ">" :: rest => scanArgList (">" :: acc) depth 0 rest
  | 0, paren + 1, ">" :: rest => scanArgList (">" :: acc) 0 (paren + 1) rest
  | 0, 0, ">>" :: rest => some (acc.reverse, ">" :: rest)
  | 1, 0, ">>" :: rest => some ((">" :: acc).reverse, rest)
  | depth + 2, 0, ">>" :: rest => scanArgList (">" :: ">" :: acc) depth 0 rest
  | 0, paren + 1, ">>" :: rest => scanArgList (">" :: ">" :: acc) 0 (paren + 1) rest
  | 0, 0, ")" :: _ => none
  | depth, paren, "<" :: rest => scanArgList ("<" :: acc) (depth + 1) paren rest
  | depth, paren, "(" :: rest => scanArgList ("(" :: acc) depth (paren + 1) rest
  | depth, paren + 1, ")" :: rest => scanArgList (")" :: acc) depth paren rest
  | depth, paren, t :: ts => scanArgList (t :: acc) depth paren ts

/-- The contents of `name < … >` and the tokens after the closing `>`. -/
def splitTemplateId (ts : List String) : Option (List String × List String) :=
  scanArgList [] 0 0 ts

-- `X<int>` and `X<int>>(...)` end at the first non-nested `>`; `>` inside
-- parentheses is nested; a `>` never closed yields `none`.
#guard scanArgList [] 0 0 ["int", ">", "class"] = some (["int"], ["class"])
#guard scanArgList [] 0 0 ["int", ">>", "x"] = some (["int"], [">", "x"])
#guard scanArgList [] 0 0 ["(", "3", ">", "4", ")", ">", "class"] = some (["(", "3", ">", "4", ")"], ["class"])
#guard scanArgList [] 0 0 ["A", "<", "int", ">", "int", ">", "y"] = some (["A", "<", "int", ">", "int"], ["y"])
#guard scanArgList [] 0 0 ["int"] = none

end CppStd.Templates.Part01

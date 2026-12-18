import CppStd.Basic.Part01.Def

/-!
# [basic.scope], [basic.scope.scope]/1–2: scopes

A program's declarations appear in *scopes*. This file models the scope graph
of a program ([basic.scope.scope]/1) and the vocabulary built on it:
enclosing, immediate, intervening, parent, host and target scopes, and the
belonging of an entity to a scope ([basic.scope.scope]/2).
-/

namespace CppStd.Basic.Part01

/-! ## Kinds of scopes -/

/-- What a `parameter-declaration-clause` is associated with ([basic.scope.param]/1). -/
inductive ParamScopeOwner where
  /-- A `declarator` preceded by a `noptr-declarator`. -/
  | declarator
  /-- A `lambda-declarator`. -/
  | lambdaDeclarator
  /-- A `requirement-parameter-list`. -/
  | requirementParameterList
  /-- A `deduction-guide`. -/
  | deductionGuide
  deriving Repr, DecidableEq, Inhabited

/-- The capture of a `lambda-expression` relevant to [basic.def.odr]/10. -/
inductive Capture where
  /-- A `capture-default`. -/
  | default
  /-- A `simple-capture` naming an entity. -/
  | simple (entity : CppStd.EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- Kinds of scope introduced in [basic.scope] and its subclauses. -/
inductive ScopeKind where
  /-- The global scope ([basic.scope.scope]/1). -/
  | global
  /-- Block scope ([basic.scope.block]/1). -/
  | block
  /-- Function parameter scope ([basic.scope.param]/1), with its owner and
  whether it corresponds to a non-static member function ([basic.def.odr]/10). -/
  | functionParameter (owner : ParamScopeOwner) (nonStaticMemberFunction : Bool)
  /-- Lambda scope ([basic.scope.lambda]), with the lambda's captures. -/
  | lambda (captures : List Capture)
  /-- Namespace scope ([basic.scope.namespace]/1). -/
  | namespace
  /-- Class scope ([basic.scope.class]/1). -/
  | class_
  /-- Enumeration scope ([basic.scope.enum]/1). -/
  | enumeration
  /-- Template parameter scope ([basic.scope.temp]/1–2). -/
  | templateParameter
  /-- Contract-assertion scope ([basic.scope.contract]/1). -/
  | contractAssertion
  deriving Repr, DecidableEq, Inhabited

/-- What introduces a scope ([basic.scope.scope]/1). -/
inductive ScopeIntroducer where
  | declaration
  | parameterDeclarationClause
  | statement
  | handler
  | lambdaExpression
  | contractAssertion
  deriving Repr, DecidableEq, Inhabited

/-! ## The scope graph -/

/-- A scope of a program. Scopes are in general discontiguous; the graph
records for each scope which scope contains it (the scope in which its
introducing construct appears) and a `depth` that decreases towards the
global scope, so that `containing` is acyclic (`ScopeGraph.WellFormed`). -/
structure Scope where
  id : ScopeId
  kind : ScopeKind
  /-- `none` exactly for the global scope. -/
  containing : Option ScopeId := none
  /-- What introduces the scope; `none` for the global scope. -/
  introducer : Option ScopeIntroducer := none
  /-- Depth below the global scope (global scope: 0). -/
  depth : Nat := 0
  /-- For a lambda scope: the block scope of the `compound-statement` of the
  lambda-expression ([basic.def.odr]/10). -/
  lambdaBlockScope : Option ScopeId := none
  /-- For a lambda scope: a contract-assertion scope introduced by a function
  contract assertion of the call operator ([basic.def.odr]/10). -/
  lambdaContractScope : Option ScopeId := none
  deriving Repr, DecidableEq, Inhabited

/-- The scopes of a program. -/
abbrev ScopeGraph := List Scope

/-- Lookup of a scope by id. -/
def ScopeGraph.find (g : ScopeGraph) (s : ScopeId) : Option Scope :=
  match g with
  | [] => none
  | t :: g' => if t.id == s then some t else ScopeGraph.find g' s

/-- The scope containing the scope with the given id, if any. -/
def ScopeGraph.container (g : ScopeGraph) (s : ScopeId) : Option ScopeId :=
  (ScopeGraph.find g s).bind (·.containing)

theorem ScopeGraph.find_cons (g : ScopeGraph) (t : Scope) (s : ScopeId) :
    ScopeGraph.find (t :: g) s = if t.id == s then some t else ScopeGraph.find g s := rfl

theorem ScopeGraph.find_here (g : ScopeGraph) (t : Scope) : ScopeGraph.find (t :: g) t.id = some t := by
  simp [ScopeGraph.find_cons]

theorem ScopeGraph.find_nil (s : ScopeId) : ScopeGraph.find [] s = none := rfl

theorem ScopeGraph.find_mem {g : ScopeGraph} {s : ScopeId} {t : Scope}
    (h : g.find s = some t) : t ∈ g ∧ t.id = s := by
  induction g with
  | nil => simp [ScopeGraph.find_nil] at h
  | cons u g ih =>
    rw [ScopeGraph.find_cons] at h
    by_cases hc : u.id == s
    · simp only [hc] at h
      injection h with h
      exact ⟨by rw [← h]; exact List.mem_cons_self, by rw [← h]; simpa using hc⟩
    · rw [Bool.not_eq_true] at hc
      simp only [hc] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

theorem ScopeGraph.find_eq {g : ScopeGraph} {s : ScopeId} {t : Scope} (h : g.find s = some t) :
    g.container s = t.containing := by
  simp [ScopeGraph.container, h]

/-- Depth of the scope with the given id (0 if there is none). -/
def ScopeGraph.depthOf (g : ScopeGraph) (s : ScopeId) : Nat :=
  (g.find s).map (·.depth) |>.getD 0

/-- The scope is the global scope: it contains the entire program and is
introduced in no other scope ([basic.scope.scope]/1). -/
def Scope.isGlobal (s : Scope) : Bool := s.containing.isNone

/-- [basic.scope.scope]/1: every other scope is introduced in another scope. -/
theorem Scope.containing_intro (s : Scope) (h : ¬s.isGlobal) : s.containing.isSome := by
  rw [Scope.isGlobal, Option.isNone_iff_eq_none] at h
  exact Option.isSome_iff_ne_none.mpr h

/-- A well-formed scope graph: scope ids are unique, and every scope's
containing scope exists and is strictly less deep (so the graph is acyclic). -/
structure ScopeGraph.WellFormed (g : ScopeGraph) : Prop where
  nodup : (g.map (·.id)).Nodup
  descends : ∀ s ∈ g, ∀ p, s.containing = some p → ∃ q ∈ g, q.id = p ∧ q.depth < s.depth

theorem ScopeGraph.find_id_of_nodup {g : ScopeGraph} (nodup : (g.map (·.id)).Nodup) {s : Scope}
    (h : s ∈ g) : g.find s.id = some s := by
  induction g with
  | nil => cases h
  | cons u g ih =>
    simp only [ScopeGraph.find_cons]
    by_cases hc : u.id == s.id
    · have hne : ∀ t ∈ g, t.id ≠ s.id := by
        intro t ht hte
        have nd := List.nodup_cons.mp nodup
        apply nd.1
        apply List.mem_map.mpr
        exact ⟨t, ht, hte.trans (beq_iff_eq.mp hc).symm⟩
      rcases List.mem_cons.mp h with h' | h'
      · rw [h']; exact ScopeGraph.find_here g u
      · exact absurd h' (fun hm => hne s hm rfl)
    · rw [Bool.not_eq_true] at hc
      simp only [hc]
      refine ih ((List.nodup_cons.mp nodup).2) ?_
      rcases List.mem_cons.mp h with h' | h'
      · rw [h'] at hc; simp at hc
      · exact h'

theorem ScopeGraph.WellFormed.find_id {g : ScopeGraph} (wf : g.WellFormed) {s : Scope}
    (h : s ∈ g) : g.find s.id = some s := ScopeGraph.find_id_of_nodup wf.nodup h

/-- In a well-formed graph, the containing scope of a scope of the graph is a
scope of the graph. -/
theorem ScopeGraph.WellFormed.container_mem {g : ScopeGraph} (wf : g.WellFormed) {s : ScopeId}
    {p : ScopeId} (hs : ∃ t ∈ g, t.id = s) (h : g.container s = some p) : ∃ q ∈ g, q.id = p := by
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨q, hq, hqp, _⟩ := wf.descends t ht p (by
    rw [← hts] at h
    rw [ScopeGraph.find_eq (wf.find_id ht)] at h
    exact h)
  exact ⟨q, hq, hqp⟩

/-- [basic.scope.scope]/1: scope `x` *encloses* (contains) scope `y`. -/
inductive Encloses (g : ScopeGraph) : ScopeId → ScopeId → Prop where
  | refl (x : ScopeId) : Encloses g x x
  | step {x y z : ScopeId} : g.container y = some z → Encloses g x z → Encloses g x y

theorem Encloses.refl' (g : ScopeGraph) (x : ScopeId) : Encloses g x x := .refl x

/-- The containing scope of a scope encloses it ([basic.scope.scope]/1: the
scope in which a scope's introducing construct appears contains it). -/
theorem Encloses.container {g : ScopeGraph} {y z : ScopeId} (h : g.container y = some z) :
    Encloses g z y := .step h (.refl' g z)

/-- Enclosure is transitive: an enclosing scope of an enclosing scope encloses. -/
theorem Encloses.trans {g : ScopeGraph} {x y z : ScopeId} (h₁ : Encloses g x y)
    (h₂ : Encloses g y z) : Encloses g x z := by
  induction h₂ generalizing x with
  | refl => exact h₁
  | step hc _ ih => exact Encloses.step hc (ih h₁)

/-- Boolean enclosure by search along `containing`, with fuel. -/
def enclosesB (g : ScopeGraph) : Nat → ScopeId → ScopeId → Bool
  | 0, _, _ => false
  | fuel + 1, x, y =>
    x == y || match g.container y with
      | some z => enclosesB g fuel x z
      | none => false

theorem enclosesB_succ (g : ScopeGraph) (f : Nat) (x y : ScopeId) :
    enclosesB g (f + 1) x y =
      (x == y || match g.container y with
        | some z => enclosesB g f x z
        | none => false) := rfl

theorem enclosesB_succ_some (g : ScopeGraph) (f : Nat) (x y z : ScopeId) (h : g.container y = some z) :
    enclosesB g (f + 1) x y = (x == y || enclosesB g f x z) := by
  rw [enclosesB_succ, h] <;> simp

theorem enclosesB_succ_none (g : ScopeGraph) (f : Nat) (x y : ScopeId) (h : g.container y = none) :
    enclosesB g (f + 1) x y = (x == y) := by
  rw [enclosesB_succ, h] <;> simp

/-- More fuel never loses an enclosure. -/
theorem enclosesB_mono (g : ScopeGraph) (f : Nat) : ∀ (x y : ScopeId),
    enclosesB g f x y = true → enclosesB g (f + 1) x y = true := by
  induction f with
  | zero => intro x y h; simp [enclosesB] at h
  | succ f ih =>
    intro x y h
    cases hm : g.container y with
    | none =>
      rw [enclosesB_succ_none g f x y hm] at h
      rw [enclosesB_succ_none g (f + 1) x y hm]
      exact h
    | some z =>
      rw [enclosesB_succ_some g f x y z hm] at h
      rw [enclosesB_succ_some g (f + 1) x y z hm]
      rw [Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih x z h)

/-- Enclosure strictly lowers depth: a strictly enclosing scope is less deep. -/
theorem Encloses.depth_lt {g : ScopeGraph} (wf : g.WellFormed) {x y : ScopeId} (hy : ∃ s ∈ g, s.id = y)
    (h : Encloses g x y) (hne : x ≠ y) : g.depthOf x < g.depthOf y := by
  induction h with
  | refl => exact absurd rfl hne
  | @step y' z hc he ih =>
    obtain ⟨t, ht, hty⟩ := hy
    rw [← hty] at hc
    rw [ScopeGraph.find_eq (wf.find_id ht)] at hc
    obtain ⟨q, hq, hqz, hlt⟩ := wf.descends t ht z hc
    rw [← hty]
    simp only [ScopeGraph.depthOf, wf.find_id ht, Option.map_some, Option.getD_some]
    by_cases hxz : x = z
    · rw [hxz]
      simp only [← hqz, wf.find_id hq, Option.map_some, Option.getD_some]
      omega
    · have := ih ⟨q, hq, hqz⟩ hxz
      simp only [ScopeGraph.depthOf, ← hqz, wf.find_id hq, Option.map_some, Option.getD_some] at this
      omega

theorem Encloses.depth_le {g : ScopeGraph} (wf : g.WellFormed) {x y : ScopeId}
    (hx : ∃ s ∈ g, s.id = x) (hy : ∃ s ∈ g, s.id = y) (h : Encloses g x y) :
    g.depthOf x ≤ g.depthOf y := by
  obtain ⟨sx, hsx⟩ := hx
  obtain ⟨sy, hsy⟩ := hy
  by_cases hxy : x = y
  · rw [hxy]
    simp only [ScopeGraph.depthOf, ← hsy.2, wf.find_id hsy.1, Option.map_some, Option.getD_some]
    exact Nat.le_refl _
  · have hlt := h.depth_lt wf ⟨sy, hsy⟩ hxy
    simp only [ScopeGraph.depthOf, ← hsx.2, wf.find_id hsx.1, ← hsy.2, wf.find_id hsy.1,
      Option.map_some, Option.getD_some] at hlt ⊢
    omega

/-- Enclosure is a partial order on scopes: it is antisymmetric. -/
theorem Encloses.antisymm {g : ScopeGraph} (wf : g.WellFormed) {x y : ScopeId}
    (hx : ∃ s ∈ g, s.id = x) (hy : ∃ s ∈ g, s.id = y) (h₁ : Encloses g x y) (h₂ : Encloses g y x) :
    x = y := by
  obtain ⟨sx, hsx⟩ := hx
  obtain ⟨sy, hsy⟩ := hy
  by_cases hxy : x = y
  · exact hxy
  · have a := h₁.depth_lt wf ⟨sy, hsy⟩ hxy
    have b := h₂.depth_lt wf ⟨sx, hsx⟩ (fun e => hxy e.symm)
    simp only [ScopeGraph.depthOf, ← hsx.2, wf.find_id hsx.1, ← hsy.2, wf.find_id hsy.1, Option.map_some, Option.getD_some] at a b
    omega

/-- A successful search with at least `depth y + 1` fuel proves enclosure. -/
theorem enclosesB_true (g : ScopeGraph) (wf : g.WellFormed) (x : ScopeId) :
    ∀ (fuel : Nat) (y : ScopeId), (∃ t ∈ g, t.id = y) → g.depthOf y + 1 ≤ fuel →
      enclosesB g fuel x y = true → Encloses g x y := by
  intro fuel
  induction fuel with
  | zero => intro y hy hf h; simp [enclosesB] at h
  | succ fuel ih =>
    intro y ⟨t, ht, hty⟩ hf h
    have hfind : ScopeGraph.find g y = some t := by rw [← hty]; exact wf.find_id ht
    rw [← hty] at h ⊢
    have hcon : g.container t.id = t.containing := by rw [hty]; exact ScopeGraph.find_eq hfind
    simp only [ScopeGraph.depthOf, hfind, Option.map_some, Option.getD_some] at hf
    match hcc : t.containing with
    | none =>
      rw [enclosesB_succ_none g fuel x t.id (by rw [hcon, hcc])] at h
      rw [beq_iff_eq] at h
      exact h ▸ Encloses.refl' g _
    | some p =>
      obtain ⟨q, hq, hqp, hlt⟩ := wf.descends t ht p hcc
      rw [enclosesB_succ_some g fuel x t.id p (by rw [hcon, hcc])] at h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [beq_iff_eq] at h; exact h ▸ Encloses.refl' g _
      · refine Encloses.step (by rw [hcon, hcc]) ?_
        refine ih p ⟨q, hq, hqp⟩ ?_ ?_
        · rw [← hqp, ScopeGraph.depthOf, wf.find_id hq, Option.map_some, Option.getD_some]
          omega
        · simpa using h

/-- Enclosure search is monotone in the fuel. -/
theorem enclosesB_mono_le (g : ScopeGraph) : ∀ (f f' : Nat) (x y : ScopeId), f ≤ f' →
    enclosesB g f x y = true → enclosesB g f' x y = true := by
  intro f f'
  induction f' with
  | zero =>
    intro x y hle h
    rw [Nat.le_zero.mp hle] at h
    simp [enclosesB] at h
  | succ f' ih =>
    intro x y hle h
    by_cases hf : f ≤ f'
    · exact enclosesB_mono g f' x y (ih x y hf h)
    · have hfe : f = f' + 1 := by omega
      exact hfe ▸ h

/-- An enclosure is found by any search with at least `depth y + 1` fuel. -/
theorem encloses_of_encloses (g : ScopeGraph) (wf : g.WellFormed) (x y : ScopeId)
    (hy : ∃ t ∈ g, t.id = y) (h : Encloses g x y) :
    ∀ f, g.depthOf y + 1 ≤ f → enclosesB g f x y = true := by
  induction h with
  | refl =>
    intro f hf
    match f with
    | 0 => omega
    | f' + 1 => rw [enclosesB_succ]; simp
  | @step y' z hc he ih =>
    intro f hf
    obtain ⟨t, ht, hty⟩ := hy
    have hcon : t.containing = some z := by
      rw [← ScopeGraph.find_eq (wf.find_id ht), hty]; exact hc
    obtain ⟨q, hq, hqz, hlt⟩ := wf.descends t ht z hcon
    simp only [← hty, ScopeGraph.depthOf, wf.find_id ht, Option.map_some, Option.getD_some] at hf
    match f with
    | 0 => omega
    | f' + 1 =>
      rw [enclosesB_succ_some g f' x y' z hc, Bool.or_eq_true]
      refine Or.inr (ih ⟨q, hq, hqz⟩ f' ?_)
      simp only [← hqz, ScopeGraph.depthOf, wf.find_id hq, Option.map_some, Option.getD_some]
      omega

/-- The search with fuel `depth y + 1` decides enclosure. -/
theorem enclosesB_iff (g : ScopeGraph) (wf : g.WellFormed) (x y : ScopeId) (hy : ∃ s ∈ g, s.id = y) :
    enclosesB g (g.depthOf y + 1) x y = true ↔ Encloses g x y := by
  constructor
  · intro h
    obtain ⟨t, ht, hty⟩ := hy
    refine enclosesB_true g wf x _ _ ⟨t, ht, hty⟩ ?_ h
    exact Nat.le_refl _
  · intro h
    exact encloses_of_encloses g wf x y hy h _ (Nat.le_refl _)

/-- Enclosure is decidable in a well-formed graph. -/
def decidableEncloses (g : ScopeGraph) (wf : g.WellFormed) (x y : ScopeId) (hy : ∃ s ∈ g, s.id = y) :
    Decidable (Encloses g x y) :=
  decidable_of_iff _ (enclosesB_iff g wf x y hy)

/-! ## [basic.scope.scope]/1: enclosing, immediate and intervening scopes -/

/-- [basic.scope.scope]/1: an *enclosing* scope at a program point whose
immediate scope is `s` is any scope that contains `s`. -/
def enclosingScope (g : ScopeGraph) (s x : ScopeId) : Prop := Encloses g x s

/-- [basic.scope.scope]/1: a scope `x` *intervenes* between a program point
whose immediate scope is `p` and a scope `s` that does not contain the point
if it is or contains `s` but does not contain `p`. -/
def Intervenes (g : ScopeGraph) (p s x : ScopeId) : Prop :=
  (x = s ∨ Encloses g x s) ∧ ¬Encloses g x p

/-- There are no intervening scopes between a point and its own immediate scope. -/
theorem intervenes_self (g : ScopeGraph) (s x : ScopeId) : ¬Intervenes g s s x := by
  intro h
  rcases h.1 with rfl | h1
  · exact h.2 (Encloses.refl' g _)
  · exact h.2 (Encloses.trans h1 (Encloses.refl' g _))

/-- If `x` intervenes between `p` and `s`, then `x` encloses `s` and does not
enclose `p`. -/
theorem Intervenes.encloses {g : ScopeGraph} {p s x : ScopeId} (h : Intervenes g p s x) :
    Encloses g x s := by
  rcases h.1 with rfl | h
  · exact Encloses.refl' g _
  · exact h

theorem Intervenes.antisymm {g : ScopeGraph} (wf : g.WellFormed) {p s x y : ScopeId}
    (hx : ∃ t ∈ g, t.id = x) (hy : ∃ t ∈ g, t.id = y)
    (_h₁ : Intervenes g p s x) (_h₂ : Intervenes g p s y) (e₁ : Encloses g x y) (e₂ : Encloses g y x) :
    x = y := Encloses.antisymm wf hx hy e₁ e₂

/-! ## [basic.scope.scope]/2: parent, inhabiting, target, host, belonging -/

/-- [basic.scope.scope]/2: unless otherwise specified, the smallest scope that
contains a scope `s` is its *parent*. -/
def parentScope (g : ScopeGraph) (s : ScopeId) : Option ScopeId := g.container s

/-- The parent scope encloses the scope. -/
theorem parentScope_encloses {g : ScopeGraph} {s p : ScopeId} (h : parentScope g s = some p) :
    Encloses g p s := Encloses.container h

/-- The parent is the smallest enclosing scope: any other enclosing scope
encloses the parent. -/
theorem parentScope_smallest {g : ScopeGraph} {s p y : ScopeId} (h : parentScope g s = some p)
    (hy : Encloses g y s) (hne : y ≠ s) : Encloses g y p := by
  cases hy with
  | refl => exact absurd rfl hne
  | @step _ z hc he =>
    have hp : g.container s = some p := h
    rw [hp] at hc
    injection hc with hc
    subst hc
    exact he

/-- [basic.scope.scope]/2: unless otherwise specified, no two declarations
(re)introduce the same entity (corresponding declarations with appropriate
linkage are the exception, [basic.link]). -/
def noSharedEntities (ds : List Declaration) : Prop :=
  ∀ d₁ ∈ ds, ∀ d₂ ∈ ds, d₁ ≠ d₂ → ∀ e, e ∈ d₁.entities → e ∉ d₂.entities

/-- [basic.scope.scope]/2: a declaration *inhabits* the immediate scope at
its locus. -/
def Declaration.inhabits (d : Declaration) (s : ScopeId) : Prop := d.locusScope = s

/-- [basic.scope.scope]/2: a declaration's *target scope* is the scope it
inhabits, unless otherwise specified (friend declarations with qualified names
and block-scope `extern` declarations target a larger enclosing scope). -/
def Declaration.target (d : Declaration) : ScopeId := d.targetScope.getD d.locusScope

theorem Declaration.target_inhabits (d : Declaration) (h : d.targetScope = none) :
    d.target = d.locusScope := by simp [Declaration.target, h]

/-- [basic.scope.scope]/2: any names (re)introduced by a declaration are
*bound* to it in its target scope (friend declarations and declarations of
template specializations bind no names). -/
def Declaration.bindsIn (d : Declaration) (s : ScopeId) : Prop :=
  d.bindsNames = true ∧ d.target = s

/-- [basic.scope.scope]/2: the *host* scope of a declaration is the inhabited
scope if that scope is a block scope, and the target scope otherwise. -/
def Declaration.host (g : ScopeGraph) (d : Declaration) : ScopeId :=
  if (g.find d.locusScope).map (·.kind) == some ScopeKind.block then d.locusScope else d.target

/-- [basic.scope.scope]/2: an entity *belongs* to a scope `s` if `s` is the
target scope of a declaration of the entity. -/
def belongsTo (ds : List Declaration) (e : CppStd.EntityId) (s : ScopeId) : Prop :=
  ∃ d ∈ ds, e ∈ d.entities ∧ d.target = s

theorem belongsTo_target (ds : List Declaration) (d : Declaration) (hd : d ∈ ds)
    (e : CppStd.EntityId) (he : e ∈ d.entities) : belongsTo ds e d.target :=
  ⟨d, hd, he, rfl⟩

/-- The declarations of an entity all target the scope it belongs to, unless
otherwise specified ([basic.scope.scope]/2). -/
theorem belongsTo_unique_target (ds : List Declaration) (e : CppStd.EntityId) (s s' : ScopeId)
    (h : noSharedEntities ds) (h₁ : belongsTo ds e s) (h₂ : belongsTo ds e s') : s = s' := by
  obtain ⟨d₁, hd₁, he₁, ht₁⟩ := h₁
  obtain ⟨d₂, hd₂, he₂, ht₂⟩ := h₂
  by_cases hdd : d₁ = d₂
  · rw [hdd] at ht₁; exact ht₁.symm.trans ht₂
  · exact absurd he₂ (h d₁ hd₁ d₂ hd₂ hdd e he₁)

end CppStd.Basic.Part01

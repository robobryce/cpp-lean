import CppStd.Statements.Part01.Jump

/-!
# Declaration statements and the declaration/expression ambiguity
([stmt.dcl], [stmt.ambig])
-/

namespace CppStd.Statements.Part01

/-! ## [stmt.dcl] -/

/-- [stmt.dcl]/1: a declaration-statement introduces one or more new names
into a block. -/
structure DeclarationFacts (D : Type) where
  /-- The identifiers introduced by a block-declaration. -/
  names : D → List Identifier
  /-- Whether a block-declaration declares a variable with automatic storage
  duration ([stmt.dcl]/3). -/
  autoStorage : D → Bool
  /-- Whether a block-declaration has static or thread storage duration
  ([stmt.dcl]/4). -/
  staticStorage : D → Bool
  /-- Whether the initialization of a block-declaration is vacuous
  ([basic.life]); a transfer of control into its scope is then allowed. -/
  vacuousInit : D → Bool
  /-- Identity of declarations, for membership in scopes. -/
  same : D → D → Bool

/-- [stmt.dcl]/1, [basic.scope.hide]: a declaration hides an outer
declaration of the same name for the remainder of the block. -/
def DeclarationFacts.hides (F : DeclarationFacts D) (outer : List D) (d : D) : Bool :=
  outer.any (fun o => (F.names o).any (fun n => n ∈ F.names d))

/-- The names visible in a block after a sequence of declarations. -/
def DeclarationFacts.visibleNames (F : DeclarationFacts D) : List D → List Identifier
  | [] => []
  | d :: ds => F.names d ++ F.visibleNames ds

/-- [stmt.dcl]/3: a block variable with automatic storage duration is
*active* everywhere in its scope after its init-declarator. -/
def DeclarationFacts.activeAt (F : DeclarationFacts D) (scope : List D) (d : D) : Bool :=
  F.autoStorage d && scope.any (F.same d)

/-- [stmt.dcl]/3: upon a transfer of control from `P` to `Q`, the
variables active at `Q` but not at `P` are initialized in declaration
order; unless all of them have vacuous initialization the transfer shall
not be a jump. -/
def transferOK (F : DeclarationFacts D) (P Q : List D) : Conformance :=
  let entered := Q.filter (fun d => F.activeAt Q d && !F.activeAt P d)
  if entered.all F.vacuousInit then .wellFormed else .illFormed

/-- The kinds of transfer of control within a function. -/
inductive JumpKind where
  /-- Sequential execution of statements ([stmt.stmt.seq]). -/
  | sequential
  /-- A `goto` ([stmt.goto]/3). -/
  | goto
  /-- "The transfer from the condition of a switch statement to a case
  label is considered a jump in this respect." -/
  | switchEntry
  deriving Repr, DecidableEq, Inhabited

/-- [stmt.dcl]/3: sequential execution of statements is a transfer of
control that may enter scopes freely (it is not a jump). -/
def transferIsJump (kind : JumpKind) : Bool :=
  match kind with
  | .sequential => false
  | .goto | .switchEntry => true

/-- [stmt.dcl]/3: when a jump would skip a non-vacuous initialization the
program is ill-formed; a sequential transfer is always fine. -/
def transferWF (F : DeclarationFacts D) (kind : JumpKind) (P Q : List D) : Conformance :=
  if !transferIsJump kind then .wellFormed else transferOK F P Q

/-- [stmt.dcl]/3: variables active at `P` and not at `Q` are destroyed in
the reverse order of their construction. -/
def destroyedOnExit (F : DeclarationFacts D) (P Q : List D) : List D :=
  (P.filter (fun d => F.activeAt P d && !F.activeAt Q d)).reverse

/-- [stmt.dcl]/4: dynamic initialization of a block variable with static or
thread storage duration is performed the first time control passes through
its declaration; the variable is considered initialized upon completion
of its initialization. -/
structure StaticInitFacts (D St : Type) where
  /-- Whether the variable's initialization has completed. -/
  initialized : D → St → Bool
  /-- Whether the variable's initialization is in progress. -/
  inProgress : D → St → Bool
  /-- Whether the variable's storage has been constructed. -/
  constructed : D → St → Bool

/-- [stmt.dcl]/4: the first time control passes through the declaration the
variable is initialized; afterwards it is considered initialized. -/
def StaticInitFacts.needsInit (S : StaticInitFacts D St) (d : D) (σ : St) : Bool :=
  !S.initialized d σ && !S.inProgress d σ

/-- [stmt.dcl]/4: concurrent entry waits for completion of the
initialization; a conforming implementation cannot introduce a deadlock. -/
def StaticInitFacts.waits (S : StaticInitFacts D St) (d : D) (σ : St) : Bool :=
  S.inProgress d σ

/-- [stmt.dcl]/5: recursive re-entry while the variable is being initialized
is undefined behavior. -/
def StaticInitFacts.recursiveReentry (S : StaticInitFacts D St) (d : D) (σ : St) : BehaviorClass :=
  if S.inProgress d σ then .undefined else .defined


/-- [stmt.dcl]/4: destruction bookkeeping for a block variable with static or
thread storage duration: `markDestroyed σ d` is the state after the object
associated with `d` has been destroyed, and after that the object is no
longer constructed. -/
structure DestroyOps (D St : Type) where
  markDestroyed : St → D → St
  /-- Whether the variable's object is constructed, in the new state. -/
  constructed' : D → St → Bool
  /-- Marking a variable destroyed removes it from the constructed set. -/
  destroyed_not_constructed : ∀ (σ : St) (d : D), constructed' d (markDestroyed σ d) = false

/-- [stmt.dcl]/4: an object associated with a block variable with static or
thread storage duration is destroyed if and only if it was constructed:
destruction is possible exactly in the states where it was constructed. -/
def StaticInitFacts.destroy (S : StaticInitFacts D St) (ops : DestroyOps D St) (σ : St) (d : D) :
    Option St :=
  if S.constructed d σ then some (ops.markDestroyed σ d) else none

theorem StaticInitFacts.destroy_isSome_iff_constructed (S : StaticInitFacts D St) (ops : DestroyOps D St)
    (σ : St) (d : D) : (S.destroy ops σ d).isSome = true ↔ S.constructed d σ = true := by
  simp [StaticInitFacts.destroy]

theorem StaticInitFacts.destroy_eq_none_of_not_constructed (S : StaticInitFacts D St) (ops : DestroyOps D St)
    {σ : St} {d : D} (h : S.constructed d σ = false) : S.destroy ops σ d = none := by
  simp [StaticInitFacts.destroy, h]

/-- [stmt.dcl]/4: after the destruction the object is no longer constructed,
so it is destroyed only once. -/
theorem StaticInitFacts.destroyed_not_constructed (S : StaticInitFacts D St) (ops : DestroyOps D St)
    {σ σ' : St} {d : D} (h : S.destroy ops σ d = some σ') : ops.constructed' d σ' = false := by
  simp only [StaticInitFacts.destroy] at h
  split at h
  · rw [← Option.some.inj h]; exact ops.destroyed_not_constructed σ d
  · exact absurd h (by simp)

-- requirement on the implementation's destruction bookkeeping
-- ([stmt.dcl]/5, [basic.life]); `constructed` records it per state.

/-- [stmt.dcl]/2: a declaration-statement executes by declaring its names,
completing normally. -/
theorem Steps.decl_iff {H : Hooks E D St V} {d : D} {σ σ' : St} :
    Steps H (.decl d) σ (.normal σ') ↔ H.declare d σ = some σ' := by
  constructor
  · intro h; cases h with | decl _ _ _ h => exact h
  · intro h; exact Steps.decl _ _ _ _ h

/-- The declaration statement completes normally in its initial state when
the declaration has no effect. -/
theorem Steps.decl_none {H : Hooks E D St V} {d : D} {σ : St} (h : H.declare d σ = some σ) :
    Steps H (.decl d) σ (.normal σ) := Steps.decl _ _ _ _ h

/-! ## [stmt.ambig] -/

/-- [stmt.ambig]/1: the syntactic facts used to disambiguate an
expression-statement from a declaration. -/
structure DisambiguationFacts (E D : Type) where
  /-- Whether a name is a type-name ([basic.lookup.qual]). -/
  typeName : Identifier → Bool
  /-- Whether the statement's leftmost subexpression is a function-style
  explicit type conversion to a type ([expr.type.conv]). -/
  functionStyleCast : E → Bool
  /-- Whether the statement can syntactically be a declaration: its first
  declarator starts with a `(`. -/
  declaratorStartsParen : E → Bool
  /-- Whether the outermost declarator has a trailing-return-type. -/
  trailingReturnType : E → Bool
  /-- Whether the statement starts with `auto`. -/
  startsAuto : E → Bool
  /-- Whether the declaration's own name is bound in a template argument
  of the declaration being parsed ([stmt.ambig.bound.diff.parse]). -/
  selfBoundInTemplateArg : E → Bool

/-- [stmt.ambig]/1: an expression-statement with a function-style cast as
its leftmost subexpression that can syntactically be a declaration is
considered a declaration. -/
def DisambiguationFacts.isDeclaration (F : DisambiguationFacts E D) (e : E) : Bool :=
  F.functionStyleCast e && F.declaratorStartsParen e

/-- [stmt.ambig]/2: a statement that can be a declaration with an outermost
declarator with a trailing-return-type is a declaration only if it starts
with `auto`. -/
def DisambiguationFacts.isDeclarationTrailing (F : DisambiguationFacts E D) (e : E) : Bool :=
  F.functionStyleCast e && F.trailingReturnType e && F.startsAuto e

/-- [stmt.ambig]/3: the resolution of an ambiguous statement. -/
def DisambiguationFacts.resolve (F : DisambiguationFacts E D) (e : E) : Conformance × Bool :=
  if F.selfBoundInTemplateArg e then (.illFormed, true)
  else if F.isDeclaration e then (.wellFormed, true)
  else (.wellFormed, false)

/-- [stmt.ambig]/1: `T(a)->m = 7 ;` and `T(a)++ ;` are expression-statements. -/
example (F : DisambiguationFacts E D) (e : E) (h₁ : F.functionStyleCast e = true)
    (h₂ : F.declaratorStartsParen e = false) : F.isDeclaration e = false := by
  simp [DisambiguationFacts.isDeclaration, h₁, h₂]

/-- [stmt.ambig]/1: `T(a) = 7 ;` is a declaration. -/
example (F : DisambiguationFacts E D) (e : E) (h₁ : F.functionStyleCast e = true)
    (h₂ : F.declaratorStartsParen e = true) : F.isDeclaration e = true := by
  simp [DisambiguationFacts.isDeclaration, h₁, h₂]

/-- [stmt.ambig]/3: "The disambiguation is purely syntactic": the meaning
of the names does not affect it. -/
theorem DisambiguationFacts.resolve_purelySyntactic (F F' : DisambiguationFacts E D) (e : E)
    (h₁ : F.functionStyleCast e = F'.functionStyleCast e)
    (h₂ : F.declaratorStartsParen e = F'.declaratorStartsParen e)
    (h₃ : F.selfBoundInTemplateArg e = F'.selfBoundInTemplateArg e) :
    F.resolve e = F'.resolve e := by
  simp [DisambiguationFacts.resolve, DisambiguationFacts.isDeclaration, h₁, h₂, h₃]

/-- [stmt.ambig]/3: a name in a template argument bound to the declaration
being parsed makes the program ill-formed. -/
theorem DisambiguationFacts.resolve_selfBound (F : DisambiguationFacts E D) (e : E)
    (h : F.selfBoundInTemplateArg e = true) : (F.resolve e).1 = .illFormed := by
  simp [DisambiguationFacts.resolve, h]

/-- [stmt.ambig]/3: disambiguation precedes parsing, so a statement
disambiguated as a declaration may still be an ill-formed declaration. -/
def DisambiguationFacts.resolveWF (F : DisambiguationFacts E D) (declWF : E → Bool) (e : E) : Conformance :=
  if F.selfBoundInTemplateArg e then .illFormed
  else if (F.resolve e).2 then if declWF e then .wellFormed else .illFormed
  else .wellFormed

/-- [stmt.ambig]/3: a statement resolved as a declaration whose declaration
is ill-formed is ill-formed although the resolution itself succeeded. -/
theorem DisambiguationFacts.resolveWF_of_illFormedDeclaration (F : DisambiguationFacts E D)
    (declWF : E → Bool) (e : E) (h : (F.resolve e).2 = true) (hself : F.selfBoundInTemplateArg e = false)
    (hdecl : declWF e = false) : F.resolveWF declWF e = .illFormed := by
  simp [DisambiguationFacts.resolveWF, h, hself, hdecl]

/-- [stmt.ambig]/3: class templates are instantiated as necessary to
determine whether a qualified name is a type-name; the result of that
determination is the only fact about a name the disambiguation uses. -/
theorem DisambiguationFacts.isDeclaration_depends_only_on_typeNames (F F' : DisambiguationFacts E D)
    (e : E) (h : F.functionStyleCast e = F'.functionStyleCast e)
    (h' : F.declaratorStartsParen e = F'.declaratorStartsParen e) :
    F.isDeclaration e = F'.isDeclaration e := by
  simp [DisambiguationFacts.isDeclaration, h, h']

/-- [stmt.ambig]/4: a statement that can be a declaration with a
trailing-return-type is a declaration only if it starts with `auto`. -/
theorem DisambiguationFacts.isDeclarationTrailing_requires_auto (F : DisambiguationFacts E D) (e : E)
    (h : F.isDeclarationTrailing e = true) : F.startsAuto e = true := by
  simp only [DisambiguationFacts.isDeclarationTrailing, Bool.and_eq_true] at h
  exact h.2

/-- [stmt.ambig]/4: `auto(s)()->M;` is a function declaration: a
trailing-return-type form that starts with `auto` is a declaration. -/
example (F : DisambiguationFacts E D) (e : E) (h₀ : F.functionStyleCast e = true)
    (h₁ : F.trailingReturnType e = true) (h₂ : F.startsAuto e = true) :
    F.isDeclarationTrailing e = true := by simp [DisambiguationFacts.isDeclarationTrailing, h₀, h₁, h₂]

/-- [stmt.ambig]/4: `S(s)()->M;` is an expression-statement: without
`auto`, the trailing-return-type form is not a declaration. -/
example (F : DisambiguationFacts E D) (e : E) (h₂ : F.startsAuto e = false) :
    F.isDeclarationTrailing e = false := by
  simp [DisambiguationFacts.isDeclarationTrailing, h₂]

end CppStd.Statements.Part01

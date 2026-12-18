import CppStd.Exec.Part04.TaskPromise

/-!
# [exec.scope.concepts] Execution scope concepts
-/

namespace CppStd.Exec.Part04

/-- Identity of an async scope ([exec.scope.concepts]/1). -/
abbrev ScopeId := Nat

/-! ### `scope_association` ([exec.scope.concepts]/1-2) -/

/-- The syntactic part of `scope_association<Assoc>` ([exec.scope.concepts]/1):
`movable`, nothrow move construction and assignment, `default_initializable`,
and the expressions `static_cast<bool>(assoc)` (`noexcept`) and
`assoc.try_associate()` returning `Assoc`. -/
structure ScopeAssociationOps (Assoc : Type) where
  /-- `static_cast<bool>(assoc)`. -/
  toBool : Assoc → Bool
  /-- `assoc.try_associate()`. -/
  tryAssociate : Assoc → Assoc
  /-- Move construction: the new object and the source afterwards. -/
  moveCtor : Assoc → Assoc × Assoc
  /-- Move assignment `assoc1 = std::move(assoc2)`: both afterwards. -/
  moveAssign : Assoc → Assoc → Assoc × Assoc
  /-- A default-constructed object. -/
  default : Assoc
  /-- `is_nothrow_move_constructible_v<Assoc>`. -/
  nothrowMoveCtor : Prop
  /-- `is_nothrow_move_assignable_v<Assoc>`. -/
  nothrowMoveAssign : Prop

/-- [exec.scope.concepts]/2: the semantics a type `Assoc` must have to model
`scope_association`. `owns a` is the association `a` owns (`none` = not
engaged). -/
structure ScopeAssociationModel (Assoc : Type) extends ScopeAssociationOps Assoc where
  /-- The association owned by an object, if engaged. -/
  owns : Assoc → Option ScopeId
  /-- `static_cast<bool>(assoc)` is `true` iff `assoc` is engaged. -/
  bool_iff : ∀ a, toBool a = (owns a).isSome
  /-- A default constructed object is not engaged. -/
  default_not_engaged : owns default = none
  /-- No two distinct objects own the same association. -/
  no_sharing : ∀ a b s, owns a = some s → owns b = some s → a = b
  /-- After move construction the source is not engaged. -/
  moveCtor_source : ∀ a, owns (moveCtor a).2 = none
  /-- The move constructor transfers the association. -/
  moveCtor_target : ∀ a, owns (moveCtor a).1 = owns a
  /-- After `assoc1 = std::move(assoc2)`, `assoc1` owns `assoc2`'s association. -/
  moveAssign_target : ∀ a b, owns (moveAssign a b).1 = owns b
  /-- After `assoc1 = std::move(assoc2)`, `assoc2` is not engaged. -/
  moveAssign_source : ∀ a b, owns (moveAssign a b).2 = none
  /-- Destroying `assoc` releases its association, if any: nothing else owns it afterwards. -/
  destroy_releases : ∀ a s, owns a = some s → ∀ b, owns b = some s → b = a

/-- An engaged object's `bool` is `true`. -/
theorem ScopeAssociationModel.engaged_iff (m : ScopeAssociationModel Assoc) (a : Assoc) :
    m.toBool a = true ↔ ∃ s, m.owns a = some s := by
  rw [m.bool_iff a]
  cases m.owns a with
  | none => simp
  | some s => simp

/-- A default-constructed object is not engaged. -/
theorem ScopeAssociationModel.default_not_engaged' (m : ScopeAssociationModel Assoc) :
    m.toBool m.default = false := by
  rw [m.bool_iff, m.default_not_engaged]
  rfl

/-- An object that is not engaged has `bool` `false`. -/
theorem ScopeAssociationModel.not_engaged_bool (m : ScopeAssociationModel Assoc) (a : Assoc)
    (h : m.owns a = none) : m.toBool a = false := by rw [m.bool_iff, h]; rfl

/-! ### `try_associate()` of an association ([exec.scope.concepts]/2) -/

/-- For an engaged `assoc`, `assoc.try_associate()` either returns an object
that is not engaged or acquires a *new* association with `assoc`'s associated
scope and returns an engaged object owning it. -/
def TryAssociateSpec (m : ScopeAssociationModel Assoc) : Prop :=
  ∀ a s, m.owns a = some s →
    m.owns (m.tryAssociate a) = none ∨
      (m.owns (m.tryAssociate a) = some s ∧ m.tryAssociate a ≠ a)

/-- For an object `assoc` that is not engaged, `assoc.try_associate()` returns an
object that is not engaged. -/
def TryAssociateDisengaged (m : ScopeAssociationModel Assoc) : Prop :=
  ∀ a, m.owns a = none → m.owns (m.tryAssociate a) = none

/-- [exec.scope.concepts]/2, last two bullets. -/
def ScopeAssociationModel.tryAssociateSpec (m : ScopeAssociationModel Assoc) : Prop :=
  TryAssociateSpec m ∧ TryAssociateDisengaged m

/-- Under the spec, `try_associate()` never returns an association with a
different scope. -/
theorem ScopeAssociationModel.tryAssociate_same_scope (m : ScopeAssociationModel Assoc)
    (h : TryAssociateSpec m) (a : Assoc) (s : ScopeId) (ha : m.owns a = some s)
    (t : ScopeId) (ht : m.owns (m.tryAssociate a) = some t) : t = s := by
  rcases h a s ha with h' | ⟨h', _⟩
  · rw [h'] at ht; cases ht
  · rw [h'] at ht; cases ht; rfl

/-- Under the spec, `try_associate()` on a disengaged object stays disengaged. -/
theorem ScopeAssociationModel.tryAssociate_disengaged (m : ScopeAssociationModel Assoc)
    (h : TryAssociateDisengaged m) (a : Assoc) (ha : m.owns a = none) :
    m.toBool (m.tryAssociate a) = false := by
  rw [m.bool_iff, h a ha]
  rfl

/-- The new association of an engaged `try_associate()` is not the old one:
by `no_sharing` it is a different object. -/
theorem ScopeAssociationModel.tryAssociate_new (m : ScopeAssociationModel Assoc)
    (h : TryAssociateSpec m) (a : Assoc) (s : ScopeId) (ha : m.owns a = some s)
    (he : (m.owns (m.tryAssociate a)).isSome = true) :
    m.owns (m.tryAssociate a) = some s ∧ m.tryAssociate a ≠ a := by
  rcases h a s ha with h' | h''
  · rw [h'] at he; cases he
  · exact h''

/-- Moving leaves the source disengaged, so its `bool` is `false`. -/
theorem ScopeAssociationModel.moveCtor_source_bool (m : ScopeAssociationModel Assoc) (a : Assoc) :
    m.toBool (m.moveCtor a).2 = false := by
  rw [m.bool_iff, m.moveCtor_source]
  rfl

theorem ScopeAssociationModel.moveAssign_source_bool (m : ScopeAssociationModel Assoc) (a b : Assoc) :
    m.toBool (m.moveAssign a b).2 = false := by
  rw [m.bool_iff, m.moveAssign_source]
  rfl

/-- Moving preserves the target's engagement. -/
theorem ScopeAssociationModel.moveCtor_target_bool (m : ScopeAssociationModel Assoc) (a : Assoc) :
    m.toBool (m.moveCtor a).1 = m.toBool a := by rw [m.bool_iff, m.bool_iff, m.moveCtor_target]

/-! ### `scope_token` ([exec.scope.concepts]/3-5) -/

/-- A sender as seen by `scope_token`: its completion signatures for each
environment type, and the environments it is a `sender_in` of. -/
structure ScopedSender (V : Type) where
  /-- `completion_signatures_of_t<S, E>`. -/
  signaturesOf : (E : Type) → CompletionSignatures V E
  /-- `sender_in<S, E>`. -/
  senderIn : (E : Type) → Prop

/-- The syntactic requirements of `scope_token<Token>` ([exec.scope.concepts]/3):
`copyable`, `token.try_associate()` is a `scope_association`, and
`token.wrap(test-sender)` is a `sender_in<test-env>`. -/
structure ScopeTokenOps (Token Assoc V : Type) where
  /-- `token.try_associate()`. -/
  tryAssociate : Token → Assoc
  /-- `token.wrap(sndr)`. -/
  wrap : Token → ScopedSender V → ScopedSender V
  /-- `copyable<Token>`. -/
  copyable : Prop

/-- [exec.scope.concepts]/5: no exceptions are thrown from copy construction,
move construction, copy assignment or move assignment of `Token`. -/
def ScopeTokenNothrowCopies (Token : Type) (copy move : Token → Token × Token) : Prop :=
  (∀ t, (copy t).1 = t) ∧ (∀ t, (move t).1 = t)

/-- [exec.scope.concepts]/4: unspecified `test-sender` and `test-env` types such
that `sender_in<test-sender, test-env>` is modeled. -/
def testSender (V : Type) : ScopedSender V where
  signaturesOf := fun _ => []
  senderIn := fun _ => True

/-- The semantic requirements a type `Token` must satisfy to model
`scope_token` ([exec.scope.concepts]/5), given a `scope_association` model for
the association type. -/
structure ScopeTokenModel (Token Assoc V : Type) extends ScopeTokenOps Token Assoc V where
  /-- The association model of `Assoc`. -/
  assoc : ScopeAssociationModel Assoc
  /-- `token.try_associate()` follows the association's rule: disengaged, or a
  new association with `token`'s associated scope. -/
  tryAssociate_spec : TryAssociateSpec assoc ∧ TryAssociateDisengaged assoc
  /-- The associated scope of every token. -/
  scope : Token → ScopeId
  /-- `token.try_associate()` acquires an association with `token`'s scope. -/
  tryAssociate_scope : ∀ t s, assoc.owns (tryAssociate t) = some s → s = scope t
  /-- `token.wrap(sndr)` is valid and its type models `sender`: it is a
  `sender_in` of every environment `sndr` is. -/
  wrap_senderIn : ∀ (t : Token) (s : ScopedSender V) (E : Type),
    s.senderIn E → (wrap t s).senderIn E
  /-- `completion_signatures_of_t<decltype(token.wrap(sndr)), E>` contains the
  same completion signatures as `completion_signatures_of_t<decltype((sndr)), E>`
  for all `E` with `sender_in<decltype((sndr)), E>`. -/
  wrap_signatures : ∀ (t : Token) (s : ScopedSender V) (E : Type),
    s.senderIn E → (wrap t s).signaturesOf E = s.signaturesOf E

/-- `token.wrap(test-sender)` is a `sender_in<test-env>` ([exec.scope.concepts]/3). -/
theorem ScopeTokenModel.wrap_testSender (m : ScopeTokenModel Token Assoc V) (t : Token) (E : Type) :
    (m.wrap t (testSender V)).senderIn E := m.wrap_senderIn t (testSender V) E trivial

/-- Wrapping twice does not change the signatures further. -/
theorem ScopeTokenModel.wrap_wrap_signatures (m : ScopeTokenModel Token Assoc V)
    (t t' : Token) (s : ScopedSender V) (E : Type) (h : s.senderIn E) :
    (m.wrap t' (m.wrap t s)).signaturesOf E = s.signaturesOf E := by
  rw [m.wrap_signatures t' (m.wrap t s) E (m.wrap_senderIn t s E h), m.wrap_signatures t s E h]

/-- A token's `try_associate()` result is disengaged or engaged with the token's scope. -/
theorem ScopeTokenModel.try_associate_scope' (m : ScopeTokenModel Token Assoc V) (t : Token)
    (_h : TryAssociateSpec m.assoc) (ht : (m.assoc.owns (m.tryAssociate t)).isSome = true) :
    ∃ s, m.assoc.owns (m.tryAssociate t) = some s ∧ s = m.scope t := by
  cases hs : m.assoc.owns (m.tryAssociate t) with
  | none => rw [hs] at ht; cases ht
  | some s =>
    refine ⟨s, rfl, ?_⟩
    exact m.tryAssociate_scope t s hs

end CppStd.Exec.Part04

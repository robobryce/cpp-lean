import CppStd.Exec.Part03.Traits
import CppStd.Exec.Part03.IntoVariant

/-!
# [exec.associate] `execution::associate`

`associate(sndr, token)` wraps a sender with `token.wrap`, tries to
associate the wrapped sender with the token's async scope, and returns a
`basic-sender` whose data is the exposition-only `associate-data`. The
operation state either connects the wrapped sender to the receiver (when the
association succeeded) or completes the receiver with `set_stopped`.

The `associate-data` class template is modelled generically over the wrapped
sender type `S` and the association type `A`, since these are
`remove_cvref_t<decltype(declval<Token&>().wrap(declval<Sender>()))>` and
`decltype(declval<Token&>().try_associate())`, i.e. determined by `Token`.
-/

namespace CppStd.Exec.Part03

/-! ## [exec.associate]/2: `associate-data` -/

/-- The exposition-only class template `associate-data<Token, Sender>`
([exec.associate]/2). `sndr` is the union member holding the wrapped sender
(`none` when it has been destroyed); `assoc` is the association. -/
structure AssociateData (S A : Type) where
  /-- `assoc`: `token.try_associate()`; `none` is a disengaged association. -/
  assoc : Option A
  /-- `sndr`: the wrapped sender, present exactly when `assoc` is engaged. -/
  sndr : Option S
  deriving Repr, Inhabited

/-- The two-argument constructor `associate-data(Token t, Sender&& s)`
([exec.associate]/2): initialises `sndr` with `t.wrap(std::forward<Sender>(s))`
and `assoc` with `t.try_associate()`, guarded so that `sndr` is destroyed
unless the association succeeded. -/
def AssociateData.make (wrap : S → S) (tryAssociate : Unit → Option A) (s : S) :
    AssociateData S A :=
  ⟨tryAssociate (), (tryAssociate ()).bind fun _ => some (wrap s)⟩

/-- [exec.associate]/3: `bool(a.assoc)` is true if and only if an association
was successfully made and is owned by `a`. -/
def AssociateData.ownsAssociation (a : AssociateData S A) : Bool := a.assoc.isSome

/-- The invariant maintained by every constructor: the wrapped sender is
present exactly when the association is owned. -/
def AssociateData.Invariant (a : AssociateData S A) : Prop :=
  a.sndr.isSome = a.ownsAssociation

theorem AssociateData.make_invariant (wrap : S → S) (tryAssociate : Unit → Option A) (s : S) :
    (AssociateData.make wrap tryAssociate s).Invariant := by
  simp [AssociateData.make, AssociateData.Invariant, AssociateData.ownsAssociation]
  cases tryAssociate () <;> rfl

/-- The copy constructor `associate-data(const associate-data& other)`
([exec.associate]/4): `assoc` is initialised with
`other.assoc.try_associate()`; if that is engaged, `sndr` is initialised with
`other.sndr`. Well-formed only when `wrap-sender` models `copy_constructible`
(the `noexcept` clause is `is_nothrow_copy_constructible_v<wrap-sender> &&
noexcept(other.assoc.try_associate())`). -/
def AssociateData.copy [Inhabited S] (copyConstructible : Bool) (tryAssociate : A → Option A)
    (copy : S → S) (other : AssociateData S A) : Option (AssociateData S A) :=
  if copyConstructible then
    some ⟨other.assoc.bind tryAssociate,
      (other.assoc.bind tryAssociate).bind fun _ => some (copy (other.sndr.getD default))⟩
  else none

/-- The parts constructor `associate-data(pair<assoc-t, sender-ref> parts)`
([exec.associate]/5): `assoc` is initialised with `std::move(parts.first)`; if
engaged, `sndr` is initialised with `std::move(*parts.second)`. -/
def AssociateData.ofParts (parts : A × S) : AssociateData S A := ⟨some parts.1, some parts.2⟩

/-- The destructor `~associate-data()` ([exec.associate]/6): if
`bool(assoc)` is true, destroys `sndr`. -/
def AssociateData.destroy (a : AssociateData S A) : AssociateData S A :=
  if a.ownsAssociation then ⟨a.assoc, none⟩ else a

/-- `release()` ([exec.associate]/7): constructs a `sender-ref` initialised
with `addressof(sndr)` if `bool(assoc)` is true and with `nullptr` otherwise,
and returns `pair{std::move(assoc), std::move(u)}`. -/
def AssociateData.release (a : AssociateData S A) : Option A × Option S :=
  if a.ownsAssociation then ⟨a.assoc, a.sndr⟩ else ⟨a.assoc, none⟩

/-- `release` of data constructed from parts yields those parts. -/
theorem AssociateData.release_ofParts (parts : A × S) :
    (AssociateData.ofParts (S := S) parts).release = ⟨some parts.1, some parts.2⟩ := by
  simp [AssociateData.release, AssociateData.ownsAssociation, AssociateData.ofParts]

/-- `release` never changes the association. -/
theorem AssociateData.release_assoc (a : AssociateData S A) : a.release.1 = a.assoc := by
  simp [AssociateData.release]; split <;> rfl

/-- The parts constructor maintains the invariant. -/
theorem AssociateData.ofParts_invariant (parts : A × S) :
    (AssociateData.ofParts (S := S) parts).Invariant := by
  simp [AssociateData.Invariant, AssociateData.ownsAssociation, AssociateData.ofParts]

/-- A copy of data that re-associates successfully maintains the invariant. -/
theorem AssociateData.copy_invariant [Inhabited S] {tryAssociate : A → Option A} {copy : S → S}
    {other : AssociateData S A} {a : AssociateData S A}
    (ha : AssociateData.copy true tryAssociate copy other = some a) : a.Invariant := by
  rw [AssociateData.copy] at ha
  split at ha
  · obtain rfl := Option.some.inj ha
    simp only [AssociateData.Invariant, AssociateData.ownsAssociation]
    cases other.assoc.bind tryAssociate <;> rfl
  · exact absurd ha (by simp)

/-! ## [exec.associate]/8: the `associate` adaptor object -/

/-- [exec.associate]/8: `associate(sndr, token)` is ill-formed if `sndr` is
not a sender or `token` is not a scope token. -/
def associateWellFormed (T : Traits) (S Token : Ty) : Conformance :=
  if T.sender S && T.scopeToken Token then .wellFormed else .illFormed

/-- Otherwise `associate(sndr, token)` is expression-equivalent to
`make-sender(associate, associate-data(token, sndr))`: a `basic-sender`
with tag `associate_t` and data the `associate-data`. -/
def associateSender : BasicSender :=
  ⟨.associate, .atom "associate-data", []⟩

/-- [exec.associate]/9: `impls-for<associate_t>::check-types<Sndr, Env...>()`:
`get_completion_signatures<child_type_t, FWD-ENV-T(Env)...>()` must be
well-formed, where `child_type_t` is `associate_data_t::wrap-sender`. -/
def fwdEnvTypeOf (Env : Ty) : Ty := .tuple (.pack [.atom "FWD-ENV-T", Env])

/-- [exec.associate]/9: `impls-for<associate_t>::check-types<Sndr, Env...>()`:
`get_completion_signatures<child_type_t, FWD-ENV-T(Env)...>()` must be
well-formed, where `child_type_t` is `associate_data_t::wrap-sender`. -/
def associateCheckTypes (T : Traits) (wrapSender Env : Ty) : Conformance :=
  if T.senderIn wrapSender (fwdEnvTypeOf Env) then .wellFormed else .illFormed

/-! ## [exec.associate]/10: `impls-for<associate_t>::get-state` -/

/-- The completions an operation state can perform on a receiver. -/
inductive Action where
  /-- `start(op)`. -/
  | start
  /-- `set_stopped(rcvr)`. -/
  | setStopped
  deriving Repr, DecidableEq, Inhabited

/-- The operation state of `associate`: either an associated operation state
(connect result of the wrapped sender and the receiver) or, when no
association was made, the receiver to complete with `set_stopped`. -/
inductive AssociateOpState (A R : Type) where
  /-- `assoc` is engaged: `op` is the connected operation. -/
  | associated (assoc : A) (op : Unit → List Action)
  /-- `assoc` is disengaged: `rcvr` points at the receiver. -/
  | unassociated (rcvr : R)
  deriving Inhabited

/-- `op_state(parts, r)` ([exec.associate]/10): initialises `assoc` with
`parts.first`; if engaged, initialises `op` with
`connect(std::move(*parts.second), std::move(r))`, otherwise `rcvr` with
`addressof(r)`. -/
def AssociateOpState.make (connect : S → R → Unit → List Action) (parts : Option A × Option S)
    (r : R) : AssociateOpState A R :=
  match parts with
  | (some a, some s) => .associated a (connect s r)
  | _ => .unassociated r

/-- `op_state(associate_data_t&& ad, r)` is `op_state(std::move(ad).release(), r)`. -/
def AssociateOpState.ofData (connect : S → R → Unit → List Action) (ad : AssociateData S A)
    (r : R) : AssociateOpState A R :=
  AssociateOpState.make connect (ad.release) r

/-- The copy-constructing overload `op_state(const associate_data_t& ad, r)`
requires `copy_constructible<associate_data_t>`; the copy is released like
the original. -/
def AssociateOpState.ofCopy (connect : S → R → Unit → List Action)
    (ad : AssociateData S A) (r : R) : AssociateOpState A R :=
  AssociateOpState.make connect (ad.release) r

/-- `run()` ([exec.associate]/10): `start(op)` if `assoc`, otherwise
`set_stopped(std::move(*rcvr))`. -/
def AssociateOpState.run : AssociateOpState A R → List Action
  | .associated _ op => op ()
  | .unassociated _ => [.setStopped]

/-- An associated operation state starts the wrapped sender's operation. -/
theorem AssociateOpState.run_associated (connect : S → R → Unit → List Action) (a : A) (s : S) (r : R) :
    (AssociateOpState.make connect (some a, some s) r).run = connect s r () := rfl

/-- An unassociated operation state completes the receiver with
`set_stopped`. -/
theorem AssociateOpState.run_unassociated (r : R) :
    (AssociateOpState.unassociated r (A := A)).run = [.setStopped] := rfl

/-- [exec.associate]/11: the `noexcept` clause of `get-state`:
`(is_same_v<Sndr, remove_cvref_t<Sndr>> || is_nothrow_constructible_v<remove_cvref_t<Sndr>, Sndr>) &&
nothrow-callable<connect_t, wrap-sender, Rcvr>`. -/
def associateGetStateNoexcept (isSameOrNothrowConstructible : Bool) (T : Traits)
    (wrapSender Rcvr : Ty) : Bool :=
  isSameOrNothrowConstructible && T.nothrowConnect wrapSender Rcvr

/-- [exec.associate]/12: `impls-for<associate_t>::start` is
`[](auto& state, auto&) noexcept { state.run(); }`. -/
def associateStart (state : AssociateOpState A R) : List Action := state.run

/-! ## [exec.associate]/13 -/

/-- [exec.associate]/13: the evaluation of `associate(sndr, token)` may cause
side effects observable via `token`'s associated async scope object: the
`try_associate` call is made when the `associate-data` is constructed. -/
theorem associate_evaluates_tryAssociate (wrap : S → S) (tryAssociate : Unit → Option A) (s : S) :
    (AssociateData.make wrap tryAssociate s).assoc = tryAssociate () := by
  simp [AssociateData.make]

/-- Example: associating with a token whose scope accepts the association
keeps the wrapped sender; one whose scope is finished does not. -/
example : (AssociateData.make (fun s => s) (fun _ => some ()) "sndr").sndr = some "sndr" := by decide

example : (AssociateData.make (fun s : String => s) (fun _ => (none : Option Unit)) "sndr").sndr = none := by
  decide

end CppStd.Exec.Part03

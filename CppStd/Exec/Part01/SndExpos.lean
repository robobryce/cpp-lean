import CppStd.Exec.Part01.Snd

/-!
# [exec.snd.expos] `product-type` as pseudo-code (/18) and the aggregate-ness of `basic-sender` (/44)
-/

namespace CppStd.Exec.Part01

/-- Member access ([class.access]). -/
inductive Access where
  | public
  | protected
  | private
  deriving Repr, DecidableEq, Inhabited

/-! ## Class layouts and aggregates -/

/-- The properties of a class type that decide whether it is an aggregate ([dcl.init.aggr]/1). -/
structure ClassLayout where
  /-- number of user-declared or inherited constructors -/
  userDeclaredCtors : Nat
  /-- access of each non-static data member, in declaration order -/
  memberAccess : List Access
  /-- direct base classes, each with its access -/
  bases : List (Ty × Access)
  /-- whether the class has virtual functions -/
  hasVirtualFunctions : Bool
  deriving Repr, DecidableEq

/-- [dcl.init.aggr]/1: a class is an aggregate iff it has no user-declared or inherited
constructors, no private or protected non-static data members, no virtual functions, and
its direct base classes, if any, are all public and non-virtual. -/
def ClassLayout.isAggregate (c : ClassLayout) : Bool :=
  c.userDeclaredCtors = 0 && c.memberAccess.all (fun a => a = .public) && !c.hasVirtualFunctions &&
    c.bases.all (fun b => b.2 = .public)

/-- A class with no constructors, all-public members, no bases and no virtual functions
is an aggregate. -/
theorem ClassLayout.isAggregate_of (c : ClassLayout) (h1 : c.userDeclaredCtors = 0)
    (h2 : c.memberAccess.all (fun a => a = .public) = true) (h3 : c.hasVirtualFunctions = false)
    (h4 : c.bases = []) : c.isAggregate = true := by
  simp only [ClassLayout.isAggregate, h1, h3, h4, Bool.not_true, Bool.false_and, List.all_nil,
    Bool.true_and, h2, decide_eq_true_eq, and_self]

/-- An aggregate has no user-declared constructors and no virtual functions. -/
theorem ClassLayout.userDeclaredCtors_of_isAggregate {c : ClassLayout} (h : c.isAggregate = true) :
    c.userDeclaredCtors = 0 := by
  simp only [ClassLayout.isAggregate, Bool.and_eq_true] at h
  exact h.1

/-- Aggregate initialization ([dcl.init.aggr]) of a class with layout `L` from the initializer
clauses `init`: well-formed iff `L` is an aggregate; the members are the initializer clauses
in order. -/
def ClassLayout.aggregateInitialize (L : ClassLayout) (init : List Value) (Ts : List Ty)
    (hty : List.map Value.typeOf init = Ts) : Res (List Value) :=
  if L.isAggregate then Res.pure init else Res.illFormed

theorem ClassLayout.aggregateInitialize_of_isAggregate {L : ClassLayout} (init : List Value)
    (Ts : List Ty) (hty : List.map Value.typeOf init = Ts) (h : L.isAggregate = true) :
    L.aggregateInitialize init Ts hty = Res.pure init := by
  simp only [ClassLayout.aggregateInitialize, h, ite_true]

theorem ClassLayout.aggregateInitialize_of_notAggregate {L : ClassLayout} (init : List Value)
    (Ts : List Ty) (hty : List.map Value.typeOf init = Ts) (h : L.isAggregate = false) :
    L.aggregateInitialize init Ts hty = Res.illFormed := by
  simp only [ClassLayout.aggregateInitialize, h, Bool.false_eq_true, ite_false]

/-! ## Tuple-like class values and structured bindings -/

/-- The value of a tuple-like class type ([tuple.helper]): a sequence of members `t₀ … tₙ`
with `get<I>` yielding the `I`-th member, together with the layout of the class. Whether the
class is an aggregate is part of the layout, not of the value. -/
structure TupleLikeClass (Ts : List Ty) extends ProductType Ts where
  /-- layout of the class ([dcl.init.aggr]) -/
  layout : ClassLayout

/-- `get<I>(self)` of a tuple-like class value: the `I`-th member. -/
def TupleLikeClass.get {Ts : List Ty} (a : TupleLikeClass Ts) (i : Nat) : Option Value :=
  a.members[i]?

/-- [dcl.struct.bind]: in a structured binding declaration `auto& [b₀, …, bₙ₋₁] = e` whose
initializer has a tuple-like class type, `bᵢ` denotes `get<i>(e)`. The values bound by the
names, in order, are therefore `get<0>(e)`, …, `get<n-1>(e)`. -/
def structuredBindingNames : Nat → (Nat → Option Value) → List Value
  | 0, _ => []
  | n + 1, get => (get 0).toList ++ structuredBindingNames n (fun i => get (i + 1))

/-- A structured binding with `n` names on `e` binds every name to a value iff `get<i>(e)` is
well-formed for every `i < n`. -/
def StructuredBindingUsable (get : Nat → Option Value) (n : Nat) : Prop :=
  ∀ i, i < n → ∃ v, get i = some v

theorem structuredBindingNames_length (get : Nat → Option Value) (n : Nat) :
    (structuredBindingNames n get).length ≤ n := by
  induction n generalizing get with
  | zero => simp only [structuredBindingNames, List.length_nil, Nat.le_refl]
  | succ n ih =>
      rw [structuredBindingNames]
      rw [List.length_append, ih (fun i => get (i + 1))]
      cases h : get 0 with
      | none => simp only [Option.toList_none, List.length_nil, Nat.zero_add, Nat.le_succ]
      | some v => simp only [Option.toList_some, List.length_cons, List.length_nil, Nat.succ_le_succ, Nat.zero_add]

/-- The value bound to the `i`-th name of a structured binding with `n` names. -/
theorem structuredBindingNames_getElem? {get : Nat → Option Value} {n i : Nat} (hi : i < n)
    (v : Value) (hv : get i = some v) : (structuredBindingNames n get)[i]? = some v := by
  induction n generalizing get i with
  | zero => cases hi
  | succ n ih =>
      rw [structuredBindingNames]
      cases i with
      | zero =>
          rw [hv, Option.toList_some, List.getElem?_cons_zero]
      | succ i =>
          have h := ih (get := fun j => get (j + 1)) (i := i) (Nat.lt_succ_iff.mp hi) v
            (by rw [show (fun j => get (j + 1)) i = get (i + 1) from rfl; rw [Nat.succ_eq_add_one])
          rw [show (structuredBindingNames (n + 1) get)[i + 1]? = (structuredBindingNames n (fun j => get (j + 1)))[i]? from rfl]
          exact h

/-- A structured binding with `n` names on a tuple-like value with at least `n` members binds
the names to the first `n` members, in order. -/
theorem structuredBindingNames_eq (get : Nat → Option Value) (members : List Value)
    (hget : get = fun i => members[i]?) (n : Nat) (hn : members.length ≤ n) :
    structuredBindingNames n get = members := by
  revert members hn
  induction n generalizing get with
  | zero =>
      intro members hn
      cases members with
      | nil => rfl
      | cons a as => exact absurd (List.length_cons .. ▸ hn) (by simp)
  | succ n ih =>
      intro members hn
      subst hget
      cases members with
      | nil =>
          rw [structuredBindingNames]
          congr 1
          funext j
          rfl
      | cons a as =>
          rw [structuredBindingNames, List.getElem?_cons_zero, Option.toList_some]
          rw [show (fun i => (a :: as)[i + 1]?) = (fun i => as[i]?) from rfl]
          rw [ih as (Nat.le_of_succ_le_succ hn)]
          rfl

/-- A tuple-like class value is usable as the initializer of a structured binding declaration
with `tuple_size` names: every `get<i>` for `i < tuple_size` yields the `i`-th member. -/
theorem TupleLikeClass.structuredBindingUsable (a : TupleLikeClass Ts) : StructuredBindingUsable a.get Ts.length := by
  have hlen : a.members.length = Ts.length := by
    have := congrArg List.length a.typed
    simpa only [List.length_map] using this
  intro i hi
  rw [TupleLikeClass.get, hlen]
  exact ⟨a.members[i], List.getElem?_eq_getElem (by simpa using hi)⟩

/-- [exec.snd.expos]/18 (note, second part): an expression of type `product-type` is usable as
the initializer of a structured binding declaration: the names bind to the members in order. -/
theorem TupleLikeClass.structuredBindingNames (a : TupleLikeClass Ts) :
    structuredBindingNames Ts.length a.get = a.members := by
  have hlen : a.members.length = Ts.length := by
    have := congrArg List.length a.typed
    simpa only [List.length_map] using this
  exact structuredBindingNames_eq a.get a.members rfl Ts.length (by rw [hlen])

/-! ## The aggregate approximation of `product-type` ([exec.snd.expos]/18) -/

/-- [exec.snd.expos]/18 (note): `product-type` is pseudo-code. Its standard-C++ approximation is a
tuple-like implementation kept an aggregate: one public data member per element, in order,
no user-declared or inherited constructors, no base classes and no virtual functions. -/
def productTypeLayout (Ts : List Ty) : ClassLayout :=
  { userDeclaredCtors := 0
    memberAccess := List.replicate Ts.length .public
    bases := []
    hasVirtualFunctions := false }

/-- The approximation of `product-type` is an aggregate. -/
theorem productTypeLayout_isAggregate (Ts : List Ty) : (productTypeLayout Ts).isAggregate = true := by
  refine ClassLayout.isAggregate_of _ rfl ?_ rfl rfl
  cases Ts with
  | nil => rfl
  | cons t ts =>
      rw [List.replicate_cons, List.all_cons]
      rw [List.all_replicate ts .public (by decide)]
      simp

/-- The standard-C++ approximation of a `product-type` value: the same members, now with the
aggregate layout. -/
def ProductType.approximate (p : ProductType Ts) : TupleLikeClass Ts :=
  ⟨p.members, p.typed, productTypeLayout Ts⟩

/-- The approximation preserves `get<I>`. -/
theorem ProductType.approximate_get (p : ProductType Ts) (i : Nat) : (p.approximate).get i = p.get i := rfl

/-- The approximation is an aggregate, so it can be aggregate-initialized from its members. -/
theorem ProductType.approximate_aggregateInitialize (p : ProductType Ts) :
    (productTypeLayout Ts).aggregateInitialize p.members Ts p.typed = Res.pure p.members := by
  exact ClassLayout.aggregateInitialize_of_isAggregate _ _ _ (productTypeLayout_isAggregate Ts)

/-- [exec.snd.expos]/17–/18: `get<I>` on the structured binding `auto& [...ts] = self` used in the
specification of `get` and `apply` yields exactly the members of the approximating aggregate. -/
theorem ProductType.approximate_structuredBindingNames (p : ProductType Ts) :
    structuredBindingNames Ts.length p.approximate.get = p.members :=
  TupleLikeClass.structuredBindingNames _

/-- [exec.snd.expos]/18 (note, second part): `product-type` (hence its approximation) is usable
as the initializer of a structured binding declaration. -/
theorem ProductType.structuredBindingUsable (p : ProductType Ts) : StructuredBindingUsable p.get Ts.length :=
  ⟨p.members, p.typed, productTypeLayout Ts⟩.structuredBindingUsable

/-! ## Whether `basic-sender` is an aggregate ([exec.snd.expos]/44) -/

/-- [exec.snd.expos]/44: it is unspecified whether a specialization of `basic-sender` is an
aggregate. The layout of the specialization is an implementation choice; the standard constrains
only that `basic-sender` derives from `product-type<Tag, Data, Child...>`, i.e. it is tuple-like
with members `Tag, Data, Child...` in that order. -/
def BasicSender.toTupleLike (b : BasicSender tag) (layout : ClassLayout) :
    TupleLikeClass (.entity tag.ctorIdx :: Value.typeOf b.data :: b.children.map (fun c => c.attrs.ty)) :=
  ⟨b.members, b.members_typeOf, layout⟩

/-- Whatever the unspecified layout, the members of a `basic-sender` are the tag, the data and
the children, and `get<I>` yields the `I`-th of them. -/
theorem BasicSender.toTupleLike_get (b : BasicSender tag) (layout : ClassLayout) (i : Nat) :
    (b.toTupleLike layout).get i = b.members[i]? := rfl

/-- [exec.snd.expos]/45, /44: a `basic-sender` expression is usable as the initializer of a
structured binding declaration, and this does not depend on whether the specialization is an
aggregate: the names bind to the tag, the data and the children, for every layout. -/
theorem BasicSender.structuredBindingNames_anyLayout (b : BasicSender tag) (layout : ClassLayout) :
    structuredBindingNames (b.members.length) (b.toTupleLike layout).get = b.members :=
  (b.toTupleLike layout).structuredBindingNames

/-- The structured binding `auto& [_, data, ...child] = sndr` in the `connect-all` lambda
([exec.snd.expos]/30) binds `data` to the `basic-sender`'s data, for every unspecified layout. -/
theorem BasicSender.structuredBinding_data_anyLayout (b : BasicSender tag) (layout : ClassLayout)
    (hb : b.children ≠ []) :
    ((structuredBindingNames (b.members.length) (b.toTupleLike layout).get).get? 1) = some b.data := by
  rw [BasicSender.structuredBindingNames_anyLayout]
  simp only [BasicSender.members, List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- It binds `child` to the remaining members, i.e. the children, for every unspecified layout. -/
theorem BasicSender.structuredBinding_children_anyLayout (b : BasicSender tag) (layout : ClassLayout)
    (hb : b.children ≠ []) :
    (structuredBindingNames (b.members.length) (b.toTupleLike layout).get).drop 2 =
      b.children.map (fun c => .other c.attrs.ty) := by
  rw [BasicSender.structuredBindingNames_anyLayout]
  simp only [BasicSender.members, List.drop_cons, List.drop_nil, List.cons_append, List.nil_append]

/-- If the implementation chooses a layout that is an aggregate, `basic-sender{tag, data, child...}`
is an aggregate initialization yielding the sender's members; otherwise it is ill-formed. -/
theorem BasicSender.aggregateInitialize_isAggregate (b : BasicSender tag) (layout : ClassLayout)
    (h : layout.isAggregate = true) :
    layout.aggregateInitialize b.members _ b.members_typeOf = Res.pure b.members :=
  ClassLayout.aggregateInitialize_of_isAggregate _ _ _ h

theorem BasicSender.aggregateInitialize_notAggregate (b : BasicSender tag) (layout : ClassLayout)
    (h : layout.isAggregate = false) :
    layout.aggregateInitialize b.members _ b.members_typeOf = Res.illFormed :=
  ClassLayout.aggregateInitialize_of_notAggregate _ _ _ h

/-- If the implementation chooses an aggregate layout, it has no user-declared constructors. -/
theorem BasicSender.noUserDeclaredCtors_of_isAggregate (layout : ClassLayout)
    (h : layout.isAggregate = true) : layout.userDeclaredCtors = 0 :=
  ClassLayout.userDeclaredCtors_of_isAggregate h

end CppStd.Exec.Part01

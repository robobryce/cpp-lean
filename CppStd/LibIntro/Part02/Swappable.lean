import CppStd.Core
import CppStd.LibIntro.Part02.Common

/-!
# [swappable.requirements] Swappable requirements
-/

namespace CppStd.LibIntro.Part02

/-! ## The evaluation context of `swap(t, u)` ([swappable.requirements]/3) -/

/-- The form of a parameter of a `swap` function. -/
inductive SwapParam where
  /-- `T&`: binds an lvalue. -/
  | lvalueRef
  /-- `T&&`: binds an rvalue. -/
  | rvalueRef
  /-- `T` (by value, e.g. `Proxy p`): binds anything. -/
  | byValue
  deriving Repr, DecidableEq

/-- Whether a parameter of this form can bind an expression of the given
value category. -/
def SwapParam.accepts : SwapParam → ValueCategory → Bool
  | .lvalueRef, .lvalue => true
  | .rvalueRef, c => c.isRvalue
  | .byValue, _ => true
  | .lvalueRef, _ => false

/-- A function named `swap` that overload resolution may select, described by
its parameter forms ([over.match]). -/
structure SwapCandidate where
  /-- Whether this is one of the two `swap` function templates declared in
  the header `<utility>` ([utility.swap]). -/
  fromUtility : Bool
  /-- Whether this is a non-member function. -/
  nonMember : Bool
  /-- Parameter forms. -/
  params : List SwapParam
  deriving Repr, DecidableEq

/-- The two `swap` function templates defined in `<utility>` ([utility.swap]):
  `swap(T&, T&)` and `swap(T (&)[N], U (&)[N])`; both take lvalues. -/
def utilitySwapTemplates : List SwapCandidate :=
  [ { fromUtility := true, nonMember := true, params := [.lvalueRef, .lvalueRef] },
    { fromUtility := true, nonMember := true, params := [.lvalueRef, .lvalueRef] } ]

/-- The lookup set produced by argument-dependent lookup ([basic.lookup.argdep])
for arguments of the given types. -/
def AdlLookup := CppType → CppType → List SwapCandidate

/-- A candidate set for `swap(t, u)` with the requirements of
[swappable.requirements]/3: a binary non-member `swap` is selected on a set
that includes the two `<utility>` templates and the ADL lookup set. -/
structure SwapContext (adl : AdlLookup) where
  /-- The candidate set of the context. -/
  candidates : List SwapCandidate
  /-- The two `swap` function templates of `<utility>` are in the set. -/
  includesUtility : ∀ c ∈ utilitySwapTemplates, c ∈ candidates
  /-- The lookup set produced by argument-dependent lookup is in the set. -/
  includesAdl : ∀ T U c, c ∈ adl T U → c ∈ candidates

/-- [swappable.requirements]/3: the context "shall" guarantee; a context not
meeting it makes the program ill-formed. -/
def swapContextRequirement (adl : AdlLookup) (cs : List SwapCandidate) : CppStd.Requirement :=
  { holds := ∃ c : SwapContext adl, c.candidates = cs, onViolation := .illFormed }

/-- If every candidate of a context is a binary non-member function, then
the function selected is a binary non-member function named `swap`. -/
theorem SwapContext.selected_binary_nonMember (c : SwapContext adl)
    (hc : (c.candidates.all (fun x => x.nonMember && x.params.length = 2)) = true) :
    ∀ x ∈ c.candidates, x.nonMember = true ∧ x.params.length = 2 := by
  intro x hx
  have := (List.all_eq_true.1 hc) x hx
  simpa using this

/-- A candidate is viable for expressions of value category `tc` and `uc` if
it is a binary non-member function whose parameters can bind them (the model
of overload resolution used here). -/
def SwapCandidate.viable (c : SwapCandidate) (tc uc : ValueCategory) : Bool :=
  c.nonMember && match c.params with
    | [p, q] => p.accepts tc && q.accepts uc
    | _ => false

/-- Overload resolution: the single viable candidate, if there is exactly
one; no match or an ambiguous match makes the expression invalid. -/
def resolveSwap (cs : List SwapCandidate) (tc uc : ValueCategory) : Option SwapCandidate :=
  let vs := cs.filter (·.viable tc uc)
  if vs.length = 1 then vs[0]? else none

/-- Semantics of the candidates: applied to the two objects a candidate yields
their new values, or fails (`none`) if the call cannot be evaluated. -/
def SwapSemantics := (α β : Type) → SwapCandidate → α → β → Option (α × β)

/-- Evaluation of `swap(t, u)` in a context. -/
def evalSwap (cs : List SwapCandidate) (sem : SwapSemantics) (tc uc : ValueCategory)
    (t : α) (u : β) : Option (α × β) :=
  (resolveSwap cs tc uc).bind (fun c => sem α β c t u)

/-! ## [swappable.requirements]/2: swappable with -/

/-- An expression: a value together with its value category. -/
structure Expr (α : Type) where
  cat : ValueCategory
  /-- The object or value designated. -/
  obj : α
  deriving Repr, DecidableEq

/-- [swappable.requirements]/2: `t` (of type `T`, values observed in `V`) is
*swappable with* `u` (of type `U`, values observed in the same `V`) if
`swap(t, u)` and `swap(u, t)` are valid in the context and have the effect
of exchanging the objects' values. -/
structure SwappableWith (cs : List SwapCandidate) (sem : SwapSemantics) (V : Type)
    (valT : α → V) (valU : β → V) (t : Expr α) (u : Expr β) : Prop where
  /-- `swap(t, u)` and `swap(u, t)` are valid. -/
  valid : (evalSwap cs sem t.cat u.cat t.obj u.obj).isSome ∧
    (evalSwap cs sem u.cat t.cat u.obj t.obj).isSome
  /-- `swap(t, u)`: the object referred to by `t` has the value originally
  held by `u` and the object referred to by `u` has the value originally
  held by `t`. -/
  effects : ∃ t' u', evalSwap cs sem t.cat u.cat t.obj u.obj = some (t', u') ∧
      valT t' = valU u.obj ∧ valU u' = valT t.obj
  /-- `swap(u, t)`: likewise with the roles exchanged. -/
  effectsRev : ∃ u'' t'', evalSwap cs sem u.cat t.cat u.obj t.obj = some (u'', t'') ∧
      valU u'' = valT t.obj ∧ valT t'' = valU u.obj

/-- "Swappable with" is symmetric. -/
theorem SwappableWith.symm {cs : List SwapCandidate} {sem : SwapSemantics} {V : Type}
    {valT : α → V} {valU : β → V} {t : Expr α} {u : Expr β} (h : SwappableWith cs sem V valT valU t u) :
    SwappableWith cs sem V valU valT u t :=
  ⟨⟨h.valid.2, h.valid.1⟩,
    let ⟨u'', t'', e, h₃, h₄⟩ := h.effectsRev; ⟨u'', t'', e, h₃, h₄⟩,
    let ⟨t', u', e, h₃, h₄⟩ := h.effects; ⟨t', u', e, h₃, h₄⟩⟩

/-- A semantics under which every candidate exchanges the two values (for
objects of a single type). -/
def exchangeSemantics (α : Type) : SwapCandidate → α → α → Option (α × α) := fun _ t u => some (u, t)

/-- With a semantics that exchanges the two values, `t` is swappable with `u`
exactly when both calls select a candidate. -/
theorem swappableWith_iff {cs : List SwapCandidate} {sem : SwapSemantics} {t u : Expr α}
    (hsem : ∀ (c : SwapCandidate) (t u : α), sem α α c t u = some (u, t)) :
    SwappableWith cs sem α id id t u ↔
      (resolveSwap cs t.cat u.cat).isSome ∧ (resolveSwap cs u.cat t.cat).isSome := by
  constructor
  · intro h
    have h₁ := h.valid.1; have h₂ := h.valid.2
    simp only [evalSwap, Option.bind_eq_some_iff] at h₁ h₂
    constructor
    · cases hr₁ : resolveSwap cs t.cat u.cat with
      | none => simp only [hr₁] at h₁; simp at h₁
      | some c => simp only [hr₁, hsem c] at h₁; simp at h₁; rfl
    · cases hr₂ : resolveSwap cs u.cat t.cat with
      | none => simp only [hr₂] at h₂; simp at h₂
      | some c => simp only [hr₂, hsem c] at h₂; simp at h₂; rfl
  · intro h
    obtain ⟨h₁, h₂⟩ := h
    cases hr₁ : resolveSwap cs t.cat u.cat with
    | none => rw [hr₁] at h₁; simp at h₁
    | some c₁ =>
      cases hr₂ : resolveSwap cs u.cat t.cat with
      | none => rw [hr₂] at h₂; simp at h₂
      | some c₂ =>
        refine ⟨⟨?_, ?_⟩, ⟨u.obj, t.obj, ?_, rfl, rfl⟩, ⟨t.obj, u.obj, ?_, rfl, rfl⟩⟩ <;>
          simp [evalSwap, hr₁, hr₂, hsem]

/-- The exchange semantics exchanges. -/
theorem exchangeSemantics_exchanges (α : Type) (c : SwapCandidate) (t u : α) :
    exchangeSemantics α c t u = some (u, t) := rfl

/-! ## [swappable.requirements]/4–6: swappable, `Swappable`, `ValueSwappable` -/

/-- [swappable.requirements]/4: an rvalue or lvalue `t` is *swappable* if it
is swappable with any rvalue or lvalue of type `T`. -/
def Swappable (cs : List SwapCandidate) (sem : SwapSemantics) (val : α → V) (t : Expr α) : Prop :=
  ∀ u : Expr α, SwappableWith cs sem V val val t u

/-- A swappable expression is swappable with itself: `swap(t, t)`. -/
theorem Swappable.self {cs : List SwapCandidate} {sem : SwapSemantics} {val : α → V} {t : Expr α}
    (h : Swappable cs sem val t) : SwappableWith cs sem V val val t t := h t

/-- Any lvalue of type `X`. -/
def LValue (X : Type) := { e : Expr X // e.cat = ValueCategory.lvalue }

/-- [swappable.requirements]/5: a type `X` meets the `Swappable` requirements
if lvalues of type `X` are swappable. -/
def MeetsSwappable (cs : List SwapCandidate) (sem : SwapSemantics) (val : X → V) : Prop :=
  ∀ l : LValue X, Swappable cs sem val l.val

/-- [swappable.requirements]/6: an iterator type `X` (meeting any of the
iterator requirements [iterator.requirements]) meets the `ValueSwappable`
requirements if for any dereferenceable object `x` of type `X`, `*x` is
swappable. -/
structure MeetsValueSwappable (cs : List SwapCandidate) (sem : SwapSemantics)
    (X : Type) (deref : X → Option α) (val : α → V) (IsIterator : Prop) : Prop where
  /-- `X` meets the iterator requirements. -/
  iterator : IsIterator
  /-- For any dereferenceable `x`, `*x` (an lvalue) is swappable. -/
  star : ∀ x : X, ∀ v, deref x = some v → Swappable cs sem val ⟨ValueCategory.lvalue, v⟩

/-- An iterator that is never dereferenceable meets `ValueSwappable`. -/
theorem meetsValueSwappable_of_never_dereferenceable (cs : List SwapCandidate) (sem : SwapSemantics)
    (X : Type) (deref : X → Option α) (val : α → V) (h : ∀ x, deref x = none) (IsIterator : Prop)
    (hi : IsIterator) : MeetsValueSwappable cs sem X deref val IsIterator :=
  ⟨hi, fun x v hv => absurd hv (by simp [h x])⟩

/-! ## Example of [swappable.requirements]/6 -/

/-- `lv_swap(i, j)` of the example, for `int` arguments: exchanges the two values. -/
def lvSwap (t₁ t₂ : Int) : Int × Int := (t₂, t₁)

#guard lvSwap 1 2 = (2, 1)
#guard (lvSwap 1 2).1 == 2 && (lvSwap 1 2).2 == 1

/-- The `N::A` objects of the example (`m` is an `int`), as a store indexed
by object. -/
abbrev AStore := List Int

/-- `N::Proxy`: a pointer to an `A`. -/
abbrev Proxy := Nat

/-- `N::swap(A& x, Proxy p)`: exchanges `x.m` with `p.a->m`. -/
def swapAProxy (s : AStore) (x p : Nat) : AStore :=
  (s.set x (s.getD p 0)).set p (s.getD x 0)

/-- `N::swap(Proxy p, A& x)`: satisfies the symmetry constraint. -/
def swapProxyA (s : AStore) (p x : Nat) : AStore := swapAProxy s x p

/-- `proxy(a)` returns a `Proxy` to `a`. -/
def proxy (a : Nat) : Proxy := a

/-- The program `main` of the example after `lv_swap(i, j)` and
`value_swap(a1, proxy(a2))`, starting from `i = 1, j = 2, a1 = {5}, a2 = {-5}`;
`a1` is object 0 and `a2` is object 1. -/
def exampleMain : Int × Int × AStore :=
  let ij := lvSwap 1 2
  let s : AStore := [5, -5]
  -- value_swap(a1, proxy(a2)) selects N::swap(A&, Proxy) with x = a1, p = a2
  let s := swapAProxy s 0 (proxy 1)
  (ij.1, ij.2, s)

#guard exampleMain.1 == 2 && exampleMain.2.1 == 1
#guard exampleMain.2.2.getD 0 0 == -5 && exampleMain.2.2.getD 1 0 == 5

-- The symmetry constraint of the example: `swap(Proxy, A0026)` is `swap(A0026, Proxy)`.
#guard swapProxyA [5, -5] 1 0 == swapAProxy [5, -5] 0 1

end CppStd.LibIntro.Part02

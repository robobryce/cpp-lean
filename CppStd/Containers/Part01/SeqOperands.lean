import CppStd.Containers.Part01.SeqOpt

/-!
# [sequence.reqmts]/2: the operand conventions `u`, `n`, `Args` and `args`
-/

namespace CppStd.Containers.Part01

variable {T A : Type}

/-! ## [sequence.reqmts]/2: `u`, the name of a variable being declared -/

/-- [sequence.reqmts]/2: `u` denotes the name of a variable being declared.
In `X u(n, t)`, `X u(i, j)`, `X(from_range, rg)` and `X(il)` (which are not
expressions but declarations, [dcl.decl]) the name is bound to the object
of type `X` the declaration initializes; the *Postconditions* of /7, /10 and
/15 are stated on that object. -/
structure DeclaredObject (T A : Type) where
  /-- The declared name (`u`). -/
  name : Nat
  /-- The object the name denotes once the declaration is complete. -/
  object : CState T A

/-- [sequence.reqmts]/5–7: `X u(n, t)` is a declaration of `u`, not an
expression: it has no result type. -/
theorem fillCtorSpec_declares (E : Env T A) : (fillCtorSpec E).result = fun _ => none := rfl

/-- [sequence.reqmts]/8–10: `X u(i, j)` is a declaration of `u`: no result. -/
theorem rangeCtorSpec_declares (E : Env T A) : (rangeCtorSpec E).result = fun _ => none := rfl

/-- [sequence.reqmts]/11–14: `X(from_range, rg)` initializes `u`: no result. -/
theorem fromRangeCtorSpec_declares (E : Env T A) (R : RangeType) :
    (fromRangeCtorSpec E R).result = fun _ => none := rfl

/-- [sequence.reqmts]/15: `X(il)` initializes `u`: no result. -/
theorem ilCtorSpec_declares (E : Env T A) (copyArg : T → E.Args) :
    (ilCtorSpec E copyArg).result = fun _ => none := rfl

/-- [sequence.reqmts]/7: the postcondition `distance(u.begin(), u.end()) == n`
is `true` for the object `u` denotes. -/
theorem DeclaredObject.distance_after_fillCtor (E : Env T A) (d : DeclaredObject T A) (n : Nat)
    (t : T) (m : A) (h : (fillCtorSpec E).ensures (n, t, m) d.object) :
    d.object.distance d.object.begin d.object.end = some (n : Int) := by
  rw [d.object.distance_begin_end]
  have : d.object.size = n := by simpa using h.2.2
  rw [this]

/-- [sequence.reqmts]/10: the postcondition `distance(u.begin(), u.end()) ==
distance(i, j)` is `true`: the distance over the constructed range equals
the length of the source range. -/
theorem DeclaredObject.distance_after_rangeCtor (E : Env T A) (d : DeclaredObject T A)
    (src : SrcRange E.Args) (m : A) (o : RangeOut T A) (h : d.object = o.c)
    (hsrc : (rangeCtorSpec E).ensures (src, m) o) (i j : Pos)
    (hij : d.object.distance i j = some src.items.length) :
    d.object.distance d.object.begin d.object.end = d.object.distance i j := by
  rw [d.object.distance_begin_end, hij]
  have : o.c.size = src.items.length := by simpa [h] using hsrc.2.2.2
  rw [h, this]
  simp

/-- [sequence.reqmts]/14: `distance(begin(), end()) == ranges::distance(rg)`. -/
theorem DeclaredObject.distance_after_fromRangeCtor (E : Env T A) (R : RangeType) (d : DeclaredObject T A)
    (src : SrcRange E.Args) (m : A) (o : RangeOut T A) (h : d.object = o.c)
    (hsrc : (fromRangeCtorSpec E R).ensures (src, m) o) (dist : Nat)
    (hdist : dist = src.items.length) :
    d.object.distance d.object.begin d.object.end = some (dist : Int) := by
  rw [d.object.distance_begin_end, hdist]
  have : o.c.size = src.items.length := by simpa [h] using hsrc.2.2.2
  rw [h, this]

/-! ## [sequence.reqmts]/2: `n`, a value of `X::size_type` -/

/-- [sequence.reqmts]/2: `n` denotes a value of type `X::size_type`
([container.reqmts]/9): an unsigned integer type. In this model such a value
is a natural number representable in `X::size_type`. -/
def SizeTypeValue (I : Implementation) (M : MemberTypes) (n : Nat) : Prop :=
  I.representable M.sizeType (n : Int)

/-- [container.reqmts]/9: `X::size_type` is an unsigned integer type, so it
is not `bool`. -/
theorem sizeType_not_bool {M : MemberTypes} (hu : M.sizeType.isUnsignedInteger = true) :
    M.sizeType ≠ .bool := by
  intro e
  have h' : M.sizeType.isUnsignedInteger = false :=
    e ▸ (show Fundamental.isUnsignedInteger .bool = false by decide)
  rw [h'] at hu
  exact Bool.noConfusion hu

/-- [container.reqmts]/9: an unsigned integer type is not signed. -/
theorem sizeType_not_signed (I : Implementation) {M : MemberTypes}
    (hu : M.sizeType.isUnsignedInteger = true) : I.isSigned M.sizeType = false := by
  cases h : M.sizeType <;> simp only [h] at hu <;>
    simp only [Implementation.isSigned, Fundamental.isSignedInteger, Fundamental.isStandardSigned,
      Fundamental.isUnsignedInteger] at hu ⊢ <;>
    first
      | rfl
      | exact absurd hu (by simp [Fundamental.isUnsignedInteger, Fundamental.isStandardUnsigned])

/-- [sequence.reqmts]/2: a value of `X::size_type` is an integer below
`2^width` (`size_type` is an unsigned integer type). -/
theorem sizeTypeValue_iff (I : Implementation) (M : MemberTypes)
    (hu : M.sizeType.isUnsignedInteger = true) (n : Nat) :
    SizeTypeValue I M n ↔ (n : Int) < 2 ^ I.width M.sizeType := by
  simp only [SizeTypeValue, Implementation.representable, sizeType_not_bool hu, ite_false,
    sizeType_not_signed I hu, ite_false]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩

/-- [sequence.reqmts]/2: a smaller value is also a value of `X::size_type`. -/
theorem sizeTypeValue_of_le {I : Implementation} {M : MemberTypes} {m n : Nat} (hmn : m ≤ n)
    (hu : M.sizeType.isUnsignedInteger = true) (h : SizeTypeValue I M n) : SizeTypeValue I M m := by
  simp only [SizeTypeValue, Implementation.representable, sizeType_not_bool hu, ite_false,
    sizeType_not_signed I hu, ite_false] at h ⊢
  exact ⟨by omega, Int.lt_of_le_of_lt (Int.ofNat_le.mpr hmn) h.2⟩

/-- [sequence.reqmts]/5–7: `X u(n, t)` constructs `n` copies of `t`; since
`distance(u.begin(), u.end())` has type `X::size_type`, `n` is a value of
`X::size_type` whenever the constructed size is. -/
theorem sizeTypeValue_of_fillCtor (I : Implementation) (M : MemberTypes) (E : Env T A) (u : CState T A)
    (n : Nat) (t : T) (m : A) (h : (fillCtorSpec E).ensures (n, t, m) u)
    (hs : SizeTypeValue I M u.size) : SizeTypeValue I M n := by
  have hsize : u.size = n := by simpa using h.2.2
  rw [← hsize]; exact hs

/-- [sequence.reqmts]/32–35: `a.insert(p, n, t)` inserts `n` copies; the
new size is the old size plus `n`, so `n` is a value of `X::size_type`
whenever both sizes are. -/
theorem sizeTypeValue_of_insertFill (I : Implementation) (M : MemberTypes) (E : Env T A)
    {a a' : CState T A} {p : Pos} {r : Iter} {n : Nat} {t : T}
    (h : InsertsBefore a p (List.replicate n (E.cm.constructCopy (E.insAlloc a.alloc) t).1) a' r)
    (hu : M.sizeType.isUnsignedInteger = true) (ha' : SizeTypeValue I M a'.size) :
    SizeTypeValue I M n := by
  have hs := h.size
  rw [List.length_replicate] at hs
  exact sizeTypeValue_of_le (by omega) hu ha'

/-! ## [sequence.reqmts]/2: `Args` and `args` -/

/-- [sequence.reqmts]/2: deduction of the template parameter `A` of a
forwarding reference `A&&` from an argument of type `U` and value category
`cat` ([temp.deduct.call]/3): an lvalue argument deduces `A = U&`,
otherwise (a prvalue or an xvalue) `A = U`. -/
def deduceForwarding (cat : ValueCategory) (U : QualType) : CppType :=
  if cat = .lvalue then .reference .lvalue U else U.ty

/-- [sequence.reqmts]/2: the declared type of a parameter of the pattern
`Args&&` once `A` is deduced — `A&&` after reference collapsing
([dcl.ref]/6): `A& &&` is `A&`. -/
def rvalueRef (A : CppType) : CppType :=
  match A with
  | .reference .lvalue q => .reference .lvalue q
  | .reference .rvalue q => .reference .rvalue q
  | _ => .reference .rvalue (.unqual A)

/-- [temp.deduct.call]/3: an lvalue argument of type `U` makes the parameter
`U&`, an lvalue reference. -/
theorem rvalueRef_lvalue (U : QualType) :
    rvalueRef (deduceForwarding .lvalue U) = .reference .lvalue U := by
  simp [rvalueRef, deduceForwarding]

/-- [temp.deduct.call]/3: an rvalue argument of non-reference type `U`
makes the parameter `U&&`. -/
theorem rvalueRef_prvalue {U : QualType} (href : U.ty.isReference = false) :
    rvalueRef (deduceForwarding .prvalue U) = .reference .rvalue (.unqual U.ty) := by
  cases U with
  | mk c t =>
    cases t <;> simp [rvalueRef, deduceForwarding, QualType.ty, CppType.isReference] at *

/-- [forward]: the value category of `std::forward<A>(t)`: an lvalue if `A`
is an lvalue reference type, otherwise an xvalue (an rvalue). -/
def forwardCategory (A : CppType) : ValueCategory :=
  match A with
  | .reference .lvalue _ => .lvalue
  | _ => .xvalue

/-- An lvalue reference type. -/
def isLvalueReference : CppType → Bool
  | .reference .lvalue _ => true
  | _ => false

/-- [sequence.reqmts]/2 with [forward]: an lvalue argument is forwarded as
an lvalue (`A` is deduced as `U&`, and `A&&` collapses to `U&`). -/
theorem forwardCategory_deduce_lvalue (U : QualType) :
    forwardCategory (deduceForwarding .lvalue U) = .lvalue := by
  simp [forwardCategory, deduceForwarding]

/-- [sequence.reqmts]/2 with [forward]: an rvalue argument (whose type is
never an lvalue reference type) is forwarded as an rvalue. -/
theorem forwardCategory_deduce_rvalue (U : QualType) (cat : ValueCategory) (h : cat ≠ .lvalue)
    (href : isLvalueReference U.ty = false) :
    forwardCategory (deduceForwarding cat U) = .xvalue := by
  cases cat with
  | lvalue => exact absurd rfl h
  | xvalue | prvalue =>
    simp only [deduceForwarding, h, if_false, forwardCategory]
    cases U with
    | mk c t =>
      cases t <;> simp only [QualType.ty] at href ⊢
      case reference k q =>
        cases k <;> simp_all [isLvalueReference]

/-- [sequence.reqmts]/2: a call `f(args...)` of a function whose parameter
pack has the pattern `Args&&`: each argument with its static type and value
category. -/
structure ForwardingCall where
  /-- The arguments: type `U_i` and value category, in order. -/
  args : List (QualType × ValueCategory)
  /-- An argument of rvalue category has a non-lvalue-reference type
  ([basic.lval]). -/
  rvalue_not_lvalueRef : ∀ a ∈ args, a.2.isRvalue = true → isLvalueReference a.1.ty = false

/-- The deduced template parameter pack `Args`. -/
def ForwardingCall.deduced (c : ForwardingCall) : List CppType :=
  c.args.map fun a => deduceForwarding a.2 a.1

/-- The types of the function parameter pack `args`: `A_i&&` for each
deduced `A_i`. -/
def ForwardingCall.paramTypes (c : ForwardingCall) : List CppType :=
  c.deduced.map rvalueRef

/-- The value categories of `std::forward<Args>(args)...`. -/
def ForwardingCall.forwarded (c : ForwardingCall) : List ValueCategory :=
  (c.args.map fun a => deduceForwarding a.2 a.1).map forwardCategory

/-- [sequence.reqmts]/2: forwarding preserves lvalue/rvalue-ness: an
lvalue argument is passed as an lvalue, an rvalue argument as an rvalue
(a prvalue becomes the xvalue result of `std::forward`). -/
theorem ForwardingCall.forwarded_isRvalues (c : ForwardingCall) :
    c.forwarded.map ValueCategory.isRvalue = c.args.map (fun a => a.2.isRvalue) := by
  have key : ∀ (as : List (QualType × ValueCategory)),
      (∀ a ∈ as, a.2.isRvalue = true → isLvalueReference a.1.ty = false) →
      ((as.map fun a => deduceForwarding a.2 a.1).map forwardCategory).map ValueCategory.isRvalue =
        as.map (fun a => a.2.isRvalue) := by
    intro as
    induction as with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      obtain ⟨U, cat⟩ := a
      simp only [List.map_cons, List.cons.injEq, true_and]
      by_cases hl : cat = .lvalue
      · rw [hl, forwardCategory_deduce_lvalue]
        exact ⟨by simp [ValueCategory.isRvalue], ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
      · have hr : cat.isRvalue = true := by
          cases cat <;> simp_all [ValueCategory.isRvalue]
        rw [forwardCategory_deduce_rvalue U cat hl (h (U, cat) List.mem_cons_self hr)]
        simp only [ValueCategory.isRvalue]
        exact ⟨by cases cat <;> simp_all [ValueCategory.isRvalue],
          ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  exact key c.args c.rvalue_not_lvalueRef

/-- Per argument: forwarding preserves rvalue-ness. -/
theorem ForwardingCall.forwarded_isRvalue (c : ForwardingCall) (i : Nat) :
    (c.forwarded[i]?).map ValueCategory.isRvalue = (c.args[i]?).map (fun a => a.2.isRvalue) := by
  rw [← List.getElem?_map (f := ValueCategory.isRvalue), ← List.getElem?_map]
  exact congrArg (fun l => l[i]?) c.forwarded_isRvalues

/-- [sequence.reqmts]/2: `std::forward<Args>(args)...` passes an lvalue
exactly for the lvalue arguments. -/
theorem ForwardingCall.forwarded_eq_lvalue (c : ForwardingCall) (i : Nat) (v : ValueCategory)
    (h : c.forwarded[i]? = some v) : v = .lvalue ↔ (c.args[i]?).map (·.2) = some .lvalue := by
  have h1 := c.forwarded_isRvalue i
  rw [h, Option.map_some] at h1
  rw [eq_comm, Option.map_eq_some_iff] at h1
  rw [Option.map_eq_some_iff]
  obtain ⟨a, ha, hva⟩ := h1
  constructor
  · intro hv
    rw [hv] at hva
    obtain ⟨U, cat⟩ := a
    cases cat <;> simp_all [ValueCategory.isRvalue]
  · rintro ⟨b, hb, hvb⟩
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab
    rw [hvb] at hva
    cases v <;> simp_all [ValueCategory.isRvalue]

/-- [sequence.reqmts]/2: the parameter pack has one parameter per argument. -/
theorem ForwardingCall.paramTypes_length (c : ForwardingCall) :
    c.paramTypes.length = c.args.length := by
  simp [ForwardingCall.paramTypes, ForwardingCall.deduced]

/-- [sequence.reqmts]/2: every parameter of the pack is an rvalue reference
type or an lvalue reference type (the pattern `Args&&` after collapsing). -/
theorem rvalueRef_isReference (A : CppType) : (rvalueRef A).isReference = true := by
  cases A with
  | reference k q => cases k <;> simp [rvalueRef, CppType.isReference]
  | _ => simp [rvalueRef, CppType.isReference]

theorem ForwardingCall.paramTypes_isReference (c : ForwardingCall) :
    ∀ t ∈ c.paramTypes, t.isReference = true := by
  simp only [ForwardingCall.paramTypes, ForwardingCall.deduced, List.mem_map]
  intro t ht
  obtain ⟨b, _, hb⟩ := ht
  rw [← hb]
  exact rvalueRef_isReference _

/-! ## [sequence.reqmts]/20–23: `args` in `a.emplace(p, args)` -/

/-- [sequence.reqmts]/20–23: "`T` is *Cpp17EmplaceConstructible* into `X`
from `args`": the element is constructed from `std::forward<Args>(args)...`,
i.e. from the forwarded argument pack, whose value categories are those of
the call. `toArgs` turns a list of argument value categories into the
argument pack of the model. -/
def ForwardingCall.EmplaceConstructibleFrom (E : Env T A) (toArgs : List ValueCategory → E.Args)
    (c : ForwardingCall) : Prop :=
  E.cm.EmplaceConstructible (toArgs c.forwarded)

/-- [sequence.reqmts]/21: the *Effects* construct the element from the
forwarded arguments; a construction depending only on the rvalue-ness of
the arguments is unchanged by forwarding. -/
theorem ForwardingCall.construct_from_forwarded (E : Env T A)
    (toArgs : List Bool → E.Args) (c : ForwardingCall) (m : A) :
    E.cm.constructArgs (E.insAlloc m) (toArgs (c.forwarded.map ValueCategory.isRvalue)) =
      E.cm.constructArgs (E.insAlloc m) (toArgs (c.args.map fun a => a.2.isRvalue)) := by
  exact congrArg (fun l => E.cm.constructArgs (E.insAlloc m) (toArgs l)) c.forwarded_isRvalues

end CppStd.Containers.Part01

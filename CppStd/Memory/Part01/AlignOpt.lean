import CppStd.Core
import CppStd.Memory.Part01.Basic
import CppStd.Memory.Part01.Align
import CppStd.Memory.Part01.TypeEq

/-!
# [ptr.align]/9: the `assume_aligned` optimization note; similar types of [conv.qual]

The note in [ptr.align]/9 is formalized as a model of code generation: the
implementation may exploit the alignment assumption for accesses through
the returned pointer (`AssumptionScope`, `Optimization`); the call itself
neither verifies nor enforces the assumption (`assumeAlignedResponse`), so
the program is responsible (`relyingOpBehavior`).

The "similar types" relation that [ptr.align]/6, /11 take from [conv.qual]
is given a minimal local definition (`similarTypes`) so that the `similar`
parameter of `AssumeAligned` and `IsSufficientlyAlignedPre` has an
instance with content.
-/

namespace CppStd.Memory.Part01

/-! ## Similar types ([conv.qual]/1) -/

/-- [conv.qual]/1 (minimal local definition): one `P_i` component of a
qualification-decomposition. -/
inductive DecompOp where
  /-- "pointer to" ([dcl.ptr]). -/
  | pointerTo
  /-- "pointer to member of class `C` of type" ([dcl.mptr]). -/
  | memberPointerTo (cls : EntityId)
  /-- "array of `N`" (`some N`) or "array of unknown bound of" (`none`)
  ([dcl.array]). -/
  | array (bound : Option Nat)
  deriving Repr, DecidableEq

/-- [conv.qual]/1 (minimal local definition): the qualification-decomposition
"`cv₀ P₀ cv₁ P₁ ⋯ cvₙ U`" of a type, taken maximally (`U` is not a pointer,
member-pointer or array type): the list of `(cvᵢ, Pᵢ)` and the terminating
`(cvₙ, U)`. As the draft prescribes, the cv-qualifiers of an array are
those of its element type. -/
def decomp : QualType → List (CV × DecompOp) × (CV × CppType)
  | .mk cv (.pointer p) => let (ops, u) := decomp p; ((cv, .pointerTo) :: ops, u)
  | .mk cv (.memberPointer c m) => let (ops, u) := decomp m; ((cv, .memberPointerTo c) :: ops, u)
  | .mk _ (.array el b) => let (ops, u) := decomp el; ((el.cv, .array b) :: ops, u)
  | .mk cv ty => ([], (cv, ty))

/-- [conv.qual]/1: corresponding `P_i` components are "either the same or
one is 'array of N' and the other is 'array of unknown bound of'". -/
def sameOp : DecompOp → DecompOp → Bool
  | .array b1, .array b2 => decide (b1 = b2) || b1.isNone || b2.isNone
  | p, q => decide (p = q)

theorem sameOp_refl (p : DecompOp) : sameOp p p = true := by
  cases p <;> simp [sameOp]

theorem sameOp_symm (p q : DecompOp) : sameOp p q = sameOp q p := by
  cases p <;> cases q <;> simp [sameOp, eq_comm, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

/-- [conv.qual]/1: two lists of `(cv, P)` components with the same length
whose corresponding `P_i` components agree up to `sameOp` (cv-qualifiers
are ignored). -/
def opsSimilar : List (CV × DecompOp) → List (CV × DecompOp) → Bool
  | [], [] => true
  | a :: as, b :: bs => sameOp a.2 b.2 && opsSimilar as bs
  | _, _ => false

theorem opsSimilar_refl : ∀ l, opsSimilar l l = true
  | [] => rfl
  | a :: as => by simp [opsSimilar, sameOp_refl, opsSimilar_refl as]

theorem opsSimilar_symm : ∀ {l₁ l₂}, opsSimilar l₁ l₂ = true → opsSimilar l₂ l₁ = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [opsSimilar, Bool.and_eq_true] at h
    simp [opsSimilar, sameOp_symm, opsSimilar_symm h.2, h.1]

/-- [conv.qual]/1: "similar types". Two types are similar if their
(qualification-)decompositions have the same `n`, corresponding `P_i`
components are the same or differ only in an array bound being unknown,
and the types denoted by `U` are the same. All cv-qualifiers are ignored.
The decomposition is taken maximally, which loses nothing: whenever two
non-maximal decompositions match, continuing both to `U` matches too. -/
def similarTypes (t₁ t₂ : QualType) : Bool :=
  let (ops₁, u₁) := decomp t₁
  let (ops₂, u₂) := decomp t₂
  opsSimilar ops₁ ops₂ && cppTypeEq u₁.2 u₂.2

/-- [conv.qual]/1: every type is similar to itself. -/
theorem similarTypes_refl (t : QualType) : similarTypes t t = true := by
  simp [similarTypes, opsSimilar_refl, cppTypeEq_refl]

/-- [conv.qual]/1: similarity is symmetric. -/
theorem similarTypes_symm (t₁ t₂ : QualType) (h : similarTypes t₁ t₂ = true) :
    similarTypes t₂ t₁ = true := by
  simp only [similarTypes, Bool.and_eq_true] at h ⊢
  refine ⟨opsSimilar_symm h.1, ?_⟩
  rw [(cppTypeEq_iff _ _ h.2).symm]
  exact cppTypeEq_refl _

/-- [conv.qual]/1 (supporting definition): the relation `AssumeAligned`
and `IsSufficientlyAlignedPre` take as parameter, instantiated with the
local definition. -/
def Similar (t₁ t₂ : QualType) : Prop := similarTypes t₁ t₂ = true

/-- [basic.fundamental] (example types for the checks): `int`. -/
def intT : QualType := .mk {} (CppType.fundamental .int)

/-- [basic.fundamental] (example types for the checks): `long`. -/
def longT : QualType := .mk {} (CppType.fundamental .long)

/-- [basic.type.qualifier] (example types for the checks): `const int`. -/
def constIntT : QualType := intT.addCV CV.c

-- `const int**` is similar to `int**` and to `int const**` (cv-qualifiers are ignored).
#guard similarTypes (ptrTo (ptrTo constIntT)) (ptrTo (ptrTo intT))
#guard similarTypes (ptrTo (ptrTo (ptrTo constIntT))) (ptrTo (ptrTo (ptrTo intT)))
-- `int*` is not similar to `long*` or to `int`.
#guard !similarTypes (ptrTo intT) (ptrTo longT)
#guard !similarTypes (ptrTo intT) intT
-- "array of 3" is similar to "array of unknown bound", as is "array of 5",
-- but "array of 3" is not similar to "array of 5": similarity is not transitive.
#guard similarTypes (.mk {} (CppType.array intT (some 3))) (.mk {} (CppType.array intT none))
#guard similarTypes (.mk {} (CppType.array intT none)) (.mk {} (CppType.array intT (some 5)))
#guard !similarTypes (.mk {} (CppType.array intT (some 3)))
  (.mk {} (CppType.array intT (some 5)))
-- A pointer to member of class `C` is similar only to a pointer to member of the same class.
#guard similarTypes (.mk {} (CppType.memberPointer ⟨7⟩ intT))
  (.mk {} (CppType.memberPointer ⟨7⟩ constIntT))
#guard !similarTypes (.mk {} (CppType.memberPointer ⟨7⟩ intT))
  (.mk {} (CppType.memberPointer ⟨8⟩ intT))
-- Decompositions: `const int**` has two `P_i` components and terminates in `int`.
example : decomp (ptrTo (ptrTo constIntT)) =
    ([(⟨false, false⟩, DecompOp.pointerTo), (⟨false, false⟩, DecompOp.pointerTo)],
      (⟨true, false⟩, CppType.fundamental .int)) := rfl

/-- [ptr.align]/6 (example): `assume_aligned<4, int>(p)` where `p` points
to a `const int` object at address 1004 has its precondition satisfied:
`const int` is similar to `int` and 1004 is a multiple of 4. -/
example : (AssumeAligned.mk ⟨2, rfl⟩ 1004 :
    AssumeAligned Similar (fun _ => some ⟨1004, constIntT⟩) 4 intT).Pre :=
  ⟨⟨1004, constIntT⟩, rfl, (by unfold Similar; decide), by decide⟩

-- [ptr.align]/11 (example): `is_sufficiently_aligned<4, int>(p)` with `p`
-- pointing to an object of type `int[4]` does not have its precondition
-- satisfied: "array of 4 `int`" is not similar to `int` (its decomposition
-- has an additional `P_0`).
#guard !similarTypes (.mk {} (CppType.array intT (some 4))) intT

/-! ## [ptr.align]/9: the optimization note -/

/-- [ptr.align]/9 (note, supporting definition): an operation on the
object `X` that `ptr` points to, performed through some pointer value. -/
structure Access where
  /-- The operation (a member access, a load, ...), identified abstractly. -/
  op : Nat
  /-- The pointer value through which `X` is accessed. -/
  via : Nat
  deriving Repr, DecidableEq

/-- [ptr.align]/9 (note, supporting definition): code generated for an
access: the value it produces and a measure of its cost (e.g. number of
instructions), by which "more efficient" is judged. -/
structure Code (V : Type) where
  /-- The value produced. -/
  value : V
  /-- Lower is more efficient. -/
  cost : Nat
  deriving Repr, DecidableEq

/-- [ptr.align]/9 (note): "An implementation might only make the assumption
for those operations on `X` that access `X` through the pointer returned by
`assume_aligned`": the accesses `assumed` whose generated code uses the
alignment assumption all go through the returned pointer. -/
structure AssumptionScope {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) (assumed : Access → Bool) : Prop where
  /-- Every access in the scope accesses `X` through the returned pointer. -/
  only_through_returned : ∀ a, assumed a = true → a.via = c.returns

/-- [ptr.align]/9 (note): the implementation generates code for each access
either without using the alignment assumption (`plain`) or under it
(`assumed`). The assumption is the only licence the latter has, so by the
as-if rule ([intro.execution]) it agrees with the plain code on every
access to an object that really has alignment `n`; its purpose is
efficiency, so it is never costlier. -/
structure Optimization (V : Type) (pointsTo : Nat → Option PointedObject) (n : Nat)
    (plain assumed : Access → Code V) : Prop where
  /-- The assumed code produces the plain code's value whenever the assumption
  holds (observable behaviour is preserved). -/
  as_if_of_aligned : ∀ (a : Access) (x : PointedObject), pointsTo a.via = some x →
    x.hasAlignment n = true → (assumed a).value = (plain a).value
  /-- "might result in generation of more efficient code": never worse. -/
  not_costlier : ∀ a : Access, (assumed a).cost ≤ (plain a).cost

/-- [ptr.align]/9 (note): "It is up to the program to ensure that the
assumption actually holds": if the precondition of the `assume_aligned`
call holds, then every access in the scope accesses an object of alignment
`n` through the returned pointer, so the optimized code is observably
identical to the plain code — the optimization is unobservable for a
conforming program. -/
theorem Optimization.unobservable {V : Type} {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    {plain assumed : Access → Code V} (opt : Optimization V pointsTo n plain assumed)
    (c : AssumeAligned similar pointsTo n t) (inScope : Access → Bool)
    (scope : AssumptionScope c inScope)
    (h : c.Pre) (a : Access) (ha : inScope a = true) : (assumed a).value = (plain a).value := by
  obtain ⟨x, hx, _, hal⟩ := h
  have hv : a.via = c.ptr := scope.only_through_returned a ha
  refine opt.as_if_of_aligned a x ?_ (by simpa [PointedObject.hasAlignment] using hal)
  rw [hv]; exact hx

/-! ## [ptr.align]/9: the call does not verify or enforce the assumption -/

/-- [ptr.align]/9 (note, supporting definition): the implementation's
response to a library call: the value produced and whether the call was
rejected (by a diagnostic or an exception) because a precondition failed. -/
structure CallResponse (α : Type) where
  /-- The value produced. -/
  returned : α
  /-- Whether the implementation refused the call. -/
  rejected : Bool
  deriving Repr, DecidableEq

/-- [ptr.align]/7, /8, /9 (note): the response to `assume_aligned(ptr)`:
it returns `ptr`, throws nothing and is never rejected, whether or not
the precondition holds — "the call does not cause the implementation to
verify or enforce this". -/
def assumeAlignedResponse {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) (_preHolds : Bool) : CallResponse Nat :=
  ⟨c.ptr, false⟩

/-- [ptr.align]/9 (note): the response does not depend on whether the
precondition holds. -/
theorem assumeAlignedResponse_indep {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) (b b' : Bool) :
    assumeAlignedResponse c b = assumeAlignedResponse c b' := rfl

/-- [ptr.align]/7: the response returns `ptr`. -/
theorem assumeAlignedResponse_returns {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) (b : Bool) :
    (assumeAlignedResponse c b).returned = c.ptr := rfl

/-- [ptr.align]/8, /9 (note): the call is never rejected (nothing is
thrown, no diagnostic). -/
theorem assumeAlignedResponse_not_rejected {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) (b : Bool) :
    (assumeAlignedResponse c b).rejected = false := rfl

/-- [ptr.align]/9 (note): an operation on `X` whose generated code relies
on the alignment assumption has defined behavior exactly when the program
has ensured the assumption; the implementation does not check it. -/
def relyingOpBehavior {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) [Decidable c.Pre] : BehaviorClass :=
  if c.Pre then .defined else .undefined

/-- [ptr.align]/9 (note): if the program ensured the assumption, an
operation relying on it has defined behavior. -/
theorem relyingOpBehavior_defined {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) [Decidable c.Pre] (h : c.Pre) :
    relyingOpBehavior c = .defined := by simp [relyingOpBehavior, h]

/-- [ptr.align]/9 (note): if the program did not ensure the assumption,
an operation relying on it has undefined behavior. -/
theorem relyingOpBehavior_undefined {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) [Decidable c.Pre] (h : ¬ c.Pre) :
    relyingOpBehavior c = .undefined := by simp [relyingOpBehavior, h]

/-- [ptr.align]/9 (note, example): the plain code generated for any access. -/
def demoPlain : Access → Code Nat := fun _ => ⟨0, 2⟩

/-- [ptr.align]/9 (note, example): code generated under the alignment
assumption: cheaper when the accessed object is aligned to `n` (the
assumption is used), and a different value when it is not. -/
def demoAssumed (pointsTo : Nat → Option PointedObject) (n : Nat) : Access → Code Nat :=
  fun a => if (pointsTo a.via).map (PointedObject.hasAlignment · n) = some true
           then ⟨0, 1⟩ else ⟨1, 1⟩

/-- [ptr.align]/9 (note, example): every object points to an `int` at
address 1008, which is aligned to 8. -/
def exPointsTo : Nat → Option PointedObject := fun _ => some ⟨1008, intT⟩

/-- [ptr.align]/9 (note): a legitimate `Optimization` showing both
permissions the note grants: for an access to an object aligned to `n` the
assumed code is cheaper and yields the same value; for an access to an
object that is not aligned to `n` the assumed code may yield a different
value — nothing on the implementation's side enforces the assumption. -/
theorem demonstration (pointsTo : Nat → Option PointedObject) (n : Nat) :
    Optimization Nat pointsTo n demoPlain (demoAssumed pointsTo n) where
  as_if_of_aligned a x hx hal := by
    unfold demoAssumed demoPlain
    simp [hx, hal]
  not_costlier a := by
    unfold demoAssumed demoPlain
    split <;> simp

-- [ptr.align]/9 (note, example): an implementation may exploit the
-- assumption for an access through the returned pointer to an aligned object:
-- cheaper code, same value.
#guard demoAssumed exPointsTo 8 ⟨0, 1008⟩ = ⟨0, 1⟩
#guard demoPlain ⟨0, 1008⟩ = ⟨0, 2⟩

-- [ptr.align]/9 (note, example): for an access to an object that is not
-- aligned to `n` the assumed code may produce another value; the call did
-- not verify the assumption.
#guard demoAssumed (fun _ => some ⟨1001, intT⟩) 8 ⟨0, 1001⟩ = ⟨1, 1⟩

/-- [ptr.align]/9 (note): for the demonstration, every access through a
pointer to the aligned object yields the plain value. -/
example : ∀ a : Access, a.via = 1008 → (demoAssumed exPointsTo 8 a).value = (demoPlain a).value := by
  intro a hv
  refine (demonstration exPointsTo 8).as_if_of_aligned a ⟨1008, intT⟩ ?_ (by decide)
  simp [exPointsTo]

/-- [ptr.align]/9 (note): with `AssumptionScope` satisfied and the
precondition of the call holding, every access in the scope yields the
plain value. -/
example (c : AssumeAligned Similar exPointsTo 8 intT) (scope : AssumptionScope c (fun a => a.via == 1008))
    (h : c.Pre) (a : Access) (ha : (a.via == 1008) = true) :
    (demoAssumed exPointsTo 8 a).value = (demoPlain a).value :=
  (demonstration exPointsTo 8).unobservable c _ scope h a ha

end CppStd.Memory.Part01

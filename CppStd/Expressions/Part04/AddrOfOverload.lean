import CppStd.Expressions.Part04.Unary

/-!
# Address of an overload set ([expr.unary.op]/6)

The note following the rules for unary `&`: the address of an overload set
can be taken only in a context that uniquely determines which function is
referred to ([over.over]); since the context determines whether the selected
function is a static or a non-static member function, it also determines
whether the expression has type "pointer to function" or "pointer to member
function".
-/

namespace CppStd.Expressions.Part04

/-- A function of an overload set ([over.dcl]): its type, and whether it is a
non-static member function (and of which class). -/
structure OverloadCandidate where
  /-- The function type of the candidate. -/
  ftype : QualType
  /-- The function is a non-static member function of `cls`. -/
  nonStaticMember : Bool
  /-- The class of which it is a member (meaningful when `nonStaticMember`). -/
  cls : EntityId

/-- The context in which the address of an overload set is taken
([over.over]/1): a target type that is either "pointer to function of type
`F`" or "pointer to member function of class `C` of type `F`". -/
inductive AddressContext where
  /-- The target is `F*`. -/
  | function (F : QualType)
  /-- The target is `F C::*`. -/
  | memberFunction (C : EntityId) (F : QualType)


/-- [expr.unary.op]/6: whether a candidate is the function referred to by the
context, given `sameType` (type identity, [basic.types]/...). A "pointer to
function" target refers to a non-member function; a "pointer to member
function" target refers to the non-static member function of that class. -/
def OverloadCandidate.matches (sameType : QualType → QualType → Bool)
    (c : OverloadCandidate) (ctx : AddressContext) : Bool :=
  match ctx with
  | .function F => !c.nonStaticMember && sameType c.ftype F
  | .memberFunction C F => c.nonStaticMember && c.cls == C && sameType c.ftype F

/-- [expr.unary.op]/6: the function referred to by the context is the unique
candidate of the overload set that matches it. -/
def selectOverload (sameType : QualType → QualType → Bool) (S : List OverloadCandidate)
    (ctx : AddressContext) : Option OverloadCandidate :=
  match S.filter (fun c => c.matches sameType ctx) with
  | [f] => some f
  | _ => none

/-- [expr.unary.op]/6: the type of `&S` when the context determines the
function `f`: "pointer to function" or "pointer to member function" according
to the context, not according to anything else in the overload set. -/
def AddressContext.resultType : AddressContext → QualType
  | .function F => .mk {} (.pointer F)
  | .memberFunction C F => .mk {} (.memberPointer C F)

/-- [expr.unary.op]/6: the address can be taken only when the context
uniquely determines the function: nothing is selected if no candidate or more
than one candidate matches. -/
theorem selectOverload_unique (sameType : QualType → QualType → Bool)
    (S : List OverloadCandidate) (ctx : AddressContext) (f : OverloadCandidate)
    (h : selectOverload sameType S ctx = some f) :
    S.filter (fun c => c.matches sameType ctx) = [f] := by
  unfold selectOverload at h
  cases m : S.filter (fun c => c.matches sameType ctx) with
  | nil => rw [m] at h; exact absurd h (by simp)
  | cons x xs =>
    cases xs with
    | nil => rw [m] at h; cases h; rfl
    | cons y ys => rw [m] at h; simp at h

/-- [expr.unary.op]/6: the context decides between a static and a non-static
member function of the same type and hence between the two result types. -/
theorem selectOverload_context_dependent (sameType : QualType → QualType → Bool)
    (F : QualType) (C : EntityId) (hF : sameType F F = true) :
    let S : List OverloadCandidate :=
      [{ ftype := F, nonStaticMember := false, cls := C },
       { ftype := F, nonStaticMember := true, cls := C }]
    (selectOverload sameType S (.function F)).map (fun f => f.nonStaticMember) = some false
      ∧ (selectOverload sameType S (.memberFunction C F)).map (fun f => f.nonStaticMember) = some true
      ∧ AddressContext.resultType (.function F) = addrOfType F
      ∧ AddressContext.resultType (.memberFunction C F) = memberPointerType C F := by
  intro S
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp [selectOverload, OverloadCandidate.matches, S, hF]
  · simp [selectOverload, OverloadCandidate.matches, S, hF]

/-- [expr.unary.op]/6: an overload set with two non-member functions of the
target type does not have an address in a context targeting that type. -/
theorem selectOverload_ambiguous (sameType : QualType → QualType → Bool) (F : QualType)
    (C : EntityId) (hF : sameType F F = true) :
    selectOverload sameType [{ ftype := F, nonStaticMember := false, cls := C },
      { ftype := F, nonStaticMember := false, cls := C }] (.function F) = none := by
  simp [selectOverload, OverloadCandidate.matches, hF]

/-- [expr.unary.op]/6: an overload set with no function of the target type
does not have an address in that context. -/
theorem selectOverload_no_match (sameType : QualType → QualType → Bool) (G : QualType)
    (S : List OverloadCandidate) (h : ∀ f ∈ S, sameType f.ftype G = false) :
    selectOverload sameType S (.function G) = none := by
  unfold selectOverload
  cases m : S.filter (fun c => c.matches sameType (.function G)) with
  | nil => rfl
  | cons x xs =>
    have hm := List.mem_filter.mp (by rw [m]; exact List.mem_cons_self ..)
    simp only [OverloadCandidate.matches, Bool.and_eq_true, Bool.not_eq_true'] at hm
    rw [h x hm.1] at hm
    exact absurd hm.2 (by simp)

end CppStd.Expressions.Part04

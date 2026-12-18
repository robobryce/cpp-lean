import CppStd.Core

/-!
# Types that mention template parameters

The vocabulary in which [temp.arg.explicit], [temp.deduct.general] and
[temp.deduct.type] are stated: a `Ty` is a type possibly written in terms of
template parameters (`tparam`, `cparam`, `TName.tparam`), a template argument
list, a pack expansion, or a type obtained from a non-deduced context.
-/

namespace CppStd.Templates.Part05

/-- A template name: a named template (by `EntityId`-style number) or a
template template parameter used as a template-name. -/
inductive TName where
  | named (id : Nat)
  | tparam (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A constant expression occurring in a type (array bound, constant
template argument, `noexcept` operand). -/
inductive Expr where
  /-- A constant with a known value. -/
  | lit (v : Int)
  /-- A constant template parameter. -/
  | cparam (i : Nat)
  /-- Any other expression (`i+1`, `T{}`, `sizeof...(T)`): identified by a
  number, never deducible ([temp.deduct.type]/5). -/
  | other (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Template parameters occurring in an expression. -/
def Expr.params : Expr → List Nat
  | cparam i => [i]
  | lit _ | other _ => []

/-- Value of a literal expression. -/
def Expr.value? : Expr → Option Int
  | lit v => some v
  | _ => none


/-- A type. Used both for the parameter type `P` (which may mention
template parameters and pack expansions) and the argument type `A`.
Template arguments are types of the `valArg`, `tmArg` or `pack` forms;
any other type is a type template argument. -/
inductive Ty where
  | fund (f : Fundamental)
  /-- A type template parameter. -/
  | tparam (i : Nat)
  /-- cv-qualified type. -/
  | cv (q : CV) (t : Ty)
  | ptr (t : Ty)
  | ref (k : RefKind) (t : Ty)
  /-- Array of `t` with bound `n`. -/
  | arr (t : Ty) (n : Expr)
  /-- Function type: return type, parameter types, trailing `...`,
  `noexcept`-operand (`lit` or a constant template parameter). -/
  | fn (ret : Ty) (params : List Ty) (variadic : Bool) (noex : Expr)
  /-- Pointer to member of `cls`. -/
  | memptr (cls : Ty) (m : Ty)
  /-- Specialization of a template (`A<int>`), with its template argument
  list ([temp.deduct.type]/9). -/
  | spec (n : TName) (args : List Ty)
  /-- `std::initializer_list<T>` ([temp.deduct.call]/1). -/
  | initList (t : Ty)
  /-- A type written through a non-deduced context (`typename A<T>::B`,
  `decltype(e)`, a pack index); identified by a number. -/
  | nonded (k : Nat)
  /-- A pack expansion `T...` ([temp.variadic]). -/
  | pack (t : Ty)
  /-- A constant template argument: expression and the type of the value
  ([temp.deduct.type]/13). -/
  | valArg (e : Expr) (t : Ty)
  /-- A template template argument. -/
  | tmArg (n : TName)
  deriving Repr, Inhabited

/-- Combinator for a hand-written `DecidableEq` instance of a unary constructor. -/
def dec1 {α β : Type} {c : α → β} (x y : α) (d : Decidable (x = y))
    (inj : c x = c y → x = y) : Decidable (c x = c y) :=
  match d with
  | isTrue h => isTrue (h ▸ rfl)
  | isFalse h => isFalse (fun e => h (inj e))

/-- Combinator for a hand-written `DecidableEq` instance of a binary constructor. -/
def dec2 {α β γ : Type} {c : α → β → γ} (x y : α) (u v : β) (d1 : Decidable (x = y))
    (d2 : Decidable (u = v)) (inj : c x u = c y v → x = y ∧ u = v) : Decidable (c x u = c y v) :=
  match d1, d2 with
  | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
  | isFalse h1, _ => isFalse (fun e => h1 (inj e).1)
  | _, isFalse h2 => isFalse (fun e => h2 (inj e).2)

mutual
  /-- Decidable equality of types (manual: `Ty` nests through `List Ty`). -/
  def Ty.decEqListTy : (as bs : List Ty) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
      match Ty.decEqTy a b, Ty.decEqListTy as bs with
      | isTrue h, isTrue h' => isTrue (by rw [h, h'])
      | isFalse h, _ => isFalse (fun e => h ((List.cons.inj e).1))
      | _, isFalse h' => isFalse (fun e => h' ((List.cons.inj e).2))
    | [], _ :: _ => isFalse (fun e => nomatch e)
    | _ :: _, [] => isFalse (fun e => nomatch e)

  /-- Decidable equality of types. -/
  def Ty.decEqTy : (a b : Ty) → Decidable (a = b)
    | fund f, fund g => if h : f = g then isTrue (h ▸ rfl) else isFalse (fun e => h (Ty.fund.inj e))
    | tparam i, tparam j => if h : i = j then isTrue (h ▸ rfl) else isFalse (fun e => h (Ty.tparam.inj e))
    | cv q t, cv r u => dec2 q r t u (decEq q r) (Ty.decEqTy t u) (Ty.cv.inj ·)
    | ptr t, ptr u => dec1 t u (Ty.decEqTy t u) (Ty.ptr.inj ·)
    | ref k t, ref l u => dec2 k l t u (decEq k l) (Ty.decEqTy t u) (Ty.ref.inj ·)
    | arr t n, arr u m => dec2 t u n m (Ty.decEqTy t u) (decEq n m) (Ty.arr.inj ·)
    | fn r ps v nx, fn r' ps' v' nx' =>
      match Ty.decEqTy r r', Ty.decEqListTy ps ps', instDecidableEqBool v v', decEq nx nx' with
      | isTrue h1, isTrue h2, isTrue h3, isTrue h4 => isTrue (h1 ▸ h2 ▸ h3 ▸ h4 ▸ rfl)
      | isFalse h, _, _, _ => isFalse (fun e => h (Ty.fn.inj e).1)
      | _, isFalse h, _, _ => isFalse (fun e => h (Ty.fn.inj e).2.1)
      | _, _, isFalse h, _ => isFalse (fun e => h (Ty.fn.inj e).2.2.1)
      | _, _, _, isFalse h => isFalse (fun e => h (Ty.fn.inj e).2.2.2)
    | memptr c m, memptr d n => dec2 c d m n (Ty.decEqTy c d) (Ty.decEqTy m n) (Ty.memptr.inj ·)
    | spec n as, spec m bs =>
      match decEq n m, Ty.decEqListTy as bs with
      | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h, _ => isFalse (fun e => h (Ty.spec.inj e).1)
      | _, isFalse h' => isFalse (fun e => h' (Ty.spec.inj e).2)
    | initList t, initList u => dec1 t u (Ty.decEqTy t u) (Ty.initList.inj ·)
    | nonded k, nonded l => if h : k = l then isTrue (h ▸ rfl) else isFalse (fun e => h (Ty.nonded.inj e))
    | pack t, pack u => dec1 t u (Ty.decEqTy t u) (Ty.pack.inj ·)
    | valArg e t, valArg f u => dec2 e f t u (decEq e f) (Ty.decEqTy t u) (Ty.valArg.inj ·)
    | tmArg n, tmArg m => if h : n = m then isTrue (h ▸ rfl) else isFalse (fun e => h (Ty.tmArg.inj e))
    | fund _, tparam _ | fund _, cv _ _ | fund _, ptr _ | fund _, ref _ _ | fund _, arr _ _ | fund _, fn _ _ _ _ | fund _, memptr _ _ | fund _, spec _ _ | fund _, initList _ | fund _, nonded _ | fund _, pack _ | fund _, valArg _ _ | fund _, tmArg _ => isFalse (fun e => nomatch e)
    | tparam _, fund _ | tparam _, cv _ _ | tparam _, ptr _ | tparam _, ref _ _ | tparam _, arr _ _ | tparam _, fn _ _ _ _ | tparam _, memptr _ _ | tparam _, spec _ _ | tparam _, initList _ | tparam _, nonded _ | tparam _, pack _ | tparam _, valArg _ _ | tparam _, tmArg _ => isFalse (fun e => nomatch e)
    | cv _ _, fund _ | cv _ _, tparam _ | cv _ _, ptr _ | cv _ _, ref _ _ | cv _ _, arr _ _ | cv _ _, fn _ _ _ _ | cv _ _, memptr _ _ | cv _ _, spec _ _ | cv _ _, initList _ | cv _ _, nonded _ | cv _ _, pack _ | cv _ _, valArg _ _ | cv _ _, tmArg _ => isFalse (fun e => nomatch e)
    | ptr _, fund _ | ptr _, tparam _ | ptr _, cv _ _ | ptr _, ref _ _ | ptr _, arr _ _ | ptr _, fn _ _ _ _ | ptr _, memptr _ _ | ptr _, spec _ _ | ptr _, initList _ | ptr _, nonded _ | ptr _, pack _ | ptr _, valArg _ _ | ptr _, tmArg _ => isFalse (fun e => nomatch e)
    | ref _ _, fund _ | ref _ _, tparam _ | ref _ _, cv _ _ | ref _ _, ptr _ | ref _ _, arr _ _ | ref _ _, fn _ _ _ _ | ref _ _, memptr _ _ | ref _ _, spec _ _ | ref _ _, initList _ | ref _ _, nonded _ | ref _ _, pack _ | ref _ _, valArg _ _ | ref _ _, tmArg _ => isFalse (fun e => nomatch e)
    | arr _ _, fund _ | arr _ _, tparam _ | arr _ _, cv _ _ | arr _ _, ptr _ | arr _ _, ref _ _ | arr _ _, fn _ _ _ _ | arr _ _, memptr _ _ | arr _ _, spec _ _ | arr _ _, initList _ | arr _ _, nonded _ | arr _ _, pack _ | arr _ _, valArg _ _ | arr _ _, tmArg _ => isFalse (fun e => nomatch e)
    | fn _ _ _ _, fund _ | fn _ _ _ _, tparam _ | fn _ _ _ _, cv _ _ | fn _ _ _ _, ptr _ | fn _ _ _ _, ref _ _ | fn _ _ _ _, arr _ _ | fn _ _ _ _, memptr _ _ | fn _ _ _ _, spec _ _ | fn _ _ _ _, initList _ | fn _ _ _ _, nonded _ | fn _ _ _ _, pack _ | fn _ _ _ _, valArg _ _ | fn _ _ _ _, tmArg _ => isFalse (fun e => nomatch e)
    | memptr _ _, fund _ | memptr _ _, tparam _ | memptr _ _, cv _ _ | memptr _ _, ptr _ | memptr _ _, ref _ _ | memptr _ _, arr _ _ | memptr _ _, fn _ _ _ _ | memptr _ _, spec _ _ | memptr _ _, initList _ | memptr _ _, nonded _ | memptr _ _, pack _ | memptr _ _, valArg _ _ | memptr _ _, tmArg _ => isFalse (fun e => nomatch e)
    | spec _ _, fund _ | spec _ _, tparam _ | spec _ _, cv _ _ | spec _ _, ptr _ | spec _ _, ref _ _ | spec _ _, arr _ _ | spec _ _, fn _ _ _ _ | spec _ _, memptr _ _ | spec _ _, initList _ | spec _ _, nonded _ | spec _ _, pack _ | spec _ _, valArg _ _ | spec _ _, tmArg _ => isFalse (fun e => nomatch e)
    | initList _, fund _ | initList _, tparam _ | initList _, cv _ _ | initList _, ptr _ | initList _, ref _ _ | initList _, arr _ _ | initList _, fn _ _ _ _ | initList _, memptr _ _ | initList _, spec _ _ | initList _, nonded _ | initList _, pack _ | initList _, valArg _ _ | initList _, tmArg _ => isFalse (fun e => nomatch e)
    | nonded _, fund _ | nonded _, tparam _ | nonded _, cv _ _ | nonded _, ptr _ | nonded _, ref _ _ | nonded _, arr _ _ | nonded _, fn _ _ _ _ | nonded _, memptr _ _ | nonded _, spec _ _ | nonded _, initList _ | nonded _, pack _ | nonded _, valArg _ _ | nonded _, tmArg _ => isFalse (fun e => nomatch e)
    | pack _, fund _ | pack _, tparam _ | pack _, cv _ _ | pack _, ptr _ | pack _, ref _ _ | pack _, arr _ _ | pack _, fn _ _ _ _ | pack _, memptr _ _ | pack _, spec _ _ | pack _, initList _ | pack _, nonded _ | pack _, valArg _ _ | pack _, tmArg _ => isFalse (fun e => nomatch e)
    | valArg _ _, fund _ | valArg _ _, tparam _ | valArg _ _, cv _ _ | valArg _ _, ptr _ | valArg _ _, ref _ _ | valArg _ _, arr _ _ | valArg _ _, fn _ _ _ _ | valArg _ _, memptr _ _ | valArg _ _, spec _ _ | valArg _ _, initList _ | valArg _ _, nonded _ | valArg _ _, pack _ | valArg _ _, tmArg _ => isFalse (fun e => nomatch e)
    | tmArg _, fund _ | tmArg _, tparam _ | tmArg _, cv _ _ | tmArg _, ptr _ | tmArg _, ref _ _ | tmArg _, arr _ _ | tmArg _, fn _ _ _ _ | tmArg _, memptr _ _ | tmArg _, spec _ _ | tmArg _, initList _ | tmArg _, nonded _ | tmArg _, pack _ | tmArg _, valArg _ _ => isFalse (fun e => nomatch e)
end
instance : DecidableEq Ty := Ty.decEqTy

/-- A template argument list; each element satisfies `Ty.isTemplateArg`. -/
abbrev Args := List Ty

/-- The type of a constant expression: `std::size_t` for array bounds
([temp.deduct.type]/14), `bool` for `noexcept` operands ([temp.deduct.type]/15). -/
def Expr.typeOfBound : Ty := .fund .unsignedLongLong

/-- The type of the operand of `noexcept(B)`: `bool` ([temp.deduct.type]/15). -/
def Expr.typeOfNoexcept : Ty := .fund .bool

/-- Renumber the template parameters mentioned by an expression. -/
def Expr.shift (k : Nat) : Expr → Expr
  | lit v => lit v
  | cparam i => cparam (i + k)
  | other n => other n

/-- Renumber the template parameters of a template name. -/
def TName.shift (k : Nat) : TName → TName
  | named n => named n
  | tparam i => tparam (i + k)

/-- Renumber the template parameters of a type by `k`: used to give the
synthesized types of the transformed template of [temp.func.order]/2 distinct
parameter positions. -/
def Ty.shift (k : Nat) : Ty → Ty
  | fund f => fund f
  | tparam i => tparam (i + k)
  | cv q t => cv q (Ty.shift k t)
  | ptr t => ptr (Ty.shift k t)
  | ref r t => ref r (Ty.shift k t)
  | arr t n => arr (Ty.shift k t) (Expr.shift k n)
  | fn r ps v nx => fn (Ty.shift k r) (ps.map (Ty.shift k)) v (Expr.shift k nx)
  | memptr c m => memptr (Ty.shift k c) (Ty.shift k m)
  | spec n args => spec (TName.shift k n) (args.map (Ty.shift k))
  | initList t => initList (Ty.shift k t)
  | nonded d => nonded d
  | pack t => pack (Ty.shift k t)
  | valArg e t => valArg (Expr.shift k e) (Ty.shift k t)
  | tmArg n => tmArg (TName.shift k n)

namespace Ty

def topCV : Ty → CV
  | cv q _ => q
  | _ => .none

def setTopCV (q : CV) : Ty → Ty
  | cv _ t => cv q t
  | t => cv q t

/-- Remove top-level cv-qualifiers. -/
def withoutTopCV : Ty → Ty
  | cv _ t => t
  | t => t

/-- Add top-level cv-qualifiers. -/
def addTopCV (q : CV) (t : Ty) : Ty := t.setTopCV (t.topCV.union q)

/-- The components of `a` that are not in `b`. -/
def cvRem (a b : CV) : CV := ⟨a.const && !b.const, a.volatile && !b.volatile⟩

/-- `[basic.type.qualifier]/5`: `a` is at least as cv-qualified as `b`. -/
def cvGE (a b : CV) : Bool := (b.const → a.const) && (b.volatile → a.volatile)

def isRef : Ty → Bool
  | ref _ _ => true
  | _ => false

/-- The type referred to by a reference type. -/
def referent : Ty → Ty
  | ref _ t => t
  | t => t

def refKind? : Ty → Option RefKind
  | ref k _ => some k
  | _ => none

def isFn : Ty → Bool
  | fn _ _ _ _ => true
  | _ => false

def isArr : Ty → Bool
  | arr _ _ => true
  | _ => false

def isVoid : Ty → Bool
  | fund Fundamental.void => true
  | _ => false

def isFundamental : Ty → Bool
  | fund _ => true
  | _ => false

/-- A class type in this model: a specialization or a named type. -/
def isClassLike : Ty → Bool
  | spec _ _ | nonded _ => true
  | _ => false

def isTParam (i : Nat) : Ty → Bool
  | tparam j => i == j
  | _ => false

/-- The template parameters (type or constant) that occur in a type. -/
def params : Ty → List Nat
  | tparam i => [i]
  | cv _ t | ptr t | initList t | pack t => t.params
  | ref _ t => t.params
  | arr t n => t.params ++ n.params
  | fn ret ps _ nx => ret.params ++ ps.flatMap params ++ nx.params
  | memptr c m => c.params ++ m.params
  | spec _ args => args.flatMap params
  | fund _ | nonded _ | valArg _ _ | tmArg _ => []

/-- Whether a pack expansion occurs anywhere in the type. -/
def hasPack : Ty → Bool
  | pack _ => true
  | cv _ t | ptr t | initList t => t.hasPack
  | ref _ t => t.hasPack
  | arr t _ => t.hasPack
  | fn ret ps _ _ => ret.hasPack || ps.any hasPack
  | memptr c m => c.hasPack || m.hasPack
  | spec _ args => args.any hasPack
  | valArg _ t => t.hasPack
  | fund _ | tparam _ | nonded _ | tmArg _ => false

/-- Size of a type: the number of constructor applications, used as a
termination measure for comparisons. -/
@[irreducible] def size : Ty → Nat
  | fund _ | tparam _ | nonded _ | tmArg _ => 1
  | cv _ t | ptr t | initList t | pack t => t.size + 1
  | ref _ t => t.size + 1
  | arr t _ => t.size + 1
  | fn ret ps _ _ => ret.size + (ps.map Ty.size).sum + 2
  | memptr c m => c.size + m.size + 1
  | spec _ args => (args.map Ty.size).sum + 2
  | valArg _ t => t.size + 1

/-- Every type has at least one constructor application. -/
theorem size_pos (A : Ty) : 0 < A.size := by
  cases A <;> simp [size] <;> omega

/-- Add qualifiers `r` to `A` unless `r` is empty (so that an unqualified `A`
stays as it is). -/
def requalify (r : CV) (A : Ty) : Ty :=
  if r == CV.none then A else A.addTopCV r

/-- Removing top-level qualifiers does not make a type larger. -/
theorem size_withoutTopCV (A : Ty) : A.withoutTopCV.size ≤ A.size := by
  cases A <;> simp [withoutTopCV, size]

/-- Re-qualifying the unqualified `A` with the qualifiers of `A` that `q` does
not contain gives a type no larger than `A`. -/
theorem size_requalify (A : Ty) (q : CV) :
    (requalify (cvRem A.topCV q) A.withoutTopCV).size ≤ A.size := by
  cases A with
  | cv qa t =>
    simp only [withoutTopCV, topCV, requalify]
    by_cases h : cvRem qa q == CV.none
    · simp [h, size]
    · cases t <;> simp [h, size, addTopCV, setTopCV]
  | fund _ | tparam _ | nonded _ | tmArg _ | ptr _ | initList _ | pack _ =>
    simp [withoutTopCV, topCV, requalify, cvRem, CV.none, size]
  | ref _ t | arr t _ =>
    simp [withoutTopCV, topCV, requalify, cvRem, CV.none, size]
  | fn ret ps _ _ =>
    simp [withoutTopCV, topCV, requalify, cvRem, CV.none, size]
  | memptr c m =>
    simp [withoutTopCV, topCV, requalify, cvRem, CV.none, size]
  | spec _ args =>
    simp [withoutTopCV, topCV, requalify, cvRem, CV.none, size]
  | valArg _ t =>
    simp [withoutTopCV, topCV, requalify, cvRem, CV.none, size]

/-- Strip a pack expansion node (the element of a transformed pack). -/
def withoutPack : Ty → Ty
  | Ty.pack t => t
  | t => t

/-- Removing a pack expansion node does not make a type larger. -/
theorem size_withoutPack (A : Ty) : A.withoutPack.size ≤ A.size := by
  cases A <;> simp [withoutPack, size]

/-- Replace an rvalue reference to a bare template parameter by the
parameter (the forwarding-reference adjustment of [temp.deduct.type]/10). -/
def adjustedForwarding (P : Ty) : Ty :=
  match P with
  | ref .rvalue (tparam i) => tparam i
  | p => p

end Ty

namespace TName

def params : TName → List Nat
  | tparam i => [i]
  | named _ => []

end TName

namespace Ty

/-- A type in a template argument list that is a template argument: a type,
a constant, a template, or a pack expansion thereof. -/
def isTemplateArg : Ty → Bool
  | fund _ | tparam _ | cv _ _ | ptr _ | ref _ _ | arr _ _ | fn _ _ _ _ | memptr _ _
  | spec _ _ | initList _ | nonded _ | valArg _ _ | tmArg _ | pack _ => true

/-- The argument is `<>`-like: no argument contains a template parameter
([temp.deduct.type]/8). -/
def mentionsNoParam (a : Ty) : Bool := a.params.isEmpty

/-- Whether an argument is a type template argument (not a value or template). -/
def isTypeArg : Ty → Bool
  | valArg _ _ | tmArg _ => false
  | _ => true

/-- Whether an argument is a pack expansion. -/
def isPack : Ty → Bool
  | pack _ => true
  | _ => false

/-- Value and type of a constant template argument. -/
def valArg? : Ty → Option (Expr × Ty)
  | valArg e t => some (e, t)
  | _ => none

end Ty

/-! ## Pack expansions -/

/-- The arguments deduced for each template parameter: a singleton for a
non-pack parameter, a (possibly empty) sequence for a template parameter pack. -/
abbrev Bindings := List (Nat × List Ty)

/-- `isPack i` tells whether template parameter `i` is a pack. -/
def Bindings.get (isPack : Nat → Bool) (b : Bindings) (i : Nat) : List Ty :=
  match b.lookup i with
  | some as => if isPack i then as else as.take 1
  | none => []

/-- The pack expansions of `pat` that are already bound determine the length. -/
def packLengths (isPack : Nat → Bool) (b : Bindings) (pat : Ty) : List Nat :=
  (pat.params.filter fun i => (b.lookup i).isSome).map fun i =>
    (b.get isPack i).length

/-- Reasons a substituted type or expression is invalid ([temp.deduct.general]/11
note, [temp.deduct.type]/12). -/
inductive Invalid where
  /-- A pack expansion containing multiple packs of differing lengths. -/
  | packLengths
  /-- Array of `void`, function or reference type. -/
  | arrayElementType
  /-- Array bound zero or negative. -/
  | arraySize
  /-- Qualified name used with a type that is not a class or enumeration. -/
  | qualifiedName
  /-- Member not found / of the wrong kind. -/
  | memberNotFound (k : Nat)
  | memberNotType (k : Nat)
  | memberNotTemplate (k : Nat)
  | memberNotValue (k : Nat)
  /-- Pointer to reference. -/
  | ptrToReference
  /-- Reference to `void`. -/
  | refToVoid
  /-- Pointer to member of a non-class type. -/
  | memPtrNonClass
  /-- Constant template argument of a non-structural type. -/
  | constantArgType
  /-- Invalid conversion in a template argument or in the declaration. -/
  | invalidConversion
  /-- Function parameter of type `void`. -/
  | voidParameter
  /-- Function returning a function or array type. -/
  | returnFunction | returnArray
  /-- Explicit object parameter of a lambda's call operator has a type not
  permitted ([expr.prim.lambda.closure]). -/
  | explicitObjectParam
  deriving Repr, DecidableEq, Inhabited

/-- Facts about types that [temp.deduct.general] defers to other subclauses. -/
structure Validity where
  /-- Type structure that [temp.param.type] calls *structural* (for constant
  template arguments); owned by [temp.param.type]. -/
  isStructural : Ty → Bool
  /-- Whether a constant of type `from` and value `v` converts to `to`
  without narrowing ([temp.arg.nontype], [dcl.init.list]). -/
  convertsValue : Ty → Ty → Int → Bool

/-- Substitute a constant expression: a bound constant template parameter is
replaced by its value ([temp.deduct.general]/5). -/
def Expr.subst (isPack : Nat → Bool) (b : Bindings) : Expr → Except Invalid Expr
  | cparam i =>
    match b.get isPack i with
    | [.valArg e _] => pure e
    | _ => pure (.cparam i)
  | e => pure e

mutual
  /-- Substitute template parameters by their arguments ([temp.deduct.general]/5, /8]).
  Unbound parameters stay. -/
  def Ty.subst (V : Validity) (isPack : Nat → Bool) (b : Bindings) : Ty → Except Invalid Ty
    | fund f => pure (.fund f)
    | tparam i =>
      match b.get isPack i with
      | [t] => if t.isTypeArg && !t.isPack then pure t else pure (.tparam i)
      | _ => pure (.tparam i)
    | cv q t => cv q <$> Ty.subst V isPack b t
    | ptr t => do
      let t' ← Ty.subst V isPack b t
      if t'.isRef then .error Invalid.ptrToReference else pure (.ptr t')
    | ref k t => do
      let t' ← Ty.subst V isPack b t
      match k, t' with
      | _, .fund .void => .error Invalid.refToVoid
      | .rvalue, cv _ _ => pure (.ref k t'.withoutTopCV)
      | _, _ => pure (.ref k t')
    | arr t n => do
      let t' ← Ty.subst V isPack b t
      let n' ← Expr.subst isPack b n
      if t'.isVoid || t'.isFn || t'.isRef then .error Invalid.arrayElementType
      else match n'.value? with
        | some v => if v ≤ 0 then .error Invalid.arraySize else pure (.arr t' n')
        | none => pure (.arr t' n')
    | fn ret ps v nx => do
      let ret' ← Ty.subst V isPack b ret
      let ps' ← Ty.substList V isPack b ps
      let nx' ← Expr.subst isPack b nx
      if ps'.any (·.isVoid) then .error Invalid.voidParameter
      else if ret'.isFn then .error Invalid.returnFunction
      else if ret'.isArr then .error Invalid.returnArray
      else pure (.fn ret' ps' v nx')
    | memptr c m => do
      let c' ← Ty.subst V isPack b c
      let m' ← Ty.subst V isPack b m
      if c'.isClassLike || (match c' with | tparam _ => true | _ => false) then
        pure (.memptr c' m')
      else .error Invalid.memPtrNonClass
    | spec n args => do
      let args' ← Ty.substList V isPack b args
      pure (.spec n args')
    | initList t => initList <$> Ty.subst V isPack b t
    | nonded k => pure (.nonded k)
    | pack pat => .pack <$> Ty.subst V isPack b pat
    | valArg e t => do
      let e' ← Expr.subst isPack b e
      let t' ← Ty.subst V isPack b t
      if e'.value?.isNone && !V.isStructural t' then .error Invalid.constantArgType
      else pure (.valArg e' t')
    | tmArg n => pure (.tmArg n)

  /-- Substitute a list of types or template arguments, flattening expanded
  packs ([temp.variadic]); a pack expansion whose packs are unbound stays. -/
  def Ty.substList (V : Validity) (isPack : Nat → Bool) (b : Bindings) :
      List Ty → Except Invalid (List Ty)
    | [] => pure []
    | pack pat :: ts =>
      -- Expand the pattern once per position of the packs bound in `b`
      -- ([temp.variadic]); an unbound pattern stays a pack expansion.
      match packLengths isPack b pat with
      | [] => do
        let p ← Ty.subst V isPack b pat
        let rest ← Ty.substList V isPack b ts
        pure (Ty.pack p :: rest)
      | l :: ls =>
        if ls.any (· != l) then .error Invalid.packLengths
        else do
          let pats := pat.params.filter fun i => (b.lookup i).isSome
          let elems ← (List.range l).mapM fun k =>
            let b' := pats.map fun i => (i, [(b.get isPack i).getD k (.fund .void)])
            Ty.subst V isPack b' pat
          let rest ← Ty.substList V isPack b ts
          pure (elems ++ rest)
    | t :: ts => do
      let t' ← Ty.subst V isPack b t
      let rest ← Ty.substList V isPack b ts
      pure (t' :: rest)
end

/-- Substitute a template argument list. -/
def Args.subst (V : Validity) (isPack : Nat → Bool) (b : Bindings) (args : Args) :
    Except Invalid Args :=
  Ty.substList V isPack b args

/-! ## Template parameter lists and explicit template arguments ([temp.arg.explicit]) -/

/-- Kind of a template parameter. -/
inductive ParamKind where
  | type
  /-- Constant template parameter of the given (possibly dependent) type. -/
  | const (ty : Ty)
  | template
  deriving Repr, DecidableEq, Inhabited

/-- One template-parameter of a template-parameter-list ([temp.param]). -/
structure TemplateParam where
  kind : ParamKind
  /-- Whether it is a template parameter pack ([temp.variadic]). -/
  isPack : Bool := false
  /-- `default-argument` of the template-parameter ([temp.param]/8). -/
  default : Option Ty := none
  deriving Repr, DecidableEq, Inhabited

/-- A template-parameter-list, indexed by position. -/
abbrev TemplateParams := List TemplateParam

/-- Whether the template parameter at position `i` is a pack. -/
def TemplateParams.packAt (ps : TemplateParams) (i : Nat) : Bool :=
  (ps[i]?).map (·.isPack) |>.getD false

namespace TemplateParams

/-- [temp.arg.explicit]/6: the explicit argument list shall not specify more
arguments than there are parameters, unless a parameter is a pack. -/
def explicitCountOK (ps : TemplateParams) (args : Args) : Bool :=
  args.length ≤ ps.length || ps.any (·.isPack)

/-- [temp.arg.explicit]/6: the arguments present are in declaration order
(the first `args.length` parameters are the ones specified). -/
def specifiedParams (ps : TemplateParams) (args : Args) : TemplateParams :=
  ps.take args.length

/-- Whether an explicit argument is valid for its parameter ([temp.arg]/1,
[temp.arg.nontype], [temp.deduct.general]/2): a type parameter takes a type,
a template parameter takes a template, a constant parameter takes a value of
a convertible type. -/
def explicitArgValid (V : Validity) : List TemplateParam → Args → Bool
  | p :: ps', a :: args' =>
    (match p.kind, a.valArg? with
      | .type, none => a.isTypeArg && !a.hasPack && !a.isPack
      | .template, none => match a with | .tmArg _ => true | _ => false
      | .const pty, some (e, aty) =>
        match e.value? with
        | some v => V.convertsValue aty pty v
        | none => !aty.hasPack
      | _, _ => false) && explicitArgValid V ps' args'
  | _, [] => true
  | [], _ => false

/-- The parameters for which no explicit argument is given: those whose
arguments are deduced or obtained from defaults ([temp.arg.explicit]/4). -/
def unspecified (ps : TemplateParams) (args : Args) : List Nat :=
  (List.range ps.length).drop args.length

/-- [temp.arg.explicit]/9: after deduction, the argument sequence for a
template parameter pack at position `i` is the explicitly specified prefix
(the arguments from position `i` on) followed by the arguments deduced for
subsequent positions. -/
def extendPack (_ps : TemplateParams) (args : Args) (i : Nat) (deduced : List Ty) : List Ty :=
  args.drop i ++ deduced

end TemplateParams

/-- Type structure that [temp.param.type] treats as structural for constant
template arguments: arithmetic types, pointers, references, pointers to members. -/
def structuralTy (t : Ty) : Bool :=
  match t with
  | Ty.fund f => f.isArithmetic || f == Fundamental.nullptrT
  | Ty.ptr _ | Ty.ref _ _ | Ty.memptr _ _ => true
  | _ => false

/-- A `Validity` for a given implementation: a constant template argument
converts to an integral parameter type iff its value is representable in that
type ([temp.arg.nontype], [dcl.init.list]/7: narrowing otherwise). Floating
point conversions between the same type are allowed; other conversions are not. -/
def numericValidity (I : Implementation) : Validity :=
  { isStructural := structuralTy
    convertsValue := fun src to v =>
      match src, to with
      | Ty.fund f, Ty.fund g =>
        if f.isIntegral && g.isIntegral then decide (I.representable g v)
        else f == g && f.isFloatingPoint
      | _, _ => false }

namespace Examples

/-- Type widths of `impl`: 8-bit `char` types, 16-bit `short`, 32-bit `int`
and `long`, 64-bit `long long`. -/
def implWidth : Fundamental → Nat
  | .signedChar | .unsignedChar => 8
  | .short | .unsignedShort => 16
  | .longLong | .unsignedLongLong => 64
  | _ => 32

/- An implementation with 32-bit `int` and 8-bit `signed char`. -/
def impl : Implementation :=
  ⟨8, by decide, implWidth, false, false, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, by intro t; cases t <;> rfl⟩

/- The result is `ok` and equals `y`. -/
def isOK {α : Type} [BEq α] (x : Except Invalid α) (y : α) : Bool :=
  match x with
  | Except.ok z => z == y
  | Except.error _ => false

/- The result is the error `e`. -/
def isErr {α : Type} (x : Except Invalid α) (e : Invalid) : Bool :=
  match x with
  | Except.ok _ => false
  | Except.error f => f == e

/- `int`. -/
abbrev int : Ty := Ty.fund .int
/- `void`. -/
abbrev void : Ty := Ty.fund .void
/- `signed char`. -/
abbrev schar : Ty := Ty.fund .signedChar

/- `template<class T> int f(T[5])`. -/
def fT5 (T : Ty) : Ty := Ty.fn int [Ty.arr T (.lit 5)] false (.lit 0)

/- [temp.deduct.general]/11: `f<int>(0)` is valid, `f<void>(0)` has an invalid
array element type. -/
#guard isOK (Ty.subst (numericValidity impl) (fun _ => false) [(0, [int])] (fT5 (.tparam 0))) (Ty.fn int [Ty.arr int (.lit 5)] false (.lit 0))
#guard isErr (Ty.subst (numericValidity impl) (fun _ => false) [(0, [void])] (fT5 (.tparam 0))) Invalid.arrayElementType

/- `template<class T> int f(int T::*)`: `f<int>(0)` creates a pointer to
member of a non-class type. -/
#guard isErr (Ty.subst (numericValidity impl) (fun _ => false) [(0, [int])] (Ty.fn int [Ty.memptr (.tparam 0) int] false (.lit 0))) Invalid.memPtrNonClass

/- `template<class T, T*> int f(int)`: the explicit argument `1` for `T*`
cannot be converted ([temp.deduct.general]/11). -/
#guard !TemplateParams.explicitArgValid (numericValidity impl) [{ kind := .type }, { kind := .const (Ty.ptr (.tparam 0)) }] [int, .valArg (.lit 1) int]

/- [temp.deduct.general]/6 note: `f<int*, float*>(0, 0, 0)` deduces `Types`
as `int*, float*, int`. -/
#guard isOK (Ty.substList (numericValidity impl) (fun i => i == 0) [(0, [Ty.ptr int, Ty.ptr (Ty.fund .float), int])] [Ty.pack (Ty.ref .lvalue (.tparam 0))]) [Ty.ref .lvalue (Ty.ptr int), Ty.ref .lvalue (Ty.ptr (Ty.fund .float)), Ty.ref .lvalue int]

/- [temp.arg.explicit]/6: `f2<char, short, int, long>()` is valid for
`template<class ... Args>`; four arguments for three parameters is not. -/
#guard TemplateParams.explicitCountOK [{ kind := .type, isPack := true }] [int, int, int, int]
#guard !TemplateParams.explicitCountOK [{ kind := .type }, { kind := .type }, { kind := .type }] [int, int, int, int]

/- [temp.deduct.general]/12: assuming `signed char` cannot represent 1000,
the argument 1000 is invalid for `template<signed char>` but 1 is valid. -/
#guard !(numericValidity impl).convertsValue int schar 1000
#guard (numericValidity impl).convertsValue int schar 1

end Examples

end CppStd.Templates.Part05

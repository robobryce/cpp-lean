import CppStd.Core

/-!
# Shared vocabulary of unit utilities-07

This unit covers [logical.operations] through [func.wrap.ref.deduct]: the
logical and bitwise function objects, `identity`, `not_fn`, `bind_front`,
`bind_back`, `bind`, `mem_fn` and the polymorphic function wrappers.

The subclauses reason about C++ *types* (traits such as `decay_t`,
`is_invocable_r_v`, `is_bind_expression_v`) and about *values* (target
objects, `INVOKE`, exceptions). Both are modelled here:

* `LType` is a small universe of the types these subclauses mention
  (fundamental types, pointers, member pointers, function types, references,
  cv-qualified types, and the library templates of this unit). Type traits
  that the draft defines by a syntactic rule are computable functions on it;
  traits whose truth depends on the program (`is_constructible_v`,
  `is_invocable_r_v`, ...) are fields of the structure `Traits`, together with
  the laws the draft places on them.
* `Semantics` supplies an opaque universe of values with `typeOf`, the
  operation `INVOKE` ([func.require]/1–2) and the primitive initializations
  the constructor specifications are phrased with.

Terms owned by [func.def] and [func.require] (target object, bound argument
entity, state entity, call pattern, perfect forwarding / argument forwarding /
simple call wrapper) are not in `CppStd.Core`; minimal local definitions are
given in the section "Call wrappers".
-/

namespace CppStd.Utilities.Part07

/-! ## Qualifier placeholders and call signatures -/

/-- The placeholders \cv{}, \placeholder{ref} and \placeholder{noex} of the
wrapper signatures `R(ArgTypes...) cv ref noexcept(noex)`
([func.wrap.move.general]/1, [func.wrap.copy.general]/1). -/
structure Quals where
  /-- \cv{}: either `const` or empty. -/
  cv : CV := {}
  /-- \placeholder{ref}: `&`, `&&` or empty. -/
  ref : RefQualifier := none
  /-- \placeholder{noex}: `true` or `false`. -/
  noex : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `cv` is either `const` or empty ([func.wrap.move.general]/1). -/
def CV.isConstOrEmpty (c : CV) : Bool := !c.volatile

/-- The constraint of [func.wrap.move.general]/1 on the \cv{} placeholder. -/
def Quals.constOrEmpty (q : Quals) : Bool := CV.isConstOrEmpty q.cv

/-- The \cv{} of a wrapper specialization: either `const` or empty. -/
def frefCVs : List CV := [{}, CV.c]

/-! ## A universe of types -/

/-- A call signature `R(Args...)` ([func.def]/2): a return type followed by
a list of zero or more argument types, over a type universe `T`. -/
structure Sig (T : Type) where
  /-- Return type. -/
  ret : T
  /-- Argument types. -/
  args : List T
  deriving DecidableEq, Repr

/-- Types mentioned by this unit. Fundamental types, pointers, member
pointers, function types, references, arrays and cv-qualified types mirror
`CppStd.CppType`; the remaining constructors name the library templates
whose specializations these subclauses constrain. -/
inductive LType where
  /-- A fundamental type. -/
  | fund (f : Fundamental)
  /-- Pointer to object or function ([dcl.ptr]). -/
  | ptr (pointee : LType)
  /-- Pointer to member `R T::*` ([dcl.mptr]); a member function is a `fun`
  inside. -/
  | memptr (cls : LType) (member : LType)
  /-- Function type `R(Args...) cv ref noexcept(noex)` ([dcl.fct]). -/
  | fun (s : Sig LType) (cv : CV) (ref : RefQualifier) (noex : Bool)
  /-- Reference ([dcl.ref]). -/
  | ref (k : RefKind) (t : LType)
  /-- Array ([dcl.array]). -/
  | array (elem : LType) (bound : Option Nat)
  /-- cv-qualified type; the qualifier is never empty. -/
  | cv (c : CV) (t : LType)
  /-- `reference_wrapper<T>` ([refwrap]). -/
  | refWrap (t : LType)
  /-- `function<R(Args...)>` ([func.wrap.func]). -/
  | function (s : Sig LType)
  /-- `move_only_function<R(Args...) cv ref noexcept(noex)>`
  ([func.wrap.move.class]). -/
  | mof (s : Sig LType) (q : Quals)
  /-- `copyable_function<R(Args...) cv ref noexcept(noex)>`
  ([func.wrap.copy.class]). -/
  | cf (s : Sig LType) (q : Quals)
  /-- `function_ref<R(Args...) cv noexcept(noex)>` ([func.wrap.ref.class]). -/
  | fref (s : Sig LType) (cv : CV) (noex : Bool)
  /-- `std::placeholders::_n` ([func.bind.place]). -/
  | placeholder (n : Nat)
  /-- The unspecified type returned by `bind` ([func.bind.bind]). -/
  | bindExpr (sig : Sig LType)
  /-- `constant_wrapper<c, F>` ([const.wrap.class]). -/
  | constantWrapper (c : Nat) (f : LType)
  /-- `in_place_type_t<T>` ([utility.const]). -/
  | inPlace (t : LType)
  /-- Any other type; the number identifies the declared entity. -/
  | other (id : Nat)
  deriving Repr

/-- A call signature `R(Args...)` ([func.def]/2) over the types of this unit. -/
abbrev Signature := Sig LType

/-! ### Decidable equality of `LType`

`LType` nests `LType` inside `Sig` and `List`, which `deriving` does not
support; the instance is written out as a mutual structural recursion. -/

mutual
  /-- Decidable equality of call signatures. -/
  def decEqSig : (a b : Sig LType) → Decidable (a = b)
    | ⟨r, as⟩, ⟨r', as'⟩ =>
        match decEqLType r r', decEqTypes as as' with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => h₁ (congrArg Sig.ret e))
        | _, isFalse h₂ => isFalse (fun e => h₂ (congrArg Sig.args e))

  /-- Decidable equality of lists of types. -/
  def decEqTypes : (as bs : List LType) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        match decEqLType a b, decEqTypes as bs with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | [], _ :: _ => isFalse (fun e => by injection e)
    | _ :: _, [] => isFalse (fun e => by injection e)

  /-- Decidable equality of types: two types are equal iff they are the same
  constructor applied to equal fields. -/
  def decEqLType : (a b : LType) → Decidable (a = b)
    | .fund f, .fund g => decidable_of_iff (f = g) (by simp)
    | .ptr p, .ptr q =>
        match decEqLType p q with
        | isTrue h => isTrue (by subst h <;> rfl)
        | isFalse h => isFalse (fun e => by injection e with e₁; exact h e₁)
    | .memptr c m, .memptr c' m' =>
        match decEqLType c c', decEqLType m m' with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | .fun s c r n, .fun s' c' r' n' =>
        match decEqSig s s', (inferInstance : Decidable (c = c')), (inferInstance : Decidable (r = r')) with
        | isTrue h₁, isTrue h₂, isTrue h₃ =>
            if h₄ : n = n' then isTrue (by subst h₁ <;> subst h₂ <;> subst h₃ <;> subst h₄ <;> rfl)
            else isFalse (fun e => by injection e with e₁ e₂ e₃ e₄; exact h₄ e₄)
        | isFalse h₁, _, _ => isFalse (fun e => by injection e with e₁ e₂ e₃ e₄; exact h₁ e₁)
        | _, isFalse h₂, _ => isFalse (fun e => by injection e with e₁ e₂ e₃ e₄; exact h₂ e₂)
        | _, _, isFalse h₃ => isFalse (fun e => by injection e with e₁ e₂ e₃ e₄; exact h₃ e₃)
    | .ref k t, .ref k' t' =>
        match (inferInstance : Decidable (k = k')), decEqLType t t' with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | .array e n, .array e' n' =>
        match decEqLType e e', (inferInstance : Decidable (n = n')) with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | .cv c t, .cv c' t' =>
        match (inferInstance : Decidable (c = c')), decEqLType t t' with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | .refWrap t, .refWrap t' =>
        match decEqLType t t' with
        | isTrue h => isTrue (by subst h <;> rfl)
        | isFalse h => isFalse (fun e => by injection e with e₁; exact h e₁)
    | .function s, .function s' =>
        match decEqSig s s' with
        | isTrue h => isTrue (by subst h <;> rfl)
        | isFalse h => isFalse (fun e => by injection e with e₁; exact h e₁)
    | .mof s q, .mof s' q' =>
        match decEqSig s s', (inferInstance : Decidable (q = q')) with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | .cf s q, .cf s' q' =>
        match decEqSig s s', (inferInstance : Decidable (q = q')) with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | .fref s c n, .fref s' c' n' =>
        match decEqSig s s', (inferInstance : Decidable (c = c')) with
        | isTrue h₁, isTrue h₂ =>
            if h₃ : n = n' then isTrue (by subst h₁ <;> subst h₂ <;> subst h₃ <;> rfl)
            else isFalse (fun e => by injection e with e₁ e₂ e₃; exact h₃ e₃)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂ e₃; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂ e₃; exact h₂ e₂)
    | .placeholder n, .placeholder n' => decidable_of_iff (n = n') (by simp)
    | .bindExpr s, .bindExpr s' =>
        match decEqSig s s' with
        | isTrue h => isTrue (by subst h <;> rfl)
        | isFalse h => isFalse (fun e => by injection e with e₁; exact h e₁)
    | .constantWrapper c f, .constantWrapper c' f' =>
        match (inferInstance : Decidable (c = c')), decEqLType f f' with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ <;> subst h₂ <;> rfl)
        | isFalse h₁, _ => isFalse (fun e => by injection e with e₁ e₂; exact h₁ e₁)
        | _, isFalse h₂ => isFalse (fun e => by injection e with e₁ e₂; exact h₂ e₂)
    | .inPlace t, .inPlace t' =>
        match decEqLType t t' with
        | isTrue h => isTrue (by subst h <;> rfl)
        | isFalse h => isFalse (fun e => by injection e with e₁; exact h e₁)
    | .other i, .other i' => decidable_of_iff (i = i') (by simp)
    | .fund _, .ptr _ => isFalse (fun e => nomatch e)
    | .fund _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .fund _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .fund _, .ref _ _ => isFalse (fun e => nomatch e)
    | .fund _, .array _ _ => isFalse (fun e => nomatch e)
    | .fund _, .cv _ _ => isFalse (fun e => nomatch e)
    | .fund _, .refWrap _ => isFalse (fun e => nomatch e)
    | .fund _, .function _ => isFalse (fun e => nomatch e)
    | .fund _, .mof _ _ => isFalse (fun e => nomatch e)
    | .fund _, .cf _ _ => isFalse (fun e => nomatch e)
    | .fund _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .fund _, .placeholder _ => isFalse (fun e => nomatch e)
    | .fund _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .fund _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .fund _, .inPlace _ => isFalse (fun e => nomatch e)
    | .fund _, .other _ => isFalse (fun e => nomatch e)
    | .ptr _, .fund _ => isFalse (fun e => nomatch e)
    | .ptr _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .ref _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .array _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .cv _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .refWrap _ => isFalse (fun e => nomatch e)
    | .ptr _, .function _ => isFalse (fun e => nomatch e)
    | .ptr _, .mof _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .cf _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .placeholder _ => isFalse (fun e => nomatch e)
    | .ptr _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .ptr _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .ptr _, .inPlace _ => isFalse (fun e => nomatch e)
    | .ptr _, .other _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .fund _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .function _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .memptr _ _, .other _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .fund _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .function _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .fun _ _ _ _, .other _ => isFalse (fun e => nomatch e)
    | .ref _ _, .fund _ => isFalse (fun e => nomatch e)
    | .ref _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .ref _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .ref _ _, .function _ => isFalse (fun e => nomatch e)
    | .ref _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .ref _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .ref _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .ref _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .ref _ _, .other _ => isFalse (fun e => nomatch e)
    | .array _ _, .fund _ => isFalse (fun e => nomatch e)
    | .array _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .array _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .array _ _, .function _ => isFalse (fun e => nomatch e)
    | .array _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .array _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .array _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .array _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .array _ _, .other _ => isFalse (fun e => nomatch e)
    | .cv _ _, .fund _ => isFalse (fun e => nomatch e)
    | .cv _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .cv _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .cv _ _, .function _ => isFalse (fun e => nomatch e)
    | .cv _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .cv _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .cv _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .cv _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .cv _ _, .other _ => isFalse (fun e => nomatch e)
    | .refWrap _, .fund _ => isFalse (fun e => nomatch e)
    | .refWrap _, .ptr _ => isFalse (fun e => nomatch e)
    | .refWrap _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .ref _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .array _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .cv _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .function _ => isFalse (fun e => nomatch e)
    | .refWrap _, .mof _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .cf _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .placeholder _ => isFalse (fun e => nomatch e)
    | .refWrap _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .refWrap _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .refWrap _, .inPlace _ => isFalse (fun e => nomatch e)
    | .refWrap _, .other _ => isFalse (fun e => nomatch e)
    | .function _, .fund _ => isFalse (fun e => nomatch e)
    | .function _, .ptr _ => isFalse (fun e => nomatch e)
    | .function _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .function _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .function _, .ref _ _ => isFalse (fun e => nomatch e)
    | .function _, .array _ _ => isFalse (fun e => nomatch e)
    | .function _, .cv _ _ => isFalse (fun e => nomatch e)
    | .function _, .refWrap _ => isFalse (fun e => nomatch e)
    | .function _, .mof _ _ => isFalse (fun e => nomatch e)
    | .function _, .cf _ _ => isFalse (fun e => nomatch e)
    | .function _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .function _, .placeholder _ => isFalse (fun e => nomatch e)
    | .function _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .function _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .function _, .inPlace _ => isFalse (fun e => nomatch e)
    | .function _, .other _ => isFalse (fun e => nomatch e)
    | .mof _ _, .fund _ => isFalse (fun e => nomatch e)
    | .mof _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .mof _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .mof _ _, .function _ => isFalse (fun e => nomatch e)
    | .mof _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .mof _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .mof _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .mof _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .mof _ _, .other _ => isFalse (fun e => nomatch e)
    | .cf _ _, .fund _ => isFalse (fun e => nomatch e)
    | .cf _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .cf _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .cf _ _, .function _ => isFalse (fun e => nomatch e)
    | .cf _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .cf _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .cf _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .cf _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .cf _ _, .other _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .fund _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .function _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .fref _ _ _, .other _ => isFalse (fun e => nomatch e)
    | .placeholder _, .fund _ => isFalse (fun e => nomatch e)
    | .placeholder _, .ptr _ => isFalse (fun e => nomatch e)
    | .placeholder _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .ref _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .array _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .cv _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .refWrap _ => isFalse (fun e => nomatch e)
    | .placeholder _, .function _ => isFalse (fun e => nomatch e)
    | .placeholder _, .mof _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .cf _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .placeholder _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .placeholder _, .inPlace _ => isFalse (fun e => nomatch e)
    | .placeholder _, .other _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .fund _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .ptr _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .ref _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .array _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .cv _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .refWrap _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .function _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .mof _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .cf _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .placeholder _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .inPlace _ => isFalse (fun e => nomatch e)
    | .bindExpr _, .other _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .fund _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .ptr _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .ref _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .array _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .cv _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .refWrap _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .function _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .mof _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .cf _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .placeholder _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .inPlace _ => isFalse (fun e => nomatch e)
    | .constantWrapper _ _, .other _ => isFalse (fun e => nomatch e)
    | .inPlace _, .fund _ => isFalse (fun e => nomatch e)
    | .inPlace _, .ptr _ => isFalse (fun e => nomatch e)
    | .inPlace _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .ref _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .array _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .cv _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .refWrap _ => isFalse (fun e => nomatch e)
    | .inPlace _, .function _ => isFalse (fun e => nomatch e)
    | .inPlace _, .mof _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .cf _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .placeholder _ => isFalse (fun e => nomatch e)
    | .inPlace _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .inPlace _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .inPlace _, .other _ => isFalse (fun e => nomatch e)
    | .other _, .fund _ => isFalse (fun e => nomatch e)
    | .other _, .ptr _ => isFalse (fun e => nomatch e)
    | .other _, .memptr _ _ => isFalse (fun e => nomatch e)
    | .other _, .fun _ _ _ _ => isFalse (fun e => nomatch e)
    | .other _, .ref _ _ => isFalse (fun e => nomatch e)
    | .other _, .array _ _ => isFalse (fun e => nomatch e)
    | .other _, .cv _ _ => isFalse (fun e => nomatch e)
    | .other _, .refWrap _ => isFalse (fun e => nomatch e)
    | .other _, .function _ => isFalse (fun e => nomatch e)
    | .other _, .mof _ _ => isFalse (fun e => nomatch e)
    | .other _, .cf _ _ => isFalse (fun e => nomatch e)
    | .other _, .fref _ _ _ => isFalse (fun e => nomatch e)
    | .other _, .placeholder _ => isFalse (fun e => nomatch e)
    | .other _, .bindExpr _ => isFalse (fun e => nomatch e)
    | .other _, .constantWrapper _ _ => isFalse (fun e => nomatch e)
    | .other _, .inPlace _ => isFalse (fun e => nomatch e)
end

instance : DecidableEq LType := fun a b => decEqLType a b

/-- Decidable equality of signatures over any decidable universe. -/
instance (T : Type) [DecidableEq T] : DecidableEq (Sig T) :=
  fun a b =>
    if h : a.ret = b.ret ∧ a.args = b.args then
      isTrue (by
        cases a; cases b
        have h₁ := h.1; have h₂ := h.2
        subst h₁; subst h₂; rfl)
    else isFalse (fun e => by
      cases a; cases b; injection e with e₁ e₂; exact h ⟨e₁, e₂⟩)

instance : Inhabited LType := ⟨.fund default⟩

namespace LType

mutual
  /-- Embedding of the core type vocabulary. -/
  def ofCppType : CppType → LType
    | .fundamental f => .fund f
    | .pointer q => .ptr (ofQualType q)
    | .reference k q => .ref k (ofQualType q)
    | .array e _ => .array (ofQualType e) none
    | .function r ps _variadic c rf nx => .fun ⟨ofQualType r, ofTypes ps⟩ c rf nx
    | .class_ id => .other id.id
    | .enum id => .other id.id
    | .memberPointer cls m => .memptr (.other cls.id) (ofQualType m)

  /-- Embedding of a possibly cv-qualified core type; qualifiers are dropped. -/
  def ofQualType : QualType → LType
    | .mk _ t => ofCppType t

  def ofTypes : List QualType → List LType
    | [] => []
    | q :: qs => ofQualType q :: ofTypes qs
end

/-- `remove_cv_t` ([meta.unary.prop]). -/
def removeCV : LType → LType
  | cv _ t => removeCV t
  | t => t

/-- `remove_reference_t` ([meta.unary.prop]). -/
def removeReference : LType → LType
  | ref _ t => t
  | t => t

/-- `remove_cvref_t` ([meta.unary.prop]). -/
def removeCVRef (t : LType) : LType := removeCV (removeReference t)

/-- `decay_t` ([meta.unary.prop]): `remove_cvref_t<T>` unless `T` is an array
 or a function type, which decay to pointers. -/
def decay (t : LType) : LType :=
  match removeCVRef t with
  | array e _ => .ptr e
  | f@(.fun ..) => .ptr f
  | t => t

/-- [basic.types.general]/8: an object type is a (non-reference) type that is
neither a function type nor `cv void`. -/
def isObjectType : LType → Bool
  | .fun .. => false
  | .ref .. => false
  | t => !(match t with
    | .fund .void => true
    | .cv _ (.fund .void) => true
    | _ => false)

theorem removeReference_ref (k : RefKind) (t : LType) : removeReference (.ref k t) = t := rfl
theorem removeReference_other (t : LType) (h : ∀ k u, t ≠ .ref k u) : removeReference t = t := by
  cases t <;> simp_all [removeReference]
theorem removeCV_cv (c : CV) (t : LType) : removeCV (.cv c t) = removeCV t := rfl

/-- `is_pointer_v<T>` ([meta.unary.prop]): pointer to object or function. -/
def isPointer : LType → Bool
  | ptr _ => true
  | _ => false

/-- `is_member_pointer_v<T>` ([meta.unary.prop]). -/
def isMemberPointer : LType → Bool
  | memptr _ _ => true
  | _ => false

/-- `is_function_v<T>` ([meta.unary.prop]). -/
def isFunction : LType → Bool
  | .fun _ _ _ _ => true
  | _ => false

/-- `is_rvalue_reference_v<T>` ([meta.unary.prop]). -/
def isRValueReference : LType → Bool
  | ref .rvalue _ => true
  | _ => false

/-- `remove_pointer_t<F0>` where `F0` is a pointer type ([func.wrap.ref.deduct]). -/
def removePointer? : LType → Option LType
  | ptr t => some t
  | _ => none

/-- `T` is a pointer to function. -/
def isFunctionPointer : LType → Bool
  | ptr t => t.isFunction
  | _ => false

/-- The type `T` if `T` is `reference_wrapper<U>` ([refwrap.const]). -/
def referenceWrapperTarget? : LType → Option LType
  | refWrap t => some t
  | _ => none

/-- `T` is a specialization of `reference_wrapper`. -/
def isReferenceWrapper (t : LType) : Bool := t.referenceWrapperTarget?.isSome

/-- The call signature if `T` is a specialization of `function`. -/
def functionSig? : LType → Option Signature
  | function s => some s
  | _ => none

/-- `T` is a specialization of `function`. -/
def isFunctionSpecialization (t : LType) : Bool := t.functionSig?.isSome

/-- Signature and qualifiers if `T` is a specialization of `move_only_function`. -/
def mofQuals? : LType → Option (Signature × Quals)
  | mof s q => some (s, q)
  | _ => none

/-- `T` is a specialization of `move_only_function`. -/
def isMofSpecialization (t : LType) : Bool := t.mofQuals?.isSome

/-- Signature and qualifiers if `T` is a specialization of `copyable_function`. -/
def cfQuals? : LType → Option (Signature × Quals)
  | cf s q => some (s, q)
  | _ => none

/-- `T` is a specialization of `copyable_function`. -/
def isCfSpecialization (t : LType) : Bool := t.cfQuals?.isSome

/-- Signature, \cv{} and \placeholder{noex} if `T` is a specialization of
`function_ref`. -/
def frefQuals? : LType → Option (Signature × CV × Bool)
  | fref s c n => some (s, c, n)
  | _ => none

/-- `T` is a specialization of `function_ref`. -/
def isFrefSpecialization (t : LType) : Bool := t.frefQuals?.isSome

/-- `T` is a specialization of `constant_wrapper`. -/
def isConstantWrapper : LType → Bool
  | .constantWrapper _ _ => true
  | _ => false

/-- `T` is a specialization of `in_place_type_t`. -/
def isInPlace : LType → Bool
  | .inPlace _ => true
  | _ => false

/-- `T` is one of the polymorphic wrapper specializations of [func.wrap]. -/
def isWrapperSpecialization (t : LType) : Bool :=
  t.isFunctionSpecialization || t.isMofSpecialization || t.isCfSpecialization ||
    t.isFrefSpecialization

/-- `T&` or `T&&`. -/
def mkRef (k : RefKind) (t : LType) : LType := .ref k t

/-- `T` qualified with `cv` and `ref`, normalized so that empty qualifiers add
nothing: the types `VT cv ref` and `VT inv-quals` of [func.wrap.move.ctor]/1. -/
def qualify (c : CV) (r : RefQualifier) (t : LType) : LType :=
  let t := if c == {} then t else .cv c t
  match r with
  | none => t
  | some k => .ref k t

/-- Add `const` unless already there. -/
def addConst (t : LType) : LType :=
  let t := t.removeCV
  .cv CV.c t

/-- `cv T&` with `cv` empty. -/
def lvalueRef (t : LType) : LType := .ref .lvalue t

end LType

/-- The placeholder \placeholder{inv-quals} ([func.wrap.move.general]/2,
/[func.wrap.copy.general]/2): `cv&` if \placeholder{ref} is empty, otherwise
`cv ref`. -/
def invQuals (q : Quals) : CV × RefQualifier :=
  if q.ref.isNone then (q.cv, some .lvalue) else (q.cv, q.ref)

theorem invQuals_ref_none {q : Quals} (h : q.ref = none) : invQuals q = (q.cv, some .lvalue) := by
  simp [invQuals, h]

theorem invQuals_ref_some {q : Quals} {r : RefKind} (h : q.ref = some r) :
    invQuals q = (q.cv, some r) := by
  simp [invQuals, h]

/-- The cv-qualifier part of \placeholder{inv-quals} is always the \cv{} of the
signature. -/
theorem invQuals_cv (q : Quals) : (invQuals q).1 = q.cv := by
  simp [invQuals]; split <;> rfl

/-! ## Program-dependent type traits -/

/-- The type traits whose values depend on the program
(`is_constructible_v`, `is_invocable_r_v`, ... are defined in [meta.unary.prop]
and [meta.unary] in terms of overload resolution). They are parameters of
this unit, together with the laws relating them that the draft states. -/
structure Traits where
  /-- `is_constructible_v<T, Args...>`. -/
  isConstructible : LType → List LType → Bool
  /-- `is_move_constructible_v<T>`. -/
  isMoveConstructible : LType → Bool
  /-- `is_copy_constructible_v<T>`. -/
  isCopyConstructible : LType → Bool
  /-- `is_invocable_r_v<R, T, Args...>` for the call signature `R(Args...)`. -/
  isInvocableR : LType → Signature → Bool
  /-- `is_nothrow_invocable_r_v<R, T, Args...>`. -/
  isNothrowInvocableR : LType → Signature → Bool
  /-- `is_convertible_v<From, To>`. -/
  isConvertible : LType → LType → Bool
  /-- `is_destructible_v<T>`. -/
  isDestructible : LType → Bool
  /-- `is_nothrow_move_constructible_v<T>`. -/
  isNothrowMoveConstructible : LType → Bool
  /-- A nothrow-invocable call is invocable ([meta.unary.prop]: `is_nothrow_invocable`
  implies `is_invocable`). -/
  nothrow_invocable {t s} : isNothrowInvocableR t s = true → isInvocableR t s = true
  /-- `is_move_constructible_v<T>` is `is_constructible_v<T, T&&>`. -/
  move_constructible {t} : isMoveConstructible t = isConstructible t [LType.lvalueRef t]

/-- `is_constructible_v<T, Args...>` in the function-pointer model: a type is
constructible from one argument type whose `remove_cvref_t` equals that of
`T`, or from `T&&`. -/
def fnptrConstructible (t : LType) (args : List LType) : Bool :=
  args.length == 1 &&
    ((args[0]!) == LType.mkRef .rvalue t || (args[0]!).removeCVRef == t.removeCV)

/-- `is_(nothrow_)invocable_r_v<R, T, S>` in the function-pointer model: `T`
is a (possibly qualified) pointer to function `R(Args...) cv ref noexcept(n)`
with `R(Args...)` the call signature, and `n` if nothrow is required. -/
def fnptrInvocable (nothrow : Bool) (t : LType) (s : Signature) : Bool :=
  match t.removeCV.removeReference with
  | LType.ptr (.fun s' _ _ n) => s' == s && (n || !nothrow)
  | _ => false

theorem fnptrInvocable_mono {t s} (h : fnptrInvocable true t s = true) : fnptrInvocable false t s = true := by
  simp only [fnptrInvocable] at h ⊢
  split at h <;> simp_all

/-- A minimal model of the program-dependent traits: a (possibly qualified)
pointer to function `R(Args...) cv ref noexcept(n)` is invocable with the call
signature `R(Args...)` and nothrow-invocable iff `n`; every type is
move-constructible; a type is constructible from a single argument type with
the same `remove_cvref_t`; nothing is copy-constructible or convertible. -/
def Traits.fnptrModel : Traits where
  isConstructible := fnptrConstructible
  isMoveConstructible := fun _ => true
  isCopyConstructible := fun _ => false
  isInvocableR := fnptrInvocable false
  isNothrowInvocableR := fnptrInvocable true
  isConvertible := fun _ _ => false
  isDestructible := fun _ => true
  isNothrowMoveConstructible := fun _ => true
  nothrow_invocable := fnptrInvocable_mono
  move_constructible := by
    intro t
    simp [fnptrConstructible, LType.lvalueRef, LType.removeCVRef, LType.removeReference]

/-! ## Values, INVOKE and exceptions -/

/-- The exceptions the specifications of this unit name. -/
inductive Exn where
  /-- `bad_function_call` ([func.wrap.badcall]). -/
  | bad_function_call
  /-- `bad_alloc`. -/
  | bad_alloc
  /-- Any other exception thrown by a user-supplied operation. -/
  | other (id : Nat)
  /-- Termination by an exception escaping a `noexcept` function
  ([except.terminate]). -/
  | terminated
  deriving DecidableEq, Repr, Inhabited

/-- The outcome of an operation that may throw. -/
inductive Result (α : Type) where
  /-- Completed normally with a value. -/
  | ok (a : α)
  /-- Exited via an exception. -/
  | throws (e : Exn)
  deriving Repr

namespace Result

def map (f : α → β) : Result α → Result β
  | ok a => ok (f a)
  | throws e => throws e

/-- The operation completed normally. -/
def isOk : Result α → Bool
  | ok _ => true
  | throws _ => false

theorem isOk_ok (a : α) : (ok a).isOk = true := rfl
theorem isOk_throws {α : Type} (e : Exn) : (@throws α e).isOk = false := rfl

theorem throws_ne_ok (e : Exn) (a : α) : (Result.throws e : Result α) ≠ .ok a := fun h => nomatch h

theorem ok_ne_throws (a : α) (e : Exn) : (Result.ok a : Result α) ≠ .throws e := fun h => nomatch h

theorem map_map (f : β → γ) (g : α → β) (r : Result α) :
    (r.map g).map f = r.map (fun a => f (g a)) := by
  cases r with
  | ok a => rfl
  | throws e => rfl

theorem map_isOk (f : α → β) (r : Result α) : (r.map f).isOk = r.isOk := by
  cases r <;> rfl

theorem map_ok (f : α → β) (a : α) : (ok a).map f = ok (f a) := rfl
theorem map_throws (f : α → β) (e : Exn) : (throws e).map f = throws e := rfl

theorem map_eq_ok_iff (f : α → β) (r : Result α) (b : β) :
    r.map f = .ok b ↔ ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => simp [Result.map_ok, Result.ok.injEq]
  | throws e => simp only [map_throws]; exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

theorem map_eq_throws_iff (f : α → β) (r : Result α) (e : Exn) :
    r.map f = .throws e ↔ r = .throws e := by
  cases r with
  | ok a => simp [Result.map_ok]
  | throws e' => simp only [map_throws, Result.throws.injEq]

/-- Sequencing of two possibly-throwing initializations. -/
def seq (r : Result α) (f : α → Result β) : Result β :=
  match r with
  | .ok a => f a
  | .throws e => .throws e

theorem seq_ok_iff {r : Result α} {f : α → Result β} {b : β} :
    r.seq f = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => simp [Result.seq, Result.ok.injEq]
  | throws e => simp [Result.seq]

theorem seq_throws {r : Result α} {f : α → Result β} {e : Exn}
    (h : r.seq f = .throws e) : r = .throws e ∨ ∃ a, r = .ok a ∧ f a = .throws e := by
  cases r with
  | ok a => exact Or.inr ⟨a, rfl, h⟩
  | throws e' => simp only [Result.seq, Result.throws.injEq] at h; exact Or.inl (h ▸ rfl)

/-- Sequencing of a list of possibly-throwing results. -/
def sequence : List (Result α) → Result (List α)
  | [] => .ok []
  | r :: rs => r.seq (fun a => (Result.sequence rs).map (fun as => a :: as))

theorem sequence_nil : Result.sequence ([] : List (Result α)) = .ok [] := rfl

theorem sequence_cons (r : Result α) (rs : List (Result α)) :
    Result.sequence (r :: rs) = r.seq (fun a => (Result.sequence rs).map (fun as => a :: as)) := rfl

theorem sequence_map_ok (l : List α) (f : α → β) :
    Result.sequence (l.map (fun a => Result.ok (f a))) = .ok (l.map f) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      rw [List.map_cons, sequence_cons, seq_ok_iff, ih]
      refine ⟨_, rfl, ?_⟩; simp [Result.map_ok]

theorem sequence_throws {l : List (Result α)} {e : Exn}
    (h : Result.sequence l = .throws e) : ∃ r ∈ l, r = .throws e := by
  induction l with
  | nil => simp [sequence] at h
  | cons r rs ih =>
      rw [sequence_cons] at h
      rcases Result.seq_throws h with h₁ | ⟨a, h₁, h₂⟩
      · exact ⟨r, List.mem_cons_self, h₁⟩
      · obtain ⟨r', hm, hr⟩ := ih ((Result.map_eq_throws_iff _ _ e).mp h₂)
        exact ⟨r', List.mem_cons_of_mem _ hm, hr⟩

end Result

/-- "May throw `bad_alloc` or any exception thrown by `e`". -/
def MayThrowBadAllocOrOther {α : Type} (r : Result α) (e : Result α) : Prop :=
  ∀ x, r = .throws x → x = .bad_alloc ∨ e = .throws x

/-- The values and primitive operations the specifications are phrased with.
Everything about values that the draft defers to the core language
(`INVOKE`, initialization, copying) is a parameter here. -/
structure Semantics where
  /-- The values of all types in the program. -/
  Val : Type
  /-- The static type of a value. -/
  typeOf : Val → LType
  /-- `INVOKE(f, t1, ..., tN)` ([func.require]/1), with `throws` standing
  for "the call exits with an exception". -/
  invoke : Val → List Val → Result Val
  /-- `INVOKE<R>(f, t1, ..., tN)` ([func.require]/2). -/
  invokeR : LType → Val → List Val → Result Val
  /-- Direct-non-list-initialization of a `decay_t<F>` from `std::forward<F>(f)`
  ([dcl.init], as used by the constructors of the wrappers and binders). -/
  initDecay : Val → Result Val
  /-- The initialized object has type `decay_t<F>`. -/
  initDecay_type {f f'} : initDecay f = .ok f' → typeOf f' = (typeOf f).decay
  /-- Copy-initialization of a target object of type `T` from `v`
  ([class.copy.ctor]). -/
  copy : Val → Result Val
  /-- The copy has the type of the original. -/
  copy_type {v v'} : copy v = .ok v' → typeOf v' = typeOf v
  /-- `f` is a null function pointer value or a null member pointer value. -/
  isNullPtrValue : Val → Bool
  /-- Such a value has pointer type. -/
  isNullPtrValue_type {f} : isNullPtrValue f = true →
    (typeOf f).isPointer || (typeOf f).isMemberPointer
  /-- `f` is an object of a wrapper specialization of [func.wrap] that has no
  target (`!f` is `true`). -/
  isEmptyWrapper : Val → Bool
  /-- Such a value has a wrapper type. -/
  isEmptyWrapper_type {f} : isEmptyWrapper f = true → (typeOf f).removeCVRef.isWrapperSpecialization
  /-- `std::addressof(f)` ([ptr.launder]). -/
  addressOf : Val → Val
  /-- The type of `addressof(f)` is `T*`. -/
  addressOf_type (f : Val) : typeOf (addressOf f) = .ptr (typeOf f)
  /-- Unary `*` on an object pointer. -/
  deref : Val → Val
  /-- `*addressof(f)` designates `f`. -/
  deref_addressOf (f : Val) : deref (addressOf f) = f

/-- Mapping with the identity function is the identity. -/
theorem List.map_id' {α : Type} (l : List α) : l.map (fun x => x) = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- A list of length zero is empty. -/
theorem List.nil_of_length_zero {α : Type} {l : List α} (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a as => simp at h

/-- A degenerate semantics used by examples: values are types themselves
(`Val := LType`), every call returns the `int` type, nothing throws, nothing
is null, copies and initializations are the identity, and `addressof` wraps a
type in a pointer. -/
def Semantics.types : Semantics where
  Val := LType
  typeOf := fun v => v
  invoke := fun _ _ => .ok (.fund .int)
  invokeR := fun _ _ _ => .ok (.fund .int)
  initDecay := fun v => .ok v.decay
  initDecay_type := fun h => by cases h; rfl
  copy := fun v => .ok v
  copy_type := fun h => by cases h; rfl
  isNullPtrValue := fun _ => false
  isNullPtrValue_type := fun h => by simp at h
  isEmptyWrapper := fun _ => false
  isEmptyWrapper_type := fun h => by simp at h
  addressOf := fun v => .ptr v
  addressOf_type := fun v => rfl
  deref := fun v => match v with | .ptr u => u | t => t
  deref_addressOf := fun v => by simp

/-! ## Call wrappers -/

/-- A target object ([func.def]/5): a callable object (or an object
representing one) held by a call wrapper, with its type. -/
structure Target (S : Semantics) where
  /-- The value of the target object. -/
  val : S.Val
  /-- Its type. -/
  ty : LType
  /-- `ty` is the type of `val`. -/
  typed : S.typeOf val = ty

/-- A call wrapper holds a target object or not; `none` is "has no target". -/
abbrev WrapperState (S : Semantics) := Option S.Val

/-- The state entities of a call wrapper with one target object. -/
abbrev StateEntity (S : Semantics) := S.Val

namespace WrapperState

variable (S : Semantics)

/-- `*this` has a target. -/
def hasTarget : WrapperState S → Bool
  | some _ => true
  | none => false

/-- The target object, if any. -/
def target? : WrapperState S → Option (Target S)
  | none => none
  | some v => some ⟨v, S.typeOf v, rfl⟩

theorem target?_isSome (s : WrapperState S) : (s.target? S).isSome = s.hasTarget := by
  cases s <;> rfl

theorem hasTarget_iff (s : WrapperState S) : s.hasTarget = true ↔ ∃ v, s = some v := by
  cases s <;> simp [hasTarget]

/-- The constructors `function() noexcept` and `function(nullptr_t) noexcept`
([func.wrap.func.con]/1–2) and their analogues: `*this` has no target. -/
def ofNothing : WrapperState S := none

theorem ofNothing_hasTarget : (ofNothing S).hasTarget = false := rfl

/-- The copy constructor's effect on the abstract state: no target if `f` has
none; otherwise a copy of `f`'s target object. -/
def copyFrom (f : WrapperState S) : Result (WrapperState S) :=
  match f with
  | none => .ok none
  | some v => (S.copy v).map some

theorem copyFrom_none : copyFrom S none = .ok none := rfl

theorem copyFrom_throws (f : WrapperState S) (e : Exn) :
    copyFrom S f = .throws e ↔ ∃ v, f = some v ∧ S.copy v = .throws e := by
  cases f with
  | none => simp [copyFrom]
  | some v =>
    simp only [copyFrom]
    cases h : S.copy v <;> simp [h, Result.map]

/-- The copy constructor gives a target iff `f` has one ([func.wrap.func.con]/3). -/
theorem copyFrom_ok_hasTarget (f : WrapperState S) {s'} (h : copyFrom S f = .ok s') :
    s'.hasTarget = f.hasTarget := by
  cases f with
  | none => simp [copyFrom] at h; subst h; rfl
  | some v =>
    simp only [copyFrom] at h
    cases h' : S.copy v with
    | ok v'' => rw [h', Result.map_ok] at h; simp only [Result.ok.injEq] at h; subst h; rfl
    | throws e => rw [h', Result.map_throws] at h; simp at h

theorem copyFrom_ok_type (f : WrapperState S) {s'} (h : copyFrom S f = .ok s') {v v' : S.Val}
    (hv : f = some v) (hv' : s' = some v') : S.typeOf v' = S.typeOf v := by
  subst hv; subst hv'
  simp only [copyFrom] at h
  cases h' : S.copy v with
  | ok v'' =>
    rw [h', Result.map_ok] at h
    simp only [Result.ok.injEq, Option.some.injEq] at h
    cases h
    exact S.copy_type h'
  | throws e => rw [h', Result.map_throws] at h; simp at h

/-- The move constructor's effect: `*this` receives the target `f` had; `f`
is left in a valid state with an unspecified value ([func.wrap.func.con]/5). -/
def moveFrom (f : WrapperState S) : WrapperState S × WrapperState S := (f, none)

/-- Postcondition of a move constructor: the new object's target equals the
old one's, and the source is in a valid state (every state is valid here),
with unspecified value. -/
def MovePost (f this _f' : WrapperState S) : Prop := this = f

theorem moveFrom_post (f : WrapperState S) : MovePost S f (moveFrom S f).1 (moveFrom S f).2 := rfl

theorem moveFrom_hasTarget (f : WrapperState S) : (moveFrom S f).1.hasTarget = f.hasTarget := rfl

/-- `swap`: interchanges the target objects ([func.wrap.func.mod]/1). -/
def swap (a b : WrapperState S) : WrapperState S × WrapperState S := (b, a)

theorem swap_swap (a b : WrapperState S) :
    (swap S (swap S a b).1 (swap S a b).2) = (a, b) := rfl

theorem swap_symm (a b : WrapperState S) : swap S a b = ((swap S b a).2, (swap S b a).1) := rfl

theorem swap_hasTarget (a b : WrapperState S) :
    (swap S a b).1.hasTarget = b.hasTarget ∧ (swap S a b).2.hasTarget = a.hasTarget := ⟨rfl, rfl⟩

theorem swap_target (a b : WrapperState S) : (swap S a b).1 = b := rfl

/-- Assignment from a null pointer constant: destroys the target and leaves
`*this` with no target ([func.wrap.func.con]/10). -/
def assignNullptr (_ : WrapperState S) : WrapperState S := none

theorem assignNullptr_hasTarget (s : WrapperState S) : (assignNullptr S s).hasTarget = false := rfl

/-- Assignment whose effect is "as if by `X(f).swap(*this)`": the state of
`*this` afterwards is the state of the temporary. -/
def assignBySwap (t : WrapperState S) (s : WrapperState S) : WrapperState S :=
  (swap S s t).1

theorem assignBySwap_eq (t s : WrapperState S) : assignBySwap S t s = t := rfl

/-- Copy assignment "as if by `X(f).swap(*this)`". -/
def assignCopy (f s : WrapperState S) : Result (WrapperState S) :=
  (copyFrom S f).map (fun t => assignBySwap S t s)

theorem assignCopy_eq (f s : WrapperState S) : assignCopy S f s = copyFrom S f := by
  simp only [assignCopy]
  cases copyFrom S f <;> rfl

/-- `explicit operator bool() const`: `true` iff `*this` has a target. -/
def toBool (s : WrapperState S) : Bool := s.hasTarget

/-- `target_type()` ([func.wrap.func.targ]/1): `typeid(T)` of the target's
type, `typeid(void)` if there is no target. -/
def targetType (s : WrapperState S) : LType :=
  match s with
  | none => .fund .void
  | some v => S.typeOf v

theorem targetType_some (v : S.Val) : targetType S (some v) = S.typeOf v := rfl
theorem targetType_none : targetType S none = .fund .void := rfl

/-- `target<T>()` ([func.wrap.func.targ]/2): the stored target if its type is
`T`, otherwise a null pointer. -/
def target (T : LType) (s : WrapperState S) : Option S.Val :=
  match s with
  | some v => if S.typeOf v = T then some v else none
  | none => none

theorem target_isSome (T : LType) (s : WrapperState S) :
    (target S T s).isSome = true ↔ s.hasTarget = true ∧ targetType S s = T := by
  cases s with
  | none => simp [target, hasTarget, targetType]
  | some v => simp [target, hasTarget, targetType]

theorem target_none (T : LType) : target S T none = none := rfl

/-- `INVOKE<R>(f, args...)` on a target, without the empty check. -/
def callTarget (R : LType) (v : S.Val) (args : List S.Val) : Result S.Val :=
  S.invokeR R v args

/-- Invocation `R operator()(ArgTypes... args) const` of `function`
([func.wrap.func.inv]/1–2): throws `bad_function_call` if `!*this`. -/
def call (R : LType) (s : WrapperState S) (args : List S.Val) : Result S.Val :=
  match s with
  | none => .throws .bad_function_call
  | some v => callTarget S R v args

theorem call_none (R : LType) (args : List S.Val) :
    call S R none args = .throws .bad_function_call := rfl

theorem call_some (R : LType) (v : S.Val) (args : List S.Val) :
    call S R (some v) args = S.invokeR R v args := rfl

/-- [func.wrap.func.inv]/2: `bad_function_call` is thrown if `*this` has no
target. -/
theorem call_no_target_throws (R : LType) {s : WrapperState S} (h : s.hasTarget = false)
    (args : List S.Val) : call S R s args = .throws .bad_function_call := by
  cases s with
  | none => rfl
  | some v => simp [hasTarget] at h

/-- Conversely, if `bad_function_call` is thrown either `*this` has no target
or the target object threw it. -/
theorem call_throws_bad_function_call (R : LType) (s : WrapperState S) (args : List S.Val)
    (h : call S R s args = .throws .bad_function_call) :
    s.hasTarget = false ∨ ∃ v, s = some v ∧ S.invokeR R v args = .throws .bad_function_call := by
  cases s with
  | none => exact Or.inl rfl
  | some v => exact Or.inr ⟨v, rfl, h⟩

/-- Any exception other than `bad_function_call` comes from the target. -/
theorem call_throws_other (R : LType) (s : WrapperState S) (args : List S.Val) {e : Exn}
    (h : call S R s args = .throws e) (hne : e ≠ .bad_function_call) :
    ∃ v, s = some v ∧ S.invokeR R v args = .throws e := by
  cases s with
  | none => simp only [call, Result.throws.injEq] at h; exact absurd h.symm hne
  | some v => exact ⟨v, rfl, h⟩

/-- Destructor ([func.wrap.func.con]/12): the target destroyed, if any. -/
def destroyedTarget (s : WrapperState S) : Option S.Val := s

theorem destroyedTarget_isSome (s : WrapperState S) :
    (destroyedTarget S s).isSome = s.hasTarget := by
  cases s <;> rfl

/-- The destructor's effect: if `*this != nullptr` (it has a target), the
target is destroyed. -/
def DestructorPost (s : WrapperState S) (d : Option S.Val) : Prop :=
  d.isSome = s.hasTarget

theorem destructor_post (s : WrapperState S) : DestructorPost S s (destroyedTarget S s) :=
  destroyedTarget_isSome S s

/-- The `F&&` constructor shared by the wrappers ([func.wrap.func.con]/6–10,
[func.wrap.move.ctor]/3–7, [func.wrap.copy.ctor]/3–7): `*this` has no target if
`f` is a null pointer value or an empty wrapper of one of the kinds in
`kinds`; otherwise it has a target of type `decay_t<F>` initialized from `f`. -/
def ctorF (kinds : LType → Bool) (f : S.Val) : Result (WrapperState S) :=
  if S.isNullPtrValue f || (S.isEmptyWrapper f && kinds (S.typeOf f).removeCVRef) then .ok none
  else (S.initDecay f).map some

theorem ctorF_null (kinds : LType → Bool) {f : S.Val} (h : S.isNullPtrValue f = true) :
    ctorF S kinds f = .ok none := by
  simp [ctorF, h]

theorem ctorF_emptyWrapper (kinds : LType → Bool) {f : S.Val}
    (h : S.isEmptyWrapper f = true) (hk : kinds (S.typeOf f).removeCVRef = true) :
    ctorF S kinds f = .ok none := by
  simp [ctorF, h, hk]

theorem ctorF_other (kinds : LType → Bool) (f : S.Val)
    (h₁ : S.isNullPtrValue f = false)
    (h₂ : S.isEmptyWrapper f = false ∨ kinds (S.typeOf f).removeCVRef = false) :
    ctorF S kinds f = (S.initDecay f).map some := by
  unfold ctorF
  split <;> rename_i hcond
  · exfalso
    simp only [h₁, Bool.false_or] at hcond
    cases h₂ with
    | inl h => simp [h] at hcond
    | inr h => simp [h] at hcond
  · rfl

/-- Nothing is thrown when the initialization of the target does not throw. -/
theorem ctorF_nothrow (kinds : LType → Bool) (f : S.Val)
    (h₁ : S.isNullPtrValue f = false)
    (h₂ : S.isEmptyWrapper f = false ∨ kinds (S.typeOf f).removeCVRef = false)
    {v : S.Val} (hi : S.initDecay f = .ok v) : ∃ s, ctorF S kinds f = .ok s := by
  rw [ctorF_other S kinds f h₁ h₂, hi]
  exact ⟨some v, rfl⟩

/-- If the `F&&` constructor produced a target, `f` was neither a null pointer
value nor an empty wrapper and the target is the initialized object. -/
theorem ctorF_eq_map (kinds : LType → Bool) (f : S.Val) {v : S.Val}
    (h : ctorF S kinds f = .ok (some v)) : ctorF S kinds f = (S.initDecay f).map some := by
  cases h0 : S.isNullPtrValue f with
  | true => rw [ctorF_null S kinds h0] at h; simp at h
  | false =>
    cases h1 : S.isEmptyWrapper f with
    | true =>
      cases hk : kinds (S.typeOf f).removeCVRef with
      | true => rw [ctorF_emptyWrapper S kinds h1 hk] at h; simp at h
      | false => rw [ctorF_other S kinds f h0 (Or.inr hk)]
    | false => rw [ctorF_other S kinds f h0 (Or.inl h1)]

/-- A target produced by the `F&&` constructor has type `decay_t<F>`. -/
theorem ctorF_ok_type (kinds : LType → Bool) (f : S.Val) {s : WrapperState S}
    (h : ctorF S kinds f = .ok s) {v : S.Val} (hs : s = some v) :
    S.typeOf v = (S.typeOf f).decay := by
  subst hs
  rw [ctorF_eq_map S kinds f h] at h
  cases h' : S.initDecay f with
  | ok v' =>
    rw [h', Result.map_ok] at h
    simp only [Result.ok.injEq, Option.some.injEq] at h
    rw [← h]
    exact S.initDecay_type h'
  | throws e => rw [h', Result.map_throws] at h; simp at h

/-- If the initialization of the target does not throw, the `F&&` constructor
does not throw; the "may throw `bad_alloc`" permission of the draft is not
exercised in that case. -/
theorem ctorF_nothrow' (kinds : LType → Bool) (f : S.Val)
    (h₁ : S.isNullPtrValue f = false)
    (h₂ : S.isEmptyWrapper f = false ∨ kinds (S.typeOf f).removeCVRef = false)
    (hi : (S.initDecay f).isOk = true) : (ctorF S kinds f).isOk = true := by
  rw [ctorF_other S kinds f h₁ h₂]
  cases h : S.initDecay f with
  | ok v => rfl
  | throws e => rw [h, Result.isOk_throws] at hi; exact Bool.noConfusion hi

/-- Auxiliary version of `ctorF_throws` with the initialization's outcome
known to be exceptional. -/
theorem ctorF_throws' (kinds : LType → Bool) (f : S.Val) {e : Exn}
    (h : ctorF S kinds f = .throws e) {e' : Exn} (h' : S.initDecay f = .throws e') :
    e' = e := by
  cases h0 : S.isNullPtrValue f with
  | true => rw [ctorF_null S kinds h0] at h; simp at h
  | false =>
    cases h1 : S.isEmptyWrapper f with
    | true =>
      cases hk : kinds (S.typeOf f).removeCVRef with
      | true => rw [ctorF_emptyWrapper S kinds h1 hk] at h; simp at h
      | false =>
        rw [ctorF_other S kinds f h0 (Or.inr hk), h', Result.map_throws] at h
        simp only [Result.throws.injEq] at h
        exact h
    | false =>
      rw [ctorF_other S kinds f h0 (Or.inl h1), h', Result.map_throws] at h
      simp only [Result.throws.injEq] at h
      exact h

/-- Any exception of the `F&&` constructor comes from the initialization of
the target object ([func.wrap.func.con]/9, [func.wrap.move.ctor]/6,
[func.wrap.copy.ctor]/6). -/
theorem ctorF_throws (kinds : LType → Bool) (f : S.Val) {e : Exn}
    (h : ctorF S kinds f = .throws e) : S.initDecay f = .throws e := by
  cases h' : S.initDecay f with
  | ok v' =>
    cases h0 : S.isNullPtrValue f with
    | true => rw [ctorF_null S kinds h0] at h; simp at h
    | false =>
      cases h1 : S.isEmptyWrapper f with
      | true =>
        cases hk : kinds (S.typeOf f).removeCVRef with
        | true => rw [ctorF_emptyWrapper S kinds h1 hk] at h; simp at h
        | false =>
          rw [ctorF_other S kinds f h0 (Or.inr hk), h', Result.map_ok] at h
          simp at h
      | false =>
        rw [ctorF_other S kinds f h0 (Or.inl h1), h', Result.map_ok] at h
        simp at h
  | throws e' =>
    have h'' := ctorF_throws' S kinds f h h'
    rw [← h'']

end WrapperState

end CppStd.Utilities.Part07

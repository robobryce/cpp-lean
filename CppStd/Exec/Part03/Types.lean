import CppStd.Core

/-!
# A minimal model of C++ types for the execution library

This unit formalizes parts of clause 20 (execution library). The draft's
specifications are phrased over C++ *types* (`set_value_t(int, float)`,
`variant<monostate, tuple<set_stopped_t>, ...>`) and over *values* of those
types (the arguments of a completion operation). Neither is part of
`CppStd.Core`, so this file introduces a small local universe of types, `Ty`,
and a family of values, `Val`. Only what this unit needs is modelled; every
other type is an abstract `Ty.atom`.
-/

namespace CppStd.Exec.Part03

/-! ## Completion tags -/

/-- The completion function tags of [exec.async.ops]/2: `set_value_t`,
`set_error_t` and `set_stopped_t`. -/
inductive CompletionTag where
  | setValue
  | setError
  | setStopped
  deriving Repr, DecidableEq, Inhabited, Ord

namespace CompletionTag

/-- The number of arguments a completion with this tag takes in a signature
of the form `Tag(Args...)`: any pack for `set_value_t`, exactly one type for
`set_error_t`, none for `set_stopped_t` ([exec.cmplsig]/5). -/
def validArity : CompletionTag → List Ty → Bool
  | setValue, _ => true
  | setError, as => as.length = 1
  | setStopped, as => as.isEmpty

end CompletionTag

/-! ## The type universe -/

/-- `std::error_code`: identified by its value ([syserr.errcode]). -/
abbrev ErrorCode := Nat

/-- A C++ type as far as this unit needs to name one. Packs of types (the
`Ts...` of `tuple<Ts...>`) are encoded as a `Ty` ending in `packNil`; use
`Ty.pack` to build one from a list. -/
inductive Ty where
  /-- `int`. -/
  | int
  /-- `float`. -/
  | float
  /-- `bool`. -/
  | bool
  /-- `void` (not an object type). -/
  | void
  /-- Any other type (class type, template specialization, ...) named by a string. -/
  | atom (name : String)
  /-- `std::exception_ptr` ([propagation.excep]). -/
  | exceptionPtr
  /-- `std::error_code` ([syserr.errcode]). -/
  | errorCode
  /-- `std::system_error` constructed from an `error_code` ([syserr.syserr]). -/
  | systemError (code : ErrorCode)
  /-- `std::monostate` ([variant.monostate]). -/
  | monostate
  /-- The exposition-only class `empty-variant` ([exec.snd.general]). -/
  | emptyVariant
  /-- The empty pack of types. -/
  | packNil
  /-- The pack `t` followed by the pack `rest`. -/
  | packCons (t : Ty) (rest : Ty)
  /-- `std::tuple<Ts...>` where `xs` is a pack ([tuple.tuple]). -/
  | tuple (xs : Ty)
  /-- `std::variant<Ts...>` where `xs` is a pack ([variant.variant]). -/
  | variant (xs : Ty)
  /-- `std::optional<T>` ([optional.optional]). -/
  | optional (t : Ty)
  /-- An lvalue or rvalue reference type `T&` / `T&&` ([dcl.ref]). -/
  | ref (t : Ty)
  /-- A completion tag type `set_value_t`, `set_error_t`, `set_stopped_t`. -/
  | completionTag (t : CompletionTag)
  deriving Repr, DecidableEq, Inhabited

/-- The type `set_value_t` etc., as a `Ty`. -/
def CompletionTag.toTy : CompletionTag → Ty
  | setValue => .completionTag .setValue
  | setError => .completionTag .setError
  | setStopped => .completionTag .setStopped

instance : Coe CompletionTag Ty := ⟨CompletionTag.toTy⟩

/-- A completion signature `Tag(Args...)`: a function type whose return type
is a completion tag ([exec.async.ops]/2, [exec.cmplsig]/5). -/
structure CompletionSignature where
  tag : CompletionTag
  args : List Ty
  deriving Repr, DecidableEq, Inhabited

/-- A function type `R(Args...)` as the draft's `completion-signature`
concept sees it ([exec.cmplsig]/3, /5). -/
structure FnType where
  ret : Ty
  params : List Ty
  deriving Repr, DecidableEq, Inhabited

/-- The completion signature named by a function type, if its return type is a
completion tag. -/
def FnType.toCompletionSignature? : FnType → Option CompletionSignature
  | ⟨Ty.completionTag t, params⟩ => some ⟨t, params⟩
  | _ => none

/-- The function type of a completion signature. -/
def CompletionSignature.toFnType (s : CompletionSignature) : FnType :=
  ⟨.completionTag s.tag, s.args⟩

namespace Ty

/-- The pack corresponding to a list of types. -/
def pack : List Ty → Ty
  | [] => .packNil
  | t :: ts => .packCons t (pack ts)

/-- The list of types of a pack. A non-pack type is treated as a singleton. -/
def packToList : Ty → List Ty
  | .packNil => []
  | .packCons t rest => t :: packToList rest
  | t => [t]

@[simp] theorem packToList_pack (l : List Ty) : packToList (pack l) = l := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [pack, packToList, ih]

/-- `tuple<Ts...>` built from a list. -/
def tupleOf (l : List Ty) : Ty := .tuple (pack l)

/-- `variant<Ts...>` built from a list. -/
def variantOf (l : List Ty) : Ty := .variant (pack l)

/-- The alternatives of a `variant<Ts...>` type. -/
def variantAlternatives? : Ty → Option (List Ty)
  | .variant xs => some (packToList xs)
  | _ => none

/-- `decay_t<T>` ([meta.unary.prop]): strips a reference. (There are no
references to references, so one level suffices.) -/
def decay : Ty → Ty
  | ref t => t
  | t => t

@[simp] theorem decay_ref (t : Ty) : decay (.ref t) = t := rfl

@[simp] theorem decay_tuple (xs : Ty) : decay (.tuple xs) = .tuple xs := rfl

/-- [basic.types.general]/8: an object type is not a function, reference or
(cv) `void` type. Every type in this universe is an object type except `void`,
reference types and the pack markers (which are not types). -/
def isObject : Ty → Bool
  | void => false
  | ref _ => false
  | packNil => false
  | packCons _ _ => false
  | _ => true

/-- A reference type. -/
def isReference : Ty → Bool
  | ref _ => true
  | _ => false

/-- `remove_reference_t<T>`. -/
def removeReference : Ty → Ty
  | ref t => t
  | t => t

@[simp] theorem decay_eq_self_of_not_reference {t : Ty} (h : ¬ t.isReference) : decay t = t := by
  cases t with
  | ref _ => exact absurd rfl h
  | _ => rfl

/-- Map a function over the types of a pack. -/
def packMap (f : Ty → Ty) : Ty → Ty
  | .packNil => .packNil
  | .packCons t rest => .packCons (f t) (packMap f rest)
  | t => f t

@[simp] theorem packMap_pack (f : Ty → Ty) (l : List Ty) : packMap f (pack l) = pack (l.map f) := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    show packCons (f t) (packMap f (pack rest)) = pack (f t :: rest.map f)
    simp [pack, ih]

@[simp] theorem packToList_packMap (f : Ty → Ty) (l : List Ty) :
    (packMap f (.pack l)).packToList = l.map f := by
  rw [packMap_pack, packToList_pack]

end Ty

/-! ## Values -/


mutual
  /-- The values of a `Ty`. Reference types denote the values of their
  referent; `void` and `empty-variant` have no values; a `variant<Ts...>` value
  is a value of one of its alternatives. -/
  inductive Val : Ty → Type where
    | intVal (n : Int) : Val .int
    | floatVal (f : Float) : Val .float
    | boolVal (b : Bool) : Val .bool
    | atomVal {n : String} : Val (.atom n)
    | exceptionPtrVal (e : Exception) : Val .exceptionPtr
    | errorCodeVal (c : ErrorCode) : Val .errorCode
    | systemErrorVal (c : ErrorCode) : Val (.systemError c)
    | monostateVal : Val .monostate
    | tupleVal {xs : Ty} (vs : ArgList xs) : Val (.tuple xs)
    | variantVal {xs : Ty} (x : {x : Ty // x ∈ xs.packToList}) (v : Val x.1) : Val (.variant xs)
    | optionalVal {t : Ty} (v : OptVal t) : Val (.optional t)
    | refVal {t : Ty} (v : Val t) : Val (.ref t)
    | tagVal (t : CompletionTag) : Val (.completionTag t)
  /-- A list of values whose types are given positionally by a pack: the
  value of `tuple<a, b>` is an `ArgList (pack [a, b])`. -/
  inductive ArgList : Ty → Type where
    | nil : ArgList .packNil
    | cons (v : Val t) (rest : ArgList ts) : ArgList (.packCons t ts)
  /-- The engaged/disengaged state of an `optional<T>`: `none` is a
  disengaged optional, `some v` an engaged one ([optional.optional]). -/
  inductive OptVal : Ty → Type where
    | none {t : Ty} : OptVal t
    | some {t : Ty} (v : Val t) : OptVal t
  /-- An exception object of some type, as captured by `std::exception_ptr`
  ([propagation.excep]). -/
  inductive Exception where
    /-- An exception object of type `t` holding `v`. -/
    | mk (t : Ty) (v : Val t)
end

instance (t : Ty) : Inhabited (Val (.optional t)) := ⟨.optionalVal .none⟩
instance : Inhabited (Val .monostate) := ⟨.monostateVal⟩
instance : Inhabited Exception := ⟨⟨.atom "e", Val.atomVal⟩⟩

namespace Val

/-- Decay at the level of values: a reference to `t` and `t` itself have the
same values ([dcl.ref]: a reference denotes the object). -/
def decayVal : (t : Ty) → Val t → Val (Ty.decay t)
  | _, refVal w => w
  | _, intVal n => intVal n
  | _, floatVal f => floatVal f
  | _, boolVal b => boolVal b
  | _, atomVal => atomVal
  | _, exceptionPtrVal e => exceptionPtrVal e
  | _, errorCodeVal c => errorCodeVal c
  | _, systemErrorVal c => systemErrorVal c
  | _, monostateVal => monostateVal
  | _, tupleVal vs => tupleVal vs
  | _, variantVal x v => variantVal x v
  | _, optionalVal v => optionalVal v
  | _, tagVal t => tagVal t

/-- `decay_t` applied to every argument. -/
def decayArgs {ts : Ty} : ArgList ts → ArgList (ts.packMap Ty.decay)
  | .nil => .nil
  | .cons v rest => .cons (decayVal _ v) (decayArgs rest)

/-- The `variant` value holding `v` in its alternative `x`, which must be one
of the alternatives ([variant.variant]). -/
def ofMembership {x : Ty} {xs : Ty} (h : x ∈ xs.packToList) (v : Val x) : Val (.variant xs) :=
  .variantVal ⟨x, h⟩ v

end Val

/-- The pack `decayed-tuple<Ts...>` ([exec.snd.general]): `tuple<decay_t<Ts>...>`. -/
def decayedTuple (ts : List Ty) : Ty := .tuple (.pack (ts.map Ty.decay))

/-- The pack `as-tuple<Tag(Args...)>` of [exec.spawn.future]/6:
`decayed-tuple<Tag, Args...>`. -/
def asTuple (s : CompletionSignature) : Ty := decayedTuple (s.tag.toTy :: s.args)

/-- Remove duplicate types from a pack (as `variant` does with duplicate
alternatives). -/
def dedup : List Ty → List Ty
  | [] => []
  | x :: rest => x :: (dedup rest).filter (· ≠ x)

theorem mem_dedup : ∀ {xs : List Ty} {x : Ty}, x ∈ dedup xs ↔ x ∈ xs := by
  intro xs
  induction xs with
  | nil => intro x; simp [dedup]
  | cons y rest ih =>
    intro x
    simp only [dedup, List.mem_cons, List.mem_filter, ih]
    constructor
    · rintro (rfl | ⟨h, hne⟩)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · by_cases hc : x = y
        · exact Or.inl hc
        · exact Or.inr ⟨h, by simp [hc]⟩

theorem dedup_nodup (xs : List Ty) : (dedup xs).Pairwise (· ≠ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons y rest ih =>
    change List.Nodup (y :: (dedup rest).filter (· ≠ y))
    rw [List.nodup_cons]
    refine ⟨fun h => by have h2 := (List.mem_filter.mp h).2; simp at h2, ?_⟩
    have ih' : List.Nodup (dedup rest) := ih
    exact List.Nodup.sublist (@List.filter_sublist Ty (fun x => x ≠ y) (dedup rest)) ih'

/-- A `variant` value for the alternative at a known position of the
alternative list ([variant.variant]). -/
def Val.variantAt {xs : List Ty} (i : Nat) (h : i < xs.length) (v : Val xs[i]) :
    Val (Ty.variantOf xs) := by
  show Val (.variant (Ty.pack xs))
  exact Val.ofMembership (by rw [Ty.packToList_pack]; exact List.mem_of_getElem rfl) v

end CppStd.Exec.Part03

import CppStd.Utilities.Part08.Search

/-!
# [unord.hash] Class template `hash`
-/

namespace CppStd.Utilities.Part08

/-- [unord.hash]/2: "Each specialization of `hash` is either enabled or
disabled". -/
inductive HashStatus where
  | enabled | disabled
  deriving Repr, DecidableEq

/-- [unord.hash]/2: the types for which every header declaring `hash`
provides an enabled specialization: `nullptr_t` and all cv-unqualified
arithmetic, enumeration, and pointer types. -/
def hashEnabledByHeader : QualType → Bool
  | .mk cv t =>
    !cv.const && !cv.volatile &&
      (t.isNullptrT || t.isArithmetic || t.isEnum || t.isPointer)

/-- [unord.hash]/2–3: who provides the specialization `hash<Key>` that is
used. -/
inductive HashProvider where
  /-- Neither the library nor the user provides an explicit or partial
  specialization: the primary template. -/
  | nobody
  /-- The library provides an explicit or partial specialization;
  `notedDisabled` records an "except as noted otherwise" for enablement and
  `notedMayThrow` one for `noexcept` ([unord.hash]/3). -/
  | library (notedDisabled : Bool) (notedMayThrow : Bool)
  /-- A program-defined specialization; its status is whatever the program
  makes it. -/
  | program (status : HashStatus)
  deriving Repr, DecidableEq

/-- [unord.hash]/2 (last sentence), /3: the status of `hash<Key>` by
provider. -/
def HashProvider.status : HashProvider → HashStatus
  | .nobody => .disabled
  | .library notedDisabled _ => if notedDisabled then .disabled else .enabled
  | .program s => s

/-- [unord.hash]/3: member functions of a library-provided specialization are
`noexcept` "except as noted otherwise". `none`: the draft does not say. -/
def HashProvider.membersNoexcept : HashProvider → Option Bool
  | .library _ notedMayThrow => some !notedMayThrow
  | _ => none

/-- [unord.hash]/2: the provider of `hash<Key>` for the types every header
must cover is the library, with nothing noted otherwise. -/
def headerProvider (key : QualType) (userProvided : Option HashStatus) : HashProvider :=
  if hashEnabledByHeader key then .library false false
  else match userProvided with
    | some s => .program s
    | none => .nobody

/-- [unord.hash]/2: `hash<int>`, `hash<double>`, `hash<T*>`, `hash<nullptr_t>`,
`hash<E>` are enabled. -/
example : [(Fundamental.int : CppType), Fundamental.double, Fundamental.nullptrT,
    .pointer (.mk .c (Fundamental.char : CppType)), .enum ⟨0⟩, Fundamental.bool].all
    (fun t => (headerProvider (.unqual t) none).status == .enabled) = true := by decide

/-- [unord.hash]/2: `hash<const int>` and `hash<S>` for a class without a
specialization are disabled. -/
example : (headerProvider (.mk .c (Fundamental.int : CppType)) none).status = .disabled ∧
    (headerProvider (.unqual (.class_ ⟨3⟩)) none).status = .disabled := by decide

/-- [unord.hash]/4: the observable properties of a specialization `H` of
`hash`: the five type-trait values and whether `H` is a function object type
([function.objects]). -/
structure HashTraits where
  isDefaultConstructible : Bool
  isCopyConstructible : Bool
  isMoveConstructible : Bool
  isCopyAssignable : Bool
  isMoveAssignable : Bool
  isFunctionObjectType : Bool
  deriving Repr, DecidableEq

/-- [unord.hash]/4: what holds of a disabled specialization. -/
def HashTraits.Disabled (t : HashTraits) : Prop :=
  t.isDefaultConstructible = false ∧ t.isCopyConstructible = false ∧
  t.isMoveConstructible = false ∧ t.isCopyAssignable = false ∧
  t.isMoveAssignable = false ∧ t.isFunctionObjectType = false

/-- [unord.hash] Decidability instance. -/
instance (t : HashTraits) : Decidable t.Disabled := inferInstanceAs (Decidable (_ ∧ _))

/-- [unord.hash]/4: the traits are determined for a disabled specialization. -/
theorem HashTraits.Disabled.eq {t : HashTraits} (h : t.Disabled) :
    t = ⟨false, false, false, false, false, false⟩ := by
  cases t; simp_all [HashTraits.Disabled]

/-- [unord.hash]/5 first bullet: the requirement sets an enabled
specialization meets (the *Cpp17Hash* ones "with `Key` as the function call
argument type"). -/
def enabledHashRequirements : List NamedRequirement :=
  [.hash, .defaultConstructible, .copyAssignable, .swappable]

/-- [unord.hash]/2 note, /4 note: using a specialization where *Cpp17Hash* is
required is ill-formed when it is disabled. -/
def useAsHash : HashStatus → Conformance
  | .enabled => .wellFormed
  | .disabled => .illFormed

/-- [unord.hash]/5: an enabled specialization `hash<Key>`. `call k` is the
evaluation of `h(k)`: either a `size_t` value or an exception; `Key`'s `==`
is `eq`. -/
structure EnabledHash (Key : Type) (E : Type) where
  /-- Whether `hash<Key>` is a program-defined specialization. -/
  programDefined : Bool
  /-- `==` on `Key`. -/
  eq : Key → Key → Bool
  /-- `h(k)`; a pure function of `k` (*Cpp17Hash*, Table [tab:cpp17.hash]:
  "the value returned shall depend only on the argument `k`"). -/
  call : Key → Except E Nat
  /-- [unord.hash]/5 first bullet (see `enabledHashRequirements`): the traits
  that *Cpp17DefaultConstructible*, *Cpp17CopyAssignable*, *Cpp17Swappable*
  and being a function object entail. -/
  traits : HashTraits
  traits_ok : traits.isDefaultConstructible = true ∧ traits.isCopyAssignable = true ∧
    traits.isFunctionObjectType = true
  /-- [unord.hash]/5 second bullet: if `k1 == k2` is `true`, `h(k1) == h(k2)`
  is also `true`. -/
  eq_hash : ∀ k1 k2 v1 v2, eq k1 k2 = true → call k1 = .ok v1 → call k2 = .ok v2 → v1 = v2
  /-- [unord.hash]/5 third bullet: `h(k)` shall not throw an exception unless
  `hash<Key>` is a program-defined specialization. -/
  nothrow : programDefined = false → ∀ k, ∃ v, call k = .ok v

/-- [unord.hash]/4–5: an enabled specialization is never a disabled one. -/
theorem EnabledHash.not_disabled {Key E : Type} (h : EnabledHash Key E) :
    ¬ h.traits.Disabled := by
  intro hd
  have := h.traits_ok.1
  rw [hd.1] at this; cases this

/-- The total hash function of a specialization that is not program-defined
([unord.hash]/5 third bullet makes it total). -/
def EnabledHash.value {Key E : Type} (h : EnabledHash Key E) (k : Key) : Nat :=
  match h.call k with
  | .ok v => v
  | .error _ => 0

/-- [unord.hash]/5 with [func.search.bm]/2: a library-provided enabled
`hash<V>` together with `V`'s `==` (the defaults `Hash = hash<V>`,
`BinaryPredicate = equal_to<>`) satisfies the Boyer-Moore searchers'
precondition. -/
theorem EnabledHash.hashCompatible {Key E : Type} (h : EnabledHash Key E)
    (hp : h.programDefined = false) : HashCompatible h.value h.eq := by
  intro a b hab
  obtain ⟨va, ha⟩ := h.nothrow hp a
  obtain ⟨vb, hb⟩ := h.nothrow hp b
  have := h.eq_hash a b va vb hab ha hb
  simp [EnabledHash.value, ha, hb, this]

/-- [unord.hash]/5: a witness that the requirements are satisfiable — the
identity hash on `Nat` keys (as implementations commonly provide for integer
types). -/
def EnabledHash.identity : EnabledHash Nat Empty where
  programDefined := false
  eq := (· == ·)
  call k := .ok k
  traits := ⟨true, true, true, true, true, true⟩
  traits_ok := ⟨rfl, rfl, rfl⟩
  eq_hash := by
    intro k1 k2 v1 v2 h h1 h2
    cases h1; cases h2; simpa using h
  nothrow := fun _ k => ⟨k, rfl⟩

end CppStd.Utilities.Part08

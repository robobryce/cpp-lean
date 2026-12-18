import CppStd.Basic.Part04.TypesGeneral

/-!
# [basic.types.trivial] Trivially copyable types

Values and value representations of trivially copyable types, acquiring a value
representation, and copying the underlying bytes of objects.
-/

namespace CppStd.Basic.Part04

/-! ## Values and value representations ([basic.types.trivial]/1) -/

/-- [basic.types.trivial]/1: each trivially copyable type has an
implementation-defined set of discrete values; each possible value representation
of an object of that type corresponds to an implementation-defined subset of
the values. -/
structure ValueCorrespondence (α ρ : Type) where
  /-- The subset of values to which a value representation corresponds. -/
  subset : ρ → α → Prop
  /-- The union of these subsets is the set of values. -/
  union_is_all : ∀ v : α, ∃ r : ρ, subset r v

/-- [basic.types.trivial]/1: "for scalar types other than object pointer types,
each such subset contains no more than one value". -/
def AtMostOneValuePerRepr (α ρ : Type) (c : ValueCorrespondence α ρ) : Prop :=
  ∀ r v₁ v₂, c.subset r v₁ → c.subset r v₂ → v₁ = v₂

/-- Scalar types other than object pointer types: arithmetic, enumeration,
pointer-to-member, `std::nullptr_t`, `std::meta::info` — but not pointers to
`void`, objects or functions. -/
def isScalarNotObjectPointer (t : CppType) : Bool :=
  match t with
  | .pointer _ => false
  | .fundamental _ | .enum _ | .memberPointer _ _ => t.isScalar
  | _ => false

theorem scalarNotObjectPointer_isScalar (t : CppType) (h : isScalarNotObjectPointer t = true) :
    t.isScalar = true := by
  cases t <;> simp_all [isScalarNotObjectPointer, CppType.isScalar]

/-- Pointer types are scalar but excluded. -/
example (p : QualType) : isScalarNotObjectPointer (.pointer p) = false := rfl
example : isScalarNotObjectPointer (.fundamental .int) = true := rfl
example : isScalarNotObjectPointer (.fundamental .void) = false := rfl

/-- The value model of a program: values and value representations for every
trivially copyable type ([basic.types.trivial]/1). -/
structure ValueModel (P : ClassPredicates) where
  /-- The discrete values of each type. -/
  Value : CppType → Type
  /-- The possible value representations of objects of each type. -/
  Repr : CppType → Type
  /-- To each possible value representation corresponds a subset of the values. -/
  subset : (T : CppType) → Repr T → Value T → Prop
  /-- The union of these subsets is the set of values. -/
  union_is_all : ∀ T (v : Value T), ∃ r, subset T r v
  /-- For scalar types other than object pointer types, each subset contains no
  more than one value. -/
  at_most_one : ∀ T, isScalarNotObjectPointer T = true → AtMostOneValuePerRepr (Value T) (Repr T)
    ⟨subset T, union_is_all T⟩
  /-- The value representation of an object of trivially copyable type `T` with
  the given bytes ([basic.types.general]/2); `none` if the bytes do not form a
  value representation that occurs for `T`. -/
  reprOf : (T : CppType) → ObjectRepresentation → Option (Repr T)

namespace ValueModel

/-- The correspondence for one type. -/
def correspondence (M : ValueModel P) (T : CppType) : ValueCorrespondence (M.Value T) (M.Repr T) :=
  ⟨M.subset T, M.union_is_all T⟩

/-- If an object of scalar type (other than object pointer type) acquires a value
representation, its value is determined by the representation. -/
theorem value_determined_by_repr (M : ValueModel P) (T : CppType)
    (h : isScalarNotObjectPointer T = true) (r : M.Repr T) (v₁ v₂ : M.Value T)
    (h₁ : M.subset T r v₁) (h₂ : M.subset T r v₂) : v₁ = v₂ :=
  M.at_most_one T h r v₁ v₂ h₁ h₂

/-- A pointer type can have several values per representation
([basic.types.trivial]/2): the model does not require `at_most_one` for it. -/
example (_M : ValueModel P) : isScalarNotObjectPointer (.pointer (.mk {} (.fundamental .void))) = false := rfl

end ValueModel

/-! ### Acquiring a value representation -/

/-- [basic.types.trivial]/2 (note): a single subset for a pointer type can
contain pointers to multiple objects in regions of storage whose durations are
disjoint. -/
structure DisjointStorageExample (M : ValueModel P) where
  /-- A pointer type. -/
  Ptr : CppType
  isPointer : Ptr.isPointer = true
  /-- The value representation shared by two pointer values. -/
  r : M.Repr Ptr
  /-- Pointers to objects in regions of storage with disjoint durations. -/
  p₁ : M.Value Ptr
  p₂ : M.Value Ptr
  both : M.subset Ptr r p₁ ∧ M.subset Ptr r p₂
  distinct : p₁ ≠ p₂

/-- The state of an object of type `T`: its bytes and, if it holds a valid
value, its value. -/
structure ObjectState (M : ValueModel P) (T : CppType) where
  /-- The underlying bytes ([intro.memory]) of the object. -/
  bytes : ObjectRepresentation
  /-- The value held by the object, if it holds a valid value of type `T`. -/
  value : Option (M.Value T)
  deriving Inhabited

/-- [basic.types.trivial]/1: an object *acquires* a value representation `r`
when its bytes come to have that representation; its value is replaced with an
unspecified member of the corresponding subset (unspecified behavior), or it
holds no valid value if the subset is empty.
-/
def Acquires (M : ValueModel P) (T : CppType) (r : M.Repr T) :
    ObjectState M T → ObjectState M T → Prop :=
  fun _s s' => M.reprOf T s'.bytes = some r ∧
    ((∃ v, M.subset T r v ∧ s'.value = some v) ∨ ((¬ ∃ v, M.subset T r v) ∧ s'.value = none))

/-- An object that acquires a value representation has that representation. -/
theorem Acquires_repr {M : ValueModel P} {T : CppType} {r : M.Repr T} {s s' : ObjectState M T}
    (h : Acquires M T r s s') : M.reprOf T s'.bytes = some r := h.1

/-- If the subset is non-empty, the object holds an unspecified member. -/
theorem Acquires_holds_member {M : ValueModel P} {T : CppType} {r : M.Repr T} {s s' : ObjectState M T}
    (h : Acquires M T r s s') (ne : ∃ v, M.subset T r v) :
    ∃ v, M.subset T r v ∧ s'.value = some v := by
  rcases h.2 with h' | h'
  · exact h'
  · exact absurd ne h'.1

/-- [basic.types.trivial]/1: "Certain operations cause an object to acquire a
value representation, in which case the object's value is replaced with an
unspecified member of the corresponding subset that would result in the program
having defined behavior, if any." The chosen value is unspecified; if no member
of the subset gives the program defined behavior, the behavior is undefined. -/
structure Acquisition (M : ValueModel P) (T : CppType) (r : M.Repr T)
    (definedIf : M.Value T → Prop) where
  /-- The member of the subset that is chosen; `none` if no member would give
  the program defined behavior. -/
  chosen : Option (M.Value T)
  member : ∀ v, chosen = some v → M.subset T r v
  defined : ∀ v, chosen = some v → definedIf v
  none_if_undefined : chosen = none → ¬ ∃ v, M.subset T r v ∧ definedIf v

/-- The behavior class of an acquisition. -/
def Acquisition.behavior (A : Acquisition M T r definedIf) : BehaviorClass :=
  if A.chosen.isSome then .unspecified else .undefined

theorem Acquisition.behavior_unspecified_of_mem (A : Acquisition M T r definedIf) {v : M.Value T}
    (h : M.subset T r v) (hd : definedIf v) : A.behavior = .unspecified := by
  rw [behavior]
  cases hc : A.chosen with
  | none => exact (A.none_if_undefined hc ⟨v, h, hd⟩).elim
  | some w => rfl

theorem Acquisition.behavior_undefined (A : Acquisition M T r definedIf)
    (h : A.chosen = none) : A.behavior = .undefined := by
  simp only [behavior, h, Option.isSome_none]
  rfl

/-! ## Copying the underlying bytes ([basic.types.trivial]/3) -/

/-- A byte buffer: an array of `char`, `unsigned char` or `std::byte`
([cstddef.syn]). -/
abbrev ByteBuffer := List Nat

/-- `std::memcpy`-like copy of `n` bytes from `src` to the front of `dst`. -/
def memcpy (n : Nat) (src dst : List Nat) : List Nat :=
  dst.take (dst.length - n) ++ src.take n

theorem memcpy_length (n : Nat) (src dst : List Nat) :
    (memcpy n src dst).length = (dst.length - n) + min n src.length := by
  simp [memcpy, List.length_take, List.length_append]


/-- Copying all of an object's bytes into a buffer of the same size yields a
buffer with exactly those bytes. -/
theorem copyOut_all {n : Nat} {obj buf : List Nat} (hn : obj.length = n) (hb : buf.length = n) :
    memcpy n obj buf = obj := by
  subst hn
  simp only [memcpy, hb, Nat.sub_self, List.take_zero, List.nil_append, List.take_length]

/-- Copying the buffer back into the object restores the object's bytes. -/
theorem copyBack_all {n : Nat} {obj buf : List Nat} (hn : obj.length = n) (hb : buf.length = n) :
    memcpy n (memcpy n obj buf) obj = obj := by
  rw [copyOut_all hn hb]
  exact copyOut_all hn hn

/-- [basic.types.trivial]/3: for an object of trivially copyable type `T` that
is not a potentially-overlapping subobject, whether or not it holds a valid
value, its underlying bytes can be copied into a byte buffer, and copying them
back makes it acquire its original value representation. -/
structure ByteCopyOps (M : ValueModel P) where
  /-- Whether an object is a potentially-overlapping subobject
  ([intro.object]). -/
  potentiallyOverlapping : CppType → Bool
  /-- Size of the object representation, when known. -/
  sizeOf : CppType → Option Nat

/-- Result of copying an object's bytes out to a buffer: the object is
unchanged and the buffer receives its bytes. -/
def copyOut (_O : ByteCopyOps M) (T : CppType) (s : ObjectState M T) (buf : ByteBuffer) :
    ObjectState M T × ByteBuffer := (s, memcpy buf.length s.bytes buf)

/-- The buffer holds the object's bytes. -/
theorem copyOut_buffer (O : ByteCopyOps M) (T : CppType) (s : ObjectState M T) (buf : ByteBuffer)
    (hs : s.bytes.length = buf.length) :
    (copyOut O T s buf).2 = s.bytes := copyOut_all hs rfl

/-- Copying the buffer back into the object: the object's bytes become the
buffer's; it holds no valid value until it acquires a value representation. -/
def copyBack (_O : ByteCopyOps M) (T : CppType) (s : ObjectState M T) (buf : ByteBuffer) :
    ObjectState M T := ⟨memcpy buf.length buf s.bytes, none⟩

/-- The round trip of [basic.types.trivial]/3: copy the object's bytes into the
buffer, then copy the buffer back into the object. -/
def roundTrip (O : ByteCopyOps M) (T : CppType) (s : ObjectState M T) (buf : ByteBuffer) :
    ObjectState M T :=
  copyBack O T (copyOut O T s buf).1 (copyOut O T s buf).2

/-- The object acquires its original value representation: its bytes after the
round trip are its original bytes, whether or not `s` held a valid value. -/
theorem roundTrip_restores_bytes (O : ByteCopyOps M) (T : CppType) (s : ObjectState M T) (buf : ByteBuffer)
    (hs : s.bytes.length = buf.length) :
    (roundTrip O T s buf).bytes = s.bytes := by
  simp only [roundTrip, copyBack, copyOut]
  have hl : (memcpy buf.length s.bytes buf).length = buf.length := by
    rw [memcpy_length]; omega
  rw [hl]
  exact copyBack_all hs rfl

/-- Hence the value representation after the round trip is the original one. -/
theorem roundTrip_restores_repr (M : ValueModel P) (O : ByteCopyOps M) (T : CppType)
    (s : ObjectState M T) (buf : ByteBuffer) (hs : s.bytes.length = buf.length) :
    M.reprOf T (roundTrip O T s buf).bytes = M.reprOf T s.bytes := by
  rw [roundTrip_restores_bytes O T s buf hs]

/-- The example of [basic.types.trivial]/3 (`char buf[N]; T obj;`) has `N = sizeof(T)`
bytes in both. -/
example (T : CppType) (O : ByteCopyOps M) (s : ObjectState M T) (buf : ByteBuffer)
    (h : O.sizeOf T = some buf.length) (hs : O.sizeOf T = some s.bytes.length) :
    s.bytes.length = buf.length := Option.some.inj (h.symm.trans hs) |>.symm

set_option linter.unusedVariables false in
/-- The example of [basic.types.trivial]/3: after the round trip, each
subobject of scalar type holds its original value. A subobject's value
representation and value are functions of its bytes; for scalar types other
than object pointer types the value is determined by the representation. -/
theorem subobject_value_restored (M : ValueModel P) (O : ByteCopyOps M) (T S : CppType)
    (hS : isScalarNotObjectPointer S = true) (s : ObjectState M T) (buf : ByteBuffer)
    (hs : s.bytes.length = buf.length)
    (subOf : ObjectRepresentation → ObjectRepresentation) (r : M.Repr S) (v : M.Value S)
    (hv : M.subset S r v) (hr : M.reprOf S (subOf s.bytes) = some r) :
    ∀ v', M.subset S r v' → M.reprOf S (subOf (roundTrip O T s buf).bytes) = some r → v' = v := by
  intro v' hv' hr'
  rw [roundTrip_restores_bytes O T s buf hs] at hr'
  exact M.value_determined_by_repr S hS r v' v hv' hv

/-! ## Copying between objects ([basic.types.trivial]/4) -/

/-- [basic.types.trivial]/4: for two distinct such objects `obj1` and `obj2`, if
the underlying bytes of `obj1` are copied into `obj2`, `obj2` acquires the value
representation of `obj1`. -/
def copyBetween (_O : ByteCopyOps M) (T : CppType) (obj1 obj2 : ObjectState M T)
    (_h : obj2.bytes.length = obj1.bytes.length) : ObjectState M T :=
  ⟨memcpy obj2.bytes.length obj1.bytes obj2.bytes, none⟩

theorem copyBetween_bytes (O : ByteCopyOps M) (T : CppType) (obj1 obj2 : ObjectState M T)
    (h : obj2.bytes.length = obj1.bytes.length) :
    (copyBetween O T obj1 obj2 h).bytes = obj1.bytes := copyOut_all h.symm rfl

/-- `obj2` acquires the value representation of `obj1`. -/
theorem copyBetween_repr (M : ValueModel P) (O : ByteCopyOps M) (T : CppType)
    (obj1 obj2 : ObjectState M T) (h : obj2.bytes.length = obj1.bytes.length) :
    M.reprOf T (copyBetween O T obj1 obj2 h).bytes = M.reprOf T obj1.bytes := by
  rw [copyBetween_bytes O T obj1 obj2 h]

/-- The example of [basic.types.trivial]/4: if `t2p` points to an initialized
object, then after `std::memcpy(t1p, t2p, sizeof(T))` every subobject of
trivially copyable type in `*t1p` contains the same value as the corresponding
subobject in `*t2p`. -/
theorem example_memcpy_values (M : ValueModel P) (O : ByteCopyOps M) (T S : CppType)
    (hS : isScalarNotObjectPointer S = true) (obj1 obj2 : ObjectState M T)
    (h1 : obj1.bytes.length = obj2.bytes.length)
    (subOf : ObjectRepresentation → ObjectRepresentation) (r : M.Repr S) (v : M.Value S)
    (hv : M.subset S r v) (_hr2 : M.reprOf S (subOf obj2.bytes) = some r) :
    ∀ v', M.subset S r v' →
      M.reprOf S (subOf (copyBetween O T obj1 obj2 h1.symm).bytes) = some r → v' = v := by
  intro v' hv' hr'
  rw [copyBetween_bytes O T obj1 obj2 h1.symm] at hr'
  exact M.value_determined_by_repr S hS r v' v hv' hv

end CppStd.Basic.Part04

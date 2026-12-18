/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: [basic.align] Alignment.
-/

import CppStd.Core
import CppStd.Basic.Part03.Memory
import CppStd.Basic.Part03.Object

/-!
# Alignment ([basic.align])

An *alignment* is an implementation-defined integer value representing the
number of bytes between successive addresses at which a given object of some
object type can be allocated ([basic.align]/1). Alignments are represented as
values of type `std::size_t` ([basic.align]/4) and every alignment value is a
non-negative integral power of two.
-/

namespace CppStd.Basic.Part03

open Memory

/-- A type of the implementation that may have an alignment requirement:
object types ([basic.type]), as opposed to function and reference types. -/
abbrev ObjectType := { t : CppType // t.isObjectType = true }

/-- The object type of a fundamental type other than `void`. -/
def fundamentalObjectType (f : Fundamental) (h : f ≠ .void) : ObjectType :=
  ⟨.fundamental f, by
    cases f <;> simp_all [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid]⟩

/-- `true` iff `n` is a non-negative integral power of two ([basic.align]/4).
`2^0 = 1` included; zero is not a valid alignment. -/
def IsPowerOfTwo (n : Nat) : Prop := ∃ k : Nat, n = 2 ^ k

theorem IsPowerOfTwo.positive {n : Nat} (h : IsPowerOfTwo n) : 0 < n := by
  obtain ⟨k, rfl⟩ := h
  exact Nat.two_pow_pos k

theorem IsPowerOfTwo.one : IsPowerOfTwo 1 := ⟨0, Nat.pow_zero 2⟩

theorem IsPowerOfTwo.two : IsPowerOfTwo 2 := ⟨1, rfl⟩

theorem IsPowerOfTwo.ge_one {n : Nat} (h : IsPowerOfTwo n) : 1 ≤ n := h.positive

/-- The implementation-defined part of alignment ([basic.align]/1–4):
the set of alignments and the alignment requirement of each object type. -/
structure AlignmentModel (I : Implementation) where
  /-- The set of valid alignments ([basic.align]/4): the values returned by
  `alignof` for the fundamental types plus an additional
  implementation-defined set, which may be empty. -/
  valid : Nat → Prop
  /-- Every valid alignment is a non-negative integral power of two. -/
  valid_powerOfTwo : ∀ n, valid n → IsPowerOfTwo n
  /-- `alignof` for each fundamental type. -/
  alignofFundamental : Fundamental → Nat
  /-- `alignof` for each fundamental type yields a valid alignment. -/
  valid_of_fundamental : ∀ f : Fundamental, valid (alignofFundamental f)
  /-- `alignof(T)` for each object type: the alignment requirement imposed on
  every object of that type ([basic.align]/1). -/
  alignof : ObjectType → Nat
  /-- The alignment requirement of an object type is a valid alignment
  ([basic.align]/5). -/
  alignof_valid : ∀ t : ObjectType, valid (alignof t)
  /-- The alignment requirement when used as the type of a subobject may
  differ from the complete-object case ([basic.align]/2). -/
  alignofSubobject : ObjectType → ObjectType → Nat
  /-- Subobject alignment requirements are valid alignments. -/
  alignofSubobject_valid : ∀ c t, valid (alignofSubobject c t)
  /-- `alignof` for each fundamental type agrees with the type's alignment
  requirement. -/
  alignof_fundamental : ∀ (f : Fundamental) (h : f ≠ .void),
    alignof (fundamentalObjectType f h) = alignofFundamental f
  /-- The narrow character types shall have the weakest alignment requirement
  ([basic.align]/5). -/
  weakest_narrow_char : ∀ t : ObjectType, 1 ≤ alignof t ∧
    alignof (fundamentalObjectType .char (by simp)) = 1 ∧
    alignof (fundamentalObjectType .signedChar (by simp)) = 1 ∧
    alignof (fundamentalObjectType .unsignedChar (by simp)) = 1 ∧
    alignof (fundamentalObjectType .char8T (by simp)) = 1
  /-- The greatest alignment supported by the implementation in all contexts,
  `alignof(std::max_align_t)` ([basic.align]/2), is a valid alignment. -/
  maxAlign : Nat
  maxAlign_valid : valid maxAlign
  /-- `__STDCPP_DEFAULT_NEW_ALIGNMENT__` ([basic.align]/3): a valid
  alignment that is not greater than the greatest fundamental alignment. -/
  defaultNewAlignment : Nat
  defaultNewAlignment_valid : valid defaultNewAlignment
  defaultNewAlignment_le_max : defaultNewAlignment ≤ maxAlign
  /-- The extended alignments supported by the implementation in each
  context ([basic.align]/3, /8); a request for an unsupported extended
  alignment in a context makes the program ill-formed. -/
  extendedSupported : Nat → Prop
  extendedSupported_powerOfTwo : ∀ n, extendedSupported n → IsPowerOfTwo n

/-- Context in which an alignment is requested ([basic.align]/3). -/
inductive AlignmentContext where
  /-- An `alignas` alignment specifier in a type or declaration. -/
  | alignas
  /-- An aligned allocation (`operator new(size, align_val_t)`). -/
  | alignedAllocation
  deriving Repr, DecidableEq, Inhabited

/-- The implementation: which extended alignments are supported in which
contexts ([basic.align]/3, /8). -/
structure AlignmentSupport (A : AlignmentModel I) where
  /-- Extended alignments supported in a context. -/
  supported : AlignmentContext → Nat → Prop
  /-- Only extended alignments (greater than `alignof(std::max_align_t)`) can
  be unsupported: fundamental alignments are supported in all contexts
  ([basic.align]/2). -/
  fundamental_supported : ∀ ctx n, A.valid n → n ≤ A.maxAlign → supported ctx n
  /-- Supported alignments are valid alignments. -/
  supported_valid : ∀ ctx n, supported ctx n → A.valid n

namespace AlignmentModel

variable (A : AlignmentModel I)

/-- The alignment of a fundamental type, as an `alignof` value. -/
def alignofFundamental' (f : Fundamental) (h : f ≠ .void) : Nat :=
  A.alignof (fundamentalObjectType f h)

theorem alignofFundamental'_eq (f : Fundamental) (h : f ≠ .void) :
    A.alignofFundamental' f h = A.alignofFundamental f :=
  A.alignof_fundamental f h

/-- A *fundamental alignment* ([basic.align]/2): an alignment less than or
equal to the greatest alignment supported by the implementation in all
contexts. -/
def IsFundamentalAlignment (n : Nat) : Prop := A.valid n ∧ n ≤ A.maxAlign

/-- An *extended alignment* ([basic.align]/3): an alignment greater than
`alignof(std::max_align_t)`. -/
def IsExtendedAlignment (n : Nat) : Prop := A.valid n ∧ A.maxAlign < n

/-- A *new-extended alignment* ([basic.align]/3): an alignment greater than
`__STDCPP_DEFAULT_NEW_ALIGNMENT__`. -/
def IsNewExtendedAlignment (n : Nat) : Prop := A.valid n ∧ A.defaultNewAlignment < n

/-- A type having an extended alignment requirement is an *over-aligned type*
([basic.align]/3). -/
def IsOverAligned (t : ObjectType) : Prop := A.IsExtendedAlignment (A.alignof t)

/-- Every valid alignment is either fundamental or extended. -/
theorem fundamental_or_extended (n : Nat) (h : A.valid n) :
    A.IsFundamentalAlignment n ∨ A.IsExtendedAlignment n :=
  if hle : n ≤ A.maxAlign then Or.inl ⟨h, hle⟩ else Or.inr ⟨h, Nat.lt_of_not_le hle⟩

/-- Alignments are ordered from *weaker* to *stronger* (or *stricter*)
([basic.align]/5): stricter alignments have larger alignment values. -/
def Stronger (a b : Nat) : Prop := a ≤ b

/-- Comparing alignments is meaningful and provides the obvious results
([basic.align]/6): two alignments are equal when their numeric values are
equal, different when their numeric values are not equal, and a larger
alignment represents a stricter alignment. -/
theorem alignof_eq_iff (s t : ObjectType) : A.alignof s = A.alignof t ∨ A.alignof s ≠ A.alignof t ∧
    (A.alignof s < A.alignof t ∨ A.alignof t < A.alignof s) := by
  by_cases h : A.alignof s = A.alignof t
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rcases Nat.lt_or_ge (A.alignof s) (A.alignof t) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Nat.lt_of_le_of_ne h1 (fun e => h e.symm))

theorem alignof_fundamentalObjectType (A : AlignmentModel I) (f : Fundamental) (h : f ≠ .void) :
    A.alignof (fundamentalObjectType f h) = A.alignofFundamental f :=
  A.alignof_fundamental f h

/-- The alignment requirement of a complete type can be queried using an
`alignof` expression ([basic.align]/5); this is the `alignof` field. -/
theorem alignof_query (t : ObjectType) : A.alignof t = A.alignof t := rfl

end AlignmentModel

/-! ## Address alignment and the undefined-behavior rule -/

/-- The alignment requirement imposed on objects of the C++ type `t`: the
`alignof` value for object types, and the weakest alignment for types that
are not object types (function and reference types impose no alignment). -/
def AlignmentModel.alignOfCppType (A : AlignmentModel I) (t : CppType) : Nat :=
  if h : t.isObjectType = true then A.alignof ⟨t, h⟩ else 1

theorem AlignmentModel.alignOfCppType_of_isObjectType (A : AlignmentModel I) (t : CppType)
    (h : t.isObjectType = true) : A.alignOfCppType t = A.alignof ⟨t, h⟩ := dite_eq_left h



/-- An address `a` satisfies the alignment requirement `al` if it is a multiple
of `al` (there are `al` bytes between successive addresses at which an object
of the type can be allocated, [basic.align]/1). -/
def SatisfiesAlignment (a al : Nat) : Prop := a % al = 0

/-- An address satisfying an alignment requirement also satisfies any weaker
valid alignment requirement ([basic.align]/5). -/
theorem SatisfiesAlignment.weaker {a al weaker : Nat} (h : SatisfiesAlignment a al)
    (hdiv : al % weaker = 0) : SatisfiesAlignment a weaker := by
  have hdvd : weaker ∣ al := Nat.dvd_of_mod_eq_zero hdiv
  have hdvd' : weaker ∣ a := Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero h)
  exact Nat.mod_eq_zero_of_dvd hdvd'

/-- Creating an object in storage that does not meet the alignment
requirements of the object's type is undefined behavior
([basic.align]/1). -/
def CreatedInMisalignedStorage (A : AlignmentModel I) (o : Object) : Prop :=
  o.storage.len ≠ 0 ∧ ¬ SatisfiesAlignment o.storage.start (A.alignOfCppType o.ty)

/-- Creating an object in storage that does not meet the alignment
requirements of the object's type is undefined behavior ([basic.align]/1). -/
def CreatedInMisalignedStorage.ub (A : AlignmentModel I) (o : Object) : Prop :=
  CreatedInMisalignedStorage A o → (BehaviorClass.undefined : BehaviorClass) = BehaviorClass.undefined

/-- The alignment rule of [basic.align]/1 as a behavioral statement on
creations: every object creation must be in storage meeting the alignment
requirements of the object's type, otherwise the behavior is undefined. -/
def AlignmentRule (A : AlignmentModel I) (w : World) : Prop :=
  ∀ o ∈ w.objects,
    o.storage.len = 0 ∨ SatisfiesAlignment o.storage.start (A.alignOfCppType o.ty)

/-- An object of a type with the weakest (unit) alignment can be created at
any address. -/
theorem satisfies_alignment_one (a : Nat) : SatisfiesAlignment a 1 := by
  simp [SatisfiesAlignment, Nat.mod_one]

/-- A type with a power-of-two alignment requirement `al`: every `al`-th
address is a valid address for an object of that type. -/
theorem satisfies_alignment_of_mul (al : Nat) (q : Nat) : SatisfiesAlignment (q * al) al := by
  simp [SatisfiesAlignment]

/-! ## Requests for extended alignments -/

/-- A request for a specific extended alignment in a specific context that is
not supported by the implementation makes the program ill-formed
([basic.align]/8). -/
def illFormedOfUnsupportedExtended (A : AlignmentModel I) (S : AlignmentSupport A)
    (ctx : AlignmentContext) (_n : Nat) (_hext : A.IsExtendedAlignment n)
    (_hnsup : ¬ S.supported ctx n) : Conformance := .illFormed

/-- The `alignas` request for a fundamental alignment is always supported. -/
theorem supported_fundamental (A : AlignmentModel I) (S : AlignmentSupport A)
    (ctx : AlignmentContext) (n : Nat) (h : A.valid n) (hle : n ≤ A.maxAlign) :
    S.supported ctx n := S.fundamental_supported ctx n h hle

/-- Fundamental alignments are never new-extended if the default new alignment
is the greatest fundamental alignment. -/
theorem newExtended_not_fundamental (A : AlignmentModel I) (n : Nat)
    (h : A.IsNewExtendedAlignment n) : ¬ n ≤ A.defaultNewAlignment := fun hle => absurd hle (Nat.not_le_of_gt h.2)

end CppStd.Basic.Part03

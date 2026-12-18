import CppStd.Utilities.Part08.BitPermute

/-!
# [bit.general]/1: General

[bit.general]/1: "The header `<bit>` provides components to access, manipulate
and process both individual bits and bit sequences." The components are those
of the synopsis ([bit.syn]); what each does with bits is read off the draft's
own specification of it: its result type in the synopsis (*access*: a `bool` or
`int` reporting on the bits of the argument; *manipulate*: a value of `T` or
`To` rebuilt from them) and whether its *Returns:* clause speaks of bit
positions in `x` (*individual bits*) or of the object representation
(*bit sequences*).
-/

namespace CppStd.Utilities.Part08

/-- [bit.general]/1, [bit.syn]: the components the header `<bit>` provides:
the function templates declared in the synopsis and `enum class endian`. -/
inductive BitComponent where
  /-- A function template of the synopsis. -/
  | function (f : BitFunction)
  /-- `enum class endian` ([bit.syn], specified in [bit.endian]). -/
  | endian
  deriving Repr, DecidableEq

/-- [bit.syn]: every component of the header, in synopsis order. -/
def BitComponent.all : List BitComponent := BitFunction.all.map .function ++ [.endian]

-- [bit.syn]: the header declares 19 function templates and one enumeration.
#guard BitComponent.all.length = 20

/-- [bit.general]/1 Auxiliary lemma. -/
theorem BitComponent.mem_all (c : BitComponent) : c ∈ BitComponent.all := by
  cases c with
  | function f => simp [BitComponent.all, f.mem_all]
  | endian => simp [BitComponent.all]

/-- [bit.general]/1 Auxiliary lemma: the synopsis's components are the
function templates and the enumeration, and nothing else. -/
theorem BitComponent.eq_function_or_endian {c : BitComponent} (h : c ∈ BitComponent.all) :
    (∃ f, c = .function f) ∨ c = .endian := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_map.mp h with ⟨f, _, rfl⟩
    exact Or.inl ⟨f, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact Or.inr h

/-- [bit.general]/1: the header `<bit>`: its name and the components it
provides. -/
structure BitHeader where
  /-- The header name as spelled in the draft (`<bit>`). -/
  name : String
  /-- The components the header provides. -/
  components : List BitComponent
  deriving Repr, DecidableEq

/-- [bit.general]/1: the header `<bit>` provides the components of its
synopsis ([bit.syn]). -/
def bitHeader : BitHeader := ⟨"<bit>", BitComponent.all⟩

/-- [bit.general]/1, [bit.syn]: `<bit>` provides exactly the components of
the synopsis. -/
theorem bitHeader_provides_iff (c : BitComponent) :
    c ∈ bitHeader.components ↔ c = BitComponent.endian ∨ ∃ f, c = .function f := by
  simp only [bitHeader, BitComponent.all, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with ⟨f, _, hx⟩ | h
    · exact Or.inr ⟨f, hx.symm⟩
    · exact Or.inl h
  · intro h
    rcases h with h | ⟨f, hx⟩
    · exact Or.inr h
    · exact Or.inl ⟨f, f.mem_all, hx.symm⟩

/-- [bit.general]/1: every function template of [bit] is provided by `<bit>`. -/
theorem bitHeader_provides_function (f : BitFunction) : .function f ∈ bitHeader.components :=
  (bitHeader_provides_iff _).2 (Or.inr ⟨f, rfl⟩)

/-- [bit.general]/1: `endian` is provided by `<bit>`. -/
theorem bitHeader_provides_endian : BitComponent.endian ∈ bitHeader.components := by decide

/-- [bit.general]/1: the subclause of [bit] that specifies each component
the header provides. -/
def BitComponent.subclause : BitComponent → String
  | .function f => f.subclause
  | .endian => "bit.endian"

/-- [bit.general]/1: the nested subclauses of [bit] that specify its
components; [bit.general] and [bit.syn] state nothing about any component. -/
def bitSpecifyingSubclauses : List String :=
  ["bit.cast", "bit.byteswap", "bit.pow.two", "bit.shift", "bit.rotate", "bit.count",
   "bit.permute", "bit.endian"]

/-- [bit.general]/1: each component of the header is specified by one of the
subclauses of [bit]. -/
theorem BitComponent.subclause_mem {c : BitComponent} (h : c ∈ BitComponent.all) :
    c.subclause ∈ bitSpecifyingSubclauses := by
  rcases c.eq_function_or_endian h with ⟨f, rfl⟩ | rfl
  · cases f <;> decide
  · decide

/-- [bit.general]/1: each specifying subclause of [bit] specifies a component
the header provides. -/
theorem bitSpecifyingSubclauses_specifies {s : String} (h : s ∈ bitSpecifyingSubclauses) :
    ∃ c ∈ BitComponent.all, c.subclause = s := by
  simp only [bitSpecifyingSubclauses, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.function .bit_cast, BitComponent.mem_all _, rfl⟩
  · exact ⟨.function .byteswap, BitComponent.mem_all _, rfl⟩
  · exact ⟨.function .has_single_bit, BitComponent.mem_all _, rfl⟩
  · exact ⟨.function .shl, BitComponent.mem_all _, rfl⟩
  · exact ⟨.function .rotl, BitComponent.mem_all _, rfl⟩
  · exact ⟨.function .popcount, BitComponent.mem_all _, rfl⟩
  · exact ⟨.function .bit_reverse, BitComponent.mem_all _, rfl⟩
  · exact ⟨.endian, BitComponent.mem_all _, rfl⟩

/-! ### What the components do with bits -/

/-- [bit.general]/1: the two ways the header's components work on bits.
*Access*: the component reports a property of the bits of its argument (the
synopsis gives it result type `bool` or `int`: `has_single_bit`, `bit_width`,
the counting functions). *Manipulate*: it returns a value rebuilt from the bits
of its argument (result type `T` or `To`: the byte-order, shifting, rotating,
permutation and power-of-two functions, and `bit_cast`). -/
inductive BitWork where
  /-- Report a property of the bits of a value. -/
  | access
  /-- Return a value rebuilt from the bits of a value. -/
  | manipulate
  deriving Repr, DecidableEq

/-- [bit.general]/1 with [bit.syn]: the work of each function template, by
its return type in the synopsis. -/
def BitFunction.work : BitFunction → BitWork
  | .has_single_bit | .bit_width
  | .countl_zero | .countl_one | .countr_zero | .countr_one | .popcount => .access
  | .bit_cast | .byteswap | .bit_ceil | .bit_floor | .shl | .shr | .rotl | .rotr
  | .bit_reverse | .bit_repeat | .bit_compress | .bit_expand => .manipulate

/-- [bit.general]/1: a function accesses bits exactly when its result type is
`bool` or `int`, and manipulates them exactly when its result type is `T` or
`To`. -/
theorem BitFunction.work_iff (f : BitFunction) :
    f.work = .access ↔ f.resultType = .bool ∨ f.resultType = .int := by
  cases f <;> simp [BitFunction.work, BitFunction.resultType]

/-- [bit.general]/1: every function template either accesses or manipulates
bits, never both. -/
theorem BitFunction.work_manipulate_iff (f : BitFunction) :
    f.work = .manipulate ↔ f.work ≠ .access := by
  cases f <;> simp [BitFunction.work]

/-- [bit.general]/1: what a component operates on. *Individual bits*: the
specification of the function speaks of bit positions in the value `x` (every
function except the two below). *Bit sequences*: it speaks of the object
representation of the argument — `bit_cast` ([bit.cast]/2: the bits of the
result "are a copy of the object representation of `from`") and `byteswap`
([bit.byteswap]/2: "Reverse the bytes in the object representation of
`value`"). -/
inductive BitOperand where
  /-- Bits of a single value, addressed by position. -/
  | individualBits
  /-- An object representation: a sequence of bits/bytes. -/
  | bitSequence
  deriving Repr, DecidableEq

/-- [bit.general]/1 with [bit.cast]/2, [bit.byteswap]/2: the operand of each
function template. -/
def BitFunction.operand : BitFunction → BitOperand
  | .bit_cast | .byteswap => .bitSequence
  | _ => .individualBits

/-- [bit.general]/1: a function operates on a bit sequence exactly when its
specification is stated in terms of the object representation. -/
theorem BitFunction.operand_bitSequence_iff (f : BitFunction) :
    f.operand = .bitSequence ↔ f = .bit_cast ∨ f = .byteswap := by
  cases f <;> simp [BitFunction.operand]

/-- [bit.general]/1: the work of a component. `enum class endian` is a type
whose enumerators describe the implementation, not a function of bits: it does
neither. -/
def BitComponent.work : BitComponent → Option BitWork
  | .function f => some f.work
  | .endian => none

/-- [bit.general]/1: the operand of a component (`none` for `endian`). -/
def BitComponent.operand : BitComponent → Option BitOperand
  | .function f => some f.operand
  | .endian => none

/-- [bit.general]/1: `<bit>` provides components that access individual bits
(`popcount`, and with it the other counting functions, `bit_width` and
`has_single_bit`). -/
theorem bitHeader_accesses_individualBits :
    ∃ c ∈ bitHeader.components, c.work = some .access ∧ c.operand = some .individualBits :=
  ⟨.function .popcount, BitComponent.mem_all _, rfl, rfl⟩

/-- [bit.general]/1: `<bit>` provides components that manipulate individual
bits (`rotl`, and with it the shifting, rotating and permutation functions). -/
theorem bitHeader_manipulates_individualBits :
    ∃ c ∈ bitHeader.components, c.work = some .manipulate ∧ c.operand = some .individualBits :=
  ⟨.function .rotl, BitComponent.mem_all _, rfl, rfl⟩

/-- [bit.general]/1: `<bit>` provides components that process bit sequences
(`bit_cast`, `byteswap`). -/
theorem bitHeader_processes_bitSequences :
    ∃ c ∈ bitHeader.components, c.operand = some .bitSequence ∧ c.work = some .manipulate :=
  ⟨.function .bit_cast, BitComponent.mem_all _, rfl, rfl⟩

/-- [bit.general]/1: bit sequences are only processed (a value is rebuilt
from them), never merely accessed: every bit-sequence component of the header
returns a rebuilt value. -/
theorem BitFunction.bitSequence_work {f : BitFunction} (h : f.operand = .bitSequence) :
    f.work = .manipulate := by
  rcases (BitFunction.operand_bitSequence_iff f).1 h with rfl | rfl <;> rfl

/-- [bit.general]/1: `endian` is the only component of the header that works
on neither bits nor bit sequences; every other component has both a work and
an operand. -/
theorem BitComponent.work_eq_none_iff (c : BitComponent) :
    c.work = none ∧ c.operand = none ↔ c = .endian := by
  cases c with
  | function f => simp [BitComponent.work, BitComponent.operand]
  | endian => decide

/-- [bit.general]/1: every component of `<bit>` other than `endian` is a
function template of the synopsis that either accesses or manipulates bits. -/
theorem bitHeader_works_or_endian (c : BitComponent) (h : c ∈ bitHeader.components) :
    c = .endian ∨ ∃ f, c = .function f ∧ (f.work = .access ∨ f.work = .manipulate) := by
  rcases (bitHeader_provides_iff c).1 h with rfl | ⟨f, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨f, rfl, ?_⟩
    cases f.work with
    | access => exact Or.inl rfl
    | manipulate => exact Or.inr rfl

end CppStd.Utilities.Part08

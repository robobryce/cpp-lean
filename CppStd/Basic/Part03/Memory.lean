import CppStd.Core
import CppStd.Lex.Charset

/-!
# [basic.memobj], [intro.memory] — Memory model

Draft: `source/basic.tex`, subclauses [basic.memobj] (heading) and
[intro.memory].
-/

namespace CppStd.Basic.Part03

/-! ## [intro.memory]/1 Bytes -/

/-- Implementation parameters of the memory model ([intro.memory]/1). -/
structure MemoryModel where
  /-- `CHAR_BIT`: the number of bits in a byte; implementation-defined
  ([intro.memory]/1). -/
  charBit : Nat
  /-- A byte contains the eight-bit code units of the UTF-8 encoding form. -/
  charBit_ge : 8 ≤ charBit
  /-- The ordinary literal encoding ([lex.charset]/5). -/
  ordinary : CppStd.Lex.LiteralEncoding
  /-- A byte is large enough to contain the ordinary literal encoding of any
  element of the basic literal character set ([intro.memory]/1). -/
  literalFits : ∀ c ∈ CppStd.Lex.basicLiteralCharset, ∃ u,
    ordinary.encode c = some [u] ∧ 0 ≤ u ∧ u < 2 ^ charBit

namespace MemoryModel

variable (M : MemoryModel)

/-- Natural number denoted by a bit sequence, least significant bit first. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    have h1 : bitsToNat bs < 2 ^ bs.length := ih
    have h2 : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
    omega

/-- A byte ([intro.memory]/1): a contiguous sequence of `charBit` bits. -/
abbrev Byte := { bits : List Bool // bits.length = M.charBit }

/-- The bits of `v`, least significant first, in `n` positions. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, v => (v % 2 == 1) :: bitsOf n (v / 2)

theorem bitsOf_length (n v : Nat) : (bitsOf n v).length = n := by
  induction n generalizing v with
  | zero => simp [bitsOf]
  | succ n ih => simp [bitsOf, ih]

theorem bitsToNat_bitsOf (n : Nat) (v : Nat) (h : v < 2 ^ n) :
    bitsToNat (bitsOf n v) = v := by
  induction n generalizing v with
  | zero => simp only [Nat.pow_zero] at h; simp [bitsOf, bitsToNat]; omega
  | succ n ih =>
    have h2 : v / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
    have h3 : v % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [bitsOf, bitsToNat, ih (v / 2) h2]
    have h4 := Nat.div_add_mod v 2
    split
    · rename_i hb
      simp only [beq_iff_eq] at hb
      omega
    · rename_i hb
      simp only [beq_iff_eq] at hb
      omega

/-- The byte with value `v`, if `v` is representable. -/
def ofNat (v : Nat) : Option (Byte M) :=
  if v < 2 ^ M.charBit then some ⟨bitsOf M.charBit v, bitsOf_length _ _⟩ else none

instance : Inhabited (Byte M) := ⟨bitsOf M.charBit 0, bitsOf_length _ _⟩

/-- Value of a byte, an integer in `[0, 2^charBit)`. -/
def value (b : Byte M) : Nat := bitsToNat b.1

theorem value_lt (b : Byte M) : value M b < 2 ^ M.charBit := by
  have h := bitsToNat_lt b.1
  rw [b.2] at h
  exact h

/-- Round trip: `value (ofNat v) = v` for every representable `v`. -/
theorem value_ofNat {v : Nat} (h : v < 2 ^ M.charBit) : value M (ofNat M v).get! = v := by
  simp only [ofNat, value]
  split
  · rename_i h'
    exact bitsToNat_bitsOf _ _ h'
  · rename_i h'
    exact absurd h h'

theorem bitsOf_bitsToNat (l : List Bool) : bitsOf l.length (bitsToNat l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have key : ∀ c x : Nat, c < 2 → (c + 2 * x) % 2 = c ∧ (c + 2 * x) / 2 = x := by
      intro c x hc
      have := Nat.div_add_mod (c + 2 * x) 2
      omega
    simp only [bitsToNat, bitsOf, List.length_cons]
    have hc : (if b then 1 else 0) < 2 := by cases b <;> decide
    have k := key (if b then 1 else 0) (bitsToNat bs) hc
    rw [k.1, k.2, ih]
    cases b <;> rfl

/-- Round trip: every byte is the byte of its value. -/
theorem ofNat_value (b : Byte M) : ofNat M (value M b) = some b := by
  have h : value M b < 2 ^ M.charBit := value_lt M b
  simp only [ofNat]
  rw [ite_eq_left h]
  apply congrArg some
  apply Subtype.ext
  have e := bitsOf_bitsToNat b.1
  rw [b.2] at e
  exact e

/-- The `UTF-8` code units are eight-bit, so a byte has at least 256 values. -/
theorem byte_values_ge_256 : 256 ≤ 2 ^ M.charBit := by
  calc 256 = 2 ^ 8 := by decide
    _ ≤ 2 ^ M.charBit := Nat.pow_le_pow_right (by decide) M.charBit_ge

/-- Distinct elements of the basic literal character set are encoded in
distinct bytes ([intro.memory]/1, via [lex.charset]/5). -/
theorem literal_bytes_injective {c d : CppStd.Lex.TChar}
    (hc : c ∈ CppStd.Lex.basicLiteralCharset) (hd : d ∈ CppStd.Lex.basicLiteralCharset)
    (h : M.ordinary.encode c = M.ordinary.encode d) : c = d :=
  M.ordinary.basic_injective c hc d hd h

end MemoryModel

/-! ## [intro.memory]/1 Addresses -/

/-- Address of a byte: its index within the memory available to the program
([intro.memory]/1). An address is the index of a byte: a natural number. -/
abbrev Address := Nat

/-- A sequence of contiguous bytes ([intro.memory]/1). -/
structure Region where
  /-- Address of the first byte. -/
  start : Nat
  /-- Number of bytes. -/
  len : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Region

/-- The addresses of the region. -/
def addresses (r : Region) : List Nat := (List.range r.len).map (· + r.start)

/-- `a` is the address of a byte in the region. -/
def Contains (r : Region) (a : Nat) : Prop := r.start ≤ a ∧ a < r.start + r.len

theorem mem_addresses_iff (r : Region) (a : Nat) : a ∈ r.addresses ↔ r.Contains a := by
  constructor
  · intro h
    simp only [addresses, List.mem_map, List.mem_range] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    show a ∈ (List.range r.len).map (· + r.start)
    rw [List.mem_map]
    have hl : a - r.start < r.len := by omega
    have e : a - r.start + r.start = a := Nat.sub_add_cancel h1
    refine ⟨a - r.start, ?_, e⟩
    rw [List.mem_range]
    exact hl

/-- Region `s` lies entirely within region `r`. -/
def Fits (s r : Region) : Prop := r.start ≤ s.start ∧ s.start + s.len ≤ r.start + r.len

/-- The two regions share no byte. -/
def Disjoint (r s : Region) : Prop :=
  r.start + r.len ≤ s.start ∨ s.start + s.len ≤ r.start

theorem disjoint_comm (r s : Region) : Disjoint r s → Disjoint s r := by
  rintro (h | h)
  · exact Or.inr h
  · exact Or.inl h

/-- Two disjoint regions share no address. -/
theorem disjoint_addresses {r s : Region} (h : Disjoint r s) {a : Nat}
    (hr : r.Contains a) (hs : s.Contains a) : False := by
  rcases hr with ⟨hr1, hr2⟩
  rcases hs with ⟨hs1, hs2⟩
  rcases h with h | h
  · omega
  · omega

/-- Fitting is transitive. -/
theorem fits_trans {s r t : Region} (h1 : s.Fits r) (h2 : r.Fits t) : s.Fits t := by
  rcases h1 with ⟨a, b⟩
  rcases h2 with ⟨c, d⟩
  exact ⟨by omega, by omega⟩

end Region

/-- The memory available to a C++ program ([intro.memory]/1): one or more
sequences of contiguous bytes. -/
structure Memory (M : MemoryModel) where
  /-- The sequences of contiguous bytes; at least one. -/
  regions : List Region
  nonempty : regions ≠ []
  /-- Distinct sequences do not share a byte. -/
  disjoint : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → r.Disjoint s
  /-- The value of the byte at each address. -/
  byte : Address → MemoryModel.Byte M

namespace Memory

variable (M : MemoryModel) (mem : Memory M)

/-- A byte of the program's memory: an address together with the proof that
some sequence of the memory contains it. -/
structure ByteLoc where
  /-- The unique address of the byte ([intro.memory]/1). -/
  addr : Nat
  contained : ∃ r ∈ mem.regions, r.Contains addr

/-- Every byte has a unique address: byte locations with equal addresses are
the same byte ([intro.memory]/1). -/
theorem ByteLoc.addr_inj (a b : mem.ByteLoc) (h : a.addr = b.addr) : a = b := by
  cases a; cases b; simp only [ByteLoc.mk.injEq]; exact h

/-- Two bytes with distinct addresses are distinct. -/
theorem ByteLoc.ne_of_addr_ne (a b : mem.ByteLoc) (h : a.addr ≠ b.addr) : a ≠ b := by
  intro e; exact h (congrArg (fun x : mem.ByteLoc => x.addr) e)

/-- The region containing a byte is unique. -/
theorem ByteLoc.region_unique (a : mem.ByteLoc) {r s : Region}
    (hr : r ∈ mem.regions) (hcr : r.Contains a.addr)
    (hs : s ∈ mem.regions) (hcs : s.Contains a.addr) : r = s := by
  rcases Classical.em (r = s) with h | hne
  · exact h
  · have hd : r.Disjoint s := mem.disjoint r hr s hs hne
    exact (Region.disjoint_addresses hd hcr hcs).elim

/-- The value stored in a byte. -/
def ByteLoc.value (b : mem.ByteLoc) : Nat := MemoryModel.value M (mem.byte b.addr)

end Memory

/-! ## [intro.memory]/3–5 Memory locations -/

/-- The members of a class, as far as memory locations are concerned
([intro.memory]/3). A member is either a bit-field of a given width or a
non-bit-field; a non-bit-field of non-scalar type has nested members, which
form memory locations of their own. -/
inductive Layout where
  /-- A non-bit-field member of non-scalar type, with its nested members. -/
  | compound (name : String) (children : List Layout)
  /-- A non-bit-field member of scalar type: it occupies one memory location. -/
  | scalar (name : String)
  /-- A bit-field of the given width; width 0 is a zero-length bit-field. -/
  | bitfield (name : String) (width : Nat)
  deriving Repr, Inhabited

/-- A memory location ([intro.memory]/3): the storage occupied by the object
representation of a scalar object that is not a bit-field, or of a maximal
sequence of adjacent bit-fields all having nonzero width. -/
inductive MemoryLocation where
  /-- The storage of a non-bit-field member of scalar type. -/
  | scalar (name : String)
  /-- A maximal sequence of adjacent bit-fields of nonzero width (nonempty). -/
  | bitfields (names : List String)
  deriving Repr, DecidableEq, Inhabited

namespace Layout

/-- A member of a class in a flat form: each member is an atom, and a nested
member list is bracketed by a boundary atom that ends any run of bit-fields. -/
inductive Atom where
  /-- A non-bit-field member of scalar type. -/
  | scalar (name : String)
  /-- A bit-field of the given width. -/
  | bitfield (name : String) (width : Nat)
  /-- Start of a non-bit-field member of non-scalar type. -/
  | boundary
  deriving Repr, DecidableEq, Inhabited

/-- The atoms of a member: a nested member list becomes a boundary followed by
the atoms of its members ([intro.memory]/3–4]). -/
def atoms : Layout → List Atom
  | .compound _ cs => .boundary :: cs.flatMap atoms
  | .scalar n => [.scalar n]
  | .bitfield n w => [.bitfield n w]

/-- The atoms of a list of members. -/
def atomsList (l : List Layout) : List Atom := l.flatMap atoms

/-- The memory location for a run of adjacent bit-fields: nothing if the run
is empty. -/
def flush (run : List String) : List MemoryLocation :=
  if run = [] then [] else [.bitfields run]

/-- Memory locations of a list of atoms, given the run of adjacent nonzero
width bit-fields accumulated so far. A zero-width bit-field, a boundary, a
scalar member or the end of the list ends a run ([intro.memory]/3–4]). -/
def locations : List Atom → List String → List MemoryLocation
  | [], run => flush run
  | .boundary :: rest, run => flush run ++ locations rest []
  | .bitfield n w :: rest, run =>
      if w = 0 then flush run ++ locations rest []
      else locations rest (run ++ [n])
  | .scalar n :: rest, run => flush run ++ .scalar n :: locations rest []

/-- The memory locations of a list of sibling members. -/
def allLocations (l : List Layout) : List MemoryLocation := locations (atomsList l) []

/-- A bit-field location produced by `flush` is the whole run, and the run is
nonempty. -/
theorem flush_mem {run ns : List String} (h : MemoryLocation.bitfields ns ∈ flush run) :
    ns = run ∧ run ≠ [] := by
  unfold flush at h
  split at h
  · exact absurd h (by simp)
  · rename_i hne
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨rfl, hne⟩
    · simp at h

/-- Every bit-field location is a nonempty run of bit-fields. -/
theorem locations_bitfields_nonempty (l : List Atom) : ∀ run ns,
    MemoryLocation.bitfields ns ∈ locations l run → ns ≠ [] := by
  induction l with
  | nil => intro run ns h; rcases flush_mem h with ⟨rfl, hne⟩; exact hne
  | cons a rest ih =>
      cases a with
      | boundary =>
          intro run ns h
          simp only [locations, List.mem_append] at h
          rcases h with h | h
          · rcases flush_mem h with ⟨rfl, hne⟩; exact hne
          · exact ih _ _ h
      | scalar n =>
          intro run ns h
          simp only [locations, List.mem_append] at h
          rcases h with h | h
          · rcases flush_mem h with ⟨rfl, hne⟩; exact hne
          · rcases List.mem_cons.mp h with h | h
            · exact MemoryLocation.noConfusion h
            · exact ih _ _ h
      | bitfield n w =>
          intro run ns h
          simp only [locations] at h
          split at h
          · simp only [List.mem_append] at h
            rcases h with h | h
            · rcases flush_mem h with ⟨rfl, hne⟩; exact hne
            · exact ih _ _ h
          · exact ih _ _ h

end Layout

/-- The class of the example in [intro.memory]/5:
`struct { char a; int b:5, c:11, :0, d:8; struct {int ee:8;} e; };`. -/
def exampleLayout : List Layout :=
  [.scalar "a", .bitfield "b" 5, .bitfield "c" 11, .bitfield "" 0, .bitfield "d" 8,
    .compound "e" [.bitfield "ee" 8]]

-- [intro.memory]/5: the example contains four separate memory locations; the
-- bit-fields `b` and `c` together occupy the fourth.
#guard Layout.allLocations exampleLayout =
  [.scalar "a", .bitfields ["b", "c"], .bitfields ["d"], .bitfields ["ee"]]

-- [intro.memory]/4: two bit-fields separated by a zero-width bit-field are in
-- separate memory locations.
#guard Layout.allLocations [.bitfield "b" 5, .bitfield "" 0, .bitfield "d" 8] =
  [.bitfields ["b"], .bitfields ["d"]]

-- [intro.memory]/4: a bit-field and an adjacent non-bit-field are in separate
-- memory locations.
#guard Layout.allLocations [.bitfield "b" 5, .scalar "a"] =
  [.bitfields ["b"], .scalar "a"]

example : MemoryLocation.scalar "a" ≠ MemoryLocation.bitfields ["b", "c"] := by
  decide

/-! ## [intro.memory]/3 Threads -/

/-- An access to a memory location by a thread of execution. -/
structure Access where
  /-- The thread of execution performing the access. -/
  thread : Nat
  /-- The memory location accessed. -/
  loc : MemoryLocation
  /-- Whether the access modifies the location. -/
  isWrite : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Two accesses interfere iff they are performed by different threads, touch
the same memory location and at least one of them is a modification. -/
def Access.conflicts (x y : Access) : Bool :=
  (x.thread != y.thread) && (x.loc == y.loc) && (x.isWrite || y.isWrite)

/-- [intro.memory]/3: two or more threads of execution can access separate
memory locations without interfering with each other. -/
theorem Access.separate_no_conflict {x y : Access} (h : x.loc ≠ y.loc) :
    x.conflicts y = false := by
  have e : (x.loc == y.loc) = false := by
    rcases Bool.eq_false_or_eq_true (x.loc == y.loc) with h' | h'
    · exact absurd (beq_iff_eq.mp h') h
    · exact h'
  simp only [conflicts, e, Bool.and_false, Bool.false_and]

/-- Conflicting accesses touch the same memory location. -/
theorem Access.conflicts_same_loc {x y : Access} (h : x.conflicts y = true) :
    x.loc = y.loc := by
  simp only [conflicts, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

end CppStd.Basic.Part03

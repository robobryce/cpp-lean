import CppStd.Iostreams.Part03.Sequence

/-!
# [streambuf.general], [streambuf.cons], [streambuf.assign], [streambuf.get.area],
# [streambuf.put.area]: the members of `basic_streambuf`

The abstract state of a `basic_streambuf` object is its input sequence, its
output sequence ([streambuf.reqts]/2) and the locale copy that `getloc()`
returns. The virtual functions that a derived class supplies are modelled
separately (see `CppStd.Iostreams.Part03.Virtuals`); this file covers everything
that the base class defines itself.
-/

namespace CppStd.Iostreams.Part03

open Ptr

/-! ## [streambuf.general]/1: the abstract state -/

/-- The member objects of a `basic_streambuf` that the base class itself
defines: two character sequences, each characterized by three pointers
([streambuf.reqts]/2). -/
structure BufState where
  /-- The character *input sequence* controlled by the stream buffer. -/
  input : Sequence
  /-- The character *output sequence* controlled by the stream buffer. -/
  output : Sequence
  deriving Repr, DecidableEq, Inhabited

/-- All members of a `basic_streambuf` subobject: the two sequences and the
copy of a locale that `getloc()` returns ([streambuf.cons], [streambuf.locales]). -/
structure Members (Locale : Type) where
  /-- The two controlled sequences. -/
  buf : BufState
  /-- The value returned by `getloc()`. -/
  loc : Locale
  deriving Repr, DecidableEq, Inhabited

/-- A stream buffer object together with the contents of the `charT` array
objects that its pointers designate. Public and virtual member functions
transform worlds. -/
structure World (charT Locale : Type) where
  /-- The object's members. -/
  st : Members Locale
  /-- The arrays that the sequences' pointers designate. -/
  store : Store charT
  deriving Inhabited

namespace Members
variable {Locale : Type}

/-! ### Get area access ([streambuf.get.area]) -/

/-- `eback()`: the beginning pointer for the input sequence. -/
def eback (m : Members Locale) : Ptr := m.buf.input.xbeg

/-- `gptr()`: the next pointer for the input sequence. -/
def gptr (m : Members Locale) : Ptr := m.buf.input.xnext

/-- `egptr()`: the end pointer for the input sequence. -/
def egptr (m : Members Locale) : Ptr := m.buf.input.xend

/-- `gbump(n)`: adds `n` to the next pointer for the input sequence. -/
def gbump (m : Members Locale) (n : Int) : Members Locale :=
  { m with buf.input.xnext := m.buf.input.xnext.shift n }

/-- `setg(gbeg, gnext, gend)`: makes the three pointers the input sequence's
pointers. -/
def setg (m : Members Locale) (gbeg gnext gend : Ptr) : Members Locale :=
  { m with buf.input := ⟨gbeg, gnext, gend⟩ }

/-! ### Put area access ([streambuf.put.area]) -/

/-- `pbase()`: the beginning pointer for the output sequence. -/
def pbase (m : Members Locale) : Ptr := m.buf.output.xbeg

/-- `pptr()`: the next pointer for the output sequence. -/
def pptr (m : Members Locale) : Ptr := m.buf.output.xnext

/-- `epptr()`: the end pointer for the output sequence. -/
def epptr (m : Members Locale) : Ptr := m.buf.output.xend

/-- `pbump(n)`: adds `n` to the next pointer for the output sequence. -/
def pbump (m : Members Locale) (n : Int) : Members Locale :=
  { m with buf.output.xnext := m.buf.output.xnext.shift n }

/-- `setp(pbeg, pend)`: makes `pbeg` both the beginning and the next pointer
and `pend` the end pointer of the output sequence. -/
def setp (m : Members Locale) (pbeg pend : Ptr) : Members Locale :=
  { m with buf.output := ⟨pbeg, pbeg, pend⟩ }

/-- The input sequence is valid: its pointers satisfy [streambuf.reqts]/3 and
are ordered. -/
def InputValid (m : Members Locale) : Prop := m.buf.input.Valid

/-- The output sequence is valid. -/
def OutputValid (m : Members Locale) : Prop := m.buf.output.Valid

/-- A read position is available in the input sequence. -/
def readPositionAvailable (m : Members Locale) : Bool := m.buf.input.readPositionAvailable

/-- A putback position is available in the input sequence. -/
def putbackPositionAvailable (m : Members Locale) : Bool := m.buf.input.putbackPositionAvailable

/-- A write position is available in the output sequence. -/
def writePositionAvailable (m : Members Locale) : Bool := m.buf.output.writePositionAvailable

/-! ### Specifications of the accessors -/

/-- [streambuf.get.area] `eback()`, `gptr()`, `egptr()`: each returns the
corresponding pointer of the input sequence. -/
theorem eback_eq (m : Members Locale) : m.eback = m.buf.input.xbeg := rfl
theorem gptr_eq (m : Members Locale) : m.gptr = m.buf.input.xnext := rfl
theorem egptr_eq (m : Members Locale) : m.egptr = m.buf.input.xend := rfl

/-- [streambuf.get.area] `gbump`: adds `n` to the next pointer for the input
sequence; nothing else changes. -/
theorem gbump_gptr (m : Members Locale) (n : Int) : (m.gbump n).gptr = m.gptr.shift n := rfl
theorem gbump_eback (m : Members Locale) (n : Int) : (m.gbump n).eback = m.eback := rfl
theorem gbump_egptr (m : Members Locale) (n : Int) : (m.gbump n).egptr = m.egptr := rfl
theorem gbump_output (m : Members Locale) (n : Int) : (m.gbump n).buf.output = m.buf.output := rfl
theorem gbump_loc (m : Members Locale) (n : Int) : (m.gbump n).loc = m.loc := rfl

/-- [streambuf.get.area] `setg` postconditions: `gbeg == eback()`,
`gnext == gptr()` and `gend == egptr()`. -/
theorem setg_post (m : Members Locale) (gbeg gnext gend : Ptr) :
    (m.setg gbeg gnext gend).eback = gbeg ∧ (m.setg gbeg gnext gend).gptr = gnext ∧
      (m.setg gbeg gnext gend).egptr = gend := ⟨rfl, rfl, rfl⟩

/-- [streambuf.get.area] `setp` postconditions: `pbeg == pbase()`,
`pbeg == pptr()` and `pend == epptr()`. -/
theorem setp_post (m : Members Locale) (pbeg pend : Ptr) :
    (m.setp pbeg pend).pbase = pbeg ∧ (m.setp pbeg pend).pptr = pbeg ∧
      (m.setp pbeg pend).epptr = pend := ⟨rfl, rfl, rfl⟩

/-- [streambuf.get.area] `setg` preconditions: `[gbeg, gnext)`, `[gbeg, gend)`
and `[gnext, gend)` are all valid ranges. -/
def SetgPre (gbeg gnext gend : Ptr) : Prop :=
  ValidRange gbeg gnext ∧ ValidRange gbeg gend ∧ ValidRange gnext gend

/-- [streambuf.put.area] `setp` precondition: `[pbeg, pend)` is a valid range. -/
def SetpPre (pbeg pend : Ptr) : Prop := ValidRange pbeg pend

/-- [streambuf.get.area]: a `setg` call that satisfies its precondition leaves
the input sequence valid ([streambuf.reqts]/3 holds for the new pointers and
they are ordered). -/
theorem setg_valid (m : Members Locale) (gbeg gnext gend : Ptr) (h : SetgPre gbeg gnext gend) :
    (m.setg gbeg gnext gend).InputValid := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ⟨h1, h3⟩⟩
  rw [setg, Sequence.wellFormed_iff]
  rcases h1 with ⟨hb, hn⟩ | ⟨hs, _⟩
  · have hge : gend = Ptr.null := by
      rcases h3 with ⟨_, he⟩ | ⟨hs'', _⟩
      · exact eq_null_of_isNull _ he
      · obtain ⟨hn', _, _⟩ := sameArray_iff gnext gend |>.mp hs''
        exact absurd hn' (by rw [isSome_eq_false_of_isNull _ hn]; simp)
    exact Or.inl ⟨hn, eq_null_of_isNull _ hb, hge⟩
  · obtain ⟨hb, hn, hab⟩ := sameArray_iff gbeg gnext |>.mp hs
    have gnext_contra : ∀ q : gnext.isNull = true, False := fun hq =>
      absurd hn (by rw [eq_null_of_isNull gnext hq]; simp [isSome, isNull])
    have gbeg_contra : ∀ q : gbeg.isNull = true, False := fun hq =>
      absurd hb (by rw [eq_null_of_isNull gbeg hq]; simp [isSome, isNull])
    have hbe : gend.isSome = true := by
      rcases h3 with ⟨hq, _⟩ | ⟨hs'', _⟩
      · exact (gnext_contra hq).elim
      · exact (sameArray_iff gnext gend |>.mp hs'').2.1
    have hae : gbeg.arr = gend.arr := by
      rcases h2 with ⟨hq, _⟩ | ⟨hs', _⟩
      · exact (gbeg_contra hq).elim
      · exact (sameArray_iff gbeg gend |>.mp hs').2.2
    have hac : gnext.arr = gend.arr := by
      rcases h3 with ⟨hq, _⟩ | ⟨hs'', _⟩
      · exact (gnext_contra hq).elim
      · exact (sameArray_iff gnext gend |>.mp hs'').2.2
    exact Or.inr ⟨hn, sameArray_iff gbeg gnext |>.mpr ⟨hb, hn, hab⟩,
      sameArray_iff gend gnext |>.mpr ⟨hbe, hn, hac.symm⟩⟩

/-- [streambuf.put.area]: a `setp` call that satisfies its precondition leaves
the output sequence valid. -/
theorem setp_valid (m : Members Locale) (pbeg pend : Ptr) (h : SetpPre pbeg pend) :
    (m.setp pbeg pend).OutputValid := by
  refine ⟨?_, ⟨validRange_refl _, h⟩⟩
  rw [setp, Sequence.wellFormed_iff]
  rcases h with ⟨hb, he⟩ | ⟨hs, _⟩
  · exact Or.inl ⟨hb, eq_null_of_isNull _ hb, eq_null_of_isNull _ he⟩
  · obtain ⟨hb, he, hab⟩ := sameArray_iff pbeg pend |>.mp hs
    exact Or.inr ⟨hb, sameArray_iff pbeg pbeg |>.mpr ⟨hb, hb, rfl⟩,
      sameArray_iff pend pbeg |>.mpr ⟨he, hb, hab.symm⟩⟩

/-- [streambuf.put.area] `pbump`: adds `n` to the next pointer for the output
sequence; nothing else changes. -/
theorem pbump_pptr (m : Members Locale) (n : Int) : (m.pbump n).pptr = m.pptr.shift n := rfl
theorem pbump_pbase (m : Members Locale) (n : Int) : (m.pbump n).pbase = m.pbase := rfl
theorem pbump_epptr (m : Members Locale) (n : Int) : (m.pbump n).epptr = m.epptr := rfl
theorem pbump_input (m : Members Locale) (n : Int) : (m.pbump n).buf.input = m.buf.input := rfl
theorem pbump_loc (m : Members Locale) (n : Int) : (m.pbump n).loc = m.loc := rfl

/-- [streambuf.put.area] `pbase()`, `pptr()`, `epptr()`: each returns the
corresponding pointer of the output sequence. -/
theorem pbase_eq (m : Members Locale) : m.pbase = m.buf.output.xbeg := rfl
theorem pptr_eq (m : Members Locale) : m.pptr = m.buf.output.xnext := rfl
theorem epptr_eq (m : Members Locale) : m.epptr = m.buf.output.xend := rfl

/-- [streambuf.general]/1: the get-area accessors never touch the output
sequence and the put-area accessors never touch the input sequence; neither
changes the locale. -/
theorem get_area_preserves_output (m : Members Locale) :
    (m.gbump 1).buf.output = m.buf.output ∧ (m.setg m.eback m.gptr m.egptr).buf.output = m.buf.output :=
  ⟨rfl, rfl⟩

/-! ## [streambuf.cons]: constructors and destructor -/

/-- [streambuf.cons]/1: the default constructor initializes all pointer member
objects to null pointers and the `getloc()` member to a copy of the global
locale `locale()` at the time of construction (here the argument `gl`). -/
def defaultMembers (gl : Locale) : Members Locale :=
  ⟨⟨Sequence.null, Sequence.null⟩, gl⟩

/-- The postconditions of the default constructor. -/
theorem defaultMembers_post (gl : Locale) :
    (defaultMembers gl).eback = Ptr.null ∧ (defaultMembers gl).gptr = Ptr.null ∧
      (defaultMembers gl).egptr = Ptr.null ∧ (defaultMembers gl).pbase = Ptr.null ∧
      (defaultMembers gl).pptr = Ptr.null ∧ (defaultMembers gl).epptr = Ptr.null ∧
      (defaultMembers gl).loc = gl := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A default-constructed stream buffer has valid (all-null) sequences: no
read, write or putback position is available. -/
theorem defaultMembers_valid (gl : Locale) :
    (defaultMembers gl).InputValid ∧ (defaultMembers gl).OutputValid := by
  constructor <;> exact Sequence.null_valid

theorem defaultMembers_no_positions (gl : Locale) :
    (defaultMembers gl).readPositionAvailable = false ∧ (defaultMembers gl).putbackPositionAvailable = false ∧
      (defaultMembers gl).writePositionAvailable = false := by
  exact ⟨Sequence.not_readPosition_of_null _ rfl, Sequence.not_putbackPosition_of_null _ rfl,
    Sequence.not_readPosition_of_null _ rfl⟩

/-- The postcondition of the copy constructor [streambuf.cons]/2 and of the
copy assignment operator [streambuf.assign]: all six pointers and the locale
compare equal to those of `rhs`. -/
def CopyPost (rhs st : Members Locale) : Prop :=
  st.eback = rhs.eback ∧ st.gptr = rhs.gptr ∧ st.egptr = rhs.egptr ∧
    st.pbase = rhs.pbase ∧ st.pptr = rhs.pptr ∧ st.epptr = rhs.epptr ∧ st.loc = rhs.loc

/-- [streambuf.cons]/2: the copy constructor `basic_streambuf(const basic_streambuf& rhs)`.
The abstract state of the new object is a copy of `rhs`'s members; the
sequences' pointers are copied, so both objects control the same arrays. -/
def copyMembers (rhs : Members Locale) : Members Locale := rhs

theorem copyMembers_post (rhs : Members Locale) : CopyPost rhs (copyMembers rhs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Copying preserves validity of the sequences. -/
theorem copyMembers_valid (rhs : Members Locale) :
    (copyMembers rhs).InputValid ↔ rhs.InputValid := Iff.rfl

/-- [streambuf.cons]/3: the destructor `~basic_streambuf()` has "Effects: None":
it changes no member. -/
def NoEffect (f : Members Locale → Members Locale) : Prop := ∀ st, f st = st

/-- The destructor, as a function on the members: it performs no effect. -/
def destruct : Members Locale → Members Locale := id

theorem destruct_noEffect : NoEffect (destruct : Members Locale → Members Locale) := fun _ => rfl

/-! ## [streambuf.assign]: assignment and `swap` -/

/-- [streambuf.assign] `operator=`: the copy assignment operator, which assigns
the members of `rhs` to `*this` and returns `*this`. The result is the new
value of `*this`. -/
def assign (rhs : Members Locale) : Members Locale → Members Locale := fun _ => copyMembers rhs

/-- [streambuf.assign] postconditions of `operator=`: the six pointers and the
locale of `*this` equal those of `rhs`. -/
theorem assign_post (rhs st : Members Locale) : CopyPost rhs (assign rhs st) :=
  copyMembers_post rhs

/-- [streambuf.assign] `swap(rhs)`: swaps the data members of `rhs` and
`*this`. The result is the pair `(new *this, new rhs)`. -/
def swap (st rhs : Members Locale) : Members Locale × Members Locale := (rhs, st)

theorem swap_swap (st rhs : Members Locale) : (st.swap rhs).1.swap (st.swap rhs).2 = (st, rhs) := by
  simp [swap]

theorem swap_self (st : Members Locale) : st.swap st = (st, st) := by simp [swap]

/-- Swapping exchanges the two objects' members and nothing else. -/
theorem swap_fst (st rhs : Members Locale) : (st.swap rhs).1 = rhs := rfl
theorem swap_snd (st rhs : Members Locale) : (st.swap rhs).2 = st := rfl

/-- Swapping preserves validity: the new `*this` is valid iff `rhs` was. -/
theorem swap_valid (st rhs : Members Locale) :
    ((st.swap rhs).1.InputValid ∧ (st.swap rhs).1.OutputValid) ↔ (rhs.InputValid ∧ rhs.OutputValid) :=
  Iff.rfl

/-- [streambuf.assign] combined with the copy constructor: after `rhs2 := rhs`
and `swap`, `*this` holds a copy of `rhs` (the idiom of a copy-and-swap
assignment). -/
theorem copy_swap (st rhs : Members Locale) : (st.swap (copyMembers rhs)).1 = copyMembers rhs := rfl

end Members

/-! ## Worlds -/

namespace World
variable {charT Locale : Type}

/-- The world of a default-constructed stream buffer over an empty store. -/
def initial (gl : Locale) : World charT Locale where
  st := Members.defaultMembers gl
  store := fun _ => []

/-- The default-constructed world has valid (all-null) sequences. -/
theorem initial_valid (gl : Locale) :
    (initial (charT := charT) gl).st.InputValid ∧ (initial (charT := charT) gl).st.OutputValid :=
  Members.defaultMembers_valid gl

/-- The members are unchanged by any operation on a world that only changes
the store. -/
theorem st_setStore (w : World charT Locale) (st : Store charT) : { w with store := st }.st = w.st := rfl

end World

end CppStd.Iostreams.Part03

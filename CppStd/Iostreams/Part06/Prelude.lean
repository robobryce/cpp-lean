import CppStd.Core

/-!
# Parameters for [string.streams]

The string stream classes of [string.streams] are templates over a character
type `charT`, a character traits class, an allocator and (through their base
classes) a locale. Those parts of the draft are owned by other subclauses; here
they are explicit parameters with the properties [string.streams] relies on.
-/

namespace CppStd.Iostreams.Part06

/-! ## [ios.openmode]: `ios_base::openmode` -/

/-- `ios_base::openmode`, a bitmask type ([ios.openmode]) whose elements are
`app`, `ate`, `binary`, `in`, `out`, `trunc`. Only `in`, `out` and `ate` are
used by [string.streams]; the other three bits are carried so that the
`which` argument of a constructor can be stored unchanged in `mode`. -/
structure OpenMode where
  /-- `ios_base::app`. -/
  app : Bool := false
  /-- `ios_base::ate`. -/
  ate : Bool := false
  /-- `ios_base::binary`. -/
  binary : Bool := false
  /-- `ios_base::in`. -/
  rd : Bool := false
  /-- `ios_base::out`. -/
  wr : Bool := false
  /-- `ios_base::trunc`. -/
  trunc : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace OpenMode

/-- `ios_base::app`. -/
def appMode : OpenMode := { app := true }
/-- `ios_base::ate`. -/
def ateMode : OpenMode := { ate := true }
/-- `ios_base::binary`. -/
def binaryMode : OpenMode := { binary := true }
/-- `ios_base::in`. -/
def inMode : OpenMode := { rd := true }
/-- `ios_base::out`. -/
def outMode : OpenMode := { wr := true }
/-- `ios_base::trunc`. -/
def truncMode : OpenMode := { trunc := true }

/-- Bitwise union of two openmode values (`which | ios_base::in`). -/
def union (a b : OpenMode) : OpenMode :=
  { app := a.app || b.app, ate := a.ate || b.ate, binary := a.binary || b.binary,
    rd := a.rd || b.rd, wr := a.wr || b.wr, trunc := a.trunc || b.trunc }

instance : Add OpenMode := ⟨union⟩

/-- `ios_base::in | ios_base::out`, the default `which` of `basic_stringbuf`
and `basic_stringstream`. -/
def inOut : OpenMode := inMode + outMode

@[simp] theorem union_self (a : OpenMode) : a + a = a := by
  simp only [HAdd.hAdd, Add.add, union, Bool.or_self]
@[simp] theorem union_comm (a b : OpenMode) : a + b = b + a := by
  simp only [HAdd.hAdd, Add.add, union, Bool.or_comm]
@[simp] theorem union_assoc (a b c : OpenMode) : a + b + c = a + (b + c) := by
  simp only [HAdd.hAdd, Add.add, union, Bool.or_assoc]

/-- `mode & ios_base::out` is nonzero ([stringbuf.virtuals] pbackfail/overflow). -/
def hasOut (m : OpenMode) : Bool := m.wr
/-- `mode & ios_base::in` is nonzero. -/
def hasIn (m : OpenMode) : Bool := m.rd

/-- `in | out` has both bits set and nothing else. -/
example : inOut.rd = true ∧ inOut.wr = true ∧ inOut.ate = false := by decide

end OpenMode

/-! ## [char.traits.require]: `char_traits<charT>` as a parameter -/

/-- The parts of `char_traits<charT>` ([char.traits.require]) that
[stringbuf.virtuals] uses: `int_type`, `eof()`, `to_char_type`,
`to_int_type`, `not_eof`. Character and `int_type` equality is the
decidable equality of the parameter types (the traits requirements make
`eq` and `eq_int_type` equivalences that agree with it). -/
structure CharTraits (α ι : Type) [DecidableEq α] [DecidableEq ι] where
  /-- `traits::eof()`. -/
  eof : ι
  /-- `traits::to_char_type(c)`. -/
  toCharType : ι → α
  /-- `traits::to_int_type(c)`. -/
  toIntType : α → ι
  /-- `traits::not_eof(c)`. -/
  notEof : ι → ι
  /-- [char.traits.require]: `to_int_type(c)` never equals `eof()`. -/
  toIntType_ne_eof : ∀ c, toIntType c ≠ eof
  /-- [char.traits.require]: `eq(to_char_type(to_int_type(c)), c)`. -/
  toCharType_toIntType : ∀ c, toCharType (toIntType c) = c
  /-- [char.traits.require]: `not_eof(c)` never equals `eof()`. -/
  notEof_ne_eof : ∀ c, notEof c ≠ eof
  /-- [char.traits.require]: `not_eof(c)` equals `c` when `c` is not `eof()`. -/
  notEof_eq : ∀ c, c ≠ eof → notEof c = c

/-- `char_traits<char>::not_eof(c)` ([char.traits.specializations]): `c`, or
`0` if `c` is `eof()`. -/
def charNotEof (c : Int) : Int := if c = -1 then 0 else c

/-- `char_traits<char>` ([char.traits.specializations]): `int_type` is `int`,
`eof()` is `-1`, `to_int_type(c)` is the code of `c`. -/
def charTraits : CharTraits Char Int :=
  { eof := -1
    , toCharType := fun i => Char.ofNat i.toNat
    , toIntType := fun c => c.toNat
    , notEof := charNotEof
    , toIntType_ne_eof := fun c h => by
        have h0 : (0 : Int) ≤ Char.toNat c := by exact_mod_cast Nat.zero_le _
        omega
    , toCharType_toIntType := fun c => Char.ofNat_toNat c
    , notEof_ne_eof := by
        intro c h
        by_cases hc : c = -1
        · simp [charNotEof, hc] at h
        · simp [charNotEof, hc] at h
    , notEof_eq := fun c h => by simp [charNotEof, h] }

/-- Example: `char_traits<char>::to_int_type('A')` is 65 and `not_eof(eof())`
is not `eof()`. -/
example : charTraits.toIntType 'A' = 65 ∧ charTraits.notEof (-1) ≠ -1 := by
  refine ⟨by decide, charTraits.notEof_ne_eof (-1)⟩

/-! ## [allocator.requirements] as a parameter -/

/-- The allocator properties [stringbuf.assign] and [stringbuf.members]
refer to: `Allocator()` ([default.constructible]), the equality of
allocators, `propagate_on_container_swap` and `is_always_equal`
([allocator.requirements]). -/
structure AllocTraits (A : Type) [DecidableEq A] where
  /-- `Allocator()`. -/
  default : A
  /-- `allocator_traits<A>::propagate_on_container_swap::value`. -/
  propagateOnContainerSwap : Bool
  /-- `allocator_traits<A>::is_always_equal::value`. -/
  isAlwaysEqual : Bool
  /-- [allocator.requirements]: if `is_always_equal` is true, `a == b` for
  all allocators. -/
  isAlwaysEqual_eq : isAlwaysEqual = true → ∀ a b : A, a = b

/-! ## [ios.seekdir], [iostreams.limits.pos] as parameters -/

/-- `ios_base::seekdir` ([ios.seekdir]) with its three constants. -/
inductive SeekDir where
  /-- `ios_base::beg`. -/
  | beg
  /-- `ios_base::cur`. -/
  | cur
  /-- `ios_base::end`. -/
  | end
  deriving Repr, DecidableEq, Inhabited

/-- The result of a positioning operation ([stringbuf.virtuals]): either the
constructed `pos_type(newoff)` or `pos_type(off_type(-1))`. -/
structure PosType where
  /-- The `off_type` value the `pos_type` stores. -/
  off : Int
  deriving Repr, DecidableEq

/-- `pos_type(off_type(-1))`, the failure value. -/
def posFail : PosType := ⟨-1⟩

/-- The implementation-defined extent of `pos_type` ([iostreams.limits.pos]):
whether a `pos_type` constructed from a nonnegative `off_type` can represent
the resultant stream position. -/
structure PosTraits where
  /-- Largest offset a `pos_type` of this implementation can represent. -/
  maxPos : Nat
  /-- `pos_type(newoff)`, if such an object can represent `newoff`. -/
  mkPos : Int → Option PosType
  /-- A nonnegative offset up to `maxPos` is representable. -/
  mkPos_ok : ∀ n : Nat, n ≤ maxPos → mkPos n = some ⟨n⟩
  /-- Negative offsets (other than the failure value, which is always formed
  directly) are not representable. -/
  mkPos_neg : ∀ n : Int, n < 0 → mkPos n = none

/-- `pos_type(o)` where it can represent the position, `pos_type(off_type(-1))`
otherwise ([stringbuf.virtuals] seekoff /5). -/
def PosTraits.posOrFail (P : PosTraits) (o : Int) : PosType :=
  match P.mkPos o with
  | some p => p
  | none => posFail

/-! ## [sstream.syn]: header `<sstream>` synopsis and [string.streams]/1 -/

/-- One declaration of the header synopsis ([sstream.syn]). -/
inductive SynDecl where
  /-- A class template with its template parameter list. -/
  | classTemplate (name : String) (templateParams : List String)
  /-- `using name = T<charType>;`. -/
  | alias (name : String) (T : String) (charType : String)
  /-- A non-member function. -/
  | function (ret : String) (name : String) (params : List String) (noexcept : String)
  deriving Repr, DecidableEq

/-- The template parameter list `class charT, class traits = char_traits<charT>,
class Allocator = allocator<charT>` shared by the four class templates. -/
def streamTemplateParams : List String :=
  ["class charT", "class traits = char_traits<charT>", "class Allocator = allocator<charT>"]

/-- The synopsis of header `<sstream>` ([sstream.syn]). -/
def sstreamSynopsis : List SynDecl :=
  let buf := "basic_stringbuf"
  let istr := "basic_istringstream"
  let ostr := "basic_ostringstream"
  let str := "basic_stringstream"
  let swapBuf n := SynDecl.function "void" "swap"
    [s!"{n}<charT, traits, Allocator>& x", s!"{n}<charT, traits, Allocator>& y"]
  [ .classTemplate buf streamTemplateParams,
    swapBuf buf "noexcept(noexcept(x.swap(y)))",
    .alias "stringbuf" buf "char", .alias "wstringbuf" buf "wchar_t",
    .classTemplate istr streamTemplateParams,
    swapBuf istr "",
    .alias "istringstream" istr "char", .alias "wistringstream" istr "wchar_t",
    .classTemplate ostr streamTemplateParams,
    swapBuf ostr "",
    .alias "ostringstream" ostr "char", .alias "wostringstream" ostr "wchar_t",
    .classTemplate str streamTemplateParams,
    swapBuf str "",
    .alias "stringstream" str "char", .alias "wstringstream" str "wchar_t" ]

/-- [string.streams]/1: the header defines four class templates ... -/
theorem sstreamSynopsis_classTemplates :
    (sstreamSynopsis.filter (fun d => match d with | .classTemplate _ _ => true | _ => false)).map
      (fun d => match d with | .classTemplate n _ => n | _ => "") =
    ["basic_stringbuf", "basic_istringstream", "basic_ostringstream", "basic_stringstream"] := by
  decide

/-- ... and eight types: the `char` and `wchar_t` specializations of each. -/
theorem sstreamSynopsis_aliases :
    (sstreamSynopsis.filter (fun d => match d with | .alias _ _ _ => true | _ => false)).map
      (fun d => match d with | .alias n _ _ => n | _ => "") =
    ["stringbuf", "wstringbuf", "istringstream", "wistringstream", "ostringstream",
      "wostringstream", "stringstream", "wstringstream"] := by decide

/-- Each alias specializes one of the four class templates ([string.streams]/1:
"eight types that associate stream buffers with objects of class
`basic_string`") with `char` or `wchar_t`. -/
def SynDecl.aliasTargets : SynDecl → List (String × String)
  | .alias _ T c => [(T, c)]
  | _ => []

example : sstreamSynopsis.flatMap SynDecl.aliasTargets =
    [("basic_stringbuf", "char"), ("basic_stringbuf", "wchar_t"),
      ("basic_istringstream", "char"), ("basic_istringstream", "wchar_t"),
      ("basic_ostringstream", "char"), ("basic_ostringstream", "wchar_t"),
      ("basic_stringstream", "char"), ("basic_stringstream", "wchar_t")] := by
  decide

end CppStd.Iostreams.Part06

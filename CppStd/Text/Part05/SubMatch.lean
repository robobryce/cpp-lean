import CppStd.Text.Part05.Traits
/-!
# [re.submatch]: class template `sub_match`
-/

namespace CppStd.Text.Part05

/-! ### Iterators and strings (context from other subclauses) -/

/-- [bidirectional.iterators] (context): the model of a
`BidirectionalIterator` used by this unit: a position in an underlying
character sequence. -/
structure Iter (C : Type) where
  /-- The sequence the iterator points into. -/
  seq : List C
  /-- The offset from the start of that sequence. -/
  pos : Nat
  deriving DecidableEq, Repr

/-- [re.submatch.members]/1: a value-initialized iterator. -/
def Iter.valueInit {C : Type} : Iter C := ⟨[], 0⟩

/-- [iterator.requirements.general] (context): `[first, second)` is a valid
range. -/
def ValidRange {C : Type} (first second : Iter C) : Prop :=
  first.seq = second.seq ∧ first.pos ≤ second.pos ∧ second.pos ≤ second.seq.length

/-- [re.submatch.members]/3: `string_type(first, second)`: the characters
of the range `[first, second)`. -/
def range {C : Type} (first second : Iter C) : List C :=
  (first.seq.drop first.pos).take (second.pos - first.pos)

/-- [re.submatch.members]/2: `distance(first, second)` ([iterator.operations]). -/
def distance {C : Type} (first second : Iter C) : Int := (second.pos : Int) - (first.pos : Int)

/-- For a valid range, the string built from it has `distance` characters. -/
theorem range_length {C : Type} (first second : Iter C) (h : ValidRange first second) :
    ((range first second).length : Int) = distance first second := by
  obtain ⟨hs, h1, h2⟩ := h
  simp only [range, distance, List.length_take, List.length_drop, hs]
  omega

/-- [string.compare], [char.traits.require] (context):
`basic_string::compare`: lexicographic comparison by `traits::compare`
(given as the three-way comparison `cmp` of characters), a proper prefix
ordering first. The `int` result is represented by its sign (`IntResult`). -/
def stringCompare {C : Type} (cmp : C → C → Ordering) : List C → List C → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (cmp a b).then (stringCompare cmp as bs)

/-- [string.compare] (context): the `int` values `r` that `compare` may
return for a given ordering: negative, zero, or positive. -/
def IntResult (o : Ordering) (r : Int) : Prop :=
  match o with
  | .lt => r < 0
  | .eq => r = 0
  | .gt => r > 0

/-- [re.submatch.op]/2: `compare(...) == 0` holds exactly for `.eq`. -/
theorem intResult_zero (o : Ordering) : IntResult o 0 ↔ o = .eq := by
  cases o <;> simp [IntResult]

/-- When `traits::eq` agrees with equality, strings compare equal exactly
when they are equal. -/
theorem stringCompare_eq_iff {C : Type} (cmp : C → C → Ordering)
    (h : ∀ a b, cmp a b = .eq ↔ a = b) (s t : List C) :
    stringCompare cmp s t = .eq ↔ s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp [stringCompare]
  | cons a as ih =>
    cases t with
    | nil => simp [stringCompare]
    | cons b bs =>
      simp only [stringCompare, List.cons.injEq]
      cases hc : cmp a b with
      | eq =>
        have hab : a = b := (h a b).1 hc
        simp [Ordering.then, hab, ih]
      | lt =>
        have hab : a ≠ b := fun e => by rw [(h a b).2 e] at hc; cases hc
        simp [Ordering.then, hab]
      | gt =>
        have hab : a ≠ b := fun e => by rw [(h a b).2 e] at hc; cases hc
        simp [Ordering.then, hab]

/-! ### [re.submatch.general], [re.submatch.members] -/

/-- [re.submatch.general]/1 and synopsis: `sub_match<BidirectionalIterator>`
"denotes the sequence of characters matched by a particular marked
sub-expression": the `pair<BidirectionalIterator, BidirectionalIterator>`
base (`first`, `second`) and the member `bool matched`. `value_type` is `C`,
`iterator` is `Iter C`, `string_type` is `List C`, `difference_type` is
`Int`. -/
structure SubMatch (C : Type) where
  /-- `pair::first`. -/
  first : Iter C
  /-- `pair::second`. -/
  second : Iter C
  /-- `bool matched`. -/
  matched : Bool
  deriving DecidableEq, Repr

namespace SubMatch
variable {C : Type}

/-- [re.submatch.members]/1: `constexpr sub_match()`: "Value-initializes
the `pair` base class subobject and the member `matched`." -/
def ctor : SubMatch C := ⟨Iter.valueInit, Iter.valueInit, false⟩

/-- [re.submatch.members]/2: `length()`: "`matched ? distance(first,
second) : 0`". -/
def length (m : SubMatch C) : Int := if m.matched then distance m.first m.second else 0

/-- [re.submatch.members]/4: `str()`: "`matched ? string_type(first,
second) : string_type()`". -/
def str (m : SubMatch C) : List C := if m.matched then range m.first m.second else []

/-- [re.submatch.members]/3: `operator string_type()`: "`matched ?
string_type(first, second) : string_type()`". -/
def toStringType (m : SubMatch C) : List C := if m.matched then range m.first m.second else []

/-- [re.submatch.members]/3–/4: the conversion and `str()` agree. -/
theorem toStringType_eq_str (m : SubMatch C) : m.toStringType = m.str := rfl

/-- [re.submatch.members]/1–/4: a default-constructed `sub_match` is
unmatched, with zero length and empty string. -/
theorem ctor_post : (ctor : SubMatch C).matched = false ∧ (ctor : SubMatch C).length = 0 ∧
    (ctor : SubMatch C).str = [] := ⟨rfl, rfl, rfl⟩

/-- [re.submatch.members]/2, /4: `length()` is the length of `str()` when
`[first, second)` is a valid range. -/
theorem length_eq_str_length (m : SubMatch C) (h : ValidRange m.first m.second) :
    m.length = m.str.length := by
  unfold length str
  split
  · exact (range_length _ _ h).symm
  · rfl

/-- [re.submatch.members]/5: `int compare(const sub_match& s) const`:
"`str().compare(s.str())`". -/
def compare (cmp : C → C → Ordering) (m s : SubMatch C) : Ordering :=
  stringCompare cmp m.str s.str

/-- [re.submatch.members]/6: `int compare(const string_type& s) const`:
"`str().compare(s)`". -/
def compareString (cmp : C → C → Ordering) (m : SubMatch C) (s : List C) : Ordering :=
  stringCompare cmp m.str s

/-- [re.submatch.members]/7: `int compare(const value_type* s) const`:
"`str().compare(s)`", `s` a null-terminated sequence. -/
def comparePtr [DecidableEq C] (cmp : C → C → Ordering) (nul : C) (m : SubMatch C)
    (s : List C) : Ordering :=
  stringCompare cmp m.str (ntbs nul s)

/-- [re.submatch.members]/8: *Preconditions* of `swap`:
"`BidirectionalIterator` meets the *Cpp17Swappable* requirements". -/
def swapBehavior (iteratorSwappable : Bool) : BehaviorClass := callBehavior iteratorSwappable

/-- [re.submatch.members]/9: `void swap(sub_match& s)`: "Equivalent to:
`this->pair<...>::swap(s); std::swap(matched, s.matched);`". Input and
output are (`*this`, `s`). -/
def swap (p : SubMatch C × SubMatch C) : SubMatch C × SubMatch C :=
  let (a, b) := p
  -- `pair::swap`: swaps `first` with `s.first` and `second` with `s.second`
  let (a1, b1) := ({ a with first := b.first, second := b.second },
                   { b with first := a.first, second := a.second })
  -- `std::swap(matched, s.matched)`
  ({ a1 with matched := b1.matched }, { b1 with matched := a1.matched })

/-- [re.submatch.members]/9: the two steps together exchange the objects. -/
theorem swap_eq (a b : SubMatch C) : swap (a, b) = (b, a) := rfl

/-- [re.submatch.members]/10: *Remarks*: "The exception specification is
equivalent to `is_nothrow_swappable_v<BidirectionalIterator>`". -/
def swapNoexcept (isNothrowSwappableIter : Bool) : Bool := isNothrowSwappableIter

/-! ### [re.submatch.op] -/

/-- [cmp.categories] (context): the comparison category types. -/
inductive ComparisonCategory where
  | strong_ordering | weak_ordering | partial_ordering
  deriving Repr, DecidableEq

/-- [re.submatch.op]/1: `SM-CAT(I)` is
`compare_three_way_result_t<basic_string<iterator_traits<I>::value_type>>`,
which by [string.cmp] is `traits::comparison_category` if that is present
and `weak_ordering` otherwise. -/
def smCat (traitsComparisonCategory : Option ComparisonCategory) : ComparisonCategory :=
  traitsComparisonCategory.getD .weak_ordering

/-- [re.submatch.op]/3: a value of a comparison category type. -/
structure ThreeWay where
  /-- The type of the result. -/
  category : ComparisonCategory
  /-- less / equivalent / greater. -/
  value : Ordering
  deriving Repr, DecidableEq

/-- [re.submatch.op]/3, /5, /7, /9: `static_cast<SM-CAT(BiIter)>(x <=> 0)`
for an `int` `x` of the given sign: the conversion preserves the value. -/
def castSmCat (tc : Option ComparisonCategory) (o : Ordering) : ThreeWay := ⟨smCat tc, o⟩

/-- [re.submatch.op]/2: `operator==(const sub_match&, const sub_match&)`:
"`lhs.compare(rhs) == 0`". -/
def opEq (cmp : C → C → Ordering) (lhs rhs : SubMatch C) : Bool := compare cmp lhs rhs == .eq

/-- [re.submatch.op]/3: `operator<=>(const sub_match&, const sub_match&)`:
"`static_cast<SM-CAT(BiIter)>(lhs.compare(rhs) <=> 0)`". -/
def opSpaceship (cmp : C → C → Ordering) (tc : Option ComparisonCategory)
    (lhs rhs : SubMatch C) : ThreeWay := castSmCat tc (compare cmp lhs rhs)

/-- [re.submatch.op]/4: `operator==(const sub_match&, const basic_string&)`:
"`lhs.compare(string_type(rhs.data(), rhs.size())) == 0`". -/
def opEqString (cmp : C → C → Ordering) (lhs : SubMatch C) (rhs : List C) : Bool :=
  compareString cmp lhs rhs == .eq

/-- [re.submatch.op]/5: `operator<=>(const sub_match&, const basic_string&)`. -/
def opSpaceshipString (cmp : C → C → Ordering) (tc : Option ComparisonCategory)
    (lhs : SubMatch C) (rhs : List C) : ThreeWay := castSmCat tc (compareString cmp lhs rhs)

/-- [re.submatch.op]/6: `operator==(const sub_match&, const value_type*)`:
"`lhs.compare(rhs) == 0`". -/
def opEqPtr [DecidableEq C] (cmp : C → C → Ordering) (nul : C) (lhs : SubMatch C)
    (rhs : List C) : Bool := comparePtr cmp nul lhs rhs == .eq

/-- [re.submatch.op]/7: `operator<=>(const sub_match&, const value_type*)`. -/
def opSpaceshipPtr [DecidableEq C] (cmp : C → C → Ordering) (tc : Option ComparisonCategory)
    (nul : C) (lhs : SubMatch C) (rhs : List C) : ThreeWay :=
  castSmCat tc (comparePtr cmp nul lhs rhs)

/-- [re.submatch.op]/8: `operator==(const sub_match&, const value_type&)`:
"`lhs.compare(string_type(1, rhs)) == 0`". -/
def opEqChar (cmp : C → C → Ordering) (lhs : SubMatch C) (rhs : C) : Bool :=
  compareString cmp lhs [rhs] == .eq

/-- [re.submatch.op]/9: `operator<=>(const sub_match&, const value_type&)`. -/
def opSpaceshipChar (cmp : C → C → Ordering) (tc : Option ComparisonCategory)
    (lhs : SubMatch C) (rhs : C) : ThreeWay := castSmCat tc (compareString cmp lhs [rhs])

/-- [re.submatch.op]/10: `operator<<(basic_ostream& os, const sub_match& m)`:
"`os << m.str()`", for a stream type `S` whose string inserter
([string.io]) is `insertString`. -/
def ostreamInsert {S : Type} (insertString : S → List C → S) (os : S) (m : SubMatch C) : S :=
  insertString os m.str

/-- [re.submatch.op]/2: with a character comparison that agrees with
equality, `==` on `sub_match` is equality of the matched strings (not of
the iterators). -/
theorem opEq_iff (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (lhs rhs : SubMatch C) : opEq cmp lhs rhs = true ↔ lhs.str = rhs.str := by
  simp [opEq, compare, stringCompare_eq_iff cmp h]

/-- [re.submatch.op]/2: `==` is reflexive. -/
theorem opEq_refl (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (m : SubMatch C) : opEq cmp m m = true := (opEq_iff cmp h m m).2 rfl

/-- [re.submatch.op]/2: `==` is symmetric. -/
theorem opEq_symm (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (a b : SubMatch C) (hab : opEq cmp a b = true) : opEq cmp b a = true :=
  (opEq_iff cmp h b a).2 ((opEq_iff cmp h a b).1 hab).symm

/-- [re.submatch.op]/2: `==` is transitive. -/
theorem opEq_trans (cmp : C → C → Ordering) (h : ∀ a b, cmp a b = .eq ↔ a = b)
    (a b c : SubMatch C) (hab : opEq cmp a b = true) (hbc : opEq cmp b c = true) :
    opEq cmp a c = true :=
  (opEq_iff cmp h a c).2 (((opEq_iff cmp h a b).1 hab).trans ((opEq_iff cmp h b c).1 hbc))

/-- [re.submatch.op]/2–/3: `==` agrees with `<=>` yielding equivalence. -/
theorem opEq_iff_spaceship (cmp : C → C → Ordering) (tc : Option ComparisonCategory)
    (lhs rhs : SubMatch C) :
    opEq cmp lhs rhs = true ↔ (opSpaceship cmp tc lhs rhs).value = .eq := by
  simp [opEq, opSpaceship, castSmCat]

/-- [re.submatch.op]/4, /8: comparing with a character is comparing with
the one-character string. -/
theorem opEqChar_eq (cmp : C → C → Ordering) (lhs : SubMatch C) (c : C) :
    opEqChar cmp lhs c = opEqString cmp lhs [c] := rfl

end SubMatch

/-! ### Checks -/

namespace Sample

/-- `char_traits<char>::compare` on single characters, for the checks. -/
def charCmp (a b : Char) : Ordering := Ord.compare a.toNat b.toNat

/-- A matched `sub_match` over `[b, e)` of the string `s`, for the checks. -/
def sub (s : String) (b e : Nat) : SubMatch Char := ⟨⟨s.toList, b⟩, ⟨s.toList, e⟩, true⟩

#guard (sub "hello world" 6 11).str == "world".toList
#guard (sub "hello world" 6 11).length == 5
#guard (SubMatch.ctor : SubMatch Char).length == 0
#guard ({ sub "hello" 0 5 with matched := false }).str == []
#guard (sub "abc" 0 2).compare charCmp (sub "xab" 1 3) == .eq
#guard (sub "abc" 0 2).compareString charCmp "abc".toList == .lt
#guard (sub "abc" 0 3).comparePtr charCmp '\x00' "abb\x00zzz".toList == .gt
#guard SubMatch.opEq charCmp (sub "abc" 0 2) (sub "xab" 1 3)
#guard SubMatch.opEqChar charCmp (sub "abc" 1 2) 'b'
#guard !SubMatch.opEqString charCmp (sub "abc" 1 2) "bc".toList
#guard SubMatch.opEqPtr charCmp '\x00' (sub "abc" 1 3) "bc\x00".toList
#guard (SubMatch.opSpaceship charCmp none (sub "a" 0 1) (sub "b" 0 1)) ==
  ⟨.weak_ordering, .lt⟩
#guard (SubMatch.opSpaceshipChar charCmp (some .strong_ordering) (sub "b" 0 1) 'a') ==
  ⟨.strong_ordering, .gt⟩
#guard SubMatch.swap (sub "ab" 0 1, SubMatch.ctor) == (SubMatch.ctor, sub "ab" 0 1)
#guard SubMatch.ostreamInsert (fun (os : List Char) s => os ++ s) "x=".toList (sub "abc" 1 3)
  == "x=bc".toList

end Sample

end CppStd.Text.Part05

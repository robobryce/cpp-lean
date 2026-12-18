import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.fill] Fill and [alg.generate] Generate

`std::fill`, `std::fill_n`, `std::generate`, `std::generate_n` and the
`ranges` overloads `fill`, `fill_n`, `generate`, `generate_n`.
-/

namespace CppStd.Algorithms.Part04

/-- [alg.fill]/3 (Effects): `fill` assigns `value` through all the iterators
in `\range{first}{last}`: for each `n < last - first`, `*(first + n) = value`.
The post-state of the range. -/
def fillWrites (value : α) (n : Nat) : List α := List.replicate n value

theorem fillWrites_length (value : α) (n : Nat) : (fillWrites value n).length = n := List.length_replicate

/-- The Effects elementwise: every position holds `value`. -/
theorem fillWrites_get (value : α) (n i : Nat) :
    (fillWrites value n)[i]? = if i < n then some value else none := List.getElem?_replicate

/-- [alg.fill]/3 (Effects) as a `WritesTo`. -/
theorem fill_post (value : α) (out : Out α) (o' : Out α) (hcap : out.elems.length ≤ out.cap) :
    WritesTo out out.elems.length (fun _ => some value) o' ↔ o' = out.write (fillWrites value out.elems.length) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [WritesAt.unique hw ⟨fillWrites_length value _, fun i hi => by rw [fillWrites_get]; simp only [hi, ite_true]⟩]
  · intro h
    exact ⟨_, ⟨fillWrites_length value _, fun i hi => by rw [fillWrites_get]; simp only [hi, ite_true]⟩, h⟩

/-- [alg.fill]/4 (Returns) for the `ranges` overloads: `{last, last}`. -/
def fillReturnRanges (src : Range α) : Subrange := ⟨src.last, src.last⟩

/-- [alg.fill]/5 (Complexity): exactly `last - first` assignments. -/
theorem fill_count (value : α) (src : Range α) : (fillWrites value src.length).length = src.length :=
  fillWrites_length _ _

/-! ## fill_n -/

/-- [alg.fill]/1: `N = max(0, n)` (an `iterator`'s difference type may be
negative). -/
def fillNN (n : Int) : Nat := copyNM n

/-- [alg.fill]/3 (Effects): for every non-negative integer `i < N`, performs
`*(first + i) = value`. -/
def fillNWrites (value : α) (n : Int) : List α := fillWrites value (fillNN n)

theorem fillNWrites_length (value : α) (n : Int) : (fillNWrites value n).length = fillNN n :=
  fillWrites_length _ _

/-- [alg.fill]/4 (Returns): `first + N` (`std`); `{first + N, first + N}`
(`ranges`: an empty subrange). -/
def fillNReturnStd (src : Range α) (n : Int) : Int := src.first + fillNN n

def fillNReturnRanges (src : Range α) (n : Int) : Subrange := ⟨src.first + fillNN n, src.first + fillNN n⟩

/-- [alg.fill]/2 (Mandates): the type `Size` is convertible to an integral type. -/
def fillNMandate (env : EntityId → Bool) (size : QualType) : Requirement :=
  copyNMandate env size

/-- [alg.fill]/5 (Complexity): exactly `N` assignments. -/
theorem fillN_count (value : α) (n : Int) : (fillNWrites value n).length = fillNN n :=
  fillNWrites_length value n

/-! ## generate -/

/-- [alg.generate]/1: the generator `gen` is invoked `last - first` times;
`gen k` is the value of its `k`-th invocation (`gen()` for `std`,
`invoke(gen)` for `ranges`). -/
abbrev Generator (α : Type) := Nat → α

/-- [alg.generate]/3 (Effects): for every non-negative integer `i < last - first`,
performs `*(first + i) = gen()` (the `i`-th invocation). -/
def generateWrites (gen : Generator α) (n : Nat) : List α := assigns n gen

theorem generateWrites_length (gen : Generator α) (n : Nat) : (generateWrites gen n).length = n :=
  assigns_length n gen

/-- The Effects elementwise: position `i` holds the `i`-th generated value. -/
theorem generateWrites_get (gen : Generator α) (n i : Nat) (hi : i < n) :
    (generateWrites gen n)[i]? = some (gen i) := assigns_get? n gen i hi

/-- [alg.generate]/3 (Effects) as a `WritesTo`. -/
theorem generate_post (gen : Generator α) (out : Out α) (o' : Out α) :
    WritesTo out out.elems.length (fun i => some (gen i)) o' ↔
      o' = out.write (generateWrites gen out.elems.length) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [WritesAt.unique hw ⟨generateWrites_length gen _, fun i hi => generateWrites_get gen _ i hi⟩]
  · intro h
    exact ⟨_, ⟨generateWrites_length gen _, fun i hi => generateWrites_get gen _ i hi⟩, h⟩

/-- [alg.generate]/4 (Returns) for the `ranges` overloads: `{last, last}`. -/
def generateReturnRanges (src : Range α) : Subrange := ⟨src.last, src.last⟩

/-- [alg.generate]/5 (Complexity): exactly `last - first` invocations of `gen`. -/
theorem generate_count (gen : Generator α) (src : Range α) :
    (generateWrites gen src.length).length = src.length := generateWrites_length gen _

/-! ## generate_n -/

/-- [alg.generate]/1: `N = max(0, n)`. -/
def generateNN (n : Int) : Nat := copyNM n

/-- [alg.generate]/3 (Effects): for every non-negative integer `i < N`,
performs `*(first + i) = gen()` (the `i`-th invocation). -/
def generateNWrites (gen : Generator α) (n : Int) : List α := generateWrites gen (generateNN n)

theorem generateNWrites_length (gen : Generator α) (n : Int) : (generateNWrites gen n).length = generateNN n :=
  generateWrites_length _ _

/-- [alg.generate]/4 (Returns): `first + N` (`std`); `{first + N, first + N}` (`ranges`). -/
def generateNReturnStd (src : Range α) (n : Int) : Int := src.first + generateNN n

def generateNReturnRanges (src : Range α) (n : Int) : Subrange := ⟨src.first + generateNN n, src.first + generateNN n⟩

/-- [alg.generate]/2 (Mandates): the type `Size` is convertible to an integral type. -/
def generateNMandate (env : EntityId → Bool) (size : QualType) : Requirement :=
  copyNMandate env size

/-- [alg.generate]/5 (Complexity): exactly `N` invocations of `gen`. -/
theorem generateN_count (gen : Generator α) (n : Int) : (generateNWrites gen n).length = generateNN n :=
  generateNWrites_length gen n

end CppStd.Algorithms.Part04

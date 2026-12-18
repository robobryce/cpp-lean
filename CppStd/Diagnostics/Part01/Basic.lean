import CppStd.Core

/-!
# [diagnostics] Diagnostics library — shared local vocabulary

Minimal local models of entities owned by other clauses that the diagnostics
library is specified in terms of: byte strings and `strcmp`
([cstring.syn], ISO C 7.26.4.2), `string_view::find` ([string.view.find]),
exceptions thrown by library functions, hardened preconditions
([structure.specifications]) and enabled `hash` specializations
([unord.hash]).
-/

namespace CppStd.Diagnostics.Part01

/-! ## Strings -/

/-- A value of type `char` ([basic.fundamental]). Modelled by its code; the
null character is `'\x00'`. -/
abbrev CChar := Char

/-- The contents of a `std::string` ([basic.string]) or of an array of
`char`: a sequence of `char` values, which may contain null characters. -/
abbrev CppString := List CChar

/-- [defns.ntcts]: the characters of a null-terminated byte string, i.e. the
sequence preceding the terminating null character. Such a sequence contains
no null character. -/
def IsNtbs (s : CppString) : Prop := ∀ c ∈ s, c ≠ '\x00'

instance (s : CppString) : Decidable (IsNtbs s) :=
  inferInstanceAs (Decidable (∀ c ∈ s, c ≠ '\x00'))

/-- [string.accessors]: the NTBS designated by `s.c_str()`: reading the
pointer as a C string stops at the first null character of `s`. -/
def cStr (s : CppString) : CppString := s.takeWhile (· ≠ '\x00')

/-- `c_str()` designates an NTBS. -/
theorem cStr_isNtbs (s : CppString) : IsNtbs (cStr s) := by
  intro c hc
  induction s with
  | nil => simp [cStr] at hc
  | cons a t ih =>
    by_cases ha : a = '\x00'
    · simp [cStr, List.takeWhile, ha] at hc
    · have : cStr (a :: t) = a :: cStr t := by simp [cStr, List.takeWhile, ha]
      rw [this] at hc
      rcases List.mem_cons.mp hc with h | h
      · exact h ▸ ha
      · exact ih h

/-- A string without null characters is its own `c_str()`. -/
theorem cStr_of_isNtbs {s : CppString} (h : IsNtbs s) : cStr s = s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    have ha : a ≠ '\x00' := h a (List.mem_cons_self ..)
    have ht : IsNtbs t := fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp [cStr, List.takeWhile, ha]
    exact ih ht

/-- An ordinary string literal as a `char` sequence. -/
def lit (s : String) : CppString := s.toList

/-- ISO C 7.26.4.2 `strcmp` on the characters of two NTBSs: the sign of the
result is that of the difference of the first pair of differing characters
(compared as `unsigned char`); a proper prefix compares less. ISO C fixes
only the sign; this model returns `-1`, `0` or `1`. -/
def strcmp : CppString → CppString → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then -1 else if b.toNat < a.toNat then 1 else strcmp as bs

/-- `strcmp(a, b) == 0` exactly when the two strings have the same
characters. This is what the `strcmp(what(), what_arg) == 0` postconditions
of [std.exceptions] rely on. -/
theorem strcmp_eq_zero_iff (a b : CppString) : strcmp a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [strcmp]
  | cons x xs ih =>
    cases b with
    | nil => simp [strcmp]
    | cons y ys =>
      unfold strcmp
      by_cases h1 : x.toNat < y.toNat
      · have : x ≠ y := fun h => by subst h; omega
        simp [h1, this]
      · by_cases h2 : y.toNat < x.toNat
        · have : x ≠ y := fun h => by subst h; omega
          simp [h1, h2, this]
        · have hxy : x = y := Char.ext (UInt32.toNat_inj.mp (by
            have : x.toNat = y.toNat := by omega
            exact this))
          subst hxy
          simp [ih]

/-- `strcmp` is antisymmetric in sign. -/
theorem strcmp_swap (a b : CppString) : strcmp b a = -strcmp a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [strcmp]
  | cons x xs ih =>
    cases b with
    | nil => simp [strcmp]
    | cons y ys =>
      unfold strcmp
      by_cases h1 : x.toNat < y.toNat
      · have : ¬ y.toNat < x.toNat := by omega
        simp [h1, this]
      · by_cases h2 : y.toNat < x.toNat
        · simp [h1, h2]
        · simp [h1, h2, ih]

#guard strcmp (lit "abc") (lit "abc") = 0
#guard strcmp (lit "abc") (lit "abd") < 0
#guard strcmp (lit "abc") (lit "ab") > 0
#guard cStr ['a', 'b', '\x00', 'c'] = lit "ab"

/-- [string.view.find]: `string_view(hay).find(needle)` — the lowest position
`pos + k` at which `needle` occurs in `hay`, or `none` for
`string_view::npos`. -/
def findFrom (needle : CppString) : CppString → Nat → Option Nat
  | [], pos => if needle = [] then some pos else none
  | h :: t, pos =>
    if needle.isPrefixOf (h :: t) then some pos else findFrom needle t (pos + 1)

/-- [string.view.find]: `string_view(hay).find(needle)`. -/
def find (hay needle : CppString) : Option Nat := findFrom needle hay 0

/-- `find(needle) != npos` holds exactly when `needle` occurs as a contiguous
subsequence of `hay`. -/
theorem findFrom_isSome_iff (needle hay : CppString) (pos : Nat) :
    (findFrom needle hay pos).isSome ↔ needle <:+: hay := by
  induction hay generalizing pos with
  | nil =>
    simp only [findFrom, List.infix_nil]
    by_cases h : needle = [] <;> simp [h]
  | cons a t ih =>
    unfold findFrom
    rw [List.infix_cons_iff]
    by_cases h : needle.isPrefixOf (a :: t) = true
    · simp only [h, ite_true, Option.isSome_some, true_iff]
      exact Or.inl (List.isPrefixOf_iff_prefix.mp h)
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · exact Or.inr
      · rintro (hp | hi)
        · exact absurd (List.isPrefixOf_iff_prefix.mpr hp) h
        · exact hi

/-- `string_view(hay).find(needle) != string_view::npos`. -/
theorem find_ne_npos_iff (hay needle : CppString) :
    find hay needle ≠ none ↔ needle <:+: hay := by
  rw [← findFrom_isSome_iff needle hay 0, find]
  cases findFrom needle hay 0 <;> simp

#guard find (lit "open: No such file") (lit "No") = some 6
#guard find (lit "abc") (lit "x") = none
#guard find (lit "abc") [] = some 0

/-- Decimal rendering of an `int` value, as produced by `os << int` with
default formatting ([ostream.inserters.arithmetic]) and by `{}` formatting
([format.string.std]). -/
def decimal (i : Int) : CppString := (toString i).toList

#guard decimal (-42) = lit "-42"

/-! ## Exceptions, preconditions, hash -/

/-- [structure.specifications]/3 (*Hardened preconditions*): what follows
when a hardened precondition does not hold: a contract violation in a
hardened implementation, undefined behavior otherwise. -/
def hardenedPreconditionFailure (hardenedImplementation : Bool) : BehaviorClass :=
  if hardenedImplementation then .defined else .undefined

/-- Result of calling a hardened-precondition function: `none` when the
precondition holds (the call proceeds), otherwise the classification of the
violation; in a hardened implementation that is a (well-defined) contract
violation ([basic.contract.eval]). -/
def checkHardened (hardenedImplementation : Bool) (pre : Prop) [Decidable pre] :
    Option BehaviorClass :=
  if pre then none else some (hardenedPreconditionFailure hardenedImplementation)

/-- [unord.hash]: an *enabled* specialization `hash<Key>` meets the
*Cpp17Hash* requirements ([hash.requirements]): the value returned depends
only on the argument, so that keys comparing equal with `==` hash equal, and
the result is a `size_t` (below `2 ^ sizeWidth`). -/
structure EnabledHash (Key : Type) (eq : Key → Key → Bool) (sizeWidth : Nat) where
  /-- `h(k)`. -/
  hash : Key → Nat
  /-- The result type is `size_t`. -/
  hash_lt : ∀ k, hash k < 2 ^ sizeWidth
  /-- `k1 == k2` implies `h(k1) == h(k2)`. -/
  hash_eq : ∀ k₁ k₂, eq k₁ k₂ = true → hash k₁ = hash k₂

end CppStd.Diagnostics.Part01

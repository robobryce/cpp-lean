import CppStd.Strings.Part01.StringView.Find

/-!
# [string.view.ops]: `copy`, `substr`, `compare`, `starts_with`, `ends_with`,
# `contains`

Draft: `source/strings.tex`, lines 1173–1332.
-/

namespace CppStd.Strings.Part01

variable (X : Traits) (m : Mem X.char_type)

/-- `rlen` of [string.view.ops]: `min(n, size() - pos)`. -/
def rlen (v : StringView X.char_type) (n pos : Nat) : Nat := min n (v.size - pos)

theorem rlen_le_size (v : StringView X.char_type) (n pos : Nat) (_h : pos ≤ v.size) :
    rlen X v n pos ≤ v.size - pos := Nat.min_le_right _ _

theorem rlen_pos_add (v : StringView X.char_type) (n pos : Nat) (h : pos ≤ v.size) :
    pos + rlen X v n pos ≤ v.size := by
  simp only [rlen]; omega

/-- [string.view.ops]/1: `copy(charT* s, size_type n, size_type pos = 0)`.
Precondition: `[s, s + rlen)` is a valid range, where `rlen = min(n, size() - pos)`.
Effects: `traits::copy(s, data_ + pos, rlen)`. Returns: `rlen`. Throws:
`out_of_range` if `pos > size()`. Complexity: O(`rlen`). -/
def StringView.copyTo (v : StringView X.char_type) (s : Addr) (n pos : Nat) :
    Outcome (Nat × Addr × Mem X.char_type) :=
  if pos > v.size then .error outOfRange
  else .ok (rlen X v n pos, X.copy m s (v.data + pos) (rlen X v n pos))

theorem StringView.copyTo_throw (v : StringView X.char_type) (s : Addr) (n pos : Nat)
    (h : v.size < pos) : v.copyTo X m s n pos = .error outOfRange := by
  simp [StringView.copyTo, h]

theorem StringView.copyTo_ok (v : StringView X.char_type) (s : Addr) (n pos : Nat)
    (h : pos ≤ v.size) :
    v.copyTo X m s n pos = .ok (rlen X v n pos, X.copy m s (v.data + pos) (rlen X v n pos)) := by
  simp [StringView.copyTo, h]

/-- Cost of `copy`: O(`rlen`) — `rlen` element copies. -/
def copyCost (r : Nat) : Nat := r

/-- [string.view.ops]/2: `substr(pos, n)`: returns
`basic_string_view(data_ + pos, rlen)` with `rlen = min(n, size() - pos)`;
throws `out_of_range` if `pos > size()`. -/
def StringView.substr (v : StringView X.char_type) (pos n : Nat) : Outcome (StringView X.char_type) :=
  if pos > v.size then .error outOfRange
  else .ok ⟨v.data + pos, rlen X v n pos⟩

theorem StringView.substr_throw (v : StringView X.char_type) (pos n : Nat) (h : v.size < pos) :
    v.substr X pos n = .error outOfRange := by
  simp [StringView.substr, h]

theorem StringView.substr_ok (v : StringView X.char_type) (pos n : Nat) (h : pos ≤ v.size) :
    v.substr X pos n = .ok ⟨v.data + pos, rlen X v n pos⟩ := by
  simp [StringView.substr, h]

/-- The view produced by a successful `substr(pos, n)` refers to the elements
`pos .. pos + rlen` of `*this`. -/
theorem StringView.substr_ok_get (v : StringView X.char_type) (pos n : Nat) (h : pos ≤ v.size)
    (i : Nat) (_hi : i < rlen X v n pos) (w : StringView X.char_type)
    (hw : v.substr X pos n = .ok w) :
    w.get m i = v.get m (pos + i) := by
  rw [StringView.substr_ok X v pos n h] at hw
  simp only [Except.ok.injEq] at hw
  subst hw
  simp [StringView.get, Nat.add_assoc]

theorem StringView.substr_ok_size (v : StringView X.char_type) (pos n : Nat) (h : pos ≤ v.size)
    (w : StringView X.char_type) (hw : v.substr X pos n = .ok w) : w.size = rlen X v n pos := by
  rw [StringView.substr_ok X v pos n h] at hw
  simp only [Except.ok.injEq] at hw
  subst hw
  rfl

/-! ## `compare` -/

/-- [string.view.ops]/3: `compare(basic_string_view str)`: let `rlen` be
`min(size(), str.size())`; `r = traits::compare(data(), str.data(), rlen)`.
Returns `r` if `r != 0`, otherwise `size() < str.size()` gives a negative value,
`size() == str.size()` gives `0` and `size() > str.size()` a positive value. -/
def StringView.compare (v s : StringView X.char_type) : Int :=
  let r := X.compare m v.data s.data (min v.size s.size)
  if r ≠ 0 then r
  else if v.size < s.size then -1 else if v.size = s.size then 0 else 1

theorem StringView.compare_of_ne (v s : StringView X.char_type)
    (h : X.compare m v.data s.data (min v.size s.size) ≠ 0) :
    v.compare X m s = X.compare m v.data s.data (min v.size s.size) := by
  simp only [StringView.compare, ite_eq_left h]

theorem StringView.compare_eq_zero (v s : StringView X.char_type) (hv : v.size = s.size)
    (h : X.compare m v.data s.data (min v.size s.size) = 0) : v.compare X m s = 0 := by
  simp only [StringView.compare]
  rw [h]
  simp [hv]

theorem StringView.compare_lt (v s : StringView X.char_type) (hv : v.size < s.size)
    (h : X.compare m v.data s.data (min v.size s.size) = 0) : v.compare X m s < 0 := by
  simp only [StringView.compare]
  rw [h]
  simp [hv]

theorem StringView.compare_gt (v s : StringView X.char_type) (hv : s.size < v.size)
    (h : X.compare m v.data s.data (min v.size s.size) = 0) : 0 < v.compare X m s := by
  simp only [StringView.compare]
  rw [h]
  have h1 : ¬ v.size < s.size := Nat.not_lt.mpr (Nat.le_of_lt hv)
  have h2 : v.size ≠ s.size := (Nat.ne_of_lt hv).symm
  simp [h1, h2]

/-- The sign of `compare` determines the ordering ([string.view.comparison]/1–4). -/
theorem StringView.compare_sign (v s : StringView X.char_type) (h : v.compare X m s ≠ 0) :
    (v.compare X m s < 0 ∧ v.compare X m s ≠ 0) ∨ (0 < v.compare X m s ∧ v.compare X m s ≠ 0) := by
  omega

/-- The overloads of `compare` are defined in terms of the `basic_string_view`
overload ([string.view.ops]/4–8):
`compare(const charT* s)` is `compare(basic_string_view(s))`;
`compare(pos1, n1, str)` is `substr(pos1, n1).compare(str)`;
`compare(pos1, n1, str, pos2, n2)` is `substr(pos1, n1).compare(str.substr(pos2, n2))`;
`compare(pos1, n1, const charT* s)` is `substr(pos1, n1).compare(basic_string_view(s))`;
`compare(pos1, n1, const charT* s, n2)` is `substr(pos1, n1).compare(basic_string_view(s, n2))`.
Each propagates the `out_of_range` exception of `substr`. -/
def StringView.compareSub (v s : StringView X.char_type) (pos1 n1 pos2 n2 : Nat) : Outcome Int :=
  match v.substr X pos1 n1 with
  | .error e => .error e
  | .ok w =>
    match s.substr X pos2 n2 with
    | .error e => .error e
    | .ok w' => .ok (w.compare X m w')

def StringView.compareCStr (v : StringView X.char_type) (str : Addr) : Int :=
  v.compare X m (StringView.ofCStr X m str)

def StringView.compareSubCStr (v : StringView X.char_type) (pos1 n1 : Nat) (str : Addr) : Outcome Int :=
  match v.substr X pos1 n1 with
  | .error e => .error e
  | .ok w => .ok (w.compare X m (StringView.ofCStr X m str))

def StringView.compareSubCStrLen (v : StringView X.char_type) (pos1 n1 : Nat) (str : Addr) (n2 : Nat) :
    Outcome Int :=
  match v.substr X pos1 n1 with
  | .error e => .error e
  | .ok w => .ok (w.compare X m (StringView.ofPtrLen (C := X.char_type) str n2))

/-! ## `starts_with`, `ends_with`, `contains` -/

/-- [string.view.comparison]/5: `lhs == rhs` is `lhs.compare(rhs) == 0`. -/
def StringView.viewEq (v s : StringView X.char_type) : Bool := decide (v.compare X m s = 0)

/-- [string.view.ops]/9: `starts_with(basic_string_view x)`: let `rlen` be
`min(size(), x.size())`; returns `basic_string_view(data(), rlen) == x`. -/
def StringView.startsWith (v x : StringView X.char_type) : Bool :=
  StringView.viewEq X m ⟨v.data, min v.size x.size⟩ x

/-- [string.view.ops]/10: `starts_with(charT x)`: returns
`!empty() && traits::eq(front(), x)`. -/
def StringView.startsWithChar (v : StringView X.char_type) (x : X.char_type) : Bool :=
  !v.empty && X.eq (v.front m) x

/-- [string.view.ops]/11: `starts_with(const charT* x)`: returns
`starts_with(basic_string_view(x))`. -/
def StringView.startsWithCStr (v : StringView X.char_type) (x : Addr) : Bool :=
  v.startsWith X m (StringView.ofCStr X m x)

/-- [string.view.ops]/12: `ends_with(basic_string_view x)`: let `rlen` be
`min(size(), x.size())`; returns `basic_string_view(data() + (size() - rlen), rlen) == x`. -/
def StringView.endsWith (v x : StringView X.char_type) : Bool :=
  StringView.viewEq X m ⟨v.data + (v.size - min v.size x.size), min v.size x.size⟩ x

/-- [string.view.ops]/13: `ends_with(charT x)`: returns
`!empty() && traits::eq(back(), x)`. -/
def StringView.endsWithChar (v : StringView X.char_type) (x : X.char_type) : Bool :=
  !v.empty && X.eq (v.back m) x

/-- [string.view.ops]/14: `ends_with(const charT* x)`: returns
`ends_with(basic_string_view(x))`. -/
def StringView.endsWithCStr (v : StringView X.char_type) (x : Addr) : Bool :=
  v.endsWith X m (StringView.ofCStr X m x)

/-- [string.view.ops]/15: `contains(basic_string_view x)`: returns `find(x) != npos`. -/
def StringView.contains (v x : StringView X.char_type) : Bool :=
  decide (v.find X m x 0 ≠ npos)

/-- [string.view.ops]/16: `contains(charT x)`: returns `find(x) != npos`, where
`find(x)` is the single-character overload. -/
def StringView.containsChar (v : StringView X.char_type) (addrOf : X.char_type → Addr) (x : X.char_type) :
    Bool := decide (StringView.findOne X m v addrOf x 0 ≠ npos)

/-- [string.view.ops]/17: `contains(const charT* x)`: returns `find(x) != npos`. -/
def StringView.containsCStr (v : StringView X.char_type) (x : Addr) : Bool :=
  decide (StringView.findCStr X m v x 0 ≠ npos)

/-- `contains` on a view is decided by the `find` specification. -/
theorem StringView.compare_refl_empty (h0 : ∀ p q, X.compare m p q 0 = 0) (v d : Addr) :
    StringView.compare X m ⟨v, 0⟩ ⟨d, 0⟩ = 0 := by
  simp [StringView.compare, h0]

theorem StringView.startsWith_empty (h0 : ∀ p q, X.compare m p q 0 = 0) (v : StringView X.char_type) :
    v.startsWith X m ⟨v.data, 0⟩ = true := by
  simp [StringView.startsWith, StringView.viewEq, StringView.compare_refl_empty X m h0]

theorem StringView.endsWith_empty (h0 : ∀ p q, X.compare m p q 0 = 0) (v : StringView X.char_type) (d : Addr) :
    v.endsWith X m ⟨d, 0⟩ = true := by
  simp [StringView.endsWith, StringView.viewEq, StringView.compare_refl_empty X m h0]

/-! ## [string.view.ops]/20–34: the results of `starts_with`, `ends_with`, `contains` -/

/-- [string.view.ops]/9, /12: the comparison of the prefix (resp. suffix) of
length `min(size(), x.size())` with `x` is decided by `traits::compare` being
zero on the common length and equal sizes. -/
theorem StringView.viewEq_iff (hcz : ∀ p q n, X.compare m p q n = 0 ↔ ∀ i < n, X.eq (m (p + i)) (m (q + i)) = true)
    (v s : StringView X.char_type) :
    v.viewEq X m s = true ↔
      v.size = s.size ∧ ∀ i < s.size, X.eq (v.get m i) (s.get m i) = true := by
  simp only [StringView.viewEq, StringView.compare]
  have hcz' := hcz v.data s.data (min v.size s.size)
  split
  · rename_i hrne
    have hmatch : ¬ ∀ i < s.size, X.eq (v.get m i) (s.get m i) = true := by
      intro h
      have hall : ∀ i < min v.size s.size, X.eq (m (v.data + i)) (m (s.data + i)) = true :=
        fun i hi => h i (Nat.le_trans hi (Nat.min_le_right _ _))
      exact hrne (hcz'.2 hall)
    constructor
    · intro h; exact absurd (of_decide_eq_true h) hrne
    · rintro ⟨hsz, hm⟩; exact (hmatch hm).elim
  · rename_i hr0
    have h0 : X.compare m v.data s.data (min v.size s.size) = 0 := by omega
    have hall := hcz'.1 h0
    have hmatch : ∀ i < min v.size s.size, X.eq (v.get m i) (s.get m i) = true :=
      fun i hi => hall i hi
    split
    · rename_i hlt
      constructor
      · intro h; have h0' : (-1 : Int) = 0 := of_decide_eq_true h; simp at h0'
      · intro hcmp; obtain ⟨hsz, _⟩ := hcmp; omega
    · split
      · rename_i heq
        rw [Nat.min_eq_left (Nat.le_of_eq heq)] at hmatch
        exact ⟨fun _ => ⟨heq, fun i hi => hmatch i (by rw [heq]; exact hi)⟩, fun _ => by simp⟩
      · rename_i hne
        constructor
        · intro h; have h0' : (1 : Int) = 0 := of_decide_eq_true h; simp at h0'
        · intro hcmp; obtain ⟨hsz, _⟩ := hcmp; omega

/-- [string.view.ops]/9: `starts_with(x)` holds iff the first `min(size(), x.size())`
elements equal those of `x` and `x` is not longer than `*this`. -/
theorem StringView.startsWith_iff (hcz : ∀ p q n, X.compare m p q n = 0 ↔ ∀ i < n, X.eq (m (p + i)) (m (q + i)) = true)
    (v x : StringView X.char_type) :
    v.startsWith X m x = true ↔
      min v.size x.size = x.size ∧ ∀ i < x.size, X.eq (v.get m i) (x.get m i) = true :=
  StringView.viewEq_iff X m hcz ⟨v.data, min v.size x.size⟩ x

/-- [string.view.ops]/12: `ends_with(x)` holds iff the last `min(size(), x.size())`
elements equal those of `x` and `x` is not longer than `*this`. -/
theorem StringView.endsWith_iff (hcz : ∀ p q n, X.compare m p q n = 0 ↔ ∀ i < n, X.eq (m (p + i)) (m (q + i)) = true)
    (v x : StringView X.char_type) :
    v.endsWith X m x = true ↔
      min v.size x.size = x.size ∧
        ∀ i < x.size,
          X.eq ((⟨v.data + (v.size - min v.size x.size), min v.size x.size⟩ : StringView X.char_type).get m i)
            (x.get m i) = true := by
  simpa only [StringView.endsWith] using
    StringView.viewEq_iff X m hcz ⟨v.data + (v.size - min v.size x.size), min v.size x.size⟩ x

/-- `decide (r ≠ npos)` holds iff `r` is a position. -/
theorem decide_ne_npos_iff (r : NPos) : decide (r ≠ npos) = true ↔ ∃ p, r = some p := by
  cases r with
  | none => simp [npos]
  | some p => simp [npos]

/-- [string.view.ops]/15: `contains(x)` holds iff `find(x)` yields a position. -/
theorem StringView.contains_iff_some (v x : StringView X.char_type) :
    v.contains X m x = true ↔ ∃ p, v.find X m x 0 = some p := by
  rw [StringView.contains, decide_ne_npos_iff]

/-- [string.view.ops]/15: `contains(x)` holds iff `x` occurs in `*this` at some
position `p` with `traits::eq(data_[p + i], x[i])` for all `i < x.size()`. -/
theorem StringView.contains_spec (v x : StringView X.char_type) :
    v.contains X m x = true ↔
      ∃ p, p + x.size ≤ v.size ∧ ∀ i < x.size, X.eq (v.get m (p + i)) (x.get m i) = true := by
  rw [StringView.contains_iff_some]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨-, hbound, hmatch, -⟩ := (StringView.find_spec X m v x 0 p (Nat.zero_le _)).1 hp
    exact ⟨p, hbound, fun i hi => hmatch i hi⟩
  · rintro ⟨p, hbound, hmatch⟩
    have hsome : v.find X m x 0 ≠ none := fun hn =>
      ((StringView.find_none X m v x 0 (Nat.zero_le _)).1 hn) p (Nat.zero_le _) hbound (fun i hi => hmatch i hi)
    cases hf : v.find X m x 0 with
    | none => exact absurd hf hsome
    | some q => exact ⟨q, rfl⟩

/-- [string.view.ops]/16: `contains(charT x)` holds iff some element equals `x`. -/
theorem StringView.containsChar_iff (v : StringView X.char_type) (addrOf : X.char_type → Addr) (c : X.char_type)
    (haddr : ∀ d : X.char_type, m (addrOf d) = d) :
    v.containsChar X m addrOf c = true ↔ ∃ p, p < v.size ∧ X.eq (v.get m p) c = true := by
  rw [StringView.containsChar, StringView.findOne, decide_ne_npos_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨-, hbound, hmatch, -⟩ := (StringView.find_spec X m v _ 0 p (Nat.zero_le _)).1 hp
    have heq : X.eq (v.get m (p + 0)) (m (addrOf c)) = true := hmatch 0 (Nat.zero_lt_succ 0)
    have hlt : p < v.size := by
      have : p + 1 ≤ v.size := hbound
      omega
    refine ⟨p, hlt, ?_⟩
    rw [haddr c] at heq
    simpa only [StringView.get, Nat.add_zero] using heq
  · rintro ⟨p, hlt, heq⟩
    have hsome :
        v.find X m (StringView.ofPtrLen (C := X.char_type) (addrOf c) 1 : StringView X.char_type) 0 ≠ none := by
      intro hn
      have h := (StringView.find_none X m v _ 0 (Nat.zero_le _)).1 hn
      refine h p (Nat.zero_le _) (by show p + 1 ≤ v.size; omega) (fun i hi => ?_)
      have hi' : i < 1 := hi
      have h0 : i = 0 := by omega
      subst h0
      show X.eq (m (v.data + (p + 0))) (m (addrOf c + 0)) = true
      simp only [Nat.add_zero, haddr c]
      simpa only [StringView.get, Nat.add_zero] using heq
    cases hf : v.find X m (StringView.ofPtrLen (C := X.char_type) (addrOf c) 1) 0 with
    | none => exact absurd hf hsome
    | some q => exact ⟨q, rfl⟩

/-- [string.view.ops]/17: `contains(const charT* x)` holds iff `x` occurs in `*this`. -/
theorem StringView.containsCStr_iff (v : StringView X.char_type) (str : Addr) :
    v.containsCStr X m str = true ↔ ∃ p, v.findCStr X m str 0 = some p := by
  rw [StringView.containsCStr, StringView.findCStr, decide_ne_npos_iff]

/-- [string.view.ops]/12: `ends_with(x)` with `x` longer than `*this` is false. -/
theorem StringView.endsWith_false_of_lt (hcz : ∀ p q n, X.compare m p q n = 0 ↔ ∀ i < n, X.eq (m (p + i)) (m (q + i)) = true)
    (v x : StringView X.char_type) (h : v.size < x.size) : v.endsWith X m x = false := by
  have h1 : ¬ v.endsWith X m x = true := fun h =>
    absurd ((StringView.endsWith_iff X m hcz v x).1 h).1 (by omega)
  rw [Bool.not_eq_true] at h1; exact h1

/-- [string.view.ops]/9: `starts_with(x)` with `x` longer than `*this` is false. -/
theorem StringView.startsWith_false_of_lt (hcz : ∀ p q n, X.compare m p q n = 0 ↔ ∀ i < n, X.eq (m (p + i)) (m (q + i)) = true)
    (v x : StringView X.char_type) (h : v.size < x.size) : v.startsWith X m x = false := by
  have h1 : ¬ v.startsWith X m x = true := fun h =>
    absurd ((StringView.startsWith_iff X m hcz v x).1 h).1 (by omega)
  rw [Bool.not_eq_true] at h1; exact h1

/-- [string.view.ops]/2: the precondition of `copy(s, n, pos)`: `[s, s + rlen)` is a
valid range; discharged in the address model. -/
theorem StringView.copyTo_pre (X : Traits) (v : StringView X.char_type) (s : Addr) (n pos : Nat)
    (_h : pos ≤ v.size) : ValidRange m s (rlen X v n pos) := validRange_all m s _

/-- [string.view.ops]/14: cost of `compare(str)`: O(`rlen`) traits comparisons. -/
def compareCost (X : Traits) (v s : StringView X.char_type) : Nat :=
  min v.size s.size

theorem compareCost_le (X : Traits) (v s : StringView X.char_type) :
    compareCost X v s ≤ min v.size s.size := Nat.le_refl _

/-- [string.view.ops]/22: `starts_with(charT x)` holds iff `*this` is non-empty and
`front()` equals `x`. -/
theorem StringView.startsWithChar_iff (v : StringView X.char_type) (x : X.char_type) :
    v.startsWithChar X m x = true ↔ (v.empty = false ∧ X.eq (v.front m) x = true) := by
  simp only [StringView.startsWithChar, Bool.and_eq_true, Bool.not_eq_true', StringView.empty]

/-- [string.view.ops]/26: `ends_with(charT x)` holds iff `*this` is non-empty and
`back()` equals `x`. -/
theorem StringView.endsWithChar_iff (v : StringView X.char_type) (x : X.char_type) :
    v.endsWithChar X m x = true ↔ (v.empty = false ∧ X.eq (v.back m) x = true) := by
  simp only [StringView.endsWithChar, Bool.and_eq_true, Bool.not_eq_true', StringView.empty]

/-- [string.view.ops]/23, /27: the `const charT*` overloads reduce to the
`basic_string_view` overloads applied to `basic_string_view(x)`. -/
theorem StringView.startsWithCStr_eq (v : StringView X.char_type) (x : Addr) :
    v.startsWithCStr X m x = v.startsWith X m (StringView.ofCStr X m x) := rfl

theorem StringView.endsWithCStr_eq (v : StringView X.char_type) (x : Addr) :
    v.endsWithCStr X m x = v.endsWith X m (StringView.ofCStr X m x) := rfl

/-- [string.view.ops]/21: `starts_with(x)` is `basic_string_view(data(), rlen) == x`. -/
theorem StringView.startsWith_eq (v x : StringView X.char_type) :
    v.startsWith X m x = StringView.viewEq X m ⟨v.data, min v.size x.size⟩ x := rfl

/-- [string.view.ops]/25: `ends_with(x)` is
`basic_string_view(data() + (size() - rlen), rlen) == x`. -/
theorem StringView.endsWith_eq (v x : StringView X.char_type) :
    v.endsWith X m x =
      StringView.viewEq X m ⟨v.data + (v.size - min v.size x.size), min v.size x.size⟩ x := rfl

/-- [string.view.ops]/28: `contains(x)` is `find(x) != npos` for all three overloads. -/
theorem StringView.contains_eq (v x : StringView X.char_type) :
    v.contains X m x = decide (v.find X m x 0 ≠ npos) := rfl

theorem StringView.containsChar_eq (v : StringView X.char_type) (addrOf : X.char_type → Addr) (x : X.char_type) :
    v.containsChar X m addrOf x = decide (StringView.findOne X m v addrOf x 0 ≠ npos) := rfl

theorem StringView.containsCStr_eq (v : StringView X.char_type) (x : Addr) :
    v.containsCStr X m x = decide (v.findCStr X m x 0 ≠ npos) := rfl

end CppStd.Strings.Part01

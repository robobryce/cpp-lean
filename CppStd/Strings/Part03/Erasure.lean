import CppStd.Strings.Part03.Basic

/-!
# [string.erasure] Erasure

The two function templates are specified by the program
`it = remove(c.begin(), c.end(), pred); r = distance(it, c.end());
c.erase(it, c.end()); return r;`. Iterators are modelled as positions in
the character sequence.
-/

namespace CppStd.Strings.Part03

/-- Position of an element of a `basic_string` ([string.iterators]). -/
abbrev Iter := Nat

/-- `distance(first, last)` ([iterator.concepts]): number of steps from
`first` to `last`. -/
def distance (first last : Iter) : Nat := last - first

/-- Two strings with the same characters are equal. -/
theorem BasicString.eq_of_chars_eq {a b : BasicString α} (h : a.chars = b.chars) : a = b := by
  cases a with | mk ca =>
    cases b with | mk cb =>
      exact congrArg _ h

/-- [alg.remove]: moves the elements `*i` for which `pred(*i)` is false to
the front, keeping their relative order, and returns an iterator to the end
of that range. The elements beyond it are left in unspecified order; the
model keeps the removed elements, in order. -/
def remove (pred : α → Bool) (xs : List α) : Iter × List α :=
  ((xs.filter (fun x => !pred x)).length, xs.filter (fun x => !pred x) ++ xs.filter pred)

theorem remove_fst_le (pred : α → Bool) (xs : List α) :
    (remove pred xs).1 ≤ xs.length := List.length_filter_le _ xs

/-- Every element either satisfies `pred` or does not. -/
theorem length_filter_add (pred : α → Bool) (xs : List α) :
    (xs.filter pred).length + (xs.filter (fun x => !pred x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases h : pred a with
      | true => simp [List.filter, h] at ih ⊢ <;> omega
      | false => simp [List.filter, h] at ih ⊢ <;> omega

/-- [alg.remove]: the returned sequence has the kept elements in front and
the removed ones behind, so its length is that of the original. -/
theorem remove_length (pred : α → Bool) (xs : List α) :
    (remove pred xs).1 + distance (remove pred xs).1 (remove pred xs).2.length = xs.length := by
  simp only [remove, List.length_append, distance, Nat.add_sub_cancel_left]
  rw [Nat.add_comm]
  exact length_filter_add pred xs

/-- `(l₁ ++ l₂).take l₁.length = l₁`. -/
theorem take_length_append (l₁ l₂ : List α) : (l₁ ++ l₂).take l₁.length = l₁ := by
  rw [List.take_append, List.take_length]
  simp

/-- [alg.remove]: the elements before the returned iterator are exactly the
elements for which `pred` is false, in their original order. -/
theorem remove_take (pred : α → Bool) (xs : List α) :
    (remove pred xs).2.take (remove pred xs).1 = xs.filter (fun x => !pred x) :=
  take_length_append _ _

/-- [alg.remove]: everything from the returned iterator to the end is
removed by the subsequent `erase`. -/
theorem remove_drop_length (pred : α → Bool) (xs : List α) :
    (remove pred xs).2.length - (remove pred xs).1 = (xs.filter pred).length := by
  simp only [remove, List.length_append]
  omega

/-- [string.erasure]/2: `remove_if(c.begin(), c.end(), pred)` is `remove`
with the same predicate. -/
theorem remove_is_remove_if (pred : α → Bool) (xs : List α) :
    remove pred xs = remove (fun x => pred x) xs := rfl

/-- [string.erasure]/1–2: the program
```
auto it = remove(c.begin(), c.end(), pred);
auto r = distance(it, c.end());
c.erase(it, c.end());
return r;
```
returns the number of erased characters and erases them from `c`. -/
def eraseIf (pred : α → Bool) (c : BasicString α) : BasicString α × Nat :=
  let ys : BasicString α := ⟨(remove pred c.chars).2⟩
  let it := (remove pred c.chars).1
  (ys.eraseRange it ys.endIndex, distance it ys.endIndex)

/-- [string.erasure]/1: `erase(c, value)` erases the characters equal to
`value` (`*it == value`, with `U = charT`). -/
def eraseValue [DecidableEq α] (v : α) (c : BasicString α) : BasicString α × Nat :=
  eraseIf (fun x => x = v) c

/-- The remaining characters are exactly those for which `pred` is false. -/
theorem eraseIf_chars (pred : α → Bool) (c : BasicString α) :
    (eraseIf pred c).1.chars = c.chars.filter (fun x => !pred x) := by
  simp only [eraseIf, BasicString.eraseRange, distance, BasicString.endIndex]
  rw [← remove_take pred c.chars, List.drop_length]
  simp

/-- The number of erased characters is the number satisfying `pred`. -/
theorem eraseIf_count (pred : α → Bool) (c : BasicString α) :
    (eraseIf pred c).2 = (c.chars.filter pred).length := remove_drop_length pred c.chars

/-- What is kept plus what is erased is the whole string. -/
theorem eraseIf_size_add (pred : α → Bool) (c : BasicString α) :
    (eraseIf pred c).1.size + (eraseIf pred c).2 = c.size := by
  simp only [BasicString.size, eraseIf_chars, eraseIf_count]
  have := length_filter_add pred c.chars
  omega

/-- No character of the result satisfies `pred`. -/
theorem eraseIf_chars_pred (pred : α → Bool) (c : BasicString α) :
    ∀ x ∈ (eraseIf pred c).1.chars, pred x = false := by
  intro x hx
  have hx' : x ∈ c.chars.filter (fun x => !pred x) := by
    rw [← eraseIf_chars]; exact hx
  have h2 := List.mem_filter.mp hx'
  simpa using h2.2

/-- Erasing with a second call removes nothing more. -/
theorem eraseIf_idem (pred : α → Bool) (c : BasicString α) :
    eraseIf pred (eraseIf pred c).1 = ((eraseIf pred c).1, 0) := by
  have h0 : ((eraseIf pred c).1.chars.filter (fun x => pred x)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by
      rw [eraseIf_chars_pred pred c x hx]
      simp
  have h1 : (eraseIf pred c).1.chars.filter (fun x => !(pred x)) = (eraseIf pred c).1.chars :=
    List.filter_eq_self.mpr fun x hx => by rw [eraseIf_chars_pred pred c x hx]; rfl
  rw [Prod.mk.injEq]
  constructor
  · apply BasicString.eq_of_chars_eq
    rw [eraseIf_chars, h1]
  · rw [eraseIf_count, h0]
    rfl

/-- Erasing characters not present leaves the string unchanged. -/
theorem eraseIf_of_not_mem (pred : α → Bool) (c : BasicString α)
    (h : ∀ x ∈ c.chars, pred x = false) : eraseIf pred c = (c, 0) := by
  have hf : c.chars.filter (fun x => pred x) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by rw [h x hx]; simp
  rw [Prod.mk.injEq]
  constructor
  · apply BasicString.eq_of_chars_eq
    rw [eraseIf_chars]
    exact List.filter_eq_self.mpr fun x hx => by rw [h x hx]; rfl
  · rw [eraseIf_count, hf]
    rfl

/-- Erasing when every character matches empties the string. -/
theorem eraseIf_of_all_mem (pred : α → Bool) (c : BasicString α)
    (h : ∀ x ∈ c.chars, pred x = true) : eraseIf pred c = (c.eraseAll, c.size) := by
  have hf : c.chars.filter (fun x => pred x) = c.chars := List.filter_eq_self.mpr h
  have hn : c.chars.filter (fun x => !(pred x)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by rw [h x hx]; simp
  rw [Prod.mk.injEq]
  constructor
  · apply BasicString.eq_of_chars_eq
    rw [eraseIf_chars, hn]
    rfl
  · rw [eraseIf_count, hf]
    rfl

/-- [string.erasure]/1: the characters equal to `value` are erased. -/
theorem eraseValue_chars [DecidableEq α] (v : α) (c : BasicString α) :
    (eraseValue v c).1.chars = c.chars.filter (fun x => !(x = v)) :=
  eraseIf_chars _ c

/-- [string.erasure]/1: the returned number counts the occurrences of
`value`. -/
theorem eraseValue_count [DecidableEq α] (v : α) (c : BasicString α) :
    (eraseValue v c).2 = c.chars.count v := by
  simp only [eraseValue, eraseIf_count]
  induction c.chars with
  | nil => rfl
  | cons a xs ih =>
      by_cases h : a = v <;> simp [List.filter, List.count, h, ih]

/-- [string.erasure]/1: `eraseValue` is the draft's program written out with
`remove`, `distance` and `erase(it, end())` on the permuted sequence. -/
theorem eraseValue_program [DecidableEq α] (v : α) (c : BasicString α) :
    eraseValue v c =
      (let ys : BasicString α := ⟨(remove (fun x => x = v) c.chars).2⟩
       (ys.eraseRange (remove (fun x => x = v) c.chars).1 ys.endIndex,
         distance (remove (fun x => x = v) c.chars).1 ys.endIndex)) := rfl

/-! ### Examples -/

#guard (eraseValue 'a' ⟨"banana".toList⟩).1.chars = "bnn".toList
#guard (eraseValue 'a' ⟨"banana".toList⟩).2 = 3
#guard (eraseValue 'z' ⟨"banana".toList⟩) = (⟨"banana".toList⟩, 0)
#guard (eraseIf (fun c => c == 'b' || c == 'n') ⟨"banana".toList⟩) = (⟨"aaa".toList⟩, 3)
#guard (remove (· = 'a') "banana".toList) = (3, "bnnaaa".toList)

end CppStd.Strings.Part03

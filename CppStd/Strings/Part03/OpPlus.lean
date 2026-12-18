import CppStd.Strings.Part03.Basic

/-!
# [string.op.plus] `operator+`

Each overload is specified as "Equivalent to" a short program that copies or
mutates one operand and appends / inserts the other. The model here makes
those programs executable on the abstract `basic_string` state and extracts
what every overload has in common: the result is the concatenation of the two
character sequences, `const` operands are unchanged, rvalue string operands
are left in a valid state, and a result longer than `max_size()` throws
`length_error` without other effects ([string.require]/1–2).
-/

namespace CppStd.Strings.Part03

/-- Kinds of parameter types in the signatures of [string.op.plus]. -/
inductive OperandKind where
  /-- `const basic_string<charT, traits, Allocator>&` -/
  | strConst
  /-- `basic_string<charT, traits, Allocator>&&` -/
  | strRvalue
  /-- `const charT*` -/
  | cstr
  /-- `charT` -/
  | char
  /-- `type_identity_t<basic_string_view<charT, traits>>` -/
  | view
  deriving Repr, DecidableEq, Inhabited

/-- An argument to `operator+`, carrying the characters it denotes. -/
inductive Operand (α : Type u) where
  /-- A `basic_string` argument; `true` for an rvalue argument. -/
  | str (isRvalue : Bool) (s : BasicString α)
  /-- `const charT*`: the characters up to the terminator. -/
  | cstr (cs : List α)
  /-- `charT`. -/
  | char (c : α)
  /-- A `basic_string_view`. -/
  | view (sv : List α)
  deriving Repr

namespace Operand

/-- The kind of an operand. -/
def kind : Operand α → OperandKind
  | str false _ => .strConst
  | str true _ => .strRvalue
  | cstr _ => .cstr
  | char _ => .char
  | view _ => .view

/-- The characters denoted. -/
def chars : Operand α → List α
  | str _ s => s.chars
  | cstr cs => cs
  | char c => [c]
  | view sv => sv

/-- An argument is valid when every `basic_string` object it denotes is valid
(`size() ≤ max_size()`). -/
def valid (maxSize : Nat) : Operand α → Prop
  | str _ s => s.Valid maxSize
  | _ => True

/-- An argument matchesKind a parameter kind of a signature ([over.match.viable]). -/
def matchesKind : Operand α → OperandKind → Bool
  | str false _, .strConst => true
  | str true _, .strRvalue => true
  | cstr _, .cstr => true
  | char _, .char => true
  | view _, .view => true
  | _, _ => false

theorem matches_strConst {a : BasicString α} {k : OperandKind}
    (h : Operand.matchesKind (Operand.str false a) k = true) : k = .strConst := by
  cases k <;> simp [matchesKind] at h <;> trivial

theorem matches_strRvalue {a : BasicString α} {k : OperandKind}
    (h : Operand.matchesKind (Operand.str true a) k = true) : k = .strRvalue := by
  cases k <;> simp [matchesKind] at h <;> trivial

end Operand

/-- One signature `operator+(Lhs, Rhs)` of [string.op.plus]. -/
structure Overload where
  /-- Parameter type of the first parameter. -/
  lhs : OperandKind
  /-- Parameter type of the second parameter. -/
  rhs : OperandKind
  deriving Repr, DecidableEq, Inhabited

/-- The sixteen signatures of [string.op.plus] in the order of the subclause
(paragraphs 1–13; paragraphs 1, 2 and 4 each give two signatures). -/
def overloads : List Overload :=
  [⟨.strConst, .strConst⟩, ⟨.strConst, .cstr⟩,              -- /1
   ⟨.strRvalue, .strConst⟩, ⟨.strRvalue, .cstr⟩,           -- /2
   ⟨.strRvalue, .strRvalue⟩,                               -- /3
   ⟨.strConst, .strRvalue⟩, ⟨.cstr, .strRvalue⟩,            -- /4
   ⟨.cstr, .strConst⟩,                                     -- /5
   ⟨.char, .strConst⟩,                                     -- /6
   ⟨.char, .strRvalue⟩,                                    -- /7
   ⟨.strConst, .char⟩,                                     -- /8
   ⟨.strRvalue, .char⟩,                                    -- /9
   ⟨.strConst, .view⟩, ⟨.strRvalue, .view⟩,                -- /10, /11
   ⟨.view, .strConst⟩, ⟨.view, .strRvalue⟩]                -- /12, /13

theorem overloads_length : overloads.length = 16 := by decide

theorem overloads_nodup : overloads.Nodup := by decide

/-- Which `basic_string` object the "Equivalent to" program of a signature
copies or mutates. -/
inductive Target where
  /-- The `lhs` object. -/
  | lhs
  /-- The `rhs` object. -/
  | rhs
  deriving Repr, DecidableEq, Inhabited

/-- The member through which the other operand is joined. -/
inductive Join where
  /-- `r.append(x)` ([string.append]). -/
  | append
  /-- `r.insert(0, x)` ([string.insert]/3). -/
  | insert0
  /-- `r.insert(r.begin(), c)` ([string.insert]/6). -/
  | insertBegin
  /-- `r.push_back(c)` ([string.push.back]). -/
  | pushBack
  deriving Repr, DecidableEq, Inhabited

/-- Shape of an "Equivalent to" program `t = x; t.<join>(y); return t`:
`copy = true` when a copy `r` of the target operand is made (the operand is
then unchanged), `copy = false` when the rvalue operand itself is mutated
and returned by `std::move`. -/
structure Strategy where
  /-- The `basic_string` operand that provides the result object. -/
  target : Target
  /-- Whether a copy of the target operand is made. -/
  copy : Bool
  /-- The member used to add the other operand. -/
  join : Join
  deriving Repr, DecidableEq, Inhabited

/-- [string.op.plus]/1–13: the "Equivalent to" program of each signature. -/
def strategyTable : List (Overload × Strategy) :=
  [(⟨.strConst, .strConst⟩, ⟨.lhs, true, .append⟩),        -- /1: r = lhs; r.append(rhs); return r
   (⟨.strConst, .cstr⟩, ⟨.lhs, true, .append⟩),
   (⟨.strRvalue, .strConst⟩, ⟨.lhs, false, .append⟩),     -- /2: lhs.append(rhs); return move(lhs)
   (⟨.strRvalue, .cstr⟩, ⟨.lhs, false, .append⟩),
   (⟨.strRvalue, .strRvalue⟩, ⟨.lhs, false, .append⟩),    -- /3: both left valid but unspecified
   (⟨.strConst, .strRvalue⟩, ⟨.rhs, false, .insert0⟩),    -- /4: rhs.insert(0, lhs); return move(rhs)
   (⟨.cstr, .strRvalue⟩, ⟨.rhs, false, .insert0⟩),
   (⟨.cstr, .strConst⟩, ⟨.rhs, true, .insert0⟩),          -- /5: r = rhs; r.insert(0, lhs); return r
   (⟨.char, .strConst⟩, ⟨.rhs, true, .insertBegin⟩),      -- /6: r = rhs; r.insert(r.begin(), lhs)
   (⟨.char, .strRvalue⟩, ⟨.rhs, false, .insertBegin⟩),    -- /7: rhs.insert(rhs.begin(), lhs)
   (⟨.strConst, .char⟩, ⟨.lhs, true, .pushBack⟩),         -- /8: r = lhs; r.push_back(rhs)
   (⟨.strRvalue, .char⟩, ⟨.lhs, false, .pushBack⟩),       -- /9: lhs.push_back(rhs); return move(lhs)
   (⟨.strConst, .view⟩, ⟨.lhs, true, .append⟩),           -- /10: r = lhs; r.append(rhs)
   (⟨.strRvalue, .view⟩, ⟨.lhs, false, .append⟩),         -- /11: lhs.append(rhs); return move(lhs)
   (⟨.view, .strConst⟩, ⟨.rhs, true, .insert0⟩),          -- /12: r = rhs; r.insert(0, lhs)
   (⟨.view, .strRvalue⟩, ⟨.rhs, false, .insert0⟩)]         -- /13: rhs.insert(0, lhs); return move(rhs)

/-- The "Equivalent to" program of a signature, if the subclause gives one
(`none` for a parameter-type pair that is not a signature of the subclause). -/
def strategy : Overload → Option Strategy
  | ⟨.strConst, .strConst⟩ => some ⟨.lhs, true, .append⟩
  | ⟨.strConst, .cstr⟩ => some ⟨.lhs, true, .append⟩
  | ⟨.strRvalue, .strConst⟩ => some ⟨.lhs, false, .append⟩
  | ⟨.strRvalue, .cstr⟩ => some ⟨.lhs, false, .append⟩
  | ⟨.strRvalue, .strRvalue⟩ => some ⟨.lhs, false, .append⟩
  | ⟨.strConst, .strRvalue⟩ => some ⟨.rhs, false, .insert0⟩
  | ⟨.cstr, .strRvalue⟩ => some ⟨.rhs, false, .insert0⟩
  | ⟨.cstr, .strConst⟩ => some ⟨.rhs, true, .insert0⟩
  | ⟨.char, .strConst⟩ => some ⟨.rhs, true, .insertBegin⟩
  | ⟨.char, .strRvalue⟩ => some ⟨.rhs, false, .insertBegin⟩
  | ⟨.strConst, .char⟩ => some ⟨.lhs, true, .pushBack⟩
  | ⟨.strRvalue, .char⟩ => some ⟨.lhs, false, .pushBack⟩
  | ⟨.strConst, .view⟩ => some ⟨.lhs, true, .append⟩
  | ⟨.strRvalue, .view⟩ => some ⟨.lhs, false, .append⟩
  | ⟨.view, .strConst⟩ => some ⟨.rhs, true, .insert0⟩
  | ⟨.view, .strRvalue⟩ => some ⟨.rhs, false, .insert0⟩
  | _ => none

/-- `strategy` agrees with the table `strategyTable`. -/
theorem strategy_eq_table (o : Overload) : ∀ s ∈ strategy o, (o, s) ∈ strategyTable := by
  cases o with | mk l r =>
    cases l <;> cases r <;> simp [strategy, strategyTable]

/-- Every signature in [string.op.plus] has an "Equivalent to" program. -/
theorem overloads_have_strategy : ∀ o ∈ overloads, ∃ s, strategy o = some s := by
  intro o ho
  cases o with | mk l r =>
    cases l <;> cases r <;>
      simp only [overloads, List.mem_cons, List.not_mem_nil] at ho <;>
      simp [strategy] at ho ⊢

/-- Facts about the table, checked by `decide`: the target of each program is
its `basic_string` operand, and it is mutated (not copied) only when that
operand is an rvalue ([string.op.plus]/3 additionally leaves the rvalue
`rhs` in a valid but unspecified state). -/
theorem strategyTable_facts : ∀ p ∈ strategyTable,
    ((p.2.target = .lhs → p.1.lhs = .strConst ∨ p.1.lhs = .strRvalue) ∧
     (p.2.target = .rhs → p.1.rhs = .strConst ∨ p.1.rhs = .strRvalue) ∧
     (p.2.target = .lhs ∧ p.2.copy = false → p.1.lhs = .strRvalue) ∧
     (p.2.target = .rhs ∧ p.2.copy = false → p.1.rhs = .strRvalue)) := by
  decide

/-! ### Running an "Equivalent to" program -/

/-- The operand that provides the result object. -/
def target (st : Strategy) (l r : Operand α) : Operand α :=
  if st.target = .lhs then l else r

/-- The operand that is appended or inserted. -/
def other (st : Strategy) (l r : Operand α) : Operand α :=
  if st.target = .lhs then r else l

/-- The program places the other operand on the correct side of the target:
before it when the target is `rhs`, after it when the target is `lhs`. -/
def Strategy.wf : Strategy → Bool
  | ⟨.lhs, _, .append⟩ => true
  | ⟨.lhs, _, .pushBack⟩ => true
  | ⟨.rhs, _, .insert0⟩ => true
  | ⟨.rhs, _, .insertBegin⟩ => true
  | _ => false

/-- The program is well-formed. -/
def Strategy.wellFormed (st : Strategy) : Prop := st.wf = true

/-- Every "Equivalent to" program of the subclause is well-formed. -/
theorem strategyTable_wellFormed : ∀ p ∈ strategyTable, p.2.wf = true := by decide

/-- The character sequence of the result object, before the `max_size` check. -/
def joined (st : Strategy) (l r : Operand α) : List α :=
  match st.join with
  | .append | .pushBack => (target st l r).chars ++ (other st l r).chars
  | .insert0 | .insertBegin => (other st l r).chars ++ (target st l r).chars

theorem other_chars (st : Strategy) (l r : Operand α) :
    (other st l r).chars = (if st.target = .lhs then r else l).chars := by
  cases st with | mk t _ _ => cases t <;> simp [other]

theorem target_chars (st : Strategy) (l r : Operand α) :
    (target st l r).chars = (if st.target = .lhs then l else r).chars := by
  cases st with | mk t _ _ => cases t <;> simp [target]

/-- Whatever program the subclause gives, the resulting sequence is `lhs`
followed by `rhs`. -/
theorem joined_eq (st : Strategy) (hw : st.wellFormed) (l r : Operand α) :
    joined st l r = l.chars ++ r.chars := by
  cases st with | mk t c j =>
    cases t <;> cases j <;>
      simp [Strategy.wellFormed, Strategy.wf, joined, target, other, Operand.chars] at hw ⊢

/-- Whether the result fits in a `basic_string` of this specialization. -/
def fits (maxSize : Nat) (st : Strategy) (l r : Operand α) : Bool :=
  (joined st l r).length ≤ maxSize

theorem fits_eq (maxSize : Nat) (st : Strategy) (hw : st.wellFormed) (l r : Operand α) :
    fits maxSize st l r = (l.chars.length + r.chars.length ≤ maxSize) := by
  simp [fits, joined_eq _ hw, List.length_append]

/-- The returned object ([string.require]/1: `length_error` if the size would
exceed `max_size()`). -/
def resultOf (maxSize : Nat) (st : Strategy) (l r : Operand α) :
    Except StdException (BasicString α) :=
  if fits maxSize st l r then .ok ⟨joined st l r⟩ else .error .length_error

/-- The state of the `basic_string` operand `o` on the given side after the
call: a copied or non-target operand is unchanged; a mutated target is moved
from (valid but unspecified: here empty) if the call succeeded and unchanged
otherwise ([string.require]/2). -/
def postState (maxSize : Nat) (st : Strategy) (l r : Operand α) (side : Target) (o : Operand α) :
    BasicString α :=
  match o with
  | .str _ s =>
      if st.target = side && !st.copy && fits maxSize st l r then ⟨[]⟩ else s
  | _ => ⟨[]⟩

/-- Outcome of an "Equivalent to" program: the returned value and the
post-states of the two `basic_string` arguments (first `lhs`, then `rhs`). -/
def runStrategy (maxSize : Nat) (st : Strategy) (l r : Operand α) :
    Except StdException (BasicString α) × BasicString α × BasicString α :=
  (resultOf maxSize st l r, postState maxSize st l r .lhs l, postState maxSize st l r .rhs r)

/-! ### Specification -/

/-- Everything [string.op.plus] requires of a call `lhs + rhs` that selects
overload `o`. `oc` is the returned value and the post-states of `lhs` and
`rhs`. -/
structure PlusSpec (o : Overload) (maxSize : Nat) (l r : Operand α)
    (oc : Except StdException (BasicString α) × BasicString α × BasicString α) : Prop where
  /-- [string.op.plus]/1–13: the result is the concatenation of the characters
  of the two operands, in order, or `length_error` ([string.require]/1). -/
  result : oc.1 = if l.chars.length + r.chars.length ≤ maxSize then
      .ok ⟨l.chars ++ r.chars⟩ else .error .length_error
  /-- [string.require]/2: when `length_error` is thrown the `basic_string`
  operands are unchanged. -/
  no_effect_on_error : l.chars.length + r.chars.length > maxSize →
      (∀ b a, l = Operand.str b a → oc.2.1 = a) ∧ (∀ b a, r = Operand.str b a → oc.2.2 = a)
  /-- [string.op.plus]/1, 4, 5, 6, 8, 10, 12: an operand bound to
  `const basic_string&` is unchanged. -/
  const_unchanged : ∀ a, l = Operand.str false a → oc.2.1 = a
  const_unchanged_rhs : ∀ a, r = Operand.str false a → oc.2.2 = a
  /-- [string.op.plus]/2, 3, 4, 7, 9, 11, 13: an rvalue `basic_string` operand
  is left in a valid but unspecified state: `size() ≤ max_size()`. -/
  rvalue_valid : ∀ a, l = Operand.str true a → a.Valid maxSize → oc.2.1.Valid maxSize
  rvalue_valid_rhs : ∀ a, r = Operand.str true a → a.Valid maxSize → oc.2.2.Valid maxSize

theorem postState_valid (maxSize : Nat) (st : Strategy) (l r : Operand α) (side : Target)
    (o : Operand α) (h : o.valid maxSize) : (postState maxSize st l r side o).Valid maxSize := by
  cases o with
  | str _ s =>
      show ((if st.target = side && !st.copy && fits maxSize st l r then
        (⟨[]⟩ : BasicString α) else s).Valid maxSize)
      by_cases _hfit : (st.target = side && !st.copy && fits maxSize st l r) = true
      · simp only [_hfit, reduceIte]; exact BasicString.valid_empty _
      · have hf : (st.target = side && !st.copy && fits maxSize st l r) = false := by simp [_hfit]
        simp only [hf]
        exact h
  | cstr _ => exact BasicString.valid_empty _
  | char _ => exact BasicString.valid_empty _
  | view _ => exact BasicString.valid_empty _

/-- A `const basic_string&` operand bound to a signature is never mutated
(only an rvalue operand is). -/
theorem postState_const (maxSize : Nat) (st : Strategy) (l r : Operand α) (side : Target)
    (a : BasicString α) (h : ¬ (st.target = side ∧ st.copy = false)) :
    postState maxSize st l r side (Operand.str false a) = a := by
  by_cases hc : (st.target = side && !st.copy && fits maxSize st l r) = true
  · exfalso
    apply h
    simp only [Bool.and_eq_true, Bool.and_assoc] at hc
    exact ⟨of_decide_eq_true hc.1, by simpa using hc.2.1⟩
  · simp [postState, hc]

/-- [string.require]/2: when the call throws, every `basic_string` operand is
unchanged. -/
theorem postState_error (maxSize : Nat) (st : Strategy) (l r : Operand α) (side : Target)
    (b : Bool) (a : BasicString α) (hf : fits maxSize st l r = false) :
    postState maxSize st l r side (Operand.str b a) = a := by
  simp [postState, hf]

/-- The returned value does not depend on which program the subclause picks. -/
theorem resultOf_independent (maxSize : Nat) {st₁ st₂ : Strategy} (h₁ : st₁.wellFormed)
    (h₂ : st₂.wellFormed) (l r : Operand α) :
    resultOf maxSize st₁ l r = resultOf maxSize st₂ l r := by
  simp only [resultOf, fits_eq _ _ h₁, fits_eq _ _ h₂, joined_eq _ h₁, joined_eq _ h₂]

/-- [string.op.plus]/1–13: for any two signatures selected by the same pair of
operands, the results agree. -/
theorem runStrategy_result_eq {o₁ o₂ : Overload} {st₁ st₂ : Strategy}
    (h₁ : st₁ ∈ strategy o₁) (h₂ : st₂ ∈ strategy o₂) (maxSize : Nat)
    (l r : Operand α) :
    (runStrategy maxSize st₁ l r).1 = (runStrategy maxSize st₂ l r).1 :=
  resultOf_independent maxSize (strategyTable_wellFormed _ (strategy_eq_table o₁ st₁ h₁))
    (strategyTable_wellFormed _ (strategy_eq_table o₂ st₂ h₂)) l r

/-! ### Examples and consequences -/

section Examples

/-- `operator+(const basic_string&, charT)` applied to `"ab"` and `'c'`. -/
example : (runStrategy 100 ⟨.lhs, true, .pushBack⟩ (.str false ⟨"ab".toList⟩) (.char 'c')).1 =
    .ok ⟨"abc".toList⟩ := by rfl

/-- [string.op.plus]/3: the rvalue operands are left valid (the mutated `lhs`
is empty here; the model leaves the rvalue `rhs` unchanged, which is one
valid state). -/
example : (runStrategy 100 ⟨.lhs, false, .append⟩ (.str true ⟨"ab".toList⟩) (.str true ⟨"cd".toList⟩)) =
    (.ok ⟨"abcd".toList⟩, ⟨[]⟩, ⟨"cd".toList⟩) := by rfl

/-- [string.require]/1: exceeding `max_size()` throws `length_error`. -/
example : (runStrategy 3 ⟨.lhs, true, .append⟩ (.str false ⟨"ab".toList⟩) (.str false ⟨"cd".toList⟩)).1 =
    .error .length_error := by rfl

/-- [string.require]/2: … and the operands are unchanged. -/
example : (runStrategy 3 ⟨.lhs, false, .append⟩ (.str true ⟨"ab".toList⟩) (.str false ⟨"cd".toList⟩)).2.2 =
    ⟨"cd".toList⟩ := by rfl

/-- `operator+(const charT*, basic_string&&)` inserts at the front. -/
example : (runStrategy 100 ⟨.rhs, false, .insert0⟩ (.cstr "ab".toList) (.str true ⟨"cd".toList⟩)).1 =
    .ok ⟨"abcd".toList⟩ := by decide

/-- Concatenation of `const` operands is associative: `(a + b) + c` and
`a + (b + c)` both yield `a ++ b ++ c` when within `max_size()`. -/
theorem concat_assoc (maxSize : Nat) (a b : BasicString Char) (c : Char)
    (h2 : a.chars.length + (b.chars ++ [c]).length ≤ maxSize) :
    (runStrategy maxSize ⟨.lhs, true, .pushBack⟩ (.str false ⟨a.chars ++ b.chars⟩) (.char c)).1 =
      (runStrategy maxSize ⟨.lhs, true, .append⟩ (.str false a)
        (.str false ⟨b.chars ++ [c]⟩)).1 := by
  have hw₁ : (⟨.lhs, true, .pushBack⟩ : Strategy).wellFormed := by rfl
  have hw₂ : (⟨.lhs, true, .append⟩ : Strategy).wellFormed := by rfl
  simp only [List.length_append, List.length_singleton] at h2
  have hf1 : fits maxSize ⟨.lhs, true, .pushBack⟩ (Operand.str false ⟨a.chars ++ b.chars⟩)
      (Operand.char c) = true := by
    rw [fits_eq _ _ hw₁]; simp only [Operand.chars, List.length_append, List.length_singleton]; omega
  have hf2 : fits maxSize ⟨.lhs, true, .append⟩ (Operand.str false a)
      (Operand.str false ⟨b.chars ++ [c]⟩) = true := by
    rw [fits_eq _ _ hw₂]; simp only [Operand.chars, List.length_append, List.length_singleton]; omega
  simp only [runStrategy, resultOf, hf1, hf2, joined_eq _ hw₁, joined_eq _ hw₂, Operand.chars]
  simp [List.append_assoc]
end Examples

/-! ### [string.op.plus]/14: the `type_identity_t` note -/

/-- Whether a parameter type of a signature takes part in deducing `charT`
and `traits`: a `type_identity_t<basic_string_view<charT, traits>>` parameter
is a non-deduced context ([temp.deduct.type]/5), so it never does. -/
def deducesCharT : OperandKind → Bool
  | .view => false
  | _ => true

/-- [string.op.plus]/14: for each signature with a `basic_string_view`
parameter, `charT` and `traits` are deduced from exactly one operand, the
`basic_string` operand, so an object of any type `T` implicitly convertible
to `basic_string_view<charT, traits>` can be concatenated. -/
theorem view_overloads_deduce_from_string : ∀ o ∈ overloads,
    o.lhs = .view ∨ o.rhs = .view →
      ((o.lhs = .strConst ∨ o.lhs = .strRvalue) ∧ deducesCharT o.lhs = true ∧ deducesCharT o.rhs = false) ∨
      ((o.rhs = .strConst ∨ o.rhs = .strRvalue) ∧ deducesCharT o.rhs = true ∧ deducesCharT o.lhs = false) := by
  decide

/-- Every signature has at least one operand from which `charT` is deduced. -/
theorem overloads_deduce (o : Overload) (h : o ∈ overloads) :
    deducesCharT o.lhs = true ∨ deducesCharT o.rhs = true := by
  cases o with | mk l r =>
    cases l <;> cases r <;> simp [deducesCharT] <;> simp [overloads] at h

end CppStd.Strings.Part03

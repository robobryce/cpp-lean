import CppStd.Threads.Part02.RefPtr

/-!
# [atomics.ref.memop] Member operators common to integers and pointers

For the integer and pointer specializations, `++`/`--` are defined in terms of
`fetch_add`/`fetch_sub` with operand `1`.
-/

namespace CppStd.Threads.Part02

/-- [atomics.ref.memop]/2: the referred type is required to be a specialization
for an integral or pointer type: the members below exist exactly for those. -/
def HasMemberOperators (t : CppType) : Bool :=
  match t with
  | .fundamental f => f.isIntegral && !(f == .bool)
  | .pointer _ => true
  | _ => false

/-- [atomics.ref.memop]/4, /6: an arithmetic model of the value type: the
plain `+`/`-` with `1` used to form the returned value. -/
structure ArithModel (A : Type) where
  /-- Plain addition. -/
  add : A → A → A
  /-- Plain subtraction. -/
  sub : A → A → A
  /-- The literal `1`. -/
  one : A

/-- [atomics.ref.memop]/5: `operator++()` is equivalent to
`return fetch_add(1) + 1;`: the object gets the atomic `+1`, the returned value
is the plain `+1` of the old value. -/
def PreIncSpec (M : ArithModel A) (fetchAdd : RefState A → RefState A × A)
    (s s' : RefState A) (result : A) : Prop :=
  ∃ old : A, fetchAdd s = (s', old) ∧ result = M.add old M.one

/-- [atomics.ref.memop]/7: `operator++(int)` is equivalent to
`return fetch_add(1);`. -/
def PostIncSpec (fetchAdd : RefState A → RefState A × A) (s s' : RefState A) (result : A) : Prop :=
  fetchAdd s = (s', result)

/-- [atomics.ref.memop]/8: `operator--()` is equivalent to
`return fetch_sub(1) - 1;`. -/
def PreDecSpec (M : ArithModel A) (fetchSub : RefState A → RefState A × A)
    (s s' : RefState A) (result : A) : Prop :=
  ∃ old : A, fetchSub s = (s', old) ∧ result = M.sub old M.one

/-- [atomics.ref.memop]/9: `operator--(int)` is equivalent to
`return fetch_sub(1);`. -/
def PostDecSpec (fetchSub : RefState A → RefState A × A) (s s' : RefState A) (result : A) : Prop :=
  fetchSub s = (s', result)

/-- The integer arithmetic model with `+`, `-` and `1`. -/
def intArith : ArithModel Int := ⟨(· + ·), (· - ·), 1⟩

/-- On integers, `fetch_add(1)` is modelled by the plain increment. -/
def intFetchAdd : RefState Int → RefState Int × Int := fun s => (s + 1, s)

/-- `++x` on an integer leaves `x + 1` in the object and returns `x + 1`. -/
theorem PreIncSpec_int (s s' : RefState Int) (result : Int) :
    PreIncSpec intArith intFetchAdd s s' result ↔ s' = s + 1 ∧ result = s + 1 := by
  constructor
  · intro h
    rcases h with ⟨old, h1, h2⟩
    simp only [intFetchAdd, intArith, Prod.mk.injEq] at h1 h2
    exact ⟨h1.1.symm, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨s, ?_, ?_⟩
    · simp only [intFetchAdd, h1, Prod.mk.injEq]
    · simp only [intArith, h2]

/-- `x++` on an integer leaves `x + 1` in the object and returns `x`. -/
theorem PostIncSpec_int (s s' : RefState Int) (result : Int) :
    PostIncSpec intFetchAdd s s' result ↔ s' = s + 1 ∧ result = s := by
  simp [PostIncSpec, intFetchAdd, Prod.mk.injEq]
  constructor <;> intro h <;> exact ⟨h.1.symm, h.2.symm⟩

end CppStd.Threads.Part02

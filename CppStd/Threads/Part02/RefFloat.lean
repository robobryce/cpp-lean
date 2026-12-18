import CppStd.Threads.Part02.RefInt

/-!
# [atomics.ref.float] Specializations for floating-point types

`atomic_ref<T>` for floating-point types provides `fetch_key`, `store_key`
and `operator op=` for `add`, `sub`, `max`, `min`, `fmaximum`, `fminimum`,
`fmaximum_num`, `fminimum_num`. The `max`/`min` results may be unspecified for
NaN arguments and for differently-signed zeros ([atomics.ref.float]/7); the
`fmaximum_num`/`fminimum_num` variants are fully determined.
-/

namespace CppStd.Threads.Part02

/-- The keys of Table [tab:atomic.types.int.comp] that are meaningful for
floating-point types ([atomics.ref.float]/5): `add`, `sub`, `max`, `min` as
for integers, and the `f*` keys specified in this subclause. -/
inductive FloatKey where
  | add | sub | max | min | fmaximum | fminimum | fmaximum_num | fminimum_num
  deriving Repr, BEq, DecidableEq

/-- [atomics.ref.float]/5: the correspondence for `add`/`sub` is that of the
integer table; `max`/`min` are specified below; the `f*` keys likewise. -/
def floatKeyOfInt : IntKey → Option FloatKey
  | .add => some .add | .sub => some .sub | .max => some .max | .min => some .min
  | _ => none

/-- The members of the floating-point specializations ([atomics.ref.float]/3). -/
def floatingRefMembers : List String :=
  ["atomic_ref", "store_key", "operator=", "load", "exchange", "compare_exchange_weak",
   "compare_exchange_strong", "wait", "notify_one", "notify_all", "address",
   "fetch_key", "operator op=", "required_alignment", "is_lock_free", "is_always_lock_free"]

/-! ## A floating-point value model -/

/-- The properties of floating-point values used by this subclause
([basic.fundamental]/12, [c.limits]): a strict order on non-NaN values and
the classification of NaN and signed zeros. -/
structure FloatModel (F : Type) where
  /-- The value is NaN. -/
  isNaN : F → Bool
  /-- The value is `-0`. -/
  isNegZero : F → Bool
  /-- The value is `+0`. -/
  isPosZero : F → Bool
  /-- `x < y` (false if either is NaN). -/
  lt : F → F → Bool
  lt_irrefl : ∀ x, lt x x = false
  lt_asymm : ∀ x y, lt x y = true → lt y x = false
  lt_trichotomy : ∀ x y, isNaN x = false → isNaN y = false → x ≠ y →
    lt x y = true ∨ lt y x = true ∨
      ((isNegZero x = true ∨ isPosZero x = true) ∧ (isNegZero y = true ∨ isPosZero y = true))
  /-- `+0` and `-0` are not ordered. -/
  negZero_not_lt_posZero : ∀ x y, isNegZero x = true → isPosZero y = true → lt x y = false
  posZero_not_lt_negZero : ∀ x y, isPosZero x = true → isNegZero y = true → lt x y = false
  /-- Signed zeros are not NaN. -/
  negZero_not_nan : ∀ x, isNegZero x = true → isNaN x = false
  posZero_not_nan : ∀ x, isPosZero x = true → isNaN x = false
  /-- The value is representable in the type ([c.limits]/`numeric_limits`). -/
  representable : F → Prop
  /-- The floating-point `+` / `-` of the type ([expr.add]); their results may
  be unspecified when not representable ([atomics.ref.float]/7 remarks). -/
  add : F → F → F
  sub : F → F → F

/-! ## The `max`/`min` computations -/

/-- The allowed results of a `max`/`min` key ([atomics.ref.float]/7). For
`max`/`fmaximum` a NaN is returned only when both arguments are NaN, and
which of differently signed zeros is returned is unspecified; the
`fmaximum_num`/`fminimum_num` variants fully determine the result. -/
def FPResult (m : FloatModel F) (k : FloatKey) (x y : F) (r : F) : Prop :=
  match k with
  | .add => r = m.add x y
  | .sub => r = m.sub x y
  | .max | .fmaximum | .fmaximum_num =>
      if m.isNaN x ∧ m.isNaN y then m.isNaN r = true
      else if m.isNaN x then r = y ∨ m.isNaN r = true
      else if m.isNaN y then r = x ∨ m.isNaN r = true
      else if m.lt x y then r = y
      else if m.lt y x then r = x
      else if m.isNegZero x ∧ m.isPosZero y ∧ k = .fmaximum_num then r = y
      else r = x
  | .min | .fminimum | .fminimum_num =>
      if m.isNaN x ∧ m.isNaN y then m.isNaN r = true
      else if m.isNaN x then r = y ∨ m.isNaN r = true
      else if m.isNaN y then r = x ∨ m.isNaN r = true
      else if m.lt x y then r = x
      else if m.lt y x then r = y
      else if m.isPosZero x ∧ m.isNegZero y ∧ k = .fminimum_num then r = y
      else r = x

/-- [atomics.ref.float]/7: `fetch_max` behaves as `fmaximum_num` when neither
argument is NaN and the zeros are not differently signed. -/
theorem fetch_max_eq_fmaximum_num (m : FloatModel F) {x y r : F}
    (hx : m.isNaN x = false) (hy : m.isNaN y = false)
    (hz : ¬ (m.isNegZero x = true ∧ m.isPosZero y = true))
    (h : FPResult m .max x y r) : FPResult m .fmaximum_num x y r := by
  simp [FPResult, hx, hy, hz] at h ⊢
  exact h

/-- [atomics.ref.float]/7: `fetch_max` returns a NaN when both arguments are NaN. -/
theorem fetch_max_nan_nan (m : FloatModel F) {x y r : F} (hx : m.isNaN x = true) (hy : m.isNaN y = true)
    (h : FPResult m .max x y r) : m.isNaN r = true := by
  simp [FPResult, hx, hy] at h
  exact h

/-- [atomics.ref.float]/7: with one NaN argument, `fetch_max` returns the
other argument or a NaN. -/
theorem fetch_max_nan_other (m : FloatModel F) {x y r : F} (hx : m.isNaN x = true)
    (hy : m.isNaN y = false) (h : FPResult m .max x y r) : r = y ∨ m.isNaN r = true := by
  simp [FPResult, hx, hy] at h
  exact h

/-- [atomics.ref.float]/7: `fetch_max` of ordered non-NaN arguments returns the
greater argument. -/
theorem fetch_max_of_lt (m : FloatModel F) {x y r : F} (hx : m.isNaN x = false)
    (hy : m.isNaN y = false) (hlt : m.lt x y = true) (h : FPResult m .max x y r) : r = y := by
  simp [FPResult, hx, hy, hlt] at h
  exact h

/-- [atomics.ref.float]/7: `fmaximum_num(-0, +0)` is `+0`. -/
theorem fmaximum_num_pos_zero (m : FloatModel F) {x y r : F} (hx : m.isNegZero x = true)
    (hy : m.isPosZero y = true) (h : FPResult m .fmaximum_num x y r) : r = y := by
  have hx' := m.negZero_not_nan x hx
  have hy' := m.posZero_not_nan y hy
  have hlt := m.negZero_not_lt_posZero x y hx hy
  have hgt := m.posZero_not_lt_negZero y x hy hx
  simp [FPResult, hx, hy, hx', hy', hlt, hgt] at h
  exact h

/-- [atomics.ref.float]/8 (recommended practice): implementations should
return `-0` from `fetch_max` when both arguments are `-0`. -/
def recommendsNegativeZero (m : FloatModel F) : Prop :=
  ∀ x y r, m.isNegZero x = true → m.isNegZero y = true → FPResult m .max x y r → r = x ∨ r = y

/-- A `fetch_max` on `-0` arguments yields a `-0`. -/
theorem recommendsNegativeZero_intro (m : FloatModel F)
    (h : ∀ x y, m.isNegZero x = true → m.isNegZero y = true →
      m.lt x y = false ∧ m.lt y x = false) :
    recommendsNegativeZero m := by
  intro x y r hx hy hr
  have hx' := m.negZero_not_nan x hx
  have hy' := m.negZero_not_nan y hy
  simp [FPResult, hx, hy, hx', hy', (h x y hx hy).1, (h x y hx hy).2] at hr
  exact Or.inl hr

/-! ## A concrete toy model -/

/-- Finite magnitudes of the toy format. -/
inductive Mag where
  | m0 | m1 | m2
  deriving Repr, BEq, DecidableEq

/-- Position of a finite magnitude (at least `1`). -/
def Mag.ordinal : Mag → Int
  | m0 => 1 | m1 => 2 | m2 => 3

/-- A toy floating-point value: NaN, `-0`, `+0`, `-∞`, `+∞`, or a finite
magnitude with sign. Every value is canonical and the domain is finite, so
all properties of the model are proved by case analysis and `decide`. -/
inductive ToyFP where
  | nan | nzero | pzero | ninf | pinf | nfin (m : Mag) | pfin (m : Mag)
  deriving Repr, BEq, DecidableEq

/-- Ordering key: NaN and the zeros have key `0`; other values are ordered by
their signed magnitude (infinities lie beyond every finite magnitude). -/
def ToyFP.key : ToyFP → Int
  | nan => 0
  | nzero => 0
  | pzero => 0
  | ninf => -1000
  | pinf => 1000
  | nfin m => -m.ordinal
  | pfin m => m.ordinal

/-- NaN classification for the toy format. -/
def toyIsNan : ToyFP → Bool
  | .nan => true | _ => false

/-- `-0` classification for the toy format. -/
def toyIsNegZero : ToyFP → Bool
  | .nzero => true | _ => false

/-- `+0` classification for the toy format. -/
def toyIsPosZero : ToyFP → Bool
  | .pzero => true | _ => false

/-- Values with key `0`: NaN and the signed zeros. -/
def keyZero : ToyFP → Bool
  | .nan | .nzero | .pzero => true | _ => false

/-- Neither is ordered against the other: a NaN is involved or both keys are
`0` (NaN or the signed zeros). -/
def unordered (x y : ToyFP) : Bool := toyIsNan x || toyIsNan y || (keyZero x && keyZero y)

/-- `x < y`: false if the values are unordered; otherwise by the ordering key. -/
def toyLt (x y : ToyFP) : Bool :=
  if unordered x y then false else decide (x.key < y.key)

/-- Case analysis on one or two toy values. -/
theorem toyLt_irrefl (x : ToyFP) : toyLt x x = false := by
  cases x <;> all_goals (try (rename_i m; cases m))
  all_goals decide

theorem toyLt_asymm (x y : ToyFP) (h : toyLt x y = true) : toyLt y x = false := by
  cases x <;> cases y <;> all_goals (try (rename_i m n; cases m <;> cases n))
    <;> all_goals (try (rename_i m; cases m))
  all_goals simp [toyLt, unordered, keyZero, ToyFP.key, Mag.ordinal, toyIsNan] at h ⊢
  all_goals try exact h.elim
  all_goals try exact Bool.noConfusion h
  all_goals decide

theorem key_zero_disj (x : ToyFP) (h : x.key = 0) :
    x = .nan ∨ toyIsNegZero x = true ∨ toyIsPosZero x = true := by
  cases x <;> all_goals (try (rename_i m; cases m))
  all_goals simp [ToyFP.key, Mag.ordinal, toyIsNegZero, toyIsPosZero] at h ⊢
  all_goals try exact h.elim
  all_goals decide

theorem toyIsNan_eq_false {x : ToyFP} (h : x ≠ .nan) : toyIsNan x = false := by
  cases x <;> all_goals (try (rename_i m; cases m))
  all_goals simp_all [toyIsNan]

theorem toyLt_not_nan {x : ToyFP} (h : toyIsNan x = false) : x ≠ .nan := by
  intro h'
  rw [h'] at h
  exact Bool.noConfusion h

/-- Trichotomy: for non-NaN values, either `x < y`, `y < x`, or the two are the
signed zeros (unordered). -/
theorem toyLt_trichotomy (x y : ToyFP) (hx : x ≠ .nan) (hy : y ≠ .nan) (hne : x ≠ y) :
    toyLt x y = true ∨ toyLt y x = true ∨
      ((toyIsNegZero x = true ∨ toyIsPosZero x = true) ∧
        (toyIsNegZero y = true ∨ toyIsPosZero y = true)) := by
  cases x <;> cases y <;> all_goals (try (rename_i m n; cases m <;> cases n))
    <;> all_goals (try (rename_i m; cases m))
  all_goals simp [toyLt, unordered, keyZero, ToyFP.key, Mag.ordinal, toyIsNan, toyIsNegZero, toyIsPosZero] at hx hy ⊢
  all_goals first
    | (left; decide)
    | (right; left; decide)
    | (right; right; exact ⟨by decide, by decide⟩)
    | (exfalso; exact hx rfl)
    | (exfalso; exact hy rfl)
    | (exfalso; exact hne rfl)

/-- The toy model of the format; `+`/`-` are left as total functions. -/
def toyModel : FloatModel ToyFP where
  isNaN := toyIsNan
  isNegZero := toyIsNegZero
  isPosZero := toyIsPosZero
  lt := toyLt
  lt_irrefl := toyLt_irrefl
  lt_asymm := toyLt_asymm
  lt_trichotomy := fun x y hx hy hne =>
    toyLt_trichotomy x y (toyLt_not_nan hx) (toyLt_not_nan hy) hne
  negZero_not_lt_posZero := by
    intro x y hx hy
    cases x <;> cases y <;> simp [toyLt, unordered, keyZero, toyIsNegZero, toyIsPosZero] at hx hy ⊢ <;>
      decide
  posZero_not_lt_negZero := by
    intro x y hx hy
    cases x <;> cases y <;> simp [toyLt, unordered, keyZero, toyIsNegZero, toyIsPosZero] at hx hy ⊢ <;>
      decide
  negZero_not_nan := by
    intro x h
    cases x <;> simp_all [toyIsNegZero, toyIsNan]
  posZero_not_nan := by
    intro x h
    cases x <;> simp_all [toyIsPosZero, toyIsNan]
  representable := fun _ => True
  add := fun _ _ => .nan
  sub := fun _ _ => .nan

theorem toyModel_isNaN (x : ToyFP) : toyModel.isNaN x = toyIsNan x := rfl
theorem toyModel_isNegZero (x : ToyFP) : toyModel.isNegZero x = toyIsNegZero x := rfl
theorem toyModel_isPosZero (x : ToyFP) : toyModel.isPosZero x = toyIsPosZero x := rfl
theorem toyModel_lt (x y : ToyFP) : toyModel.lt x y = toyLt x y := rfl

/-- Example: `fetch_max(-0, +0)` under `fmaximum_num` is `+0`. -/
example : FPResult toyModel .fmaximum_num .nzero .pzero .pzero := by
  simp [FPResult, toyModel_isNaN, toyModel_isNegZero, toyModel_isPosZero, toyModel_lt, toyLt,
    unordered, keyZero, ToyFP.key, Mag.ordinal, toyIsNan, toyIsNegZero, toyIsPosZero]

/-- Example: `fetch_max(+0, -0)` returns either zero (unspecified which). -/
example : FPResult toyModel .max .pzero .nzero .pzero := by
  simp [FPResult, toyModel_isNaN, toyModel_isNegZero, toyModel_isPosZero, toyModel_lt, toyLt,
    unordered, keyZero, ToyFP.key, Mag.ordinal, toyIsNan, toyIsNegZero, toyIsPosZero]

/-- Example: `fetch_max(1, 2)` returns `2`. -/
example : FPResult toyModel .max (.pfin .m0) (.pfin .m1) (.pfin .m1) := by
  simp [FPResult, toyModel_isNaN, toyModel_isNegZero, toyModel_isPosZero, toyModel_lt, toyLt,
    unordered, keyZero, ToyFP.key, Mag.ordinal, toyIsNan, toyIsNegZero, toyIsPosZero]

/-- Example: `fetch_max(NaN, 2)` returns `2` or NaN. -/
example : FPResult toyModel .max .nan (.pfin .m1) (.pfin .m1) := by
  simp only [FPResult, toyModel_isNaN, toyModel_isNegZero, toyModel_isPosZero, toyModel_lt, toyIsNan]
  rw [if_neg (by decide), if_pos (by decide)]
  simp

/-! ## `fetch_key`, `store_key`, `operator op=` -/

/-- [atomics.ref.float]/6, /10: `fetch_key(operand, order)`: constraints `T`
not `const`; atomically replaces the value with the computation; memory
affected per `order`; read-modify-write; returns the old value. -/
def FetchKeySpecF (m : FloatModel F) (k : FloatKey) (operand : F) (order : MemoryOrder)
    (s s' : RefState F) (result : F) : Prop :=
  FPResult m k s operand s' ∧ result = s ∧ MemoryAffectedRMW order

/-- [atomics.ref.float]/11–14: `store_key` requires a store order and stores
the computation. -/
def StoreKeySpecF (m : FloatModel F) (k : FloatKey) (operand : F) (order : MemoryOrder)
    (s s' : RefState F) : Prop :=
  order.isStoreOrder = true ∧ FPResult m k s operand s' ∧ MemoryAffected true order

/-- [atomics.ref.float]/15–17: `operator op=(operand)` is equivalent to
`return fetch_key(operand) op operand;` for `+` and `-`. -/
def AssignKeySpecF (m : FloatModel F) (k : FloatKey) (operand : F) (s s' : RefState F) (result : F) : Prop :=
  ∃ old : F, FetchKeySpecF m k operand .seqCst s s' old ∧ result = m.add old operand

/-! ## [atomics.ref.float]/7, /13: no undefined behavior, `numeric_limits`, environment -/

/-- The type has a NaN value. -/
def HasNaN (m : FloatModel F) : Prop := ∃ z, m.isNaN z = true

/-- The toy model has a NaN. -/
theorem toyModel_hasNaN : HasNaN toyModel := ⟨.nan, rfl⟩

/-- [atomics.ref.float]/7: for every arguments the computation has a result,
so the operations have no undefined behavior (results may be unspecified). -/
theorem FPResult_total (m : FloatModel F) (hn : HasNaN m) (k : FloatKey) (x y : F) :
    ∃ r, FPResult m k x y r := by
  obtain ⟨z, hz⟩ := hn
  cases k with
  | add => exact ⟨m.add x y, rfl⟩
  | sub => exact ⟨m.sub x y, rfl⟩

  | max =>
      simp only [FPResult]

      by_cases h1 : m.isNaN x = true ∧ m.isNaN y = true
      · refine ⟨z, ?_⟩
        rw [if_pos h1] <;> first | rfl | exact hz
      ·
        by_cases h2 : m.isNaN x = true
        · refine ⟨y, ?_⟩
          rw [if_neg h1, if_pos h2] <;> first | rfl | exact Or.inl rfl
        ·
          by_cases h3 : m.isNaN y = true
          · refine ⟨x, ?_⟩
            rw [if_neg h1, if_neg h2, if_pos h3] <;> first | rfl | exact Or.inl rfl
          ·
            by_cases h4 : m.lt x y = true
            · refine ⟨y, ?_⟩
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] <;> first | rfl | exact rfl
            ·
              by_cases h5 : m.lt y x = true
              · refine ⟨x, ?_⟩
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] <;> first | rfl | exact rfl
              ·
                by_cases h6 : m.isNegZero x = true ∧ m.isPosZero y = true ∧ False
                · exact absurd h6.2.2 (by decide)
                · refine ⟨x, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg (fun h => absurd h.2.2 (by decide))] <;> rfl
  | fmaximum =>
      simp only [FPResult]

      by_cases h1 : m.isNaN x = true ∧ m.isNaN y = true
      · refine ⟨z, ?_⟩
        rw [if_pos h1] <;> first | rfl | exact hz
      ·
        by_cases h2 : m.isNaN x = true
        · refine ⟨y, ?_⟩
          rw [if_neg h1, if_pos h2] <;> first | rfl | exact Or.inl rfl
        ·
          by_cases h3 : m.isNaN y = true
          · refine ⟨x, ?_⟩
            rw [if_neg h1, if_neg h2, if_pos h3] <;> first | rfl | exact Or.inl rfl
          ·
            by_cases h4 : m.lt x y = true
            · refine ⟨y, ?_⟩
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] <;> first | rfl | exact rfl
            ·
              by_cases h5 : m.lt y x = true
              · refine ⟨x, ?_⟩
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] <;> first | rfl | exact rfl
              ·
                by_cases h6 : m.isNegZero x = true ∧ m.isPosZero y = true ∧ False
                · exact absurd h6.2.2 (by decide)
                · refine ⟨x, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg (fun h => absurd h.2.2 (by decide))] <;> rfl
  | fmaximum_num =>
      simp only [FPResult]

      by_cases h1 : m.isNaN x = true ∧ m.isNaN y = true
      · refine ⟨z, ?_⟩
        rw [if_pos h1] <;> first | rfl | exact hz
      ·
        by_cases h2 : m.isNaN x = true
        · refine ⟨y, ?_⟩
          rw [if_neg h1, if_pos h2] <;> first | rfl | exact Or.inl rfl
        ·
          by_cases h3 : m.isNaN y = true
          · refine ⟨x, ?_⟩
            rw [if_neg h1, if_neg h2, if_pos h3] <;> first | rfl | exact Or.inl rfl
          ·
            by_cases h4 : m.lt x y = true
            · refine ⟨y, ?_⟩
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] <;> first | rfl | exact rfl
            ·
              by_cases h5 : m.lt y x = true
              · refine ⟨x, ?_⟩
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] <;> first | rfl | exact rfl
              ·
                by_cases h6 : m.isNegZero x = true ∧ m.isPosZero y = true ∧ True
                · refine ⟨y, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6] <;> rfl
                · refine ⟨x, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6] <;> rfl
  | min =>
      simp only [FPResult]

      by_cases h1 : m.isNaN x = true ∧ m.isNaN y = true
      · refine ⟨z, ?_⟩
        rw [if_pos h1] <;> first | rfl | exact hz
      ·
        by_cases h2 : m.isNaN x = true
        · refine ⟨y, ?_⟩
          rw [if_neg h1, if_pos h2] <;> first | rfl | exact Or.inl rfl
        ·
          by_cases h3 : m.isNaN y = true
          · refine ⟨x, ?_⟩
            rw [if_neg h1, if_neg h2, if_pos h3] <;> first | rfl | exact Or.inl rfl
          ·
            by_cases h4 : m.lt x y = true
            · refine ⟨x, ?_⟩
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] <;> first | rfl | exact rfl
            ·
              by_cases h5 : m.lt y x = true
              · refine ⟨y, ?_⟩
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] <;> first | rfl | exact rfl
              ·
                by_cases h6 : m.isPosZero x = true ∧ m.isNegZero y = true ∧ False
                · exact absurd h6.2.2 (by decide)
                · refine ⟨x, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg (fun h => absurd h.2.2 (by decide))] <;> rfl
  | fminimum =>
      simp only [FPResult]

      by_cases h1 : m.isNaN x = true ∧ m.isNaN y = true
      · refine ⟨z, ?_⟩
        rw [if_pos h1] <;> first | rfl | exact hz
      ·
        by_cases h2 : m.isNaN x = true
        · refine ⟨y, ?_⟩
          rw [if_neg h1, if_pos h2] <;> first | rfl | exact Or.inl rfl
        ·
          by_cases h3 : m.isNaN y = true
          · refine ⟨x, ?_⟩
            rw [if_neg h1, if_neg h2, if_pos h3] <;> first | rfl | exact Or.inl rfl
          ·
            by_cases h4 : m.lt x y = true
            · refine ⟨x, ?_⟩
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] <;> first | rfl | exact rfl
            ·
              by_cases h5 : m.lt y x = true
              · refine ⟨y, ?_⟩
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] <;> first | rfl | exact rfl
              ·
                by_cases h6 : m.isPosZero x = true ∧ m.isNegZero y = true ∧ False
                · exact absurd h6.2.2 (by decide)
                · refine ⟨x, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg (fun h => absurd h.2.2 (by decide))] <;> rfl
  | fminimum_num =>
      simp only [FPResult]

      by_cases h1 : m.isNaN x = true ∧ m.isNaN y = true
      · refine ⟨z, ?_⟩
        rw [if_pos h1] <;> first | rfl | exact hz
      ·
        by_cases h2 : m.isNaN x = true
        · refine ⟨y, ?_⟩
          rw [if_neg h1, if_pos h2] <;> first | rfl | exact Or.inl rfl
        ·
          by_cases h3 : m.isNaN y = true
          · refine ⟨x, ?_⟩
            rw [if_neg h1, if_neg h2, if_pos h3] <;> first | rfl | exact Or.inl rfl
          ·
            by_cases h4 : m.lt x y = true
            · refine ⟨x, ?_⟩
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] <;> first | rfl | exact rfl
            ·
              by_cases h5 : m.lt y x = true
              · refine ⟨y, ?_⟩
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] <;> first | rfl | exact rfl
              ·
                by_cases h6 : m.isPosZero x = true ∧ m.isNegZero y = true ∧ True
                · refine ⟨y, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6] <;> rfl
                · refine ⟨x, ?_⟩
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6] <;> rfl

/-- The `numeric_limits` traits of a floating-point type ([limits.syn]). -/
structure NumericLimits (F : Type) where
  /-- `has_quiet_NaN`. -/
  hasQuietNaN : Bool
  /-- `has_infinity`. -/
  hasInfinity : Bool
  /-- `lowest()`. -/
  lowest : F
  /-- `max()`. -/
  max : F

/-- [atomics.ref.float]/7: atomic arithmetic conforms to the
`numeric_limits` traits: a NaN value exists exactly when `has_quiet_NaN`, and
an infinite value exists exactly when `has_infinity` (`+inf`/`-inf`). -/
def ConformsToNumericLimits (m : FloatModel F) (nl : NumericLimits F) : Prop :=
  (nl.hasQuietNaN = true ↔ HasNaN m) ∧
    (nl.hasInfinity = true ↔ ∃ x, m.isNaN x = false ∧ ∀ y, m.isNaN y = true ∨ m.lt y x = true ∨ y = x)

/-- The toy model conforms to a `numeric_limits` without NaN or infinity
(its NaN is a signalling value in this instance) or with both. -/
def toyLimitsNaN : NumericLimits ToyFP where
  hasQuietNaN := true
  hasInfinity := true
  lowest := .ninf
  max := .pinf

theorem toyModel_conforms : ConformsToNumericLimits toyModel toyLimitsNaN := by
  refine ⟨?_, ?_⟩
  · rw [toyLimitsNaN]
    exact ⟨fun _ => toyModel_hasNaN, fun _ => rfl⟩
  · rw [toyLimitsNaN]
    refine ⟨fun _ => ⟨.pinf, rfl, ?_⟩, fun _ => rfl⟩
    intro y
    simp only [toyModel_isNaN, toyModel_lt]
    cases y <;> all_goals (try (rename_i m; cases m))
    all_goals simp [toyLt, unordered, keyZero, ToyFP.key, Mag.ordinal, toyIsNan]
    all_goals decide

/-- The floating-point environment of an evaluation ([cfenv]). -/
structure FPEnvironment (F : Type) (Env : Type) where
  /-- The arithmetic as seen under each environment. -/
  model : Env → FloatModel F
  /-- The environment used by an atomic arithmetic operation. -/
  atomicEnv : Env
  /-- The environment of the calling thread. -/
  callingEnv : Env

/-- [atomics.ref.float]/7: `fetch_key` under the atomic operation's
floating-point environment, which may differ from the calling thread's. -/
def FetchKeySpecEnv (env : FPEnvironment F Env) (k : FloatKey) (operand : F) (order : MemoryOrder)
    (s s' : RefState F) (result : F) : Prop :=
  FPResult (env.model env.atomicEnv) k s operand s' ∧ result = s ∧ MemoryAffectedRMW order

/-- The specification does not identify the two environments: the atomic
operation's environment is an independent component ([atomics.ref.float]/7). -/
theorem FPEnvironment_independent (F Env : Type) [DecidableEq Env] (m m' : FloatModel F)
    {e e' : Env} (hne : e' ≠ e) :
    ∃ env : FPEnvironment F Env, env.model env.atomicEnv = m ∧ env.model env.callingEnv = m' ∧
      env.atomicEnv = e ∧ env.callingEnv = e' :=
  ⟨⟨fun v => if v = e then m else m', e, e'⟩, by simp, by simp [hne], rfl, rfl⟩

/-- When the arithmetic does not depend on the environment, the environment
aware specification is the plain one for every calling environment. -/
theorem FetchKeySpecEnv_of_constant (m : FloatModel F) (e : Env) (k : FloatKey) (operand : F)
    (order : MemoryOrder) (s s' : RefState F) (result : F) :
    FetchKeySpecEnv (⟨fun _ => m, e, e⟩ : FPEnvironment F Env) k operand order s s' result ↔
      FetchKeySpecF m k operand order s s' result := Iff.rfl

/-- Arithmetic that is independent of the environment can be checked in the
calling thread's environment. -/
theorem FetchKeySpecEnv_env_independent (env : FPEnvironment F Env)
    (h : ∀ e, env.model e = env.model env.callingEnv) (k : FloatKey) (operand : F)
    (order : MemoryOrder) (s s' : RefState F) (result : F) :
    FetchKeySpecEnv env k operand order s s' result ↔
      FetchKeySpecF (env.model env.callingEnv) k operand order s s' result := by
  rw [FetchKeySpecEnv, FetchKeySpecF, h env.atomicEnv]

end CppStd.Threads.Part02

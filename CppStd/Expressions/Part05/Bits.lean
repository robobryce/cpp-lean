import CppStd.Expressions.Part05.Common

/-!
# [expr.bit.and], [expr.xor], [expr.or] Bitwise AND, exclusive OR, inclusive OR
-/

namespace CppStd.Expressions.Part05

open CppStd

/-! ## Base-2 representation ([basic.fundamental]) -/

/-- The value of a coefficient list `x₀, x₁, …` of a base-2 representation,
least significant coefficient first ([basic.fundamental]/4). -/
def valueOf : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valueOf bs

/-- The base-2 representation of `v` with `N` coefficients ([basic.fundamental]/4). -/
def rep : Nat → Nat → List Bool
  | 0, _ => []
  | N + 1, v => (v % 2 == 1) :: rep N (v / 2)

/-- The `i`-th coefficient of the base-2 representation of `v`. -/
def coeff (v i : Nat) : Bool := (v / 2 ^ i) % 2 == 1

@[simp] theorem valueOf_nil : valueOf [] = 0 := rfl
@[simp] theorem valueOf_cons (b : Bool) (bs : List Bool) :
    valueOf (b :: bs) = (if b then 1 else 0) + 2 * valueOf bs := rfl
@[simp] theorem rep_zero (v : Nat) : rep 0 v = [] := rfl
@[simp] theorem rep_succ (N v : Nat) : rep (N + 1) v = (v % 2 == 1) :: rep N (v / 2) := by
  simp [rep]

theorem rep_all_zero (N : Nat) : rep N 0 = List.replicate N false := by
  induction N with
  | zero => rfl
  | succ N ih => rw [rep_succ, ih, List.replicate_succ]; simp

theorem valueOf_lt (bs : List Bool) : valueOf bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [valueOf_cons, List.length_cons, Nat.pow_succ]
    have h1 : valueOf bs < 2 ^ bs.length := ih
    have h2 : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
    omega

theorem valueOf_rep (N : Nat) : ∀ v, v < 2 ^ N → valueOf (rep N v) = v := by
  induction N with
  | zero => intro v h; simp only [rep_zero, valueOf_nil]; omega
  | succ N ih =>
    intro v h
    have hp : (0 : Nat) < 2 ^ N := Nat.pow_pos (by decide)
    have hpow : (2 : Nat) ^ (N + 1) = 2 ^ N * 2 := Nat.pow_succ 2 N
    have hdiv : v / 2 < 2 ^ N := (Nat.div_lt_iff_lt_mul (k := 2) (by decide)).mpr (by rw [← hpow]; exact h)
    simp only [rep_succ, valueOf_cons, ih _ hdiv]
    have hm : v % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt v (by decide))
    have hb : (if v % 2 == 1 then 1 else 0) = v % 2 := by
      cases hm' : v % 2 with
      | zero => simp [hm']
      | succ k => cases k with
        | zero => simp
        | succ k => omega
    rw [hb]
    have h := Nat.div_add_mod v 2
    omega

/-- The coefficients of the representation of `v`. -/
theorem rep_get? (N : Nat) : ∀ i v, i < N → (rep N v)[i]? = some (coeff v i) := by
  induction N with
  | zero => intro i v h; omega
  | succ N ih =>
    intro i v h
    cases i with
    | zero => simp [coeff]
    | succ i =>
      have hlt : i < N := by omega
      rw [rep_succ, List.getElem?_cons_succ, ih i (v / 2) hlt]
      congr 1
      simp only [coeff, Nat.pow_succ]
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ i)]

theorem rep_length (N v : Nat) : (rep N v).length = N := by
  induction N generalizing v with
  | zero => simp
  | succ N ih => simp [ih]

/-- The `i`-th entry of the representation of `v` is its `i`-th coefficient. -/
theorem rep_getElem (N : Nat) (i v : Nat) (h : i < N) : (rep N v)[i]'(by rw [rep_length]; exact h) = coeff v i := by
  have h1 : (rep N v)[i]? = some (coeff v i) := rep_get? N i v h
  rw [List.getElem?_eq_getElem (l := rep N v) (i := i) (by rw [rep_length]; exact h)] at h1
  exact Option.some.inj h1

/-- Round trip: the representation of the value of a coefficient list of
length at most `N` is the list itself (padded with zero coefficients). -/
theorem rep_valueOf (N : Nat) : ∀ bs : List Bool, bs.length ≤ N → rep N (valueOf bs) = bs ++ List.replicate (N - bs.length) false := by
  induction N with
  | zero =>
    intro bs h
    cases bs with
    | nil => rfl
    | cons b bs => simp at h
  | succ N ih =>
    intro bs h
    cases bs with
    | nil => simp [rep_all_zero, List.replicate_succ]
    | cons b bs =>
      have hlt : bs.length ≤ N := by simp at h; omega
      have hmod : valueOf (b :: bs) % 2 = (if b then 1 else 0) := by
        simp only [valueOf_cons]
        rw [Nat.add_mul_mod_self_left]
        cases b <;> simp
      have hdiv : valueOf (b :: bs) / 2 = valueOf bs := by
        simp only [valueOf_cons]
        rw [Nat.add_mul_div_left _ _ (by decide)]
        cases b <;> simp
      rw [rep_succ, hdiv, hmod, ih bs hlt]
      cases b <;> simp

/-- Round trip for coefficient lists of exactly length `N`. -/
theorem rep_valueOf_exact (N : Nat) (bs : List Bool) (h : bs.length = N) : rep N (valueOf bs) = bs := by
  rw [rep_valueOf N bs (Nat.le_of_eq h)]
  simp [h]

/-! ## The operators -/

/-- [expr.bit.and]/1: the result's coefficient `r_i` is 1 iff both `x_i` and `y_i` are 1. -/
def bitAnd (N x y : Nat) : Nat := valueOf ((rep N x).zipWith (· && ·) (rep N y))

/-- [expr.xor]/1: the result's coefficient `r_i` is 1 iff exactly one of `x_i`, `y_i` is 1. -/
def bitXor (N x y : Nat) : Nat := valueOf ((rep N x).zipWith (· ^^ ·) (rep N y))

/-- [expr.or]/1: the result's coefficient `r_i` is 1 iff at least one of `x_i`, `y_i` is 1. -/
def bitOr (N x y : Nat) : Nat := valueOf ((rep N x).zipWith (· || ·) (rep N y))

theorem zipWith_length (N x y : Nat) :
    ((rep N x).zipWith (· && ·) (rep N y)).length = N ∧
    ((rep N x).zipWith (· ^^ ·) (rep N y)).length = N ∧
    ((rep N x).zipWith (· || ·) (rep N y)).length = N := by
  simp [rep_length]

theorem rep_bitAnd (N x y : Nat) : rep N (bitAnd N x y) = (rep N x).zipWith (· && ·) (rep N y) :=
  rep_valueOf_exact N _ (zipWith_length N x y).1

theorem rep_bitXor (N x y : Nat) : rep N (bitXor N x y) = (rep N x).zipWith (· ^^ ·) (rep N y) :=
  rep_valueOf_exact N _ (zipWith_length N x y).2.1

theorem rep_bitOr (N x y : Nat) : rep N (bitOr N x y) = (rep N x).zipWith (· || ·) (rep N y) :=
  rep_valueOf_exact N _ (zipWith_length N x y).2.2

/-- The coefficients of the result of `&` are `x_i && y_i`. -/
theorem coeff_bitAnd (N x y : Nat) (i : Nat) (h : i < N) :
    coeff (bitAnd N x y) i = (coeff x i && coeff y i) := by
  have h1 := rep_get? N i (bitAnd N x y) h
  rw [rep_bitAnd] at h1
  have hl := (zipWith_length N x y).1
  rw [List.getElem?_eq_getElem (by rw [hl]; omega), List.getElem_zipWith (h := by rw [hl]; omega)] at h1
  rw [rep_getElem N i x h, rep_getElem N i y h] at h1
  exact Option.some.inj h1.symm

/-- The coefficients of the result of `^` are `x_i ^^ y_i`. -/
theorem coeff_bitXor (N x y : Nat) (i : Nat) (h : i < N) :
    coeff (bitXor N x y) i = (coeff x i ^^ coeff y i) := by
  have h1 := rep_get? N i (bitXor N x y) h
  rw [rep_bitXor] at h1
  have hl := (zipWith_length N x y).2.1
  rw [List.getElem?_eq_getElem (by rw [hl]; omega), List.getElem_zipWith (h := by rw [hl]; omega)] at h1
  rw [rep_getElem N i x h, rep_getElem N i y h] at h1
  exact Option.some.inj h1.symm

/-- The coefficients of the result of `|` are `x_i || y_i`. -/
theorem coeff_bitOr (N x y : Nat) (i : Nat) (h : i < N) :
    coeff (bitOr N x y) i = (coeff x i || coeff y i) := by
  have h1 := rep_get? N i (bitOr N x y) h
  rw [rep_bitOr] at h1
  have hl := (zipWith_length N x y).2.2
  rw [List.getElem?_eq_getElem (by rw [hl]; omega), List.getElem_zipWith (h := by rw [hl]; omega)] at h1
  rw [rep_getElem N i x h, rep_getElem N i y h] at h1
  exact Option.some.inj h1.symm

/-! ## Algebraic laws -/

/-- Pointwise operation commutes when the Boolean operation does. -/
theorem zipWith_comm {f g : Bool → Bool → Bool} (h : ∀ a b, f a b = g b a) (x y : List Bool) :
    x.zipWith f y = y.zipWith g x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      show f a b :: x.zipWith f y = g b a :: y.zipWith g x
      rw [ih y, h a b]

/-- Pointwise operation associates on lists of equal length. -/
theorem zipWith_assoc (f : Bool → Bool → Bool) (h : ∀ a b c, f (f a b) c = f a (f b c))
    (x y z : List Bool) (hx : x.length = y.length) (hy : y.length = z.length) :
    (x.zipWith f y).zipWith f z = x.zipWith f (y.zipWith f z) := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at hx
    | cons b y =>
      cases z with
      | nil => simp at hy
      | cons c z =>
        simp only [List.zipWith_cons_cons, List.length_cons] at *
        rw [ih y z (by omega) (by omega)]
        simp [h]

theorem zipWith_idem (f : Bool → Bool → Bool) (h : ∀ a, f a a = a) (x : List Bool) :
    x.zipWith f x = x := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [List.zipWith_cons_cons, ih, h]

/-- Pointwise `&&` distributes over pointwise `||` on lists of equal length. -/
theorem zipWith_and_or_distrib (x y z : List Bool) (hx : x.length = y.length)
    (hxz : x.length = z.length) :
    x.zipWith (· && ·) (y.zipWith (· || ·) z) =
      (x.zipWith (· && ·) y).zipWith (· || ·) (x.zipWith (· && ·) z) := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at hx
    | cons b y =>
      cases z with
      | nil => simp at hxz
      | cons c z =>
        simp only [List.zipWith_cons_cons, List.length_cons] at *
        rw [ih y z (by omega) (by omega)]
        cases a <;> cases b <;> cases c <;> simp

theorem bitAnd_comm (N x y : Nat) : bitAnd N x y = bitAnd N y x := by
  simp only [bitAnd]; rw [zipWith_comm Bool.and_comm]

theorem bitOr_comm (N x y : Nat) : bitOr N x y = bitOr N y x := by
  simp only [bitOr]; rw [zipWith_comm Bool.or_comm]

theorem bitXor_comm (N x y : Nat) : bitXor N x y = bitXor N y x := by
  simp only [bitXor]; rw [zipWith_comm Bool.xor_comm]

theorem bitAnd_assoc (N x y z : Nat) : bitAnd N (bitAnd N x y) z = bitAnd N x (bitAnd N y z) := by
  show valueOf (List.zipWith (· && ·) (rep N (bitAnd N x y)) (rep N z)) =
    valueOf (List.zipWith (· && ·) (rep N x) (rep N (bitAnd N y z)))
  rw [rep_bitAnd N x y, rep_bitAnd N y z]
  exact congrArg valueOf (zipWith_assoc _ Bool.and_assoc _ _ _
    ((rep_length N x).trans (rep_length N y).symm)
    ((rep_length N y).trans (rep_length N z).symm))

theorem bitOr_assoc (N x y z : Nat) : bitOr N (bitOr N x y) z = bitOr N x (bitOr N y z) := by
  show valueOf (List.zipWith (· || ·) (rep N (bitOr N x y)) (rep N z)) =
    valueOf (List.zipWith (· || ·) (rep N x) (rep N (bitOr N y z)))
  rw [rep_bitOr N x y, rep_bitOr N y z]
  exact congrArg valueOf (zipWith_assoc _ Bool.or_assoc _ _ _
    ((rep_length N x).trans (rep_length N y).symm)
    ((rep_length N y).trans (rep_length N z).symm))

theorem bitXor_assoc (N x y z : Nat) : bitXor N (bitXor N x y) z = bitXor N x (bitXor N y z) := by
  show valueOf (List.zipWith (· ^^ ·) (rep N (bitXor N x y)) (rep N z)) =
    valueOf (List.zipWith (· ^^ ·) (rep N x) (rep N (bitXor N y z)))
  rw [rep_bitXor N x y, rep_bitXor N y z]
  exact congrArg valueOf (zipWith_assoc _ Bool.xor_assoc _ _ _
    ((rep_length N x).trans (rep_length N y).symm)
    ((rep_length N y).trans (rep_length N z).symm))

theorem bitAnd_idem (N x : Nat) (h : x < 2 ^ N) : bitAnd N x x = x := by
  simp only [bitAnd]
  rw [zipWith_idem _ Bool.and_self _]
  exact valueOf_rep N x h

theorem bitOr_idem (N x : Nat) (h : x < 2 ^ N) : bitOr N x x = x := by
  simp only [bitOr]
  rw [zipWith_idem _ Bool.or_self _]
  exact valueOf_rep N x h

theorem bitAnd_or_distrib (N x y z : Nat) :
    bitAnd N x (bitOr N y z) = bitOr N (bitAnd N x y) (bitAnd N x z) := by
  show valueOf (List.zipWith (· && ·) (rep N x) (rep N (bitOr N y z))) =
    valueOf (List.zipWith (· || ·) (rep N (bitAnd N x y)) (rep N (bitAnd N x z)))
  rw [rep_bitOr N y z, rep_bitAnd N x y, rep_bitAnd N x z]
  rw [zipWith_and_or_distrib _ _ _ (by simp only [rep_length]) (by simp only [rep_length])]

/-- The all-ones coefficient list of width `N`: the value `2^N − 1`. -/
def ones (N : Nat) : List Bool := List.replicate N true

theorem ones_length (N : Nat) : (ones N).length = N := List.length_replicate

theorem valueOf_true (bs : List Bool) : valueOf (true :: bs) = 1 + 2 * valueOf bs := rfl

theorem valueOf_false (bs : List Bool) : valueOf (false :: bs) = 2 * valueOf bs := by simp [valueOf]

theorem valueOf_ones (N : Nat) : valueOf (ones N) = 2 ^ N - 1 := by
  induction N with
  | zero => simp [ones]
  | succ N ih =>
    rw [ones, List.replicate_succ, valueOf_true, ← ones, ih, Nat.pow_succ]
    have h2 : 2 * (2 ^ N - 1) + 1 = 2 * 2 ^ N - 1 := by
      have : 2 ^ N ≥ 1 := Nat.one_le_two_pow
      omega
    omega

/-- Bitwise complement of an `N`-coefficient value ([expr.unary.op] `~`). -/
def bitCompl (N x : Nat) : Nat := valueOf ((rep N x).map not)

theorem rep_bitCompl (N x : Nat) : rep N (bitCompl N x) = (rep N x).map not := by
  refine rep_valueOf_exact N _ ?_
  rw [List.length_map, rep_length]

/-- Pointwise De Morgan for `&&` over lists of equal length. -/
theorem zipWith_not_and (x : List Bool) : ∀ y : List Bool, x.length = y.length →
    (x.zipWith (· && ·) y).map not = (x.map not).zipWith (· || ·) (y.map not) := by
  induction x with
  | nil => intro y h; cases y with
    | nil => rfl
    | cons b u => simp at h
  | cons a x ih =>
    intro y h
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.length_cons] at *
      rw [ih y (by omega)]
      cases a <;> cases b <;> simp

/-- Pointwise De Morgan for `||` over lists of equal length. -/
theorem zipWith_not_or (x : List Bool) : ∀ y : List Bool, x.length = y.length →
    (x.zipWith (· || ·) y).map not = (x.map not).zipWith (· && ·) (y.map not) := by
  induction x with
  | nil => intro y h; cases y with
    | nil => rfl
    | cons b u => simp at h
  | cons a x ih =>
    intro y h
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.length_cons] at *
      rw [ih y (by omega)]
      cases a <;> cases b <;> simp

/-- Pointwise expansion `x ^^ y = (x && ~y) || (~x && y)` over lists of equal length. -/
theorem zipWith_xor_expand (x : List Bool) : ∀ y : List Bool, x.length = y.length →
    x.zipWith (· ^^ ·) y =
      (x.zipWith (· && ·) (y.map not)).zipWith (· || ·) ((x.map not).zipWith (· && ·) y) := by
  induction x with
  | nil => intro y h; cases y with
    | nil => rfl
    | cons b u => simp at h
  | cons a x ih =>
    intro y h
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.length_cons] at *
      rw [ih y (by omega)]
      cases a <;> cases b <;> simp

/-- De Morgan: `~(x & y) = ~x | ~y`. -/
theorem bitAnd_deMorgan (N x y : Nat) :
    bitCompl N (bitAnd N x y) = bitOr N (bitCompl N x) (bitCompl N y) := by
  show valueOf (List.map not (rep N (bitAnd N x y))) =
    valueOf (List.zipWith (· || ·) (rep N (bitCompl N x)) (rep N (bitCompl N y)))
  rw [rep_bitAnd N x y, rep_bitCompl N x, rep_bitCompl N y]
  rw [zipWith_not_and _ _ (by simp only [rep_length])]

/-- De Morgan: `~(x | y) = ~x & ~y`. -/
theorem bitOr_deMorgan (N x y : Nat) :
    bitCompl N (bitOr N x y) = bitAnd N (bitCompl N x) (bitCompl N y) := by
  show valueOf (List.map not (rep N (bitOr N x y))) =
    valueOf (List.zipWith (· && ·) (rep N (bitCompl N x)) (rep N (bitCompl N y)))
  rw [rep_bitOr N x y, rep_bitCompl N x, rep_bitCompl N y]
  rw [zipWith_not_or _ _ (by simp only [rep_length])]

/-- Expansion: `x ^ y = (x & ~y) | (~x & y)`. -/
theorem bitXor_expand (N x y : Nat) :
    bitXor N x y = bitOr N (bitAnd N x (bitCompl N y)) (bitAnd N (bitCompl N x) y) := by
  show valueOf (List.zipWith (· ^^ ·) (rep N x) (rep N y)) =
    valueOf (List.zipWith (· || ·) (rep N (bitAnd N x (bitCompl N y)))
      (rep N (bitAnd N (bitCompl N x) y)))
  rw [rep_bitAnd N x (bitCompl N y), rep_bitAnd N (bitCompl N x) y, rep_bitCompl N x,
    rep_bitCompl N y]
  rw [zipWith_xor_expand _ _ (by simp only [rep_length])]

/-- Pointwise `x ^^ x = 0` over lists. -/
theorem zipWith_xor_self (x : List Bool) : x.zipWith (· ^^ ·) x = List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [List.zipWith_cons_cons, List.length_cons, List.replicate_succ]; rw [ih]; cases a <;> simp

/-- `x ^ x = 0`. -/
theorem bitXor_self (N x : Nat) : bitXor N x x = 0 := by
  simp only [bitXor, zipWith_xor_self, rep_length]
  induction N with
  | zero => rfl
  | succ N ih => simp [List.replicate_succ, valueOf_false, ih]

theorem zipWith_xor_zero (x : List Bool) :
    x.zipWith (· ^^ ·) (List.replicate x.length false) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons]
    rw [ih]
    cases a <;> simp

/-- `x ^ 0 = x` (for `x` of width `N`). -/
theorem bitXor_zero (N x : Nat) (h : x < 2 ^ N) : bitXor N x 0 = x := by
  have e : List.replicate N false = List.replicate (rep N x).length false :=
    (congrArg (fun k => List.replicate k false) (rep_length N x)).symm
  simp only [bitXor, rep_all_zero, e, zipWith_xor_zero]
  exact valueOf_rep N x h

theorem valueOf_replicate_false (n : Nat) : valueOf (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, valueOf_false, ih]

theorem zipWith_and_zero (x : List Bool) :
    x.zipWith (· && ·) (List.replicate x.length false) = List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons]
    rw [ih]
    cases a <;> simp

/-- `x & 0 = 0` (for `x` of width `N`). -/
theorem bitAnd_zero (N x : Nat) : bitAnd N x 0 = 0 := by
  have e : List.replicate N false = List.replicate (rep N x).length false :=
    (congrArg (fun k => List.replicate k false) (rep_length N x)).symm
  simp only [bitAnd, rep_all_zero, e, zipWith_and_zero]
  exact valueOf_replicate_false _

theorem zipWith_or_zero (x : List Bool) :
    x.zipWith (· || ·) (List.replicate x.length false) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons]
    rw [ih]
    cases a <;> simp

/-- `x | 0 = x` (for `x` of width `N`). -/
theorem bitOr_zero (N x : Nat) (h : x < 2 ^ N) : bitOr N x 0 = x := by
  have e : List.replicate N false = List.replicate (rep N x).length false :=
    (congrArg (fun k => List.replicate k false) (rep_length N x)).symm
  simp only [bitOr, rep_all_zero, e, zipWith_or_zero]
  exact valueOf_rep N x h

/-! ## Well-formedness ([expr.bit.and]/1, [expr.xor]/1, [expr.or]/1) -/

/-- The operands of `&`, `^` and `|` shall be of integral or unscoped
enumeration type; the usual arithmetic conversions are performed and the
result has the common type. -/
def bitwiseRequirement (P : ConvParams) (lhs rhs : TypedExpr) : Requirement :=
  ⟨P.isIntegralOrUnscopedEnum lhs.ty = true ∧ P.isIntegralOrUnscopedEnum rhs.ty = true ∧
    (P.uac lhs.ty rhs.ty).isSome, .illFormed⟩

/-- The result of a bitwise operator is a prvalue of the common type obtained
by the usual arithmetic conversions. -/
def bitwiseResultType (P : ConvParams) (lhs rhs : TypedExpr) : Option TypedExpr :=
  (P.uac lhs.ty rhs.ty).map (fun c => ⟨c, .prvalue, false⟩)

/-- The result value: `r_i = x_i ∘ y_i` for the converted operands `x`, `y`
of width `N` (the width of the common type). -/
def bitwiseResult (I : Implementation) (t : Fundamental) (op : Bool → Bool → Bool) (x y : Nat) : Nat :=
  match op true true, op true false, op false true, op false false with
  | true, false, false, false => bitAnd (I.width t) x y
  | false, true, true, false => bitXor (I.width t) x y
  | true, true, true, false => bitOr (I.width t) x y
  | _, _, _, _ => x

/-! ## Checks -/

#guard bitAnd 8 0b1100 0b1010 == 0b1000
#guard bitOr 8 0b1100 0b1010 == 0b1110
#guard bitXor 8 0b1100 0b1010 == 0b0110
#guard bitCompl 4 0b0101 == 0b1010
#guard valueOf (rep 8 200) == 200
#guard coeff 200 6 == true
#guard coeff 200 0 == false

example : bitAnd 8 0b1100 0b1010 = 0b1000 := by decide
example : bitXor 8 0b1100 0b1010 = 0b0110 := by decide
example : bitOr 8 0b1100 0b1010 = 0b1110 := by decide

/-- Two's complement representation of a signed value of width `N`
([basic.fundamental]/4): the representation of `v mod 2^N`. -/
def repSigned (N : Nat) (v : Int) : List Bool := rep N ((v % 2 ^ N).toNat)

/-- `-1` is all ones; `-2` of width 8 has value 254. -/
example : repSigned 8 (-1) = List.replicate 8 true := by decide
example : valueOf (repSigned 8 (-2)) = 254 := by decide

end CppStd.Expressions.Part05

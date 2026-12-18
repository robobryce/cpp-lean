import CppStd.Core

/-!
# Implicit conversion sequences: [over.best.ics.general], [over.ics.scs],
[over.ics.user], [over.ics.ellipsis]

An implicit conversion sequence is modelled as a value of `ICS`. Its standard
part (`StdConvSeq`) is a canonical-form sequence ([over.ics.scs]/2): an
optional Lvalue Transformation, an optional Promotion or Conversion, an
optional Qualification Adjustment, in that order, plus an optional reference
binding. Each conversion is executable on an `Operand` (type and value
category of the argument expression).
-/

namespace CppStd.Overloading.Part02

/-! ## Equality of types

`CppStd.Core` does not equip `CppType`/`QualType` with decidable equality;
it is provided here for the comparisons of this unit. -/

/-- Decision procedure for `f a = f a'` from injectivity of `f`. -/
def decEq1 {α γ : Type} (f : α → γ) (inj : ∀ a a', f a = f a' → a = a') (a a' : α)
    (da : Decidable (a = a')) : Decidable (f a = f a') :=
  if h : a = a' then isTrue (by rw [h]) else isFalse (fun e => h (inj a a' e))

/-- Conjunction of two decided propositions. -/
def decAnd {p q : Prop} (dp : Decidable p) (dq : Decidable q) : Decidable (p ∧ q) :=
  @instDecidableAnd p q dp dq

/-- Decision procedure for `f a b = f a' b'` from injectivity of `f`. -/
def decEq2' {α β γ : Type} (f : α → β → γ)
    (inj : ∀ a b a' b', f a b = f a' b' → a = a' ∧ b = b') (a a' : α) (b b' : β)
    (da : Decidable (a = a')) (db : Decidable (b = b')) : Decidable (f a b = f a' b') :=
  if h : a = a' ∧ b = b' then isTrue (by rw [h.1, h.2])
  else isFalse (fun e => h (inj a b a' b' e))

mutual
  /-- Decidable equality of `CppType`. -/
  def cppEq : (a b : CppType) → Decidable (a = b)
    | .fundamental f, .fundamental g => decEq1 CppType.fundamental (fun _ _ e => CppType.fundamental.inj e) f g (decEq f g)
    | .pointer p, .pointer q => decEq1 CppType.pointer (fun _ _ e => CppType.pointer.inj e) p q (qualEq p q)
    | .reference k r, .reference k' r' =>
        decEq2' (fun (k : RefKind) (r : QualType) => CppType.reference k r) (fun _ _ _ _ e => CppType.reference.inj e) k k' r r'
          (decEq k k') (qualEq r r')
    | .array e n, .array e' n' =>
        decEq2' (fun (e : QualType) (n : Option Nat) => CppType.array e n) (fun _ _ _ _ e => CppType.array.inj e) e e' n n'
          (qualEq e e') (decEq n n')
    | .function r p v c n x, .function r' p' v' c' n' x' =>
        match decAnd (qualEq r r') (decAnd (listQualEq p p') (decAnd (decEq v v') (decAnd (decEq c c')
              (decAnd (decEq n n') (decEq x x'))))) with
        | isTrue h =>
            isTrue (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2])
        | isFalse h =>
            isFalse (fun e => by
              injection e with h1 h2 h3 h4 h5 h6
              exact h ⟨h1, h2, h3, h4, h5, h6⟩)
    | .class_ c, .class_ c' => decEq1 CppType.class_ (fun _ _ e => CppType.class_.inj e) c c' (decEq c c')
    | .enum c, .enum c' => decEq1 CppType.enum (fun _ _ e => CppType.enum.inj e) c c' (decEq c c')
    | .memberPointer c m, .memberPointer c' m' =>
        decEq2' (fun (c : EntityId) (m : QualType) => CppType.memberPointer c m) (fun _ _ _ _ e => CppType.memberPointer.inj e) c c' m m'
          (decEq c c') (qualEq m m')
        | .fundamental _, .pointer _
    | .fundamental _, .reference _ _
    | .fundamental _, .array _ _
    | .fundamental _, .function _ _ _ _ _ _
    | .fundamental _, .class_ _
    | .fundamental _, .enum _
    | .fundamental _, .memberPointer _ _
    | .pointer _, .fundamental _
    | .pointer _, .reference _ _
    | .pointer _, .array _ _
    | .pointer _, .function _ _ _ _ _ _
    | .pointer _, .class_ _
    | .pointer _, .enum _
    | .pointer _, .memberPointer _ _
    | .reference _ _, .fundamental _
    | .reference _ _, .pointer _
    | .reference _ _, .array _ _
    | .reference _ _, .function _ _ _ _ _ _
    | .reference _ _, .class_ _
    | .reference _ _, .enum _
    | .reference _ _, .memberPointer _ _
    | .array _ _, .fundamental _
    | .array _ _, .pointer _
    | .array _ _, .reference _ _
    | .array _ _, .function _ _ _ _ _ _
    | .array _ _, .class_ _
    | .array _ _, .enum _
    | .array _ _, .memberPointer _ _
    | .function _ _ _ _ _ _, .fundamental _
    | .function _ _ _ _ _ _, .pointer _
    | .function _ _ _ _ _ _, .reference _ _
    | .function _ _ _ _ _ _, .array _ _
    | .function _ _ _ _ _ _, .class_ _
    | .function _ _ _ _ _ _, .enum _
    | .function _ _ _ _ _ _, .memberPointer _ _
    | .class_ _, .fundamental _
    | .class_ _, .pointer _
    | .class_ _, .reference _ _
    | .class_ _, .array _ _
    | .class_ _, .function _ _ _ _ _ _
    | .class_ _, .enum _
    | .class_ _, .memberPointer _ _
    | .enum _, .fundamental _
    | .enum _, .pointer _
    | .enum _, .reference _ _
    | .enum _, .array _ _
    | .enum _, .function _ _ _ _ _ _
    | .enum _, .class_ _
    | .enum _, .memberPointer _ _
    | .memberPointer _ _, .fundamental _
    | .memberPointer _ _, .pointer _
    | .memberPointer _ _, .reference _ _
    | .memberPointer _ _, .array _ _
    | .memberPointer _ _, .function _ _ _ _ _ _
    | .memberPointer _ _, .class_ _
    | .memberPointer _ _, .enum _ => isFalse (fun e => nomatch e)

  /-- Decidable equality of `QualType`. -/
  def qualEq : (a b : QualType) → Decidable (a = b)
    | .mk c t, .mk c' t' =>
        decEq2' QualType.mk (fun _ _ _ _ e => QualType.mk.inj e) c c' t t'
          (decEq c c') (cppEq t t')

  /-- Decidable equality of lists of types. -/
  def listQualEq : (a b : List QualType) → Decidable (a = b)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        decEq2' (fun (x : QualType) (xs : List QualType) => x :: xs) (fun _ _ _ _ e => List.cons.inj e) x y xs ys (qualEq x y) (listQualEq xs ys)
    | [], _ :: _ | _ :: _, [] => isFalse (fun e => nomatch e)
end

instance : DecidableEq CppType := fun a b => cppEq a b
instance : DecidableEq QualType := fun a b => qualEq a b
instance : DecidableEq (List QualType) := fun a b => listQualEq a b

/-! ## Operands and ranks -/

/-- An argument expression as seen by an implicit conversion sequence
([over.best.ics]/2): only its type and value category matter. -/
structure Operand where
  ty : QualType
  vc : ValueCategory
  deriving DecidableEq, Inhabited

/-- A prvalue of a type. -/
def Operand.prvalue (q : QualType) : Operand := ⟨q, .prvalue⟩
/-- An lvalue of a type. -/
def Operand.lvalue (q : QualType) : Operand := ⟨q, .lvalue⟩

/-- Rank of a conversion or of a conversion sequence ([over.ics.scs]/3). -/
inductive Rank where
  | exactMatch
  | promotion
  | conversion
  deriving Repr, Inhabited

instance : DecidableEq Rank := fun a b => match a, b with
  | .exactMatch, .exactMatch | .promotion, .promotion | .conversion, .conversion => isTrue rfl
  | .exactMatch, .promotion | .exactMatch, .conversion | .promotion, .exactMatch
  | .promotion, .conversion | .conversion, .exactMatch | .conversion, .promotion => isFalse (fun e => nomatch e)

/-- [over.ics.rank]/4: Exact Match is better than Promotion, which is better
than Conversion. -/
def Rank.lt : Rank → Rank → Prop
  | .exactMatch, .exactMatch => False
  | .exactMatch, .promotion => True
  | .exactMatch, .conversion => True
  | .promotion, .exactMatch => False
  | .promotion, .promotion => False
  | .promotion, .conversion => True
  | .conversion, .exactMatch => False
  | .conversion, .promotion => False
  | .conversion, .conversion => False

instance : LT Rank := ⟨Rank.lt⟩

/-- "At least as good a rank". -/
def Rank.le (a b : Rank) : Prop := Rank.lt a b ∨ a = b

instance : LE Rank := ⟨Rank.le⟩

/-- Decision of `a < b`. -/
def Rank.decLt : (a b : Rank) → Decidable (a < b)
  | .exactMatch, .exactMatch => isFalse (fun h => h)
  | .exactMatch, .promotion => isTrue (by exact True.intro)
  | .exactMatch, .conversion => isTrue (by exact True.intro)
  | .promotion, .exactMatch => isFalse (fun h => h)
  | .promotion, .promotion => isFalse (fun h => h)
  | .promotion, .conversion => isTrue (by exact True.intro)
  | .conversion, .exactMatch => isFalse (fun h => h)
  | .conversion, .promotion => isFalse (fun h => h)
  | .conversion, .conversion => isFalse (fun h => h)

/-- Decision of `a ≤ b`. -/
def Rank.decLe : (a b : Rank) → Decidable (a ≤ b)
  | .exactMatch, .exactMatch => isTrue (Or.inr rfl)
  | .exactMatch, .promotion => isTrue (Or.inl (by exact True.intro))
  | .exactMatch, .conversion => isTrue (Or.inl (by exact True.intro))
  | .promotion, .exactMatch => isFalse (fun h => nomatch h)
  | .promotion, .promotion => isTrue (Or.inr rfl)
  | .promotion, .conversion => isTrue (Or.inl (by exact True.intro))
  | .conversion, .exactMatch => isFalse (fun h => nomatch h)
  | .conversion, .promotion => isFalse (fun h => nomatch h)
  | .conversion, .conversion => isTrue (Or.inr rfl)

instance (a b : Rank) : Decidable (a < b) := Rank.decLt a b
instance (a b : Rank) : Decidable (Rank.lt a b) := Rank.decLt a b
instance (a b : Rank) : Decidable (Rank.le a b) := Rank.decLe a b
instance (a b : Rank) : Decidable (a ≤ b) := Rank.decLe a b

/-- `a < b` iff `a` is Exact Match and `b` is not, or `a` is Promotion and
`b` is Conversion. -/
theorem Rank.lt_iff (a b : Rank) : a < b ↔
    ((a = exactMatch ∧ b ≠ exactMatch) ∨ (a = promotion ∧ b = conversion)) := by
  cases a <;> cases b <;> decide

/-- `a ≤ b` iff `a < b` or `a = b`. -/
theorem Rank.le_iff (a b : Rank) : a ≤ b ↔ (a < b ∨ a = b) := Iff.rfl

theorem Rank.lt_irrefl (a : Rank) : ¬ a < a := by cases a <;> decide
theorem Rank.le_refl (a : Rank) : a ≤ a := Or.inr rfl
theorem Rank.lt_asymm {a b : Rank} (h : a < b) : ¬ b < a := by
  cases a <;> cases b <;> first | decide | exact absurd h (by decide)
theorem Rank.lt_trans {a b c : Rank} (h₁ : a < b) (h₂ : b < c) : a < c := by
  cases a <;> cases b <;> cases c <;>
    first | decide | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
theorem Rank.le_total (a b : Rank) : a ≤ b ∨ b ≤ a := by
  cases a <;> cases b <;> decide
theorem Rank.le_trans {a b c : Rank} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    cases a <;> cases b <;> cases c <;>
      first | decide | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
theorem Rank.le_antisymm {a b : Rank} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · cases a <;> cases b <;> first | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
  · exact h₂.symm
  · exact h₁
  · exact h₁
theorem Rank.le_conversion (r : Rank) : r ≤ Rank.conversion := by cases r <;> decide

/-- The maximum of two ranks: "if any of those has Conversion rank, the
sequence has Conversion rank; otherwise, if any of those has Promotion rank,
the sequence has Promotion rank; otherwise, the sequence has Exact Match
rank" ([over.ics.scs]/3). -/
def Rank.max : Rank → Rank → Rank
  | exactMatch, x => x
  | x, exactMatch => x
  | promotion, conversion | conversion, promotion => conversion
  | x, _ => x

theorem Rank.max_comm (a b : Rank) : a.max b = b.max a := by
  cases a <;> cases b <;> decide
theorem Rank.max_left (a b : Rank) (h : b ≤ a) : a.max b = a := by
  cases a <;> cases b <;> first | decide | exact absurd h (by decide)
theorem Rank.le_max_right (a b : Rank) : b ≤ a.max b := by
  cases a <;> cases b <;> decide
theorem Rank.le_max_left (a b : Rank) : a ≤ a.max b := by
  cases a <;> cases b <;> decide
theorem Rank.lt_of_lt_max_left {a b : Rank} (h : a < a.max b) : a < b := by
  cases a <;> cases b <;> first | decide | exact absurd h (by decide)
theorem Rank.lt_of_lt_max_right {a b : Rank} (h : b < a.max b) : b < a := by
  cases a <;> cases b <;> first | decide | exact absurd h (by decide)

/-- Maximum of a list of ranks: the worst of them. -/
def Rank.maxs : List Rank → Rank
  | [] => .exactMatch
  | x :: xs => x.max (maxs xs)

theorem Rank.le_maxs {x : Rank} : ∀ {l : List Rank}, x ∈ l → x ≤ Rank.maxs l := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a xs ih =>
      intro h
      rcases List.mem_cons.1 h with h | h
      · rw [h]; exact Rank.le_max_left _ _
      · exact Rank.le_trans (ih h) (Rank.le_max_right _ _)

theorem Rank.max_le {a b c : Rank} (ha : a ≤ c) (hb : b ≤ c) : a.max b ≤ c := by
  cases a <;> cases b <;> cases c <;>
    first | decide | exact absurd ha (by decide) | exact absurd hb (by decide)

theorem Rank.maxs_le {c : Rank} : ∀ {l : List Rank}, (∀ x ∈ l, x ≤ c) → Rank.maxs l ≤ c := by
  intro l
  induction l with
  | nil => intro _; cases c <;> decide
  | cons a xs ih =>
      intro h
      exact Rank.max_le (h a List.mem_cons_self ..) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## [over.ics.scs] Standard conversion sequences -/

/-- The four categories of Table [over.ics.scs] plus Identity. -/
inductive Category where
  | identity
  | lvalueTransformation
  | qualificationAdjustment
  | promotion
  | conversion
  deriving Repr, Inhabited

instance : DecidableEq Category := fun a b => match a, b with
  | .identity, .identity | .lvalueTransformation, .lvalueTransformation
  | .qualificationAdjustment, .qualificationAdjustment | .promotion, .promotion
  | .conversion, .conversion => isTrue rfl
  | .identity, .lvalueTransformation | .identity, .qualificationAdjustment | .identity, .promotion
  | .identity, .conversion | .lvalueTransformation, .identity
  | .lvalueTransformation, .qualificationAdjustment | .lvalueTransformation, .promotion
  | .lvalueTransformation, .conversion | .qualificationAdjustment, .identity
  | .qualificationAdjustment, .lvalueTransformation | .qualificationAdjustment, .promotion
  | .qualificationAdjustment, .conversion | .promotion, .identity | .promotion, .lvalueTransformation
  | .promotion, .qualificationAdjustment | .promotion, .conversion | .conversion, .identity
  | .conversion, .lvalueTransformation | .conversion, .qualificationAdjustment
  | .conversion, .promotion => isFalse (fun e => nomatch e)

/-- One row of Table [over.ics.scs]. -/
structure TableRow where
  conversion : String
  category : Category
  /-- The rank column; blank for the first six rows, which share Exact Match
  (written once in the table). -/
  rank : Option Rank
  subclause : String
  deriving Repr, DecidableEq

/-- Table [over.ics.scs]: "Conversions", with the same rows in the same order. -/
def scsTable : List TableRow :=
  [⟨"No conversions required", .identity, none, ""⟩,
   ⟨"Lvalue-to-rvalue conversion", .lvalueTransformation, none, "conv.lval"⟩,
   ⟨"Array-to-pointer conversion", .lvalueTransformation, none, "conv.array"⟩,
   ⟨"Function-to-pointer conversion", .lvalueTransformation, none, "conv.func"⟩,
   ⟨"Qualification conversions", .qualificationAdjustment, none, "conv.qual"⟩,
   ⟨"Function pointer conversion", .qualificationAdjustment, none, "conv.fctptr"⟩,
   ⟨"Integral promotions", .promotion, some .promotion, "conv.prom"⟩,
   ⟨"Floating-point promotion", .promotion, some .promotion, "conv.fpprom"⟩,
   ⟨"Integral conversions", .conversion, some .conversion, "conv.integral"⟩,
   ⟨"Floating-point conversions", .conversion, some .conversion, "conv.double"⟩,
   ⟨"Floating-integral conversions", .conversion, some .conversion, "conv.fpint"⟩,
   ⟨"Pointer conversions", .conversion, some .conversion, "conv.ptr"⟩,
   ⟨"Pointer-to-member conversions", .conversion, some .conversion, "conv.mem"⟩,
   ⟨"Boolean conversions", .conversion, some .conversion, "conv.bool"⟩]

#guard scsTable.length == 14
#guard scsTable.map (·.category) == [.identity, .lvalueTransformation, .lvalueTransformation,
  .lvalueTransformation, .qualificationAdjustment, .qualificationAdjustment, .promotion,
  .promotion, .conversion, .conversion, .conversion, .conversion, .conversion, .conversion]

/-- Lvalue Transformations of Table [over.ics.scs]: rows 2–4. -/
inductive LvalueTransform where
  | lvalueToRvalue
  | arrayToPointer
  | functionToPointer
  deriving Repr, DecidableEq, Inhabited

/-- Promotions and Conversions of Table [over.ics.scs]: rows 7–14, plus the
derived-to-base conversion of [over.best.ics]/6, which is not a standard
conversion but has Conversion rank. Conversions with a choice of destination
carry the destination type. -/
inductive PromoConv where
  | integralPromotion
  /-- Integral promotion of an enumeration with fixed underlying type `U`:
  to `U` itself (`promoted = false`) or to the promoted underlying type
  ([conv.prom]/2, /4). -/
  | enumPromotion (promoted : Bool)
  | floatingPointPromotion
  | integral (t : Fundamental)
  | floatingPoint (t : Fundamental)
  | floatingIntegral (t : Fundamental)
  /-- Pointer conversion to a pointer whose pointee is `tp` ([conv.ptr]). -/
  | pointer (tp : QualType)
  /-- Pointer-to-member conversion to the member pointer type `tp` ([conv.mem]). -/
  | memberPointer (tp : QualType)
  | boolean
  /-- [over.best.ics]/6: derived-to-base conversion to class `b`, Conversion rank. -/
  | derivedToBase (b : EntityId)
  deriving DecidableEq, Inhabited

/-- Qualification Adjustments of Table [over.ics.scs]: rows 5–6. -/
inductive QualAdjust where
  /-- Qualification conversion adding `q` ([conv.qual]). -/
  | qualification (q : CV)
  | functionPointer
  deriving DecidableEq, Inhabited

/-- The table row a conversion belongs to. -/
def LvalueTransform.row : LvalueTransform → TableRow
  | lvalueToRvalue => scsTable[1]
  | arrayToPointer => scsTable[2]
  | functionToPointer => scsTable[3]

def PromoConv.row : PromoConv → TableRow
  | integralPromotion => scsTable[6]
  | enumPromotion _ => scsTable[6]
  | floatingPointPromotion => scsTable[7]
  | integral _ => scsTable[8]
  | floatingPoint _ => scsTable[9]
  | floatingIntegral _ => scsTable[10]
  | pointer _ => scsTable[11]
  | memberPointer _ => scsTable[12]
  | boolean => scsTable[13]
  -- Not in the table; [over.best.ics]/6 gives it Conversion rank.
  | derivedToBase _ => ⟨"Derived-to-base conversion", .conversion, some .conversion, "over.best.ics"⟩

def QualAdjust.row : QualAdjust → TableRow
  | qualification _ => scsTable[4]
  | functionPointer => scsTable[5]

/-- Category of a conversion ([over.ics.scs], Table): every Lvalue
Transformation is in the Lvalue Transformation category. -/
def LvalueTransform.category (_ : LvalueTransform) : Category := .lvalueTransformation

/-- Category of a conversion ([over.ics.scs], Table): the two promotions have
Promotion category, every other row Conversion. -/
def PromoConv.category : PromoConv → Category
  | integralPromotion | enumPromotion _ | floatingPointPromotion => .promotion
  | _ => .conversion

/-- Category of a conversion ([over.ics.scs], Table). -/
def QualAdjust.category (_ : QualAdjust) : Category := .qualificationAdjustment

/-- The categories agree with the Category column of Table [over.ics.scs]. -/
theorem LvalueTransform.category_eq_row (c : LvalueTransform) : c.category = c.row.category := by
  cases c <;> rfl
theorem PromoConv.category_eq_row (c : PromoConv) : c.category = c.row.category := by
  cases c <;> rfl
theorem QualAdjust.category_eq_row (c : QualAdjust) : c.category = c.row.category := by
  cases c <;> rfl

def LvalueTransform.rank (_ : LvalueTransform) : Rank := .exactMatch
def PromoConv.rank : PromoConv → Rank := fun c => c.row.rank.getD .exactMatch
def QualAdjust.rank (_ : QualAdjust) : Rank := .exactMatch

/-- The ranks agree with the Rank column of Table [over.ics.scs]. -/
theorem LvalueTransform.rank_eq_row (c : LvalueTransform) : c.rank = c.row.rank.getD .exactMatch := by
  cases c <;> rfl
theorem PromoConv.rank_eq_row (c : PromoConv) : c.rank = c.row.rank.getD .exactMatch := by
  cases c <;> rfl
theorem QualAdjust.rank_eq_row (c : QualAdjust) : c.rank = c.row.rank.getD .exactMatch := by
  cases c <;> rfl

/-! ## Class hierarchy facts -/

/-- Facts about class types that [over] uses but [class.derived] owns. -/
structure ClassHierarchy where
  /-- `derivedFrom D B`: `B` is a direct or indirect base class of `D`. -/
  derivedFrom : EntityId → EntityId → Bool
  /-- Underlying type of an enumeration with a fixed underlying type
  ([dcl.enum]); `none` if not fixed or not an enumeration. -/
  underlying : EntityId → Option Fundamental

/-- A hierarchy in which `d` derives from `b`, for examples. -/
def ClassHierarchy.pair (d b : EntityId) : ClassHierarchy :=
  { derivedFrom := fun x y => (x == d && y == b), underlying := fun _ => none }

/-- Default hierarchy: no class has a base. -/
def ClassHierarchy.empty : ClassHierarchy := ⟨fun _ _ => false, fun _ => none⟩

/-! ## Applying conversions -/

/-- [conv.prom]/2–3: the result of integral promotion of a cv-unqualified
integral type, if it promotes. Only the cases that do not depend on the
implementation's type widths are decided here; `unsigned short` goes to `int`
if `int` is wider than `short`, else to `unsigned int`. -/
def promote (I : Implementation) : Fundamental → Option Fundamental
  | .bool | .char | .signedChar | .unsignedChar | .char8T | .char16T | .char32T
  | .wcharT | .short => some .int
  | .unsignedShort => some (if I.width .short < I.width .int then .int else .unsignedInt)
  | .int | .unsignedInt | .long | .unsignedLong | .longLong | .unsignedLongLong
  | .extSigned _ | .extUnsigned _ => none
  | _ => none

/-- [conv.fpprom]: `float` promotes to `double`. -/
def floatPromote : Fundamental → Option Fundamental
  | .float => some .double
  | _ => none

/-- The pointee of a pointer type, if any. -/
def ptrPointee : CppType → Option QualType
  | .pointer q => some q
  | _ => none

/-- Pointer conversion ([conv.ptr]) of a pointer to `D` or a null pointer to
a pointer whose pointee is `tp`. -/
def pointerConversionOK (h : ClassHierarchy) (src : QualType) (tp : QualType) : Bool :=
  match src.ty with
  | .fundamental .nullptrT => !tp.ty.isFunction
  | .pointer sp =>
      if sp.ty.isFunction then tp.ty == sp.ty
      else
        (tp.ty.isVoid && sp.cv ≤ tp.cv) ||
        (match sp.ty, tp.ty with
         | .class_ d, .class_ b => h.derivedFrom d b && sp.cv ≤ tp.cv
         | _, _ => false)
  | _ => false

/-- Pointer-to-member conversion ([conv.mem]): a member of class `C` converts
to a member of a class derived from `C`. -/
def memberPointerConversionOK (h : ClassHierarchy) (src tp : QualType) : Bool :=
  match src.ty, tp.ty with
  | .memberPointer c m, .memberPointer c' m' =>
      (c' == c || h.derivedFrom c' c) && m.ty == m'.ty && m.cv ≤ m'.cv
  | _, _ => false

/-- Apply one Lvalue Transformation ([conv.lval], [conv.array], [conv.func]). -/
def LvalueTransform.apply : LvalueTransform → Operand → Option Operand
  | .lvalueToRvalue, o =>
      if o.vc.isGlvalue && !o.ty.ty.isFunction && !o.ty.ty.isArray then
        /- [conv.lval]/1: the prvalue has the cv-unqualified type unless `T`
        is a class type. -/
        some ⟨.mk (if o.ty.ty.isClass then o.ty.cv else CV.none) o.ty.ty, .prvalue⟩
      else none
  | .arrayToPointer, o =>
      match o.ty.ty, o.vc.isGlvalue with
      | .array elem _, true => some ⟨.mk CV.none (.pointer elem), .prvalue⟩
      | _, _ => none
  | .functionToPointer, o =>
      match o.ty.ty, o.vc.isGlvalue with
      | .function _ _ _ _ _ _, true => some ⟨.mk CV.none (.pointer o.ty.ty), .prvalue⟩
      | _, _ => none

/-- Apply a Promotion or Conversion to the prvalue `o`, converting to the
conversion's destination type. Returns `none` if the conversion is not
applicable to `o`. -/
def PromoConv.apply (I : Implementation) (h : ClassHierarchy) (c : PromoConv)
    (o : Operand) : Option Operand :=
  let isPrv (cv : CV) := o.vc == ValueCategory.prvalue && o.ty.cv == cv
  let fp (g : Fundamental) := some (Operand.prvalue (.mk CV.none (.fundamental g)))
  match c with
  | .integralPromotion =>
      if isPrv CV.none then match o.ty.ty with
        | .fundamental f => if f.isIntegral then (promote I f).bind fp else none
        | _ => none
      else none
  | .enumPromotion promoted =>
      if isPrv CV.none then match o.ty.ty with
        | .enum e => match h.underlying e with
          | none => none
          | some u => if promoted then (promote I u).bind fp else fp u
        | _ => none
      else none
  | .floatingPointPromotion =>
      if isPrv CV.none then match o.ty.ty with
        | .fundamental f => (floatPromote f).bind fp
        | _ => none
      else none
  | .integral g =>
      if isPrv CV.none then match o.ty.ty with
        | .fundamental f =>
            if (f.isIntegral || f.isFloatingPoint) && g.isIntegral && g != .bool then
              fp g else none
        | _ => none
      else none
  | .floatingPoint g =>
      if isPrv CV.none then match o.ty.ty with
        | .fundamental f => if f.isFloatingPoint && g.isFloatingPoint then fp g else none
        | _ => none
      else none
  | .floatingIntegral g =>
      if isPrv CV.none then match o.ty.ty with
        | .fundamental f =>
            if (f.isIntegral && g.isFloatingPoint) || (f.isFloatingPoint && g.isIntegral) then
              fp g else none
        | _ => none
      else none
  | .pointer tp =>
      if isPrv CV.none then
        if pointerConversionOK h o.ty tp then some (Operand.prvalue (.mk CV.none (.pointer tp)))
        else none
      else none
  | .memberPointer tp =>
      if isPrv CV.none then
        if memberPointerConversionOK h o.ty tp then some (Operand.prvalue tp) else none
      else none
  | .boolean =>
      if isPrv CV.none then
        if o.ty.ty.isArithmetic || o.ty.ty.isPointer || o.ty.ty.isMemberPointer
            || o.ty.ty.isNullptrT then fp .bool else none
      else none
  | .derivedToBase b =>
      match o.ty.ty with
      | .class_ d => some (Operand.prvalue (.mk (if o.ty.cv ≤ CV.c then o.ty.cv else CV.c) (.class_ b)))
      | _ => none

/-- Apply a Qualification Adjustment ([conv.qual], [conv.fctptr]). The
destination is `target`. -/
def QualAdjust.apply : QualAdjust → Operand → QualType → Option Operand
  | .qualification _, o, target =>
      match o.ty.ty, target.ty with
      | .pointer (.mk c p), .pointer (.mk c' p') =>
          if p == p' && c ≤ c' then Operand.prvalue target else none
      | .memberPointer c m, .memberPointer c' m' =>
          if c == c' && m.ty == m'.ty && m.cv ≤ m'.cv then Operand.prvalue target else none
      | _, _ => none
  | .functionPointer, o, target =>
      match o.ty.ty, target.ty with
      | .pointer (.mk c (.function r ps v _ _ true)), .pointer (.mk c' (.function r' ps' v' _ _ false)) =>
          if c == c' && r == r' && ps == ps' && v == v' then Operand.prvalue target else none
      | _, _ => none

/-! ## Reference binding -/

/-- A reference binding included in a standard conversion sequence
([over.ics.ref], [over.ics.scs]/3). -/
structure RefBinding where
  /-- Kind of the reference parameter: lvalue or rvalue reference. -/
  kind : RefKind
  /-- Referenced type `T`. -/
  referent : CppType
  /-- cv-qualification of the referenced type. -/
  cv : CV
  /-- Whether the parameter binds directly ([dcl.init.ref]). -/
  direct : Bool
  /-- Rank contributed by the binding to the sequence ([over.ics.ref]/1). -/
  rank : Rank
  /-- The argument expression the parameter binds to (type `D` or `T`). -/
  source : Operand
  /-- The parameter is the implicit object parameter of a non-static member
  function declared without a ref-qualifier ([over.ics.rank]/3.2, rules for
  reference bindings do not apply to it). -/
  implicitObjNoRefQual : Bool := false
  deriving DecidableEq

/-- "reference to cv T" as a type. -/
def RefBinding.referenceType (r : RefBinding) : QualType :=
  .mk CV.none (.reference r.kind (.mk r.cv r.referent))


/-! ## Standard conversion sequences -/

/-- A standard conversion sequence in canonical form ([over.ics.scs]/2): at
most one Lvalue Transformation, then at most one Promotion or Conversion,
then at most one Qualification Adjustment; optionally a reference binding
whose rank contributes ([over.ics.scs]/3). -/
structure StdConvSeq where
  lt : Option LvalueTransform := none
  pc : Option PromoConv := none
  qa : Option QualAdjust := none
  /-- Reference binding ([over.ics.ref]). -/
  ref : Option RefBinding := none
  /-- [over.best.ics]/7: the parameter is the implicit object parameter of a
  static member function; the sequence is neither better nor worse than any
  other standard conversion sequence. -/
  staticObj : Bool := false
  deriving DecidableEq

/-- The Identity conversion ([over.ics.scs], Table row 1). -/
def StdConvSeq.identity : StdConvSeq := {}

/-- [over.ics.rank]/3.2: the conversions of a sequence excluding any Lvalue
Transformation. -/
def StdConvSeq.core (s : StdConvSeq) : Option PromoConv × Option QualAdjust := (s.pc, s.qa)

/-- Whether a sequence is the Identity conversion (ignoring any reference
binding). -/
def StdConvSeq.isIdentity (s : StdConvSeq) : Bool := s.lt.isNone && s.pc.isNone && s.qa.isNone

/-- The rank of an optional conversion: Exact Match if absent. -/
def optRank {α : Type} (o : Option α) (f : α → Rank) : Rank :=
  match o with | some x => f x | none => .exactMatch

theorem optRank_le {α : Type} {o : Option α} {f : α → Rank} {c : Rank}
    (h : ∀ x, o = some x → f x ≤ c) : optRank o f ≤ c := by
  cases o with
  | none => show Rank.exactMatch ≤ c; cases c <;> decide
  | some x => exact h x rfl

/-- The ranks of the conversions of a sequence and of its reference binding
([over.ics.scs]/3). -/
def StdConvSeq.componentRanks (s : StdConvSeq) : List Rank :=
  [optRank s.lt LvalueTransform.rank, optRank s.pc PromoConv.rank,
    optRank s.qa QualAdjust.rank, optRank s.ref RefBinding.rank]

/-- Rank of a standard conversion sequence ([over.ics.scs]/3): "if any of those
has Conversion rank, the sequence has Conversion rank; otherwise, if any of
those has Promotion rank, the sequence has Promotion rank; otherwise, the
sequence has Exact Match rank". -/
def StdConvSeq.rank (s : StdConvSeq) : Rank := Rank.maxs s.componentRanks

theorem StdConvSeq.rank_identity : StdConvSeq.identity.rank = .exactMatch := by decide
/-- Membership of the rank of a present Promotion/Conversion in the component
ranks. -/
theorem StdConvSeq.pc_rank_mem {s : StdConvSeq} {c : PromoConv} (h : s.pc = some c) :
    c.rank ∈ s.componentRanks := by
  simp [StdConvSeq.componentRanks, h, optRank]

theorem StdConvSeq.ref_rank_mem {s : StdConvSeq} {r : RefBinding} (h : s.ref = some r) :
    r.rank ∈ s.componentRanks := by
  simp [StdConvSeq.componentRanks, h, optRank]

/-- The rank of a sequence is at least the rank of its Promotion/Conversion. -/
theorem StdConvSeq.rank_ge_pc {s : StdConvSeq} {c : PromoConv} (h : s.pc = some c) :
    c.rank ≤ s.rank := Rank.le_maxs (s.pc_rank_mem h)

/-- The rank of a sequence is at least the rank of its reference binding. -/
theorem StdConvSeq.rank_ge_ref {s : StdConvSeq} {r : RefBinding} (h : s.ref = some r) :
    r.rank ≤ s.rank := Rank.le_maxs (s.ref_rank_mem h)

/-- The rank of a sequence is at most Conversion. -/
theorem StdConvSeq.rank_le_conversion (s : StdConvSeq) : s.rank ≤ .conversion := by
  show Rank.maxs (StdConvSeq.componentRanks s) ≤ _
  refine Rank.maxs_le ?_
  intro x hx
  simp only [StdConvSeq.componentRanks, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | h
  · exact optRank_le (fun _ _ => Rank.le_conversion _)
  · exact optRank_le (fun _ _ => Rank.le_conversion _)
  · exact optRank_le (fun _ _ => Rank.le_conversion _)
  · exact optRank_le (fun _ _ => Rank.le_conversion _)
  · cases h

/-- [over.ics.scs]/3: if the Promotion/Conversion of a sequence has Conversion
rank, the sequence has Conversion rank. -/
theorem StdConvSeq.rank_conversion_of_pc {s : StdConvSeq} {c : PromoConv}
    (h : s.pc = some c) (hc : c.rank = .conversion) : s.rank = .conversion :=
  Rank.le_antisymm (s.rank_le_conversion) (by rw [← hc]; exact StdConvSeq.rank_ge_pc h)

/-- [over.ics.scs]/3: if the reference binding of a sequence has Conversion
rank, the sequence has Conversion rank. -/
theorem StdConvSeq.rank_conversion_of_ref {s : StdConvSeq} {r : RefBinding}
    (h : s.ref = some r) (hr : r.rank = .conversion) : s.rank = .conversion :=
  Rank.le_antisymm (s.rank_le_conversion) (by rw [← hr]; exact StdConvSeq.rank_ge_ref h)

theorem Rank.exactMatch_le (r : Rank) : Rank.exactMatch ≤ r := by cases r <;> decide

/-- [over.ics.scs]/3: a sequence of Exact Match rank has an Exact Match rank
Promotion/Conversion. -/
theorem StdConvSeq.rank_exactMatch_of_pc {s : StdConvSeq} {c : PromoConv}
    (h : s.pc = some c) (hs : s.rank = .exactMatch) : c.rank = .exactMatch :=
  Rank.le_antisymm (by rw [← hs]; exact StdConvSeq.rank_ge_pc h) (Rank.exactMatch_le _)

/-- [over.ics.scs]/3: a sequence of Exact Match rank has an Exact Match rank
reference binding. -/
theorem StdConvSeq.rank_exactMatch_of_ref {s : StdConvSeq} {r : RefBinding}
    (h : s.ref = some r) (hs : s.rank = .exactMatch) : r.rank = .exactMatch :=
  Rank.le_antisymm (by rw [← hs]; exact StdConvSeq.rank_ge_ref h) (Rank.exactMatch_le _)

/-- Apply a sequence to an operand, yielding the converted operand. The
sequence is in canonical order by construction. A reference binding is not a
step: the conversions produce the referenced type (any difference in top-level
cv-qualification is subsumed by the initialization itself, [over.ics.ref]/2). -/
def StdConvSeq.apply (I : Implementation) (h : ClassHierarchy) (s : StdConvSeq)
    (o : Operand) (target : QualType) : Option Operand := do
  let o₁ ← match s.lt with
    | some c => c.apply o | none => some o
  let o₂ ← match s.pc with
    | some c => c.apply I h o₁ | none => some o₁
  let o₃ ← match s.qa with
    | some c => c.apply o₂ target | none => some o₂
  return o₃

/-- The categories of the conversions of a sequence, in order. -/
def StdConvSeq.categories (s : StdConvSeq) : List Category :=
  s.lt.toList.map LvalueTransform.category ++ s.pc.toList.map PromoConv.category
  ++ s.qa.toList.map QualAdjust.category

/-- The canonical order of [over.ics.scs]/2. -/
def canonicalCategories : List Category :=
  [.lvalueTransformation, .promotion, .conversion, .qualificationAdjustment]

/-- [over.ics.scs]/2: the categories of a sequence are a subsequence of the
canonical order Lvalue Transformation, Promotion or Conversion, Qualification
Adjustment. -/
theorem StdConvSeq.canonicalOrder (s : StdConvSeq) (c : Category) :
    c ∈ s.categories → c ∈ canonicalCategories := by
  intro h
  simp only [StdConvSeq.categories, List.mem_append, List.mem_map] at h
  rcases h with (h | h) | h
  · obtain ⟨a, _, rfl⟩ := h
    cases a <;> simp [LvalueTransform.category, canonicalCategories]
  · obtain ⟨a, _, rfl⟩ := h
    cases a <;> simp [PromoConv.category, canonicalCategories]
  · obtain ⟨a, _, rfl⟩ := h
    cases a <;> simp [QualAdjust.category, canonicalCategories]

--  The Identity conversion of a prvalue of the parameter type is the sequence
--with no conversions.
#guard (StdConvSeq.identity).categories == []
#guard ({ lt := some .lvalueToRvalue, pc := some (.integral .int) } : StdConvSeq).categories
  == [.lvalueTransformation, .conversion]
#guard ({ pc := some .integralPromotion } : StdConvSeq).rank == .promotion
#guard ({ pc := some (.integral .int) } : StdConvSeq).rank == .conversion
#guard ({ pc := some (.derivedToBase ⟨0⟩) } : StdConvSeq).rank == .conversion
#guard ({ lt := some .arrayToPointer } : StdConvSeq).rank == .exactMatch

/-! ## User-defined conversion sequences -/

/-- The user-defined conversion of [over.ics.user]/1: a constructor or a
conversion function, with the type the initial standard conversion converts to
(first parameter / object parameter). -/
structure UserConv where
  /-- Identity of the function (a constructor or a conversion function). -/
  fn : Nat
  /-- Whether it is a constructor (`true`) or a conversion function. -/
  isCtor : Bool
  /-- Whether it is a specialization of a conversion function template
  ([over.ics.user]/3). -/
  convTemplate : Bool
  /-- First parameter of the constructor or object parameter of the conversion
  function. -/
  firstParam : QualType
  /-- Class of which it is a member. -/
  cls : EntityId
  /-- Result type of the conversion function (`none` for constructors, whose
  result is `cls`). -/
  result : Option QualType
  deriving DecidableEq

/-- Whether a constructor of class `u.cls` is applied to an operand of class
type `src` that is that class or a derived class ([over.ics.user]/4). -/
def UserConv.ctorFor (u : UserConv) (src : QualType) (h : ClassHierarchy) : Bool :=
  u.isCtor && match src.ty with
    | .class_ d => d == u.cls || h.derivedFrom d u.cls
    | _ => false

/-! ## Implicit conversion sequences -/

/-- What a list-initialization sequence ([over.ics.list]) converts an
initializer list to; used to rank such sequences ([over.ics.rank]/3). -/
inductive ListTarget where
  /-- Converts to `std::initializer_list<X>` for some `X`. -/
  | initList
  /-- Converts to an array of `n` elements (unknown bound if `none`) of
  element type `elem`. -/
  | array (elem : QualType) (n : Option Nat)
  /-- Neither of the above. -/
  | other
  deriving DecidableEq, Inhabited

/-- The implicit conversion sequence [over.best.ics]/3: one of three basic
forms, or the ambiguous conversion sequence of [over.best.ics]/10, or a
list-initialization sequence ([over.ics.list]). -/
inductive ICS where
  /-- Standard conversion sequence ([over.ics.scs]). -/
  | standard (s : StdConvSeq)
  /-- User-defined conversion sequence ([over.ics.user]/1): initial standard
  conversion, user-defined conversion, second standard conversion. -/
  | userDefined (s1 : StdConvSeq) (u : UserConv) (s2 : StdConvSeq)
  /-- Ellipsis conversion sequence ([over.ics.ellipsis]). -/
  | ellipsis
  /-- The ambiguous conversion sequence ([over.best.ics]/10). -/
  | ambiguous
  /-- List-initialization sequence ([over.ics.list]): what it converts to, and
  the sequence it is. -/
  | list (target : ListTarget) (ics : ICS)
  deriving DecidableEq

/-- The basic forms of [over.best.ics]/3. -/
inductive BasicForm where
  | standard | userDefined | ellipsis
  deriving Repr, DecidableEq, Inhabited

/-- Basic form of a sequence ([over.ics.rank]/2): the ambiguous sequence is
treated as a user-defined sequence ([over.best.ics]/10) and a list sequence has
the form of the sequence it is. -/
def ICS.form : ICS → BasicForm
  | standard _ => .standard
  | userDefined _ _ _ => .userDefined
  | ellipsis => .ellipsis
  | ambiguous => .userDefined
  | list _ i => i.form

theorem ICS.list_form (t : ListTarget) (i : ICS) : (ICS.list t i).form = i.form := by
  cases i <;> rfl

/-- Whether a sequence is a user-defined conversion sequence ([over.ics.user]);
the ambiguous sequence counts as one ([over.best.ics]/10). -/
def ICS.isUserDefined : ICS → Bool
  | userDefined _ _ _ => true
  | ambiguous => true
  | list _ i => i.isUserDefined
  | _ => false

theorem ICS.isUserDefined_iff_form (i : ICS) : i.isUserDefined → i.form = .userDefined := by
  intro h
  induction i with
  | list _ ics ih => exact ih h
  | userDefined _ _ _ => rfl
  | ambiguous => rfl
  | standard s | ellipsis => simp [ICS.isUserDefined] at h

/-- Whether a sequence is the ambiguous conversion sequence. -/
def ICS.isAmbiguous : ICS → Bool
  | ambiguous => true
  | list _ i => i.isAmbiguous
  | _ => false

/-- [over.ics.user]/3: if the user-defined conversion is a specialization of a
conversion function template, the second standard conversion sequence shall
have Exact Match rank. -/
def ICS.conformsTemplateRule : ICS → Bool
  | userDefined _ u s2 => !u.convTemplate || s2.rank == .exactMatch
  | list _ i => i.conformsTemplateRule
  | _ => true

/-! ## Targets where user-defined conversions are not considered -/

/-- The set of candidate functions by which a constructor or conversion
function is a candidate ([over.best.ics]/4). -/
inductive CandidateSet where
  /-- [over.match.ctor]: the argument is the temporary in the second step of a
  class copy-initialization. -/
  | matchCtorSecondStep
  | matchCopy
  | matchConv
  | matchRef
  /-- Second phase of [over.match.list]. -/
  | matchListSecondPhase
  /-- Not a candidate of a constructor or conversion function. -/
  | ordinary
  deriving Repr, DecidableEq, Inhabited

/-- What is being converted ([over.best.ics]/4, /7, /8). -/
inductive TargetKind where
  /-- The first parameter of a constructor. -/
  | firstParamOfCtor
  /-- The object parameter of a user-defined conversion function. -/
  | objectParamOfConv
  /-- The implicit object parameter of a static member function. -/
  | staticObjectParam
  /-- The implicit object parameter (other than the static case) or the left
  operand of an assignment. -/
  | implicitObjectParamOrAssignLeft
  /-- Any other parameter. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The parameter an implicit conversion sequence converts an argument to. -/
structure Target where
  kind : TargetKind := .other
  /-- For `firstParamOfCtor` and `objectParamOfConv`: the set of candidate
  functions the function is a candidate by. -/
  via : CandidateSet := .ordinary
  /-- For the second phase of [over.match.list]: the initializer list has
  exactly one element that is itself an initializer list, the target is the
  first parameter of a constructor of class `X` and the conversion is to `X`
  or reference to cv `X`. -/
  nestedListToSelf : Bool := false
  deriving DecidableEq

/-- [over.best.ics]/4: whether user-defined conversion sequences are
considered for a target. -/
def Target.considersUserDefined (t : Target) : Bool :=
  match t.kind with
  | .firstParamOfCtor | .objectParamOfConv =>
      match t.via with
      | .matchCtorSecondStep | .matchCopy | .matchConv | .matchRef => false
      | .matchListSecondPhase => !t.nestedListToSelf
      | .ordinary => true
  | _ => true

/-- [over.best.ics]/8: when converting to the implicit object parameter or the
left operand of an assignment only standard conversion sequences are allowed
(note: an explicit object parameter is not an implicit object parameter). -/
def Target.onlyStandard (t : Target) : Bool :=
  t.kind == .implicitObjectParamOrAssignLeft

/-- Whether a sequence may be used for a target: a user-defined sequence needs
`considersUserDefined`, and if `onlyStandard`, the sequence must be standard. -/
def Target.allows (t : Target) (ics : ICS) : Bool :=
  (ics.isUserDefined → t.considersUserDefined) && (t.onlyStandard → ics.form == .standard)

/-- [over.best.ics]/7: the target for the implicit object parameter of a
static member function. -/
def Target.staticObject : Target := { kind := .staticObjectParam }

--  [over.best.ics]/4, example: `Y y1 = A();` — the first parameter of `Y`'s
--constructor is the target (a candidate by [over.match.copy]) and
--`A::operator int()` is not a candidate.
#guard !Target.considersUserDefined { kind := .firstParamOfCtor, via := .matchCopy }
-- `B::operator X()` is not a candidate for `X x{{b}}` (nested list).
#guard !Target.considersUserDefined { kind := .objectParamOfConv, via := .matchListSecondPhase, nestedListToSelf := true }
-- ... but it is for `X x{b}`.
#guard Target.considersUserDefined { kind := .objectParamOfConv, via := .matchListSecondPhase }
#guard Target.considersUserDefined { kind := .other, via := .matchCopy }
#guard Target.allows { kind := .implicitObjectParamOrAssignLeft } (ICS.standard .identity)
#guard !Target.allows { kind := .implicitObjectParamOrAssignLeft }
  (ICS.userDefined .identity ⟨0, true, false, .unqual (.fundamental .void), default, none⟩ .identity)
#guard Target.allows { kind := .other } (ICS.userDefined .identity ⟨0, true, false, .unqual (.fundamental .void), default, none⟩ .identity)

--  A user-defined sequence using a conversion function template whose second
--standard conversion sequence is not Exact Match violates [over.ics.user]/3.
#guard !ICS.conformsTemplateRule
  (ICS.userDefined .identity ⟨0, false, true, .unqual (.fundamental .void), default, none⟩
    { pc := some (.integral .int) })
#guard ICS.conformsTemplateRule
  (ICS.userDefined .identity ⟨0, false, true, .unqual (.fundamental .void), default, none⟩ .identity)

end CppStd.Overloading.Part02

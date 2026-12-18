import CppStd.Threads.Part01.Threads.Attributes

/-!
# [thread.thread.id] Class `thread::id`
-/

namespace CppStd.Threads.Part01

/-- [cmp.strongord] `std::strong_ordering`. -/
inductive StrongOrdering where
  | less | equal | greater
  deriving Repr, DecidableEq, Inhabited

/-- [thread.thread.id]/1: every thread of execution has an associated
`thread::id` not equal to the id of any other thread, and not equal to the id
of any `thread` object that does not represent a thread. -/
theorem ThreadId.unique (m n : Nat) : (ThreadId.thread m = ThreadId.thread n) ↔ m = n := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; rfl

theorem ThreadId.thread_ne_none (n : Nat) : (ThreadId.thread n : ThreadId) ≠ ThreadId.none := by
  intro h; cases h

/-- [thread.thread.id]/5: `id() noexcept;` Ensures: the constructed object
does not represent a thread of execution. -/
def ThreadId.ctor : ThreadId := .none

theorem ThreadId.ctor_spec : ThreadId.ctor = ThreadId.none := rfl

/-- [thread.thread.id]/6: `bool operator==(thread::id x, thread::id y) noexcept;`
Returns `true` only if `x` and `y` represent the same thread of execution or
neither represents a thread. -/
def ThreadId.eq (x y : ThreadId) : Bool :=
  match x, y with
  | .none, .none => true
  | .thread m, .thread n => m == n
  | _, _ => false

theorem ThreadId.eq_iff (x y : ThreadId) : ThreadId.eq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [ThreadId.eq]

/-- [thread.thread.id]/7-8: `strong_ordering operator<=>(thread::id x, thread::id y) noexcept;`
Let `P(x, y)` be an unspecified total ordering over `thread::id`. Returns
`less` if `P(x, y)`, otherwise `greater` if `P(y, x)`, otherwise `equal`. -/
def ThreadId.compare (P : ThreadId → ThreadId → Bool) (x y : ThreadId) : StrongOrdering :=
  if P x y then .less else if P y x then .greater else .equal

/-- [alg.sorting]: an unspecified total ordering over `thread::id`, given as a
decidable strict order. -/
structure TotalOrdering (P : ThreadId → ThreadId → Bool) : Prop where
  irrefl : ∀ x, P x x = false
  asymm : ∀ x y, P x y = true → P y x = false
  trans : ∀ x y z, P x y = true → P y z = true → P x z = true
  total : ∀ x y, x ≠ y → P x y = true ∨ P y x = true

theorem ThreadId.compare_spec {P : ThreadId → ThreadId → Bool} (_hP : TotalOrdering P) (x y : ThreadId) :
    ThreadId.compare P x y = .less ↔ P x y = true := by
  simp only [ThreadId.compare]
  constructor
  · intro h
    cases hx : P x y with
    | true => rfl
    | false =>
      split at h
      · simp_all
      · split at h <;> simp_all
  · intro h
    simp [h]

theorem ThreadId.compare_spec' {P : ThreadId → ThreadId → Bool} (_hP : TotalOrdering P) (x y : ThreadId)
    (hx : P x y = false) : ThreadId.compare P x y = .greater ↔ P y x = true := by
  simp only [ThreadId.compare, hx]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hy : P y x = true
  · simp [hy]
  · simp [hy]

theorem ThreadId.compare_eq {P : ThreadId → ThreadId → Bool} (_hP : TotalOrdering P) (x y : ThreadId) :
    ThreadId.compare P x y = .equal ↔ P x y = false ∧ P y x = false := by
  simp only [ThreadId.compare]
  constructor
  · intro h
    cases hx : P x y with
    | true => rw [hx] at h; simp at h
    | false =>
      cases hy : P y x with
      | true =>
        split at h <;> simp_all
      | false => rw [hx, hy] at h; simp at h; exact ⟨rfl, rfl⟩
  · intro h
    simp [h.1, h.2]

/-- [thread.thread.id]/7-8: the returned value is consistent with `operator==`:
`compare P x y = equal` iff `x == y`. -/
theorem ThreadId.compare_equal_iff_eq {P : ThreadId → ThreadId → Bool} (hP : TotalOrdering P) (x y : ThreadId) :
    ThreadId.compare P x y = .equal ↔ ThreadId.eq x y = true := by
  rw [ThreadId.compare_eq hP, ThreadId.eq_iff]
  constructor
  · intro h
    by_cases hxy : x = y
    · exact hxy
    · exact absurd (hP.total x y hxy) (by
      rintro (h' | h')
      · exact absurd (h'.symm.trans h.1) (by simp)
      · exact absurd (h'.symm.trans h.2) (by simp))
  · intro h
    subst h
    exact ⟨hP.irrefl x, hP.irrefl x⟩

/-! ## Text representation -/

/-- [thread.thread.id]/2: the *text representation* for character type `charT`
of a `thread::id` object is an unspecified sequence of `charT`. -/
structure TextRepresentation (charT : Type) where
  /-- The implementation's text representation function. -/
  repr : ThreadId → List charT
  /-- If `x == y` the objects have the same text representation. -/
  same_if_eq : ∀ x y, ThreadId.eq x y = true → repr x = repr y
  /-- If `x != y` the objects have distinct text representations. -/
  distinct_if_neq : ∀ x y, ThreadId.eq x y = false → repr x ≠ repr y
  /-- The behavior is unspecified ([thread.thread.id]/2). -/
  behavior : BehaviorClass := .unspecified

/-- [thread.thread.id]/9-10: `operator<<` inserts the text representation for
`charT` of `id` into `out` and returns `out`. -/
def ThreadId.insert (charT : Type) (r : TextRepresentation charT) (out : List charT) (id : ThreadId) :
    List charT × Unit :=
  (out ++ r.repr id, ())

theorem ThreadId.insert_spec (charT : Type) (r : TextRepresentation charT) (out : List charT) (id : ThreadId) :
    (ThreadId.insert charT r out id).1 = out ++ r.repr id := rfl

/-- [format.string.std] alignment options. -/
inductive Align where
  | left | right | center
  deriving Repr, DecidableEq, Inhabited

/-- [thread.thread.id]/12: `thread-id-format-spec ::= opt fill-and-align opt width`. -/
structure ThreadIdFormatSpec (charT : Type) where
  /-- The fill character; `charT()` when omitted. -/
  fill : charT
  /-- The alignment; defaults to `>` ([thread.thread.id]/13). -/
  align : Option Align
  /-- The minimum width; absent when omitted. -/
  width : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- [thread.thread.id]/13: if the `align` option is omitted it defaults to `>`. -/
def ThreadIdFormatSpec.effectiveAlign (s : ThreadIdFormatSpec charT) : Align :=
  s.align.getD Align.right

/-- [format.string.std]: padding and adjustment of a text representation. -/
def pad (charT : Type) (fill : charT) (align : Align) (width : Option Nat) (text : List charT) :
    List charT :=
  match width with
  | none => text
  | some w =>
    let n := w - text.length
    if n = 0 then text
    else match align with
      | Align.left => text ++ List.replicate n fill
      | Align.right => List.replicate n fill ++ text
      | Align.center =>
        let left := n / 2
        List.replicate left fill ++ text ++ List.replicate (n - left) fill

theorem pad_none (charT : Type) (fill : charT) (align : Align) (text : List charT) :
    pad charT fill align none text = text := rfl

theorem pad_length (charT : Type) (fill : charT) (align : Align) (w : Nat) (text : List charT)
    (hw : text.length ≤ w) : (pad charT fill align (some w) text).length = w := by
  simp only [pad]
  by_cases h : w - text.length = 0
  · simp only [h, ite_true]; omega
  · simp only [h, ite_false]
    cases align <;> simp [List.length_append, List.length_replicate] <;> omega

/-- [thread.thread.id]/14: a `thread::id` object is formatted by writing its
text representation for `charT` to the output with additional padding and
adjustments as specified by the format specifiers. -/
def ThreadId.format (charT : Type) [Inhabited charT] (r : TextRepresentation charT)
    (s : ThreadIdFormatSpec charT) (id : ThreadId) : List charT :=
  pad charT s.fill (s.effectiveAlign) s.width (r.repr id)

/-- [thread.thread.id]/14: with an omitted width the output is the text
representation. -/
theorem ThreadId.format_noWidth (charT : Type) [Inhabited charT] (r : TextRepresentation charT)
    (s : ThreadIdFormatSpec charT) (id : ThreadId) (hw : s.width = (Option.none : Option Nat)) :
    ThreadId.format charT r s id = r.repr id := by
  simp [ThreadId.format, hw, pad]

/-- [thread.thread.id]/3: `thread::id` is a trivially copyable class. -/
def ThreadId.triviallyCopyable (tt : TypeTraits) (id : CppType) : Requirement :=
  ⟨tt.copyable id = true, Conformance.illFormed⟩

/-- [thread.thread.id]/15: the specialization `hash<thread::id>` is enabled. -/
def ThreadId.hashEnabled (isEnabledHash : CppType → Bool) (id : CppType) : Requirement :=
  ⟨isEnabledHash id = true, Conformance.illFormed⟩

end CppStd.Threads.Part01

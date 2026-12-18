import CppStd.Iostreams.Part08.SyncBufOps

/-!
# [syncstream.syncbuf.members]/2: the synchronization guarantee of `emit()`

"All `emit()` calls transferring characters to the same stream buffer object
appear to execute in a total order consistent with the 'happens before'
relation [intro.races], where each `emit()` call synchronizes with subsequent
`emit()` calls in that total order."

Also [syncstream.syncbuf.overview]/2: transfers "are atomic with respect to
transfers by other `basic_syncbuf` objects with the same wrapped stream
buffer object".
-/

namespace CppStd.Iostreams.Part08

/-- One call to `emit()` that transfers a sequence of characters to a
wrapped stream buffer. -/
structure EmitEvent (charT : Type) where
  /-- The execution agent making the call. -/
  agent : Nat
  /-- The wrapped stream buffer object (`*wrapped`). -/
  buf : StreamBufId
  /-- The characters transferred, in order. -/
  content : List charT
  deriving Repr

/-- The "happens before" relation of [intro.races] restricted to `emit()`
calls; a strict partial order, supplied by the memory model. -/
structure HappensBefore (charT : Type) where
  rel : EmitEvent charT → EmitEvent charT → Prop
  /-- Irreflexive. -/
  irrefl (e : EmitEvent charT) : ¬ rel e e
  /-- Transitive. -/
  trans {a b c : EmitEvent charT} : rel a b → rel b c → rel a c

/-- A total order on the `emit()` calls to the same stream buffer, consistent
with "happens before": the position of each event. -/
structure Serialization (hb : HappensBefore charT) (es : List (EmitEvent charT)) where
  /-- Position in the total order. -/
  pos : EmitEvent charT → Nat
  /-- Distinct `emit()` calls to the same stream buffer have distinct
  positions (the order is total). -/
  injective : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.buf = e₂.buf → pos e₁ = pos e₂ → e₁ = e₂
  /-- The total order is consistent with "happens before". -/
  consistent : ∀ e₁ ∈ es, ∀ e₂ ∈ es, hb.rel e₁ e₂ → pos e₁ < pos e₂

/-- `e₁` synchronizes with `e₂`: both transfer to the same stream buffer and
`e₁` precedes `e₂` in the total order. -/
def Serialization.synchronizesWith {charT : Type} {hb : HappensBefore charT}
    {es : List (EmitEvent charT)} (S : Serialization hb es) (e₁ e₂ : EmitEvent charT) : Prop :=
  e₁.buf = e₂.buf ∧ S.pos e₁ < S.pos e₂

namespace Serialization

variable {charT : Type} {hb : HappensBefore charT} {es : List (EmitEvent charT)} (S : Serialization hb es)

/-- Synchronization is irreflexive. -/
theorem synchronizesWith_irrefl (e : EmitEvent charT) : ¬ S.synchronizesWith e e :=
  fun ⟨_, h⟩ => Nat.lt_irrefl _ h

/-- Synchronization is transitive. -/
theorem synchronizesWith_trans {a b c : EmitEvent charT} (h₁ : S.synchronizesWith a b)
    (h₂ : S.synchronizesWith b c) : S.synchronizesWith a c :=
  ⟨h₁.1.trans h₂.1, Nat.lt_trans h₁.2 h₂.2⟩

/-- Synchronization is asymmetric. -/
theorem synchronizesWith_asymm {a b : EmitEvent charT} (h : S.synchronizesWith a b) :
    ¬ S.synchronizesWith b a :=
  fun h' => Nat.lt_irrefl _ (Nat.lt_trans h.2 h'.2)

/-- Every `emit()` call that happens before another one to the same buffer
synchronizes with it: the total order extends "happens before". -/
theorem synchronizesWith_of_happensBefore {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es) (h₂ : e₂ ∈ es)
    (hrel : hb.rel e₁ e₂) (hbuf : e₁.buf = e₂.buf) : S.synchronizesWith e₁ e₂ :=
  ⟨hbuf, S.consistent e₁ h₁ e₂ h₂ hrel⟩

/-- The position strictly decreases along "happens before" or
synchronization. -/
theorem pos_decreases {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es) (h₂ : e₂ ∈ es)
    (h : hb.rel e₁ e₂ ∨ S.synchronizesWith e₁ e₂) : S.pos e₁ < S.pos e₂ := by
  rcases h with h | h
  · exact S.consistent e₁ h₁ e₂ h₂ h
  · exact h.2

end Serialization

/-- The relation "happens before or synchronizes with". -/
def Serialization.hbOrSync {charT : Type} {hb : HappensBefore charT}
    {es : List (EmitEvent charT)} (S : Serialization hb es) (a b : EmitEvent charT) : Prop :=
  hb.rel a b ∨ S.synchronizesWith a b

/-- A walk along a relation `R`: `e` steps to the head of the list, and so on. -/
inductive Walk (charT : Type) (R : EmitEvent charT → EmitEvent charT → Prop) :
    EmitEvent charT → List (EmitEvent charT) → Prop where
  | nil (e : EmitEvent charT) : Walk charT R e []
  | cons {a b : EmitEvent charT} {l : List (EmitEvent charT)} : R a b → Walk charT R b l → Walk charT R a (b :: l)

/-- Along a walk of steps each of which is "happens before" or
synchronization, between events of `es`, the position strictly increases at
every step. -/
theorem walk_pos {charT : Type} {hb : HappensBefore charT} {es : List (EmitEvent charT)}
    {S : Serialization hb es} {e : EmitEvent charT} {l : List (EmitEvent charT)}
    (hw : Walk charT S.hbOrSync e l) (hm : ∀ x ∈ e :: l, x ∈ es) :
    ∃ x, (e :: l).getLast? = some x ∧ S.pos e + l.length ≤ S.pos x := by
  induction hw with
  | nil e => exact ⟨e, rfl, Nat.le_refl _⟩
  | @cons a b l hstep hw ih =>
    have hm' : ∀ x ∈ b :: l, x ∈ es := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    have hpos : S.pos a < S.pos b :=
      S.pos_decreases (hm a (List.mem_cons_self ..)) (hm' b (List.mem_cons_self ..)) hstep
    obtain ⟨x, hx, hle⟩ := ih hm'
    refine ⟨x, by rw [List.getLast?_cons_cons]; exact hx, ?_⟩
    simp only [List.length_cons]
    omega

/-- No cycle: a walk of at least one step along "happens before" and
synchronization never returns to its start ([intro.races] consistency). -/
theorem no_cycle {charT : Type} {hb : HappensBefore charT} {es : List (EmitEvent charT)}
    {S : Serialization hb es} {e : EmitEvent charT} {l : List (EmitEvent charT)}
    (hw : Walk charT S.hbOrSync e l) (hm : ∀ x ∈ e :: l, x ∈ es)
    (hne : l ≠ []) (hlast : (e :: l).getLast? = some e) : False := by
  obtain ⟨x, hx, hle⟩ := walk_pos hw hm
  rw [hlast] at hx
  cases hx
  obtain ⟨f, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.length_cons] at hle
  omega

def insertSorted (pos : EmitEvent charT → Nat) (e : EmitEvent charT) : List (EmitEvent charT) → List (EmitEvent charT)
  | [] => [e]
  | f :: l => if pos f ≤ pos e then f :: insertSorted pos e l else e :: f :: l

def sortEvents (pos : EmitEvent charT → Nat) : List (EmitEvent charT) → List (EmitEvent charT)
  | [] => []
  | e :: l => insertSorted pos e (sortEvents pos l)

theorem mem_insertSelf (pos : EmitEvent charT → Nat) (e : EmitEvent charT) : ∀ l : List (EmitEvent charT), e ∈ insertSorted pos e l := by
  intro l
  induction l with
  | nil => simp [insertSorted]
  | cons f l ih =>
    show e ∈ (if pos f ≤ pos e then f :: insertSorted pos e l else e :: f :: l)
    split
    · exact List.mem_cons_of_mem _ ih
    · simp

theorem mem_insertSorted {pos : EmitEvent charT → Nat} {e x : EmitEvent charT} :
    ∀ {l : List (EmitEvent charT)}, x ∈ l → x ∈ insertSorted pos e l := by
  intro l
  induction l with
  | nil => intro h; exact absurd h List.not_mem_nil
  | cons f l ih =>
    intro h
    show x ∈ (if pos f ≤ pos e then f :: insertSorted pos e l else e :: f :: l)
    split
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih h'))
    · rcases List.mem_cons.mp h with rfl | h'
      · simp
      · simp [h']

theorem mem_insertSorted_inv {pos : EmitEvent charT → Nat} {f x : EmitEvent charT} :
    ∀ {l : List (EmitEvent charT)}, x ∈ insertSorted pos f l → x = f ∨ x ∈ l := by
  intro l
  induction l with
  | nil =>
    intro h
    rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inl rfl
    · exact absurd h' List.not_mem_nil
  | cons g l ih =>
    intro h
    rw [show insertSorted pos f (g :: l) = (if pos g ≤ pos f then g :: insertSorted pos f l else f :: g :: l) from rfl] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
      · rcases ih h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons.mpr (Or.inr h''))
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
        · exact Or.inr (List.mem_cons.mpr (Or.inr h''))

theorem length_insertSorted (pos : EmitEvent charT → Nat) (e : EmitEvent charT) (l : List (EmitEvent charT)) :
    (insertSorted pos e l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    show (if pos f ≤ pos e then f :: insertSorted pos e l else e :: f :: l).length = (f :: l).length + 1
    split <;> simp [ih]

/-- Length is preserved by sorting: each transfer is listed exactly once. -/
theorem length_sortEvents (pos : EmitEvent charT → Nat) (l : List (EmitEvent charT)) :
    (sortEvents pos l).length = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [sortEvents, length_insertSorted, ih]

/-- A list is sorted by position when every later element has a position at
least as large. -/
def SortedByPos (pos : EmitEvent charT → Nat) : List (EmitEvent charT) → Prop
  | [] => True
  | f :: l => (∀ x ∈ l, pos f ≤ pos x) ∧ SortedByPos pos l

theorem SortedByPos.insert (pos : EmitEvent charT → Nat) (e : EmitEvent charT) {l : List (EmitEvent charT)}
    (h : SortedByPos pos l) : SortedByPos pos (insertSorted pos e l) := by
  cases l with
  | nil => exact ⟨fun x hx => absurd hx List.not_mem_nil, True.intro⟩
  | cons f l =>
    obtain ⟨hf, hs⟩ := h
    show SortedByPos pos (if pos f ≤ pos e then f :: insertSorted pos e l else e :: f :: l)
    by_cases hle : pos f ≤ pos e
    · rw [if_pos hle]
      refine ⟨fun x hx => ?_, SortedByPos.insert pos e hs⟩
      rcases mem_insertSorted_inv hx with rfl | hx'
      · exact hle
      · exact hf x hx'
    · rw [if_neg hle]
      refine ⟨fun x hx => ?_, ⟨hf, hs⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_of_not_le hle
      · exact Nat.le_trans (Nat.le_of_not_le hle) (hf x hx')

theorem SortedByPos.sort (pos : EmitEvent charT → Nat) (l : List (EmitEvent charT)) : SortedByPos pos (sortEvents pos l) := by
  induction l with
  | nil => exact True.intro
  | cons e l ih => exact SortedByPos.insert pos e ih

theorem mem_sortEvents {pos : EmitEvent charT → Nat} {e : EmitEvent charT} {l : List (EmitEvent charT)} (h : e ∈ l) : e ∈ sortEvents pos l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons f l ih =>
    show e ∈ insertSorted pos f (sortEvents pos l)
    rcases List.mem_cons.mp h with rfl | h'
    · exact mem_insertSelf pos e _
    · exact mem_insertSorted (ih h')

theorem mem_sortEvents_inv {pos : EmitEvent charT → Nat} {e : EmitEvent charT} {l : List (EmitEvent charT)} (h : e ∈ sortEvents pos l) : e ∈ l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons f l ih =>
    rw [show sortEvents pos (f :: l) = insertSorted pos f (sortEvents pos l) from rfl] at h
    rcases mem_insertSorted_inv h with rfl | h'
    · simp
    · simp [ih h']

/-- Every member of a list splits it into a prefix, the member and a suffix. -/
theorem mem_split {α : Type} {e : α} : ∀ {l : List α}, e ∈ l → ∃ l₁ l₂, l = l₁ ++ e :: l₂ := by
  intro l h
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons f l ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨[], l, rfl⟩
    · obtain ⟨l₁, l₂, hl⟩ := ih h'
      exact ⟨f :: l₁, l₂, by simp [hl]⟩

theorem flatMap_split {α : Type} (c : α → List charT) {l l₁ : List α} {e : α} {l₂ : List α}
    (hl : l = l₁ ++ e :: l₂) : l.flatMap c = l₁.flatMap c ++ c e ++ l₂.flatMap c := by
  subst hl
  induction l₁ with
  | nil => simp
  | cons f l₁ ih => simp [ih]

/-- The characters transferred to buffer `b`, in total order. -/
def outputOf {charT : Type} {hb : HappensBefore charT} {es : List (EmitEvent charT)}
    (S : Serialization hb es) (b : StreamBufId) : List charT :=
  (sortEvents S.pos (es.filter fun e => e.buf == b)).flatMap (·.content)

/-- The list of transfers to `b` underlying `outputOf` is sorted by position
and contains every transfer to `b`. -/
theorem outputOf_sorted_complete {charT : Type} {hb : HappensBefore charT} {es : List (EmitEvent charT)}
    (S : Serialization hb es) (b : StreamBufId) :
    SortedByPos S.pos (sortEvents S.pos (es.filter fun e => e.buf == b)) ∧
    (sortEvents S.pos (es.filter fun e => e.buf == b)).length = (es.filter fun e => e.buf == b).length ∧
    ∀ e ∈ es.filter fun e => e.buf == b, e ∈ sortEvents S.pos (es.filter fun e => e.buf == b) :=
  ⟨SortedByPos.sort _ _, length_sortEvents _ _, fun _ h => mem_sortEvents h⟩

/-- [syncstream.syncbuf.members]/1: each `emit()` call to `b` appears in the
output of `b` as one contiguous sequence of characters; the output is the
output of the calls before it, then its characters, then the output of the
calls after it in the total order. -/
theorem outputOf_contiguous {charT : Type} {hb : HappensBefore charT} {es : List (EmitEvent charT)}
    (S : Serialization hb es) (b : StreamBufId) (e : EmitEvent charT) (he : e ∈ es.filter fun e => e.buf == b) :
    ∃ l₁ l₂, sortEvents S.pos (es.filter fun e => e.buf == b) = l₁ ++ e :: l₂ ∧
      outputOf S b = (l₁.flatMap (·.content)) ++ e.content ++ (l₂.flatMap (·.content)) := by
  have hmem : e ∈ sortEvents S.pos (es.filter fun e => e.buf == b) := mem_sortEvents he
  obtain ⟨l₁, l₂, hl⟩ := mem_split hmem
  exact ⟨l₁, l₂, hl, flatMap_split _ hl⟩

/-- Atomicity ([syncstream.syncbuf.overview]/2): the output of a buffer is
the concatenation of the whole transfers in the total order; every transfer
in it is a call made to that buffer. -/
theorem outputOf_is_concatenation {charT : Type} {hb : HappensBefore charT} {es : List (EmitEvent charT)}
    (S : Serialization hb es) (b : StreamBufId) :
    ∃ l, (∀ e ∈ l, e ∈ es ∧ e.buf = b) ∧ outputOf S b = l.flatMap (·.content) ∧ SortedByPos S.pos l := by
  refine ⟨sortEvents S.pos (es.filter fun e => e.buf == b), fun e h => ?_, rfl, SortedByPos.sort _ _⟩
  have h' := List.mem_filter.mp (mem_sortEvents_inv h)
  exact ⟨h'.1, by simpa using h'.2⟩

end CppStd.Iostreams.Part08

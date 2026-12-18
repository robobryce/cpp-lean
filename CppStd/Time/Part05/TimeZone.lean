import CppStd.Time.Part05.Info

/-!
# [time.zone.timezone] Class `time_zone`

A `time_zone` represents all time zone transitions for a geographic area
([time.zone.overview]/1). The abstract state used here is the list of
transitions: for each maximal interval `[begin, end)` of `sys_time`s during
which the offset and abbreviation are constant, one `sys_info`. The list is
ordered by `begin` and tiles the time line without gaps (`Tiles`); as in the
IANA database, the first interval is unbounded below and the last is
unbounded above. The classification of a `local_time` (`local_info`) and the
conversions `to_sys` / `to_local` are computed from that list, and the
properties the draft states (uniqueness of `get_info(sys_time)`, the
structure of `local_info`, round trips, the equality of the two results for a
nonexistent time) are proved from the tiling property.
-/

namespace CppStd.Time.Part05

/-! ## [time.zone.overview] Overview -/

/-- [time.zone.overview]/1 synopsis: a `time_zone` is its name and its
transitions. Construction is unspecified ([time.zone.overview]/1) and
performed as part of database initialization. -/
structure TimeZone where
  /-- `name()`. -/
  name : String
  /-- The transitions, oldest first; see `TimeZone.Tiles`. -/
  segments : List SysInfo
  deriving Repr, DecidableEq, Inhabited

/-- The exceptions `to_sys` can throw ([time.zone.exception]). -/
inductive ZoneError where
  /-- `ambiguous_local_time(tp, i)`. -/
  | ambiguous (tp : Int) (info : LocalInfo)
  /-- `nonexistent_local_time(tp, i)`. -/
  | nonexistent (tp : Int) (info : LocalInfo)
  deriving Repr, DecidableEq

/-- `choose` ([time.zone.members]). -/
inductive Choose where
  | earliest | latest
  deriving Repr, DecidableEq, Inhabited

/-! ## Transitions tile the time line -/

inductive Tiles : List SysInfo → Int → Prop where
  | nil (b : Int) : Tiles [] b
  | cons (i : SysInfo) (l : List SysInfo) (b : Int) : i.begin = b → i.begin < i.«end» →
      Tiles l i.«end» → Tiles (i :: l) b

namespace Tiles

theorem head_begin {k : SysInfo} {l : List SysInfo} {b : Int} (h : Tiles (k :: l) b) : k.begin = b := by
  cases h with | cons _ _ _ e _ _ => exact e
theorem tiles_tail {k : SysInfo} {l : List SysInfo} {b : Int} (h : Tiles (k :: l) b) : Tiles l k.«end» := by
  cases h with | cons _ _ _ _ _ t => exact t
theorem head_lt {k : SysInfo} {l : List SysInfo} {b : Int} (h : Tiles (k :: l) b) : k.begin < k.«end» := by
  cases h with | cons _ _ _ _ lt _ => exact lt

theorem begin_le : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {i}, i ∈ l → b ≤ i.begin
  | [], _, h, _, hi => by cases h; cases hi
  | k :: l, b, h, j, hj => by
    rcases List.mem_cons.mp hj with h' | h'
    · rw [h']; exact Int.le_of_eq (head_begin h).symm
    · exact Int.le_trans (Int.le_of_lt ((head_begin h) ▸ head_lt h)) (begin_le (tiles_tail h) h')

theorem before_end_le : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {i j}, i ∈ l → j ∈ l →
    i.begin < j.begin → i.«end» ≤ j.begin
  | [], _, h, _, _, hi, _, _ => by cases h; cases hi
  | k :: l, b, h, i, j, hi, hj, hlt => by
    rcases List.mem_cons.mp hi with hi | hi
    · rw [hi] at hlt ⊢
      rcases List.mem_cons.mp hj with hj | hj
      · rw [hj] at hlt; exact absurd hlt (Int.lt_irrefl _)
      · exact Int.le_trans (Int.le_refl k.«end») (begin_le (tiles_tail h) hj)
    · rcases List.mem_cons.mp hj with hj | hj
      · rw [hj] at hlt
        exact absurd hlt (Int.not_lt_of_ge (Int.le_trans (Int.le_of_lt ((head_begin h) ▸ head_lt h))
          (begin_le (tiles_tail h) hi)))
      · exact before_end_le (tiles_tail h) hi hj hlt

theorem ne_head_begin_ge {k : SysInfo} {l : List SysInfo} {b : Int} (h : Tiles (k :: l) b) {i}
    (hi : i ∈ k :: l) (hne : i ≠ k) : k.«end» ≤ i.begin := by
  rcases List.mem_cons.mp hi with h' | h'
  · exact absurd h' hne
  · exact begin_le (tiles_tail h) h'

/-- [time.zone.members]/1: `IsLast l i` holds when `i` has the latest
`end` of the segments of `l` (the database has no end). -/
def IsLast (l : List SysInfo) (i : SysInfo) : Prop := ∀ j ∈ l, j.«end» ≤ i.«end»

theorem getLast_cons (k : SysInfo) (l : List SysInfo) (i : SysInfo) :
    (k :: l).getLast? = some i ↔ (l = [] ∧ i = k) ∨ (l ≠ [] ∧ l.getLast? = some i) := by
  cases l with
  | nil => simp [eq_comm]
  | cons m l' => simp

theorem head_cons (k : SysInfo) (l : List SysInfo) : (k :: l).head? = some k := rfl

theorem head_lt' : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {i}, i ∈ l → i.begin < i.«end»
  | [], _, h, _, hi => by cases h; cases hi
  | k :: l, b, h, i, hi => by
    rcases List.mem_cons.mp hi with e | m
    · rw [e]; exact head_lt h
    · exact head_lt' (tiles_tail h) m

theorem eq_of_begin_eq : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {i j}, i ∈ l → j ∈ l →
    i.begin = j.begin → i = j
  | [], _, h, _, _, _, hi, _ => by cases h; cases hi
  | k :: l, b, h, i, j, hi, hj, he => by
    rcases List.mem_cons.mp hi with e | m
    · rcases List.mem_cons.mp hj with e' | m'
      · rw [e, e']
      · have hlt : k.begin < j.begin := Int.lt_of_lt_of_le (head_lt h) (begin_le (tiles_tail h) m')
        rw [e] at he
        exact absurd he (fun h' => Int.not_le_of_gt hlt (by rw [h']; exact Int.le_refl _))
    · rcases List.mem_cons.mp hj with e' | m'
      · have hlt : k.begin < i.begin := Int.lt_of_lt_of_le (head_lt h) (begin_le (tiles_tail h) m)
        rw [e'] at he
        exact absurd he.symm (fun h' => Int.not_le_of_gt hlt (by rw [h']; exact Int.le_refl _))
      · exact eq_of_begin_eq (tiles_tail h) m m' he

theorem end_le_of_begin_le : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {i j}, i ∈ l → j ∈ l →
    i.begin ≤ j.begin → i.«end» ≤ j.«end»
  | [], _, h, _, _, _, hi, _ => by cases h; cases hi
  | k :: l, b, h, i, j, hi, hj, hle => by
    rcases Int.lt_or_eq_of_le hle with hlt | he
    · exact Int.le_trans (before_end_le h hi hj hlt) (Int.le_of_lt (head_lt' h hj))
    · cases eq_of_begin_eq h hi hj he
      exact Int.le_refl _

theorem getLast_begin_le : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {i}, l.getLast? = some i →
    ∀ j ∈ l, j.begin ≤ i.begin
  | [], _, h, i, hi, _, _ => by cases h; simp at hi
  | k :: l, b, h, i, hi, j, hj => by
    rcases (getLast_cons k l i).mp hi with ⟨he, hk⟩ | ⟨hne, hl⟩
    · rw [he] at hj
      rcases List.mem_cons.mp hj with e | m
      · rw [e, hk]; exact Int.le_refl _
      · cases m
    · rcases List.mem_cons.mp hj with hj | hj
      · cases hj
        have hmem : i ∈ l := List.mem_of_getLast? hl
        exact Int.le_of_lt (Int.lt_of_lt_of_le (head_lt h) (begin_le (tiles_tail h) hmem))
      · exact getLast_begin_le (tiles_tail h) hl j hj

theorem getLast_isLast {l : List SysInfo} {b : Int} (h : Tiles l b) {i} (hi : l.getLast? = some i) :
    IsLast l i := fun j hj =>
      end_le_of_begin_le (i := j) (j := i) h hj (List.mem_of_getLast? hi) (getLast_begin_le h hi j hj)

end Tiles

open Tiles

def findSysInfo : List SysInfo → Int → Option SysInfo
  | [], _ => none
  | [i], _ => some i
  | i :: j :: l, st => if st < i.«end» then some i else findSysInfo (j :: l) st

theorem findSysInfo_of_contains : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {st : Int} {i : SysInfo},
    i ∈ l → (l.head? = some i ∨ i.begin ≤ st) → (st < i.«end» ∨ IsLast l i) →
    findSysInfo l st = some i
  | [], _, h, _, _, hi, _, _ => by cases h; cases hi
  | [k], _, _, st, i, hi, _, hst => by
    rcases List.mem_cons.mp hi with h' | h'
    · rw [h'] at hst ⊢
      rcases hst with h | h
      · simp [findSysInfo]
      · exact rfl
    · cases h'
  | k :: j :: l, b, h, st, i, hi, hlow, hst => by
    have hke : k.«end» < j.«end» := by rw [← head_begin (tiles_tail h)]; exact head_lt (tiles_tail h)
    rcases List.mem_cons.mp hi with h' | h'
    · rw [h'] at hst
      have hst' : st < k.«end» := hst.resolve_right (fun hl =>
        absurd (hl j (List.mem_cons_of_mem _ List.mem_cons_self)) (Int.not_le_of_gt hke))
      rw [findSysInfo, ite_eq_left hst', h']
    · have hke' : k.«end» ≤ i.begin := begin_le (tiles_tail h) h'
      have hne : i ≠ k := by
        intro e; rw [e] at hke'; exact absurd hke' (Int.not_le_of_gt (head_lt h))
      have hib : i.begin ≤ st := hlow.resolve_left (fun hh => hne (Option.some.inj hh).symm)
      have hst' : k.«end» ≤ st := Int.le_trans hke' hib
      rw [findSysInfo, ite_eq_right (Int.not_lt_of_ge hst')]
      have hlast : st < i.«end» ∨ IsLast (k :: j :: l) i → st < i.«end» ∨ IsLast (j :: l) i :=
        Or.imp id (fun hl m hm => hl m (List.mem_cons_of_mem _ hm))
      rcases List.mem_cons.mp h' with h'' | h''
      · exact findSysInfo_of_contains (tiles_tail h) (List.mem_cons.mpr (Or.inl h''))
          (Or.inl ((head_cons j l).trans (congrArg some h''.symm))) (hlast hst)
      · exact findSysInfo_of_contains (tiles_tail h) (List.mem_cons_of_mem _ h'') (Or.inr hib) (hlast hst)

theorem findSysInfo_before_begin : ∀ {l : List SysInfo} {b : Int}, Tiles l b → st < b →
    findSysInfo l st = l.head?
  | [], _, _, _ => rfl
  | [k], _, _, _ => rfl
  | k :: j :: l, b, h, hlt => by
    simp [findSysInfo, Int.lt_of_lt_of_le hlt (Int.le_of_lt ((head_begin h) ▸ head_lt h))]

/-- [time.zone.members]/2: if a segment contains `st` the result is that
segment; the result is never `none` for a non-empty zone whose database
has started, and the resulting segment either contains `st` or is the last
segment (the database has no end). -/
theorem findSysInfo_exists : ∀ {l : List SysInfo} {b : Int}, Tiles l b → l ≠ [] → b ≤ st →
    ∃ i, findSysInfo l st = some i ∧ i ∈ l ∧ i.begin ≤ st ∧ (st < i.«end» ∨ IsLast l i)
  | [], _, _, hne, _ => absurd rfl hne
  | [k], b, h, _, hst =>
      ⟨k, rfl, List.mem_cons_self, Int.le_trans (Int.le_of_eq (head_begin h)) hst, Or.inr (fun j hj => by
        rw [← List.mem_singleton.mp hj]; exact Int.le_refl _)⟩
  | k :: j :: l, b, h, _, hst => by
    have hke : k.«end» < j.«end» := by rw [← head_begin (tiles_tail h)]; exact head_lt (tiles_tail h)
    by_cases hlt : st < k.«end»
    · exact ⟨k, by rw [findSysInfo]; exact ite_eq_left hlt, List.mem_cons_self,
        Int.le_trans (Int.le_of_eq (head_begin h)) hst, Or.inl hlt⟩
    · obtain ⟨i, hi, himem, hlow, hlast⟩ :=
        findSysInfo_exists (tiles_tail h) (List.cons_ne_nil _ _) (Int.not_lt.mp hlt)
      refine ⟨i, by rw [findSysInfo]; exact ite_eq_right hlt ▸ hi, List.mem_cons_of_mem _ himem, hlow, ?_⟩
      rcases hlast with hup | hlast
      · exact Or.inl hup
      · refine Or.inr (fun m hm => ?_)
        rcases List.mem_cons.mp hm with hm | hm'
        · cases hm
          exact end_le_of_begin_le h (List.mem_cons_self) (List.mem_cons_of_mem _ himem)
            (Int.le_of_lt (Int.lt_of_lt_of_le (head_lt h) (begin_le (tiles_tail h) himem)))
        · exact hlast m hm'

/-- `candidatesFrom first l tp`: the segments of `l` whose local interval
contains `tp`, in order. The first segment (`first`) is unbounded below and
the last segment is unbounded above, mirroring `findSysInfo`: the database
starts at the first transition and has no end. -/
def candidatesFrom (first : Bool) : List SysInfo → Int → List SysInfo
  | [], _ => []
  | i :: l, tp =>
    (if (first || i.begin + i.offset ≤ tp) && (l == [] || tp < i.«end» + i.offset) then [i] else []) ++
      candidatesFrom false l tp

/-- [time.zone.members]/3: the segments whose local interval contains `tp`
(`tp - offset ∈ [begin, end)`). -/
def localCandidates (l : List SysInfo) (tp : Int) : List SysInfo := candidatesFrom true l tp

/-- Every candidate is a segment of the zone, ends after `tp` in local time
(or is the last segment), and starts at or before `tp` in local time (or is
the first segment). -/
theorem candidatesFrom_mem : ∀ (l : List SysInfo) (first : Bool) (tp : Int) (i : SysInfo),
    i ∈ candidatesFrom first l tp → i ∈ l ∧
      (tp < i.«end» + i.offset ∨ l.getLast? = some i) ∧
      (i.begin + i.offset ≤ tp ∨ first = true ∧ l.head? = some i) := by
  intro l first
  induction l generalizing first with
  | nil => intro tp i h; simp [candidatesFrom] at h
  | cons k l ih =>
    intro tp i h
    rw [candidatesFrom, List.mem_append] at h
    have tail : i ∈ candidatesFrom false l tp → i ∈ k :: l ∧
        (tp < i.«end» + i.offset ∨ (k :: l).getLast? = some i) ∧
        (i.begin + i.offset ≤ tp ∨ first = true ∧ (k :: l).head? = some i) := by
      intro ht
      obtain ⟨himem, hup, hlow⟩ := ih false tp i ht
      have hne : l ≠ [] := by intro e; rw [e] at himem; simp at himem
      have hup' : tp < i.«end» + i.offset ∨ (k :: l).getLast? = some i := by
        rcases hup with h | h
        · exact Or.inl h
        · exact Or.inr ((getLast_cons k l i).mpr (Or.inr ⟨hne, h⟩))
      have hlow' : i.begin + i.offset ≤ tp ∨ first = true ∧ (k :: l).head? = some i :=
        hlow.elim (fun hb => Or.inl hb) (fun hf => absurd hf.1 (by simp))
      exact ⟨List.mem_cons.mpr (Or.inr himem), hup', hlow'⟩
    split at h
    · next hc =>
      obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hc
      rcases h with h | h
      · rw [List.mem_singleton] at h
        have hup : tp < k.«end» + k.offset ∨ (k :: l).getLast? = some k := by
          rcases Bool.or_eq_true_iff.mp hB with he | hb
          · cases l with
            | nil => rw [getLast_cons]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            | cons m l' => simp at he
          · exact Or.inl (decide_eq_true_iff.mp hb)
        have hlow : k.begin + k.offset ≤ tp ∨ first = true ∧ (k :: l).head? = some k := by
          rw [head_cons]
          rcases Bool.or_eq_true_iff.mp hA with hf | hb
          · exact Or.inr ⟨hf, rfl⟩
          · exact Or.inl (decide_eq_true_iff.mp hb)
        rw [h]
        exact ⟨List.mem_cons_self, hup, hlow⟩
      · exact tail h
    · next _ =>
      rcases h with h | h
      · simp at h
      · exact tail h

/-- Members of `localCandidates` are segments that govern `tp`. -/
theorem localCandidates_mem (l : List SysInfo) (tp : Int) {i : SysInfo}
    (hi : i ∈ localCandidates l tp) : i ∈ l ∧ (tp < i.«end» + i.offset ∨ l.getLast? = some i) ∧
      (i.begin + i.offset ≤ tp ∨ l.head? = some i) := by
  obtain ⟨h1, h2, h3⟩ := candidatesFrom_mem l true tp i hi
  exact ⟨h1, h2, h3.elim (fun hb => Or.inl hb) (fun hf => Or.inr hf.2)⟩

theorem localCandidates_cons (i j : SysInfo) (l : List SysInfo) (tp : Int) :
    localCandidates (i :: j :: l) tp =
      (if tp < i.«end» + i.offset then [i] else []) ++ candidatesFrom false (j :: l) tp := by
  simp [localCandidates, candidatesFrom]

theorem localCandidates_cons_last (i : SysInfo) (tp : Int) :
    localCandidates [i] tp = [i] := by simp [localCandidates, candidatesFrom]

/-- The segment at index `k`, if any. -/
def nth : List SysInfo → Nat → Option SysInfo
  | [], _ => none
  | i :: _, 0 => some i
  | _ :: l, k + 1 => nth l k

/-- The index `k` of the pair of adjacent segments `l[k]`, `l[k+1]` between
which `tp` lies (a nonexistent local time), if any. -/
def gapIndex : List SysInfo → Int → Option Nat
  | [], _ => none
  | [_], _ => none
  | i :: j :: l, tp =>
    if i.«end» + i.offset ≤ tp ∧ tp < j.begin + j.offset then some 0
    else (gapIndex (j :: l) tp).map (· + 1)

/-- [time.zone.info.local]/1: `get_info(tp)` is computed from the
candidates: one segment gives a unique result, two give `ambiguous`, and
none give `nonexistent` with the surrounding segments. -/
def localInfo : List SysInfo → Int → LocalInfo
  | l, tp =>
    match localCandidates l tp with
    | [i] => LocalInfo.ofUnique i
    | [i, j] => LocalInfo.ofAmbiguous i j
    | _ =>
      match gapIndex l tp with
      | some k =>
        match nth l k, nth l (k + 1) with
        | some a, some b => LocalInfo.ofNonexistent a b
        | _, _ => LocalInfo.ofNonexistent default default
      | none => LocalInfo.ofNonexistent default default

/-- Two candidates are listed in transition order. -/
theorem localCandidates_pair_order : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ (first : Bool) (tp : Int)
    (i j : SysInfo), candidatesFrom first l tp = [i, j] → i.begin < j.begin := by
  intro l b h
  match l, h with
  | [], _ => intro first tp i j hc; simp [candidatesFrom] at hc
  | [k], _ =>
    intro first tp i j hc
    rw [candidatesFrom] at hc
    split at hc <;> simp_all [candidatesFrom, List.cons.injEq]
  | k :: m :: l, h =>
    intro first tp i j hc
    rw [candidatesFrom] at hc
    split at hc
    · next hcond =>
      rw [List.singleton_append, List.cons.injEq] at hc
      obtain ⟨rfl, hc⟩ := hc
      obtain ⟨hjmem, -, -⟩ := candidatesFrom_mem _ false tp j (by rw [hc]; exact List.mem_cons_self)
      have hlt : k.begin < j.begin := Int.lt_of_lt_of_le (head_lt h) (begin_le (tiles_tail h) hjmem)
      have hne : j ≠ k := by intro e; rw [e] at hlt; exact absurd hlt (Int.lt_irrefl _)
      exact hlt
    · next _ =>
      rw [List.nil_append] at hc
      exact localCandidates_pair_order (tiles_tail h) false tp i j hc

/-- The segment governing `st` is a candidate for the local time of `st`. -/
theorem candidate_of_findSysInfo : ∀ {l : List SysInfo} (first : Bool), (∃ b, Tiles l b) →
    ∀ {st : Int} {i : SysInfo}, findSysInfo l st = some i →
    (first = true ∨ ∃ h', l.head? = some h' ∧ h'.begin ≤ st) →
    i ∈ candidatesFrom first l (st + i.offset)
  | [], _, _, _, _, _, _ => by simp [findSysInfo] at *
  | [k], first, hb, st, i, hi, hfirst => by
    obtain rfl := Option.some.inj hi
    obtain ⟨b, h⟩ := hb
    have hA : (first || decide (k.begin + k.offset ≤ st + k.offset)) = true := by
      cases first with
      | true => simp
      | false =>
        obtain ⟨h', hh, hb⟩ := hfirst.resolve_left (fun e => absurd e (by simp))
        have hk : h' = k := by simpa using hh.symm
        rw [hk] at hb
        simp only [Bool.false_or, decide_eq_true_eq]
        exact Int.add_le_add_right hb k.offset
    have hB : (([] : List SysInfo) == [] || decide (st + k.offset < k.«end» + k.offset)) = true := by
      simp
    rw [candidatesFrom, hA, hB]
    simp [candidatesFrom]
  | k :: j :: l, first, hb, st, i, hi, hfirst => by
    obtain ⟨b, h⟩ := hb
    rw [findSysInfo] at hi
    split at hi
    · next hlt =>
      obtain rfl := Option.some.inj hi
      have h1 : (first || decide (k.begin + k.offset ≤ st + k.offset)) = true := by
        cases first with
        | true => simp
        | false =>
          obtain ⟨h', hh, hb⟩ := hfirst.resolve_left (fun e => absurd e (by simp))
          have hk : h' = k := by simpa using hh.symm
          rw [hk] at hb
          simp only [Bool.false_or, decide_eq_true_eq]
          exact Int.add_le_add_right hb k.offset
      have h2 : ((j :: l) == [] || decide (st + k.offset < k.«end» + k.offset)) = true := by
        simp [Int.add_lt_add_right hlt k.offset]
      rw [candidatesFrom, h1, h2]
      simp only [Bool.true_and, ite_true, List.singleton_append, List.mem_cons, true_or]
    · next hge =>
      have hst : k.«end» ≤ st := Int.not_lt.mp hge
      exact List.mem_append.mpr (Or.inr (candidate_of_findSysInfo false ⟨_, tiles_tail h⟩ hi
        (Or.inr ⟨j, rfl, Int.le_trans (Int.le_of_eq (head_begin (tiles_tail h))) hst⟩)))

/-- A list of length at most two is empty, a singleton or a pair. -/
theorem length_le_two_cases {α : Type} (l : List α) (h : l.length ≤ 2) :
    l = [] ∨ (∃ i, l = [i]) ∨ (∃ i j, l = [i, j]) := by
  match l with
  | [] => exact Or.inl rfl
  | [i] => exact Or.inr (Or.inl ⟨i, rfl⟩)
  | [i, j] => exact Or.inr (Or.inr ⟨i, j, rfl⟩)
  | i :: j :: k :: l' =>
    exfalso
    simp [List.length_cons] at h

/-- The pair of adjacent segments `l[k]`, `l[k+1]` between which `tp` lies. -/
def GapAt (l : List SysInfo) (tp : Int) (k : Nat) : Prop :=
  ∃ i j, nth l k = some i ∧ nth l (k + 1) = some j ∧
    i.«end» + i.offset ≤ tp ∧ tp < j.begin + j.offset

theorem nth_tail (i : SysInfo) (l : List SysInfo) (k : Nat) : nth (i :: l) (k + 1) = nth l k := rfl

theorem gapIndex_sound : ∀ {l : List SysInfo} {tp : Int} {k}, gapIndex l tp = some k → GapAt l tp k
  | [], _, _, _ => by simp [gapIndex] at *
  | [_], _, _, _ => by simp [gapIndex] at *
  | [i, j], tp, k, h => by
    rw [gapIndex] at h
    split at h
    · next hcond =>
      obtain rfl := Option.some.inj h
      exact ⟨i, j, rfl, rfl, hcond.1, hcond.2⟩
    · rw [gapIndex] at h
      simp at h
  | i :: j :: l, tp, k, h => by
    rw [gapIndex] at h
    split at h
    · next hcond =>
      obtain rfl := Option.some.inj h
      exact ⟨i, j, rfl, rfl, hcond.1, hcond.2⟩
    · next _ =>
      obtain ⟨k', hk', hk⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a, b, ha, hb, h1, h2⟩ := gapIndex_sound hk'
      obtain rfl := hk
      exact ⟨a, b, ha, hb, h1, h2⟩

/-- The head segment of `l` has ended (in local time) at or before `tp`. -/
def headEnded (l : List SysInfo) (tp : Int) : Prop :=
  ∃ hd, l.head? = some hd ∧ hd.«end» + hd.offset ≤ tp

/-- If no segment governs `tp` in a non-empty tiling, `tp` lies in the gap
between two adjacent segments, provided the zone's head is unbounded below
(`first = true`, the whole zone) or has already ended at `tp`. -/
theorem gapIndex_exists : ∀ {l : List SysInfo} {b : Int}, Tiles l b → l ≠ [] → ∀ (first : Bool) (tp : Int),
    candidatesFrom first l tp = [] → (first = true ∨ headEnded l tp) → ∃ k, gapIndex l tp = some k
  | [], _, _, hne, _, _, _, _ => absurd rfl hne
  | [k], b, h, _, first, tp, hc, hH => by
    rw [candidatesFrom] at hc
    split at hc
    · rw [List.singleton_append] at hc; exact absurd hc (List.cons_ne_nil _ _)
    · next hcnd =>
      cases first with
      | true => exact absurd (Bool.and_eq_true_iff.mpr ⟨by simp, by simp⟩) hcnd
      | false =>
        obtain ⟨p, hp, hpe⟩ := hH.resolve_left (fun e => absurd e (by simp))
        have hpk : p = k := by simpa using hp.symm
        rw [hpk] at hpe
        have hlo : ¬ (k.begin + k.offset ≤ tp) := fun hlo =>
          hcnd (Bool.and_eq_true_iff.mpr ⟨by simp [hlo], by simp⟩)
        have hlt : tp < k.begin + k.offset := Int.not_le.mp hlo
        have hlt2 : k.«end» + k.offset < k.begin + k.offset := Int.lt_of_le_of_lt hpe hlt
        exact absurd (Int.lt_trans (Int.add_lt_add_right (head_lt h) k.offset) hlt2) (Int.lt_irrefl _)
  | i :: j :: l, b, h, _, first, tp, hc, hH => by
    rw [candidatesFrom] at hc
    split at hc
    · rw [List.singleton_append] at hc; exact absurd hc (List.cons_ne_nil _ _)
    · next hcnd =>
      have hend : i.«end» + i.offset ≤ tp := by
        by_cases hup : tp < i.«end» + i.offset
        · have h1 : ¬ ((first || decide (i.begin + i.offset ≤ tp)) = true) :=
            fun hf => hcnd (Bool.and_eq_true_iff.mpr ⟨hf, by simp [hup]⟩)
          obtain ⟨hf, hlo⟩ := by simpa using h1
          rw [hf] at hH
          obtain ⟨p, hp, hpe⟩ := hH.resolve_left (fun e => absurd e (by simp))
          have hpi : p = i := by simpa using hp.symm
          rw [hpi] at hpe
          have hlt : tp < i.begin + i.offset := hlo
          have hlt2 : i.«end» + i.offset < i.begin + i.offset := Int.lt_of_le_of_lt hpe hlt
          exact absurd (Int.lt_trans (Int.add_lt_add_right (head_lt h) i.offset) hlt2) (Int.lt_irrefl _)
        · exact Int.not_lt.mp hup
      by_cases hgap : tp < j.begin + j.offset
      · rw [gapIndex, ite_eq_left ⟨hend, hgap⟩]
        exact ⟨0, rfl⟩
      · have hlo : j.begin + j.offset ≤ tp := Int.not_lt.mp hgap
        have hc1 : candidatesFrom false (j :: l) tp = [] := hc
        rw [candidatesFrom] at hc
        split at hc
        · rw [List.singleton_append] at hc; exact absurd hc (List.cons_ne_nil _ _)
        · next hcnd' =>
          have hup : ¬ (tp < j.«end» + j.offset) := fun hup =>
            hcnd' (Bool.and_eq_true_iff.mpr ⟨by simp [hlo], by simp [hup]⟩)
          obtain ⟨k', hk'⟩ := gapIndex_exists (tiles_tail h) (List.cons_ne_nil _ _) false tp hc1
            (Or.inr ⟨j, rfl, Int.not_lt.mp hup⟩)
          rw [gapIndex, ite_eq_right (fun hgap' => hgap hgap'.2)]
          exact ⟨k' + 1, by rw [hk']; rfl⟩

theorem nth_adjacent : ∀ {l : List SysInfo} {b : Int}, Tiles l b → ∀ {k i j}, nth l k = some i →
    nth l (k + 1) = some j → j.begin = i.«end»
  | [], _, _, _, _, _, _, _ => by simp [nth] at *
  | k :: l, b, h, 0, i, j, hi, hj => by
    obtain rfl := Option.some.inj hi
    match l with
    | [] => simp [nth] at hj
    | m :: l' =>
      rw [nth] at hj
      obtain rfl := Option.some.inj hj
      exact head_begin (tiles_tail h)
  | k :: l, b, h, n + 1, i, j, hi, hj => by
    rw [nth_tail] at hi hj
    exact nth_adjacent (tiles_tail h) hi hj

namespace TimeZone

/-- The well-formedness invariant of a constructed `time_zone` ([time.zone.db]/2):
the transitions tile the time line starting at some `begin`, there is at
least one, and every local time has at most two governing segments (so
`get_info(local_time)` is one of `unique`, `nonexistent` or `ambiguous`,
[time.zone.info.local]/2). -/
structure WellFormed (tz : TimeZone) : Prop where
  /-- The transitions tile the time line. -/
  tiles : ∃ b, Tiles tz.segments b
  /-- At least one transition. -/
  nonempty : tz.segments ≠ []
  /-- At most two candidates for any local time. -/
  atMostTwo : ∀ tp : Int, (localCandidates tz.segments tp).length ≤ 2

/-! ### Specification of `get_info(local_time)`, `to_sys` and `to_local` -/

/-- [time.zone.members]/3: `get_info(tp)`. -/
def getLocalInfo (tz : TimeZone) (tp : LocalTime p) : LocalInfo :=
  localInfo tz.segments tp.floorSeconds

theorem localInfo_of_unique {l : List SysInfo} {tp : Int} {i : SysInfo}
    (h : localCandidates l tp = [i]) : localInfo l tp = LocalInfo.ofUnique i := by
  rw [localInfo, h]

theorem localInfo_of_ambiguous {l : List SysInfo} {tp : Int} {i j : SysInfo}
    (h : localCandidates l tp = [i, j]) : localInfo l tp = LocalInfo.ofAmbiguous i j := by
  rw [localInfo, h]

theorem localInfo_of_nonexistent {l : List SysInfo} {tp : Int} {k : Nat}
    (h : localCandidates l tp = []) (hk : gapIndex l tp = some k)
    (a b : SysInfo) (ha : nth l k = some a) (hb : nth l (k + 1) = some b) :
    localInfo l tp = LocalInfo.ofNonexistent a b := by
  rw [localInfo, h]
  simp only [hk, ha, hb]

/-- [time.zone.info.local]/2 under the well-formedness invariant: a unique
conversion yields `result == unique` with `first` the governing segment;
an ambiguous one yields `result == ambiguous` with `first` the segment that
ends just after `tp` and `second` the one that starts just before it; a
nonexistent one yields `result == nonexistent` with `first` the segment
that ends just prior to `tp` and `second` the adjacent one beginning just
after, so `first.end == second.begin`. -/
theorem localInfo_spec (tz : TimeZone) (h : WellFormed tz) (tp : Int) :
    ((∃ i, localCandidates tz.segments tp = [i] ∧ localInfo tz.segments tp = LocalInfo.ofUnique i ∧
        i ∈ tz.segments ∧ (tp < i.«end» + i.offset ∨ tz.segments.getLast? = some i) ∧
        (i.begin + i.offset ≤ tp ∨ tz.segments.head? = some i)) ∨
     (∃ i j, localCandidates tz.segments tp = [i, j] ∧
        localInfo tz.segments tp = LocalInfo.ofAmbiguous i j ∧
        i ∈ tz.segments ∧ j ∈ tz.segments ∧ i.begin < j.begin ∧
        (tp < i.«end» + i.offset ∨ tz.segments.getLast? = some i) ∧
        (j.begin + j.offset ≤ tp ∨ tz.segments.head? = some j)) ∨
     (localCandidates tz.segments tp = [] ∧ ∃ k i j, gapIndex tz.segments tp = some k ∧
        nth tz.segments k = some i ∧ nth tz.segments (k + 1) = some j ∧
        localInfo tz.segments tp = LocalInfo.ofNonexistent i j ∧
        i.«end» + i.offset ≤ tp ∧ tp < j.begin + j.offset ∧ j.begin = i.«end»)) ∧
    (localInfo tz.segments tp).validResult := by
  have h2 := h.atMostTwo tp
  obtain ⟨b, ht⟩ := h.tiles
  rcases length_le_two_cases _ h2 with hc | ⟨i, hc⟩ | ⟨i, j, hc⟩
  · obtain ⟨k, hk⟩ := gapIndex_exists ht h.nonempty true tp hc (Or.inl rfl)
    obtain ⟨a, c, ha, hb, h1, h2'⟩ := gapIndex_sound hk
    refine ⟨Or.inr (Or.inr ⟨hc, k, a, c, hk, ha, hb, localInfo_of_nonexistent hc hk a c ha hb, h1, h2',
      nth_adjacent ht ha hb⟩), (localInfo_of_nonexistent hc hk a c ha hb) ▸ LocalInfo.ofNonexistent_validResult a c⟩
  · obtain ⟨himem, hup, hlow⟩ := localCandidates_mem _ _ (by rw [hc]; exact List.mem_cons_self)
    exact ⟨Or.inl ⟨i, hc, localInfo_of_unique hc, himem, hup, hlow⟩,
      (localInfo_of_unique hc) ▸ LocalInfo.ofUnique_validResult i⟩
  · obtain ⟨himem, hup, hlow⟩ := localCandidates_mem _ _ (by rw [hc]; exact List.mem_cons_self)
    obtain ⟨hjmem, hjup, hjlow⟩ := localCandidates_mem _ _ (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hlt : i.begin < j.begin := localCandidates_pair_order ht true tp i j hc
    refine ⟨Or.inr (Or.inl ⟨i, j, hc, localInfo_of_ambiguous hc, himem, hjmem, hlt, hup, ?_⟩),
      (localInfo_of_ambiguous hc) ▸ LocalInfo.ofAmbiguous_validResult i j⟩
    exact hjlow

/-- The `sys_seconds` for which `tp` is the local time under the `i`-th
candidate: `tp - i.offset`. -/
def resolveUnique (tp : Int) (i : SysInfo) : Int := tp - i.offset

/-- [time.zone.members]/5 `to_sys(tp)`: the `sys_seconds` chosen without a
`choose` argument, or the `local_info` describing why none can be. -/
def toSysRaw (l : List SysInfo) (tp : Int) : Except LocalInfo Int :=
  let li := localInfo l tp
  if li.result = LocalResult.unique.toInt then .ok (resolveUnique tp li.first) else .error li

/-- [time.zone.members]/6 `to_sys(tp, z)`: the `sys_seconds` chosen by `z`.
For a nonexistent time both choices give the same `sys_time`, the end of
the gap's first segment ([time.zone.members]/6); for an ambiguous time
`earliest` picks `first` and `latest` picks `second`. -/
def toSysChooseRaw (l : List SysInfo) (tp : Int) (c : Choose) : Int :=
  let li := localInfo l tp
  if li.result = LocalResult.nonexistent.toInt then li.first.«end»
  else if li.result = LocalResult.ambiguous.toInt then
    (if c = Choose.earliest then resolveUnique tp li.first else resolveUnique tp li.second)
  else resolveUnique tp li.first

/-- `get_info(st).offset`, 0 if the zone has no segments. -/
def offsetAt (l : List SysInfo) (st : Int) : Int := (findSysInfo l st).map (·.offset) |>.getD 0

/-- [time.zone.members]/7 `to_local(tp)`: `tp + get_info(tp).offset`. -/
def toLocalRaw (l : List SysInfo) (st : Int) : Int := st + offsetAt l st

theorem toSysRaw_unique {l : List SysInfo} {tp : Int} {i : SysInfo}
    (h : localCandidates l tp = [i]) : toSysRaw l tp = .ok (tp - i.offset) := by
  rw [toSysRaw, localInfo_of_unique h]
  simp [resolveUnique, LocalInfo.ofUnique, LocalResult.toInt, LocalInfo.uniqueValue]

theorem toSysRaw_nonexistent {l : List SysInfo} {tp : Int} {k : Nat} {a b : SysInfo}
    (h : localCandidates l tp = []) (hk : gapIndex l tp = some k) (ha : nth l k = some a)
    (hb : nth l (k + 1) = some b) : toSysRaw l tp = .error (LocalInfo.ofNonexistent a b) := by
  rw [toSysRaw, localInfo_of_nonexistent h hk a b ha hb]
  simp [LocalInfo.ofNonexistent, LocalResult.toInt, LocalInfo.nonexistentValue]

theorem toSysRaw_ambiguous {l : List SysInfo} {tp : Int} {i j : SysInfo}
    (h : localCandidates l tp = [i, j]) : toSysRaw l tp = .error (LocalInfo.ofAmbiguous i j) := by
  rw [toSysRaw, localInfo_of_ambiguous h]
  simp [LocalInfo.ofAmbiguous, LocalResult.toInt, LocalInfo.ambiguousValue]

theorem toSysChooseRaw_unique {l : List SysInfo} {tp : Int} {i : SysInfo} (c : Choose)
    (h : localCandidates l tp = [i]) : toSysChooseRaw l tp c = tp - i.offset := by
  rw [toSysChooseRaw, localInfo_of_unique h]
  cases c <;> simp [resolveUnique, LocalInfo.ofUnique, LocalResult.toInt, LocalInfo.uniqueValue]

theorem toSysChooseRaw_ambiguous {l : List SysInfo} {tp : Int} {i j : SysInfo}
    (h : localCandidates l tp = [i, j]) :
    toSysChooseRaw l tp Choose.earliest = tp - i.offset ∧
      toSysChooseRaw l tp Choose.latest = tp - j.offset := by
  simp only [toSysChooseRaw, localInfo_of_ambiguous h]
  refine ⟨?_, ?_⟩ <;> simp [resolveUnique, LocalInfo.ofAmbiguous, LocalResult.toInt, LocalInfo.ambiguousValue]

theorem toSysChooseRaw_nonexistent {l : List SysInfo} {tp : Int} {k : Nat} {a b : SysInfo}
    (h : localCandidates l tp = []) (hk : gapIndex l tp = some k) (ha : nth l k = some a)
    (hb : nth l (k + 1) = some b) (c c' : Choose) :
    toSysChooseRaw l tp c = a.«end» ∧ toSysChooseRaw l tp c = toSysChooseRaw l tp c' := by
  simp only [toSysChooseRaw, localInfo_of_nonexistent h hk a b ha hb]
  refine ⟨?_, ?_⟩ <;> simp [LocalInfo.ofNonexistent, LocalResult.toInt, LocalInfo.nonexistentValue]

/-- The `sys_time` of a candidate is governed by that segment, so `to_local`
maps it back to `tp` ([time.zone.members]/7 with /5, /6). -/
theorem toLocalRaw_of_candidate {l : List SysInfo} {b : Int} (h : Tiles l b) {tp : Int}
    {i : SysInfo} (hi : i ∈ l) (hup : tp < i.«end» + i.offset ∨ l.getLast? = some i)
    (hlow : l.head? = some i ∨ i.begin + i.offset ≤ tp) :
    toLocalRaw l (tp - i.offset) = tp := by
  have hfind : findSysInfo l (tp - i.offset) = some i := by
    refine findSysInfo_of_contains h hi ?_ ?_
    · rcases hlow with hh | hlow
      · exact Or.inl hh
      · refine Or.inr ?_
        have hle := Int.sub_le_sub_right hlow i.offset
        rw [Int.add_sub_cancel] at hle
        exact hle
    · rcases hup with hup | hup
      · refine Or.inl ?_
        have hlt := Int.sub_lt_sub_right hup i.offset
        rw [Int.add_sub_cancel] at hlt
        exact hlt
      · exact Or.inr (getLast_isLast h hup)
  rw [toLocalRaw, offsetAt, hfind]
  simp

/-- Round trip for a unique local time: `to_local(to_sys(tp, z)) == tp` for
either `z`. -/
theorem toLocal_from_sys_unique {l : List SysInfo} {b : Int} (h : Tiles l b) {tp : Int}
    {i : SysInfo} (hc : localCandidates l tp = [i]) (c : Choose) :
    toLocalRaw l (toSysChooseRaw l tp c) = tp := by
  rw [toSysChooseRaw_unique c hc]
  obtain ⟨himem, hup, hlow⟩ := localCandidates_mem l tp (by rw [hc]; exact List.mem_cons_self)
  exact toLocalRaw_of_candidate h himem hup hlow.symm

/-- Round trip for an ambiguous local time: `to_local(to_sys(tp, z)) == tp`
for either `z`. -/
theorem toLocal_from_sys_ambiguous {l : List SysInfo} {b : Int} (h : Tiles l b) {tp : Int}
    {i j : SysInfo} (hc : localCandidates l tp = [i, j]) (c : Choose) :
    toLocalRaw l (toSysChooseRaw l tp c) = tp := by
  obtain ⟨hi, hj⟩ := toSysChooseRaw_ambiguous hc
  obtain ⟨himem, hup, hlow⟩ := localCandidates_mem l tp (by rw [hc]; exact List.mem_cons_self)
  have hlow' : l.head? = some i ∨ i.begin + i.offset ≤ tp := hlow.symm
  obtain ⟨hjmem, hjup, hjlow⟩ := localCandidates_mem l tp (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hjlow' : l.head? = some j ∨ j.begin + j.offset ≤ tp := hjlow.symm
  cases c
  · rw [hi]; exact toLocalRaw_of_candidate h himem hup hlow'
  · rw [hj]; exact toLocalRaw_of_candidate h hjmem hjup hjlow'

/-- The local time of a `sys_time` is never nonexistent: the governing
segment is a candidate ([time.zone.info.local]/2). -/
theorem localInfo_of_toLocal_not_nonexistent {l : List SysInfo} (hb : ∃ b, Tiles l b)
    (st : Int) {i : SysInfo} (hi : findSysInfo l st = some i) :
    localCandidates l (toLocalRaw l st) ≠ [] := by
  intro hc
  have hnil : localCandidates l (st + i.offset) = [] := by rw [toLocalRaw, offsetAt, hi] at hc; exact hc
  have hmem : i ∈ localCandidates l (st + i.offset) := candidate_of_findSysInfo true hb hi (Or.inl rfl)
  rw [hnil] at hmem
  simp at hmem

/-- In the other direction: if the local time of `st` is unique, then
`to_sys(to_local(st), z) == st`. -/
theorem toSys_from_toLocal_unique {l : List SysInfo} (st : Int)
    {i : SysInfo} (hi : findSysInfo l st = some i) (hu : localCandidates l (toLocalRaw l st) = [i])
    (c : Choose) : toSysChooseRaw l (toLocalRaw l st) c = st := by
  rw [toSysChooseRaw_unique c hu, toLocalRaw, offsetAt, hi]
  exact Int.add_sub_cancel _ _

end TimeZone

end CppStd.Time.Part05

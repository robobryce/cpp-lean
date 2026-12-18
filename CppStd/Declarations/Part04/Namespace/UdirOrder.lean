import CppStd.Declarations.Part04.Namespace.Udir

/-!
# [namespace.udir]/8: using-directives and overload resolution

The note of [namespace.udir]/8 states that the order in which namespaces are
considered and the relationships among namespaces implied by using-directives
do not affect overload resolution, and that no function is excluded because
another has the same signature. This module proves these statements for the
model of `resolveOverloaded` ([over.match], first cut) of `Pre.lean`:

* the outcome depends only on the set of viable candidates with their ranks:
  it is invariant (up to the order of an ambiguous candidate list) under any
  permutation of the candidate list (`resolveOverloaded_orderIndependent`);
* a candidate with the strictly least rank is always selected
  (`resolveOverloaded_strictMin_selected`), and two candidates with the same
  least rank are both best (`resolveOverloaded_tied_ambiguous`): neither is
  excluded because of the other's signature;
* unqualified lookup returns an overload set exactly when every declaration
  found is a function and at least one was found (`classify_isOverloadSet_iff`),
  and the classification never consults a class hierarchy, so no "hiding
  along some paths" can disambiguate names found through using-directives
  (`classify_ambiguous_of_twoEntities`).
-/

namespace CppStd.Declarations.Part04

open List

/-! ## Viability ranks and the outcome as a function of the viable set -/

/-- Viability rank of candidate `d` for a call with arguments `args`
([over.match.viable], [over.ics.rank], first cut): `none` if `d` is not
viable, otherwise the total conversion rank. This is the `rankOf` of
`resolveOverloaded`; [namespace.udir]/8 relies on its being a function of the
candidate alone, not of its position or namespace. -/
def candidateRank (d : Decl) (args : List Fundamental) : Option Nat :=
  if d.params.length != args.length then none
  else if d.isGenericTemplate then some args.length
  else (d.params.zip args).foldl (fun acc (q, a) =>
    match acc, convRank a (.mk {} q) with
    | some s, some r => some (s + r)
    | _, _ => none) (some 0)

/-- The viable candidates paired with their rank. -/
def viablePairs (cands : List Decl) (args : List Fundamental) : List (Decl × Nat) :=
  cands.map (fun d => (d, candidateRank d args)) |>.filterMap (fun (d, r) => r.map (fun r => (d, r)))

/-- The least rank of a non-empty list of ranks. -/
def lowest : List Nat → Option Nat
  | [] => none
  | x :: xs => some (List.foldl min x xs)

/-- Selection over an ordered candidate list: a unique best candidate is
selected, otherwise the call is ambiguous. -/
def pickList : List Decl → OverloadResult
  | [d] => .selected d
  | ds => .ambiguous ds

/-- The outcome for a non-empty set of viable candidates with least rank
`m`: a unique best candidate is selected, otherwise the call is ambiguous. -/
def pickOf (m : Nat) (v : List (Decl × Nat)) : OverloadResult :=
  let bests := (v.filter (·.2 = m)).map Prod.fst
  if bests.length = 1 then .selected bests.head! else .ambiguous bests

theorem pickOf_eq_pickList (m : Nat) (v : List (Decl × Nat)) :
    pickOf m v = pickList ((v.filter (fun e => e.2 = m)).map Prod.fst) := by
  simp only [pickOf]
  cases h : (v.filter (fun e => e.2 = m)).map Prod.fst with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => rfl
    | cons b bs => rfl

/-- Overload resolution over a non-empty set of viable (candidate, rank)
pairs: the candidates of least rank compete; a unique one is selected. -/
def pickBests : List (Decl × Nat) → OverloadResult
  | [] => .noMatch
  | (d, r) :: vs => pickOf ((vs.map Prod.snd).foldl min r) ((d, r) :: vs)

theorem pickList_singleton (d : Decl) : pickList [d] = .selected d := rfl

theorem pickList_pair (d e : Decl) (rest : List Decl) :
    pickList (d :: e :: rest) = .ambiguous (d :: e :: rest) := rfl

/-- Two or more best candidates: the call is ambiguous. -/
theorem pickList_cons_nonempty (d : Decl) (l : List Decl) (h : l ≠ []) :
    pickList (d :: l) = .ambiguous (d :: l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons e rest => exact pickList_pair d e rest

/-- `resolveOverloaded` in the shape of the model of `Pre.lean`, with the
viable candidates made explicit. -/
theorem resolveOverloaded_unfold (cands : List Decl) (args : List Fundamental) :
    resolveOverloaded cands args =
      let viable := viablePairs cands args
      if viable.isEmpty then .noMatch
      else
        let best := (viable.map Prod.snd).foldl min (viable.head!).2
        let bests := (viable.filter (·.2 = best)).map Prod.fst
        if bests.length = 1 then .selected bests.head! else .ambiguous bests := rfl

/-- `resolveOverloaded` is `pickBests` applied to the viable candidates. -/
theorem resolveOverloaded_eq (cands : List Decl) (args : List Fundamental) :
    resolveOverloaded cands args = pickBests (viablePairs cands args) := by
  rw [resolveOverloaded_unfold]
  cases h : viablePairs cands args with
  | nil => rfl
  | cons x xs =>
    cases x with
    | mk d r =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons, List.foldl_cons]
      rw [show List.head! ((d, r) :: xs) = (d, r) from rfl]
      simp only [Prod.snd, Nat.min_self]
      rfl

/-- `pickBests` depends only on the least rank of the viable pairs. -/
theorem pickBests_eq_lowest (v : List (Decl × Nat)) :
    pickBests v = match lowest (v.map Prod.snd) with
      | none => .noMatch
      | some m => pickOf m v := by
  cases v with
  | nil => rfl
  | cons x xs =>
    cases x with
    | mk d r => rfl

theorem lowest_cons (x : Nat) (xs : List Nat) : lowest (x :: xs) = some (List.foldl min x xs) := rfl

theorem lowest_eq_none_iff {l : List Nat} : lowest l = none ↔ l = [] := by
  cases l with
  | nil => simp [lowest]
  | cons x xs => simp [lowest_cons]

theorem pickList_ne_noMatch (l : List Decl) : pickList l ≠ .noMatch := by
  cases l with
  | nil => simp [pickList]
  | cons a as =>
    cases as with
    | nil => simp [pickList]
    | cons b bs => simp [pickList]

theorem pickOf_ne_noMatch (m : Nat) (v : List (Decl × Nat)) : pickOf m v ≠ .noMatch := by
  rw [pickOf_eq_pickList]
  exact pickList_ne_noMatch _

theorem pickBests_noMatch_iff {v : List (Decl × Nat)} : pickBests v = .noMatch ↔ v = [] := by
  rw [pickBests_eq_lowest]
  cases hl : lowest (v.map Prod.snd) with
  | none =>
    constructor
    · intro _
      exact List.map_eq_nil_iff.mp (lowest_eq_none_iff.mp hl)
    · intro h; rw [h]
  | some m =>
    show pickOf m v = .noMatch ↔ v = []
    constructor
    · intro h; exact absurd h (pickOf_ne_noMatch m v)
    · intro h
      rw [h] at hl
      exact absurd hl (by simp [lowest])

/-- With no candidates there is no viable function. -/
theorem resolveOverloaded_noCandidates (args : List Fundamental) :
    resolveOverloaded [] args = .noMatch := rfl

/-- The viable pairs are exactly the candidates with a rank. -/
theorem mem_viablePairs {cands : List Decl} {args : List Fundamental} {d : Decl} {r : Nat} :
    (d, r) ∈ viablePairs cands args ↔ d ∈ cands ∧ candidateRank d args = some r := by
  unfold viablePairs
  constructor
  · intro h
    obtain ⟨a, ha, he₂⟩ := List.mem_filterMap.mp h
    obtain ⟨a₁, ha₁, he₁⟩ := List.mem_map.mp ha
    subst he₁
    cases hc : candidateRank a₁ args with
    | none => rw [hc] at he₂; simp at he₂
    | some r' =>
      rw [hc] at he₂
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he₂
      obtain ⟨rfl, rfl⟩ := he₂
      exact ⟨ha₁, hc⟩
  · intro ⟨ha, hr⟩
    have h1 : (d, candidateRank d args) ∈ List.map (fun d => (d, candidateRank d args)) cands :=
      List.mem_map_of_mem ha
    refine List.mem_filterMap.mpr ⟨(d, candidateRank d args), h1, ?_⟩
    rw [hr]
    rfl

theorem viablePairs_cons (d : Decl) (cands : List Decl) (args : List Fundamental) :
    viablePairs (d :: cands) args =
      (match candidateRank d args with | some r => [(d, r)] | none => []) ++ viablePairs cands args := by
  simp only [viablePairs, List.filterMap_cons, List.map_cons]
  cases candidateRank d args <;> simp

theorem viablePairs_append (c₁ c₂ : List Decl) (args : List Fundamental) :
    viablePairs (c₁ ++ c₂) args = viablePairs c₁ args ++ viablePairs c₂ args := by
  induction c₁ with
  | nil => simp [viablePairs]
  | cons d ds ih =>
    rw [List.cons_append, viablePairs_cons, ih, viablePairs_cons, List.append_assoc]

theorem candidateRank_length {d : Decl} {args : List Fundamental}
    (h : d.params.length ≠ args.length) : candidateRank d args = none := by
  simp [candidateRank, h]

theorem candidateRank_generic {d : Decl} {args : List Fundamental}
    (h : d.isGenericTemplate) (hl : d.params.length = args.length) :
    candidateRank d args = some args.length := by
  simp [candidateRank, h, hl]

/-- The rank fold of a zip of exact matches is 0. -/
theorem rankZip_exact (args : List Fundamental) :
    (List.zip (args.map CppType.fundamental) args).foldl
      (fun acc (q, a) =>
        match acc, convRank a (.mk {} q) with
        | some s, some r => some (s + r)
        | _, _ => none) (some 0) = some 0 := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons]
    rw [List.zip_cons_cons, List.foldl_cons]
    have h0 : convRank a (QualType.mk {} (CppType.fundamental a)) = some 0 := by
      simp only [convRank, QualType.ty, if_true]
    rw [h0, ih]

/-- A candidate that is not a generic template and whose parameters are
exactly the argument types is viable with rank 0. -/
theorem candidateRank_exact {d : Decl} {args : List Fundamental}
    (ht : ¬d.isGenericTemplate) (hp : d.params = args.map CppType.fundamental) :
    candidateRank d args = some 0 := by
  simp only [candidateRank, hp]
  rw [if_neg (by simp), if_neg ht]
  exact rankZip_exact args

/-- A candidate with a different number of parameters is never viable. -/
theorem candidateRank_not_viable (d : Decl) (args : List Fundamental) (n : Nat)
    (hl : d.params.length = n) (hne : n ≠ args.length) : candidateRank d args = none := by
  simp [candidateRank, hl, hne]

/-! ## Properties of the least rank -/

theorem lowest_nil : lowest [] = none := rfl

theorem foldl_min_const {l : List Nat} (s : Nat) (h : ∀ x ∈ l, s ≤ x) :
    List.foldl min s l = s := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, Nat.min_eq_left (h b (List.mem_cons_self)), ih]
    exact fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem foldl_min_le_self (l : List Nat) (s : Nat) : List.foldl min s l ≤ s := by
  induction l generalizing s with
  | nil => exact Nat.le_refl s
  | cons b bs ih => exact Nat.le_trans (ih (min s b)) (Nat.min_le_left s b)

theorem foldl_min_le_mem {l : List Nat} {s m : Nat} (hm : m ∈ l) :
    List.foldl min s l ≤ m := by
  induction l generalizing s with
  | nil => exact absurd hm (by simp)
  | cons b bs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact Nat.le_trans (foldl_min_le_self bs _) (Nat.min_le_right s m)
    · exact ih hm'

/-- Swapping the accumulator of a `min`-fold. -/
theorem foldl_min_swap (l : List Nat) (s a : Nat) :
    List.foldl min (min s a) l = min (List.foldl min s l) a := by
  induction l generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have key : min (min s a) b = min (min s b) a := by omega
    rw [List.foldl_cons, List.foldl_cons, key, ih]

theorem lowest_eq_of_min {l : List Nat} {m : Nat} (hm : m ∈ l) (hle : ∀ x ∈ l, m ≤ x) :
    lowest l = some m := by
  cases l with
  | nil => exact absurd hm (by simp)
  | cons x xs =>
    rw [lowest_cons]
    simp only [Option.some.injEq]
    have h1 : List.foldl min (min x m) xs = min x m :=
      foldl_min_const _ (fun y hy => Nat.le_trans (Nat.min_le_right _ _) (hle y (List.mem_cons_of_mem _ hy)))
    have h2 : List.foldl min x xs ≤ m := by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact foldl_min_le_self xs m
      · exact foldl_min_le_mem (s := x) hm'
    have h3 : min (List.foldl min x xs) m = List.foldl min x xs := Nat.min_eq_left h2
    have h4 : List.foldl min (min x m) xs = min (List.foldl min x xs) m := foldl_min_swap xs x m
    rw [h1, h3] at h4
    have hx : m ≤ x := hle x List.mem_cons_self
    rw [Nat.min_eq_right hx] at h4
    exact h4.symm

theorem lowest_le {l : List Nat} {m : Nat} (h : lowest l = some m) : ∀ r ∈ l, m ≤ r := by
  cases l with
  | nil => simp [lowest] at h
  | cons x xs =>
    rw [lowest_cons] at h
    simp only [Option.some.injEq] at h
    subst h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact foldl_min_le_self xs _
    · exact foldl_min_le_mem hr'

theorem lowest_mem {l : List Nat} {m : Nat} (h : lowest l = some m) : m ∈ l := by
  have key : ∀ (l : List Nat) (s : Nat), List.foldl min s l = s ∨ List.foldl min s l ∈ l := by
    intro l
    induction l with
    | nil => intro _; exact Or.inl rfl
    | cons b bs ih =>
      intro s
      rw [List.foldl_cons]
      rcases ih (min s b) with heq | hmem
      · rcases Nat.le_total s b with hle | hle
        · exact Or.inl (heq.trans (Nat.min_eq_left hle))
        · rw [heq, Nat.min_eq_right hle]
          exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
  cases l with
  | nil => simp [lowest] at h
  | cons x xs =>
    rw [lowest_cons] at h
    simp only [Option.some.injEq] at h
    subst h
    rcases key xs x with heq | hmem
    · rw [heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hmem

theorem lowest_perm {l₁ l₂ : List Nat} (h : l₁ ~ l₂) : lowest l₁ = lowest l₂ := by
  cases l₂ with
  | nil => rw [h.eq_nil]
  | cons y ys =>
    rw [lowest_cons]
    have h2 : lowest (y :: ys) = some (List.foldl min y ys) := lowest_cons _ _
    have hm : List.foldl min y ys ∈ l₁ := h.mem_iff.mpr (lowest_mem h2)
    have hle : ∀ x ∈ l₁, List.foldl min y ys ≤ x :=
      fun x hx => lowest_le h2 x (h.mem_iff.mp hx)
    exact lowest_eq_of_min hm hle

/-! ## Order independence -/

/-- Two outcomes describe the same resolution: the same selected function, or
the same ambiguous candidates up to order. -/
def Agree : OverloadResult → OverloadResult → Prop
  | .noMatch, .noMatch => True
  | .selected d, .selected e => d = e
  | .ambiguous ds, .ambiguous es => (∀ d ∈ ds, d ∈ es) ∧ (∀ d ∈ es, d ∈ ds)
  | _, _ => False

theorem Agree_refl (r : OverloadResult) : Agree r r := by
  cases r with
  | noMatch => trivial
  | selected d => rfl
  | ambiguous ds => exact ⟨fun _ h => h, fun _ h => h⟩

theorem Agree_symm {r₁ r₂ : OverloadResult} (h : Agree r₁ r₂) : Agree r₂ r₁ := by
  cases r₁ with
  | noMatch => cases r₂ <;> simp [Agree] at h ⊢
  | selected d =>
    cases r₂ <;> simp [Agree] at h ⊢
    exact h.symm
  | ambiguous ds =>
    cases r₂ <;> simp [Agree] at h ⊢
    exact ⟨h.2, h.1⟩

/-- Filtering preserves permutation. -/
theorem filter_perm {α : Type _} (p : α → Bool) {l₁ l₂ : List α} (h : l₁ ~ l₂) :
    List.filter p l₁ ~ List.filter p l₂ := by
  induction h with
  | nil => exact List.Perm.refl _
  | @cons x _ _ _ ih =>
    simp only [List.filter_cons]
    cases hpx : p x with
    | true => exact List.Perm.cons _ ih
    | false => exact ih
  | swap x y l =>
    simp only [List.filter_cons]
    cases hpx : p x with
    | true =>
      cases hpy : p y with
      | true => exact List.Perm.swap _ _ _
      | false => exact List.Perm.refl _
    | false =>
      cases hpy : p y with
      | true => exact List.Perm.refl _
      | false => exact List.Perm.refl _
  | trans _ _ ih₁ ih₂ => exact List.Perm.trans ih₁ ih₂

theorem pickList_perm {b₁ b₂ : List Decl} (p : b₁ ~ b₂) : Agree (pickList b₁) (pickList b₂) := by
  cases b₁ with
  | nil =>
    have h : b₂ = [] := p.symm.eq_nil
    rw [h]; exact Agree_refl _
  | cons a as =>
    cases as with
    | nil =>
      have h : b₂ = [a] := List.perm_singleton.mp p.symm
      rw [h]; exact Agree_refl _
    | cons c cs =>
      cases b₂ with
      | nil => exact absurd p.symm (List.not_perm_nil_cons _ _)
      | cons b bs =>
        cases bs with
        | nil => exact absurd (List.perm_singleton.mp p) (by simp)
        | cons d ds =>
          exact ⟨fun x hx => p.mem_iff.mp hx, fun x hx => p.mem_iff.mpr hx⟩

theorem pickOf_perm (m : Nat) {v₁ v₂ : List (Decl × Nat)} (p : v₁ ~ v₂) :
    Agree (pickOf m v₁) (pickOf m v₂) := by
  rw [pickOf_eq_pickList, pickOf_eq_pickList]
  exact pickList_perm (List.Perm.map Prod.fst (filter_perm _ p))

/-- [namespace.udir]/8: the outcome of overload resolution over the viable
candidates is independent of their order. -/
theorem pickBests_perm {v₁ v₂ : List (Decl × Nat)} (p : v₁ ~ v₂) :
    Agree (pickBests v₁) (pickBests v₂) := by
  rw [pickBests_eq_lowest, pickBests_eq_lowest, lowest_perm (p.map Prod.snd)]
  cases hl : lowest (v₂.map Prod.snd) with
  | none => exact Agree_refl _
  | some m => exact pickOf_perm m p

/-- [namespace.udir]/8: the order in which the candidates are considered does
not affect overload resolution: any permutation of the candidate list yields
the same outcome. -/
theorem resolveOverloaded_orderIndependent {c₁ c₂ : List Decl} (args : List Fundamental)
    (h : c₁ ~ c₂) : Agree (resolveOverloaded c₁ args) (resolveOverloaded c₂ args) := by
  rw [resolveOverloaded_eq, resolveOverloaded_eq]
  exact pickBests_perm (List.Perm.filterMap _ (h.map _))

theorem resolveOverloaded_append_comm (c₁ c₂ : List Decl) (args : List Fundamental) :
    Agree (resolveOverloaded (c₁ ++ c₂) args) (resolveOverloaded (c₂ ++ c₁) args) :=
  resolveOverloaded_orderIndependent args List.perm_append_comm

/-- The candidates of a scope are those of its own declarations followed by
those nominated by its using-directives; swapping the two groups (the order
of namespaces) does not change the resolution. -/
theorem resolveOverloaded_lookupOrderIndependent (own nominated : List Decl)
    (args : List Fundamental) :
    Agree (resolveOverloaded (own ++ nominated) args)
      (resolveOverloaded (nominated ++ own) args) :=
  resolveOverloaded_append_comm _ _ args

/-- Relationships implied by using-directives: when a using-directive
designates `N` and `N` contains a using-directive for `M`, the declarations of
`M` and of `N` are both nominated. Taking the nominated declarations in
either order (own, `N`, `M` or own, `M`, `N`) yields the same resolution. -/
theorem resolveOverloaded_transitiveNomination (own n m : List Decl) (args : List Fundamental) :
    Agree (resolveOverloaded (own ++ n ++ m) args)
      (resolveOverloaded (own ++ m ++ n) args) :=
  resolveOverloaded_orderIndependent args (by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left own (List.perm_append_comm (l₁ := n) (l₂ := m)))

/-! ## No function is excluded because another has the same signature -/

theorem filter_eq_nil_iff {α : Type _} (p : α → Bool) {l : List α} :
    List.filter p l = [] ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    constructor
    · intro h
      split at h
      · simp at h
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rename_i hpx; simp [hpx]
        · exact ih.mp h y hy'
    · intro h
      split
      · rename_i hpx; exact absurd (h x List.mem_cons_self) (by simp [hpx])
      · exact ih.mpr (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The ranks occurring among the viable pairs of a candidate list all
dominate `r` when every viable candidate does. -/
theorem ranks_ge_of_le {l : List Decl} {args : List Fundamental} {r : Nat}
    (hle : ∀ e ∈ l, ∀ s, candidateRank e args = some s → r ≤ s) :
    ∀ x ∈ (viablePairs l args).map Prod.snd, r ≤ x := by
  intro x hx
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp hx
  obtain ⟨ha1, hra⟩ := mem_viablePairs.mp ha
  rw [← heq]
  exact hle a.1 ha1 a.2 hra

theorem ranks_ne_of_ne {l : List Decl} {args : List Fundamental} {r : Nat}
    (hother : ∀ e ∈ l, candidateRank e args ≠ some r) (x : Decl × Nat)
    (hx : x ∈ viablePairs l args) : x.2 ≠ r := by
  obtain ⟨hx1, hr⟩ := mem_viablePairs.mp hx
  exact fun h => hother x.1 hx1 (h ▸ hr)

/-- [namespace.udir]/8: a candidate whose rank is strictly least is selected
no matter where in the candidate list it occurs. -/
theorem resolveOverloaded_strictMin_selected (l₁ : List Decl) (d : Decl) (l₂ : List Decl)
    (args : List Fundamental) (r : Nat) (hd : candidateRank d args = some r)
    (hother : ∀ e ∈ l₁ ++ l₂, candidateRank e args ≠ some r)
    (hle : ∀ e ∈ l₁ ++ l₂, ∀ s, candidateRank e args = some s → r ≤ s) :
    resolveOverloaded (l₁ ++ d :: l₂) args = .selected d := by
  rw [resolveOverloaded_eq, viablePairs_append, viablePairs_cons, hd]
  dsimp only
  rw [pickBests_eq_lowest]
  simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append, Prod.snd]
  have hlow : lowest ((viablePairs l₁ args).map Prod.snd ++ r ::
      (viablePairs l₂ args).map Prod.snd) = some r := by
    refine lowest_eq_of_min (List.mem_append_right _ List.mem_cons_self) ?_
    intro x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · exact ranks_ge_of_le (fun e he => hle e (List.mem_append_left _ he)) x hx'
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact Nat.le_refl _
      · exact ranks_ge_of_le (fun e he => hle e (List.mem_append_right _ he)) x hx''
  rw [hlow]
  show pickOf r (_ ++ (d, r) :: _) = _
  rw [pickOf_eq_pickList]
  have hF₁ : List.filter (fun e => e.2 = r) (viablePairs l₁ args) = [] :=
    filter_eq_nil_iff _ |>.mpr (fun x hx => by
      simp [ranks_ne_of_ne (fun e he => hother e (List.mem_append_left _ he)) x hx])
  have hF₂ : List.filter (fun e => e.2 = r) (viablePairs l₂ args) = [] :=
    filter_eq_nil_iff _ |>.mpr (fun x hx => by
      simp [ranks_ne_of_ne (fun e he => hother e (List.mem_append_right _ he)) x hx])
  simp only [List.filter_append, List.map_append, hF₁, hF₂, List.nil_append, List.append_nil,
    List.filter_cons, List.map_cons]
  simp [pickList]

/-- [namespace.udir]/8 note: no function is excluded because another has the
same signature. Two candidates with the same (least) rank are both best, so
the call is ambiguous and both appear in the ambiguous set; neither hides
the other. -/
theorem resolveOverloaded_tied_ambiguous (l₁ : List Decl) (d e : Decl) (l₂ : List Decl)
    (args : List Fundamental) (r : Nat) (hd : candidateRank d args = some r)
    (he : candidateRank e args = some r)
    (hle : ∀ f ∈ l₁ ++ d :: e :: l₂, ∀ s, candidateRank f args = some s → r ≤ s) :
    ∃ ds, resolveOverloaded (l₁ ++ d :: e :: l₂) args = .ambiguous ds ∧ d ∈ ds ∧ e ∈ ds := by
  rw [resolveOverloaded_eq, viablePairs_append, viablePairs_cons, viablePairs_cons, hd, he]
  dsimp only
  rw [pickBests_eq_lowest]
  simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append, List.nil_append,
    List.cons_append, Prod.snd]
  have hlow : lowest ((viablePairs l₁ args).map Prod.snd ++ r :: r ::
      (viablePairs l₂ args).map Prod.snd) = some r := by
    refine lowest_eq_of_min (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    intro x hx
    rcases List.mem_append.mp hx with hx' | hx''
    · exact ranks_ge_of_le (fun f hf => hle f (List.mem_append_left _ hf)) x hx'
    · rcases List.mem_cons.mp hx'' with rfl | hx3
      · exact Nat.le_refl _
      · rcases List.mem_cons.mp hx3 with rfl | hx4
        · exact Nat.le_refl _
        · exact ranks_ge_of_le (l := l₂) (fun f hf => hle f (by simpa using List.mem_append_right (l₁ ++ [d, e]) hf)) x hx4
  simp only [hlow]
  refine ⟨List.map Prod.fst (List.filter (fun e => e.2 = r) (viablePairs l₁ args)) ++ d :: e ::
      List.map Prod.fst (List.filter (fun e => e.2 = r) (viablePairs l₂ args)), ?_, ?_, ?_⟩
  · rw [pickOf_eq_pickList]
    simp only [List.filter_append, List.map_append, List.filter_cons, List.map_cons, if_true,
      decide_true]
    cases List.map Prod.fst (List.filter (fun e => e.2 = r) (viablePairs l₁ args)) with
    | nil => exact pickList_pair d e _
    | cons a as =>
      exact pickList_cons_nonempty a _ (by simp)
  · exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- A candidate has a unique rank. -/
theorem candidateRank_unique {d : Decl} {args : List Fundamental} {r s : Nat}
    (h₁ : candidateRank d args = some r) (h₂ : candidateRank d args = some s) : r = s := by
  rw [h₁] at h₂; exact Option.some.inj h₂

/-- A candidate with rank `r` is not viable with a different rank. -/
theorem candidateRank_ne {d : Decl} {args : List Fundamental} {r s : Nat}
    (h : candidateRank d args = some r) (hne : r ≠ s) : candidateRank d args ≠ some s :=
  fun h' => hne (candidateRank_unique h h')

/-- Two declarations of functions with the same signature and the same rank
for a call are both ambiguous: neither is excluded. -/
theorem resolveOverloaded_sameSignature_ambiguous {d e : Decl} (args : List Fundamental)
    (r : Nat) (hd : candidateRank d args = some r) (he : candidateRank e args = some r) :
    ∃ ds, resolveOverloaded [d, e] args = .ambiguous ds ∧ d ∈ ds ∧ e ∈ ds :=
  resolveOverloaded_tied_ambiguous [] d e [] args r hd he (by
    intro f hf s hs
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [← candidateRank_unique hd hs]; omega
    · rcases List.mem_cons.mp hf with rfl | hf
      · rw [← candidateRank_unique he hs]; omega
      · exact absurd hf (by simp))

/-! ## The candidate set found through using-directives -/

/-- Lookup returns an overload set exactly when every declaration found is a
function or function template and at least one was found. -/
theorem classify_isOverloadSet_iff {ds : List Decl} :
    classify ds = .overloadSet ds ↔ (ds ≠ [] ∧ ds.all (·.isFunction) = true) := by
  cases ds with
  | nil => simp [classify]
  | cons d ds =>
    cases ds with
    | nil =>
      simp only [classify, List.all_cons, List.all_nil]
      constructor
      · intro h
        split at h
        · rename_i hf
          exact ⟨by simp, by simp [hf]⟩
        · simp at h
      · intro ⟨_, hall⟩
        rw [if_pos (by simpa using hall)]
    | cons d' ds =>
      simp only [classify]
      constructor
      · intro h
        split at h
        · rename_i hall
          exact ⟨by simp, by simpa using hall⟩
        · split at h <;> simp at h
      · intro ⟨_, hall⟩
        have hall' : (d :: d' :: ds).all (·.isFunction) = true := by
          simp only [List.all_cons]; exact hall
        rw [if_pos hall']

/-- [namespace.udir]/8 footnote: there is no disambiguation by hiding along
paths when considering names found through using-directives: two declarations
of different entities, not both functions, found in different namespaces make
the use of the name ill-formed whatever the class hierarchy says. -/
theorem classify_ambiguous_of_twoEntities (d₁ d₂ : Decl) (rest : List Decl)
    (h₁ : ¬d₁.isFunction) (hne : d₁.entity ≠ d₂.entity) :
    classify (d₁ :: d₂ :: rest) = .ambiguous (d₁ :: d₂ :: rest) := by
  have hall : (d₁ :: d₂ :: rest).all (·.isFunction) = false := by
    simp only [List.all_cons, h₁, Bool.false_and]
  have he : (d₁ :: d₂ :: rest).all (fun d => d.entity == d₁.entity) = false := by
    simp [hne.symm]
  simp only [classify, hall, he, Bool.false_eq_true, ite_false]

/-- [namespace.udir]/7 note, second sentence: the name of a variable or
enumerator does not hide the name of a class or enumeration declared in a
different namespace: both declarations are found, and since they are not
functions and declare different entities the use is ill-formed. -/
theorem variable_doesNotHideClass (v : Decl) (hv : v.kind = .variable) (c : Decl)
    (hc : c.kind == .type_ false) (hne : v.entity ≠ c.entity) :
    useConformance (classify [v, c]) = .illFormed := by
  have hvf : ¬v.isFunction := by simp [Decl.isFunction, hv]
  rw [classify_ambiguous_of_twoEntities v c [] hvf hne, useConformance_ambiguous_illFormed]

/-! ## The example of [namespace.udir]/8 -/

namespace UdirOrderExamples

open UdirExamples

/-- The program of the example: `D` (`d1`, `f(char)`), a global `d1`,
`using namespace D;` in the global scope, the namespace extension of `D`
(`d2`, `using namespace E;`, `f(int)`) and `E` (`e`, `f(int)`). -/
def prog : Program :=
  -- 0: global, 1: D (both parts), 2: E
  [ { parent := none, decls := [varDecl "d1" 1], udirs := [1] }
  , { parent := some 0, decls := [fnDecl "f" 2 [CppType.fundamental .char], varDecl "d1" 3,
      varDecl "d2" 4, fnDecl "f" 5 [CppType.fundamental .int]], udirs := [2] }
  , { parent := some 0, decls := [varDecl "e" 6, fnDecl "f" 7 [CppType.fundamental .int]] } ]

/-- `D::f(char)`. -/
def dFchar : Decl := fnDecl "f" 2 [CppType.fundamental .char]
/-- `D::f(int)` (declared in the namespace extension). -/
def dFint : Decl := fnDecl "f" 5 [CppType.fundamental .int]
/-- `E::f(int)`. -/
def eFint : Decl := fnDecl "f" 7 [CppType.fundamental .int]

-- `d1++`: `::d1` or `D::d1` is ambiguous: the name is found in two namespaces.
#guard unqualifiedLookup prog [] [] 0 "d1" == .ambiguous [varDecl "d1" 1, varDecl "d1" 3]
#guard useConformance (unqualifiedLookup prog [] [] 0 "d1") == .illFormed

-- `d2++` is `D::d2`; `e++` is `E::e`.
#guard unqualifiedLookup prog [] [] 0 "d2" == .unique (varDecl "d2" 4)
#guard unqualifiedLookup prog [] [] 0 "e" == .unique (varDecl "e" 6)

-- `f` is found as an overload set of three functions in the order of
-- namespaces `D`, then `E`.
#guard unqualifiedLookup prog [] [] 0 "f" == .overloadSet [dFchar, dFint, eFint]

theorem dFchar_int : candidateRank dFchar [.int] = some 1 := rfl
theorem dFint_int : candidateRank dFint [.int] = some 0 := rfl
theorem eFint_int : candidateRank eFint [.int] = some 0 := rfl
theorem dFchar_char : candidateRank dFchar [.char] = some 0 := rfl
theorem dFint_char : candidateRank dFint [.char] = some 1 := rfl
theorem eFint_char : candidateRank eFint [.char] = some 1 := rfl

/-- `f(1)`: `D::f(int)` and `E::f(int)` have the same rank; the call is
ambiguous and both functions are candidates: neither is excluded because of
the other's signature. -/
theorem f_int_ambiguous :
    ∃ ds, resolveOverloaded [dFchar, dFint, eFint] [.int] = .ambiguous ds ∧ dFint ∈ ds ∧ eFint ∈ ds :=
  resolveOverloaded_tied_ambiguous [dFchar] dFint eFint [] [.int] 0
    dFint_int eFint_int (by
      intro f hf s hs
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [← candidateRank_unique dFchar_int hs]; omega
      · rcases List.mem_cons.mp hf with rfl | hf
        · rw [← candidateRank_unique dFint_int hs]; omega
        · rcases List.mem_cons.mp hf with rfl | hf
          · rw [← candidateRank_unique eFint_int hs]; omega
          · exact absurd hf (by simp))

-- The ambiguous candidates are exactly `D::f(int)` and `E::f(int)`.
#guard resolveOverloaded [dFchar, dFint, eFint] [.int] == .ambiguous [dFint, eFint]
#guard resolveOverloaded [dFchar, dFint, eFint] [.char] == .selected dFchar

/-- `f('a')`: `D::f(char)` is an exact match and is selected wherever it
occurs in the candidate list. -/
theorem f_char_selects :
    resolveOverloaded [dFchar, dFint, eFint] [.char] = .selected dFchar :=
  resolveOverloaded_strictMin_selected [] dFchar [dFint, eFint] [.char] 0 dFchar_char
    (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact candidateRank_ne dFint_char (by decide)
      · rcases List.mem_cons.mp he with rfl | he
        · exact candidateRank_ne eFint_char (by decide)
        · exact absurd he (by simp))
    (by
      intro e he s hs
      rcases List.mem_cons.mp he with rfl | he
      · rw [← candidateRank_unique dFint_char hs]; omega
      · rcases List.mem_cons.mp he with rfl | he
        · rw [← candidateRank_unique eFint_char hs]; omega
        · exact absurd he (by simp))

/-- The order of the namespaces does not matter: resolving over `E`'s
declarations followed by `D`'s yields the same outcome. -/
theorem f_int_order_independent :
    Agree (resolveOverloaded [dFchar, dFint, eFint] [.int])
      (resolveOverloaded [eFint, dFchar, dFint] [.int]) :=
  resolveOverloaded_orderIndependent [.int]
    (List.perm_append_comm (l₁ := [dFchar, dFint]) (l₂ := [eFint]))

/-- The candidates found in the global scope through `using namespace D`
(the declarations of `D` and, transitively, of `E`) resolve the same when
the two groups are swapped. -/
theorem f_lookup_order_independent :
    Agree (resolveOverloaded ([] ++ [1, 2].flatMap (fun t => prog.namedIn t "f")) [.int])
      (resolveOverloaded ([1, 2].flatMap (fun t => prog.namedIn t "f") ++ []) [.int]) :=
  resolveOverloaded_lookupOrderIndependent _ _ _

/-- The two `f(int)` declarations are both candidates of the ambiguous call. -/
theorem f_sameSignature_bothBest :
    ∃ ds, resolveOverloaded [dFint, eFint] [.int] = .ambiguous ds ∧ dFint ∈ ds ∧ eFint ∈ ds :=
  resolveOverloaded_sameSignature_ambiguous [.int] 0 dFint_int eFint_int

/-- `int d1;` in the global scope is no conflict with `D::d1` at the point of
declaration: both declarations coexist in the snapshot; only the *use* of the
unqualified name is ambiguous. -/
theorem d1_declarations_coexist :
    (prog.namedIn 0 "d1").length = 1 ∧ (prog.namedIn 1 "d1").length = 1 := by
  decide

/-- `D::d1` and `::d1` declare different entities, so the unqualified use is
ill-formed ([namespace.udir]/7): the declaration itself is fine. -/
theorem d1_use_illFormed : useConformance (unqualifiedLookup prog [] [] 0 "d1") = .illFormed := rfl

end UdirOrderExamples

end CppStd.Declarations.Part04

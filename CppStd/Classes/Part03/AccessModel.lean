import CppStd.Core
import CppStd.Grammar.Basic

/-!
# Model for [class.access]: classes, members, bases, friends and contexts

The access rules of [class.access.general]–[class.access.nest] are relations
between a *program* (a set of class declarations), a *context* `R` (the
declaration in which a name is used) and the class in whose scope a member or
base class is designated. This file defines the model and the two central
relations, *accessible base class* ([class.access.base]/4) and *accessible
member* ([class.access.base]/5), both as inductive definitions (the draft's
"if" clauses) and as executable checkers, and proves the two equivalent.
-/

namespace CppStd.Classes.Part03

/-! ## Declarations -/

/-- The class-key used in a class definition ([class.derived.general], [class.pre]). -/
inductive ClassKey where
  | classKey | structKey | unionKey
  deriving Repr, DecidableEq, Inhabited

/-- Access specifiers [class.access.spec] and member access ([class.access.general]/1). -/
inductive Access where
  | priv | prot | pub
  deriving Repr, DecidableEq, Inhabited, Ord

namespace Access

/-- Rank used to compare amounts of access: `public` grants the most. -/
def rank : Access → Nat
  | priv => 0 | prot => 1 | pub => 2

theorem rank_lt_three (a : Access) : a.rank < 3 := by cases a <;> decide

/-- The access granting at least what `b` grants. -/
def atLeast (a b : Access) : Bool := b.rank ≤ a.rank

@[simp] theorem atLeast_refl (a : Access) : a.atLeast a = true := by
  cases a <;> decide

/-- The most permissive of two accesses ([class.paths]: the path that gives
most access). -/
def max : Access → Access → Access
  | pub, _ => pub
  | _, pub => pub
  | prot, _ => prot
  | _, prot => prot
  | priv, priv => priv

@[simp] theorem max_public_left (a : Access) : Access.max pub a = pub := by
  cases a <;> rfl
@[simp] theorem max_public_right (a : Access) : Access.max a pub = pub := by
  cases a <;> rfl
@[simp] theorem max_priv (a : Access) : Access.max a priv = a := by
  cases a <;> rfl
@[simp] theorem max_self (a : Access) : Access.max a a = a := by cases a <;> rfl

theorem max_comm (a b : Access) : Access.max a b = Access.max b a := by
  cases a <;> cases b <;> rfl

/-- `max` is monotone in the second argument. -/
theorem max_mono_right (a b c : Access) (h : b.rank ≤ c.rank) : (Access.max a b).rank ≤ (Access.max a c).rank := by
  cases a <;> cases b <;> cases c <;> simp [Access.max, Access.rank] at * <;> omega

/-- The join of optional accesses; `none` (not a member at all, or only via an
inaccessible path) is below everything. -/
def maxOption : Option Access → Option Access → Option Access
  | none, b => b
  | a, none => a
  | some a, some b => some (Access.max a b)

@[simp] theorem maxOption_none_left (b : Option Access) : Access.maxOption none b = b := by
  cases b <;> rfl
@[simp] theorem maxOption_none_right (a : Option Access) : Access.maxOption a none = a := by
  cases a <;> rfl

end Access

open Access

/-- A direct base class as written in a base-specifier-list ([class.derived.general]). -/
structure BaseSpec where
  /-- The base class. -/
  base : EntityId
  /-- The access specifier of the base-specifier, explicit or defaulted
  ([class.access.base]/2). -/
  access : Access
  /-- Whether the base is `virtual`. -/
  virtual : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Kinds of member that the access rules distinguish. -/
inductive MemberKind where
  | nonStaticData | staticData | nonStaticFunction | staticFunction
  | nestedClass | enumeration | typeAlias
  deriving Repr, DecidableEq, Inhabited

/-- A member declaration in a class member-specification ([class.mem]). -/
structure Member where
  name : String
  kind : MemberKind
  /-- Access given by the access-specifier in force ([class.access.spec]/1). -/
  access : Access
  deriving Repr, DecidableEq, Inhabited

/-- A friend declaration ([class.friend]). -/
structure FriendDecl where
  /-- The befriended class or function. -/
  target : EntityId
  /-- Whether the friend is a class (otherwise a function). -/
  isClass : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A class definition. -/
structure ClassDecl where
  key : ClassKey
  bases : List BaseSpec
  members : List Member
  friends : List FriendDecl
  deriving Repr, DecidableEq, Inhabited

/-- A set of class definitions. -/
structure Program where
  classes : List (EntityId × ClassDecl)
  deriving Repr, DecidableEq, Inhabited

namespace Program

def size (P : Program) : Nat := P.classes.length

/-- All class ids of the program: the defined classes and every class named as
a base class (a class so named is declared, [class.name]). -/
def allClassIds (P : Program) : List EntityId :=
  (P.classes.map (·.1) ++ P.classes.flatMap (·.2.bases.map (·.base))).eraseDups

theorem mem_allClassIds_of_mem_classes (P : Program) (c : EntityId) (d : ClassDecl) (h : (c, d) ∈ P.classes) :
    c ∈ P.allClassIds := by
  simp only [allClassIds, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  exact Or.inl (List.mem_map_of_mem (f := (·.1)) h)

/-- The definition of a class. -/
def class? (P : Program) (c : EntityId) : Option ClassDecl :=
  (P.classes.find? (·.1 == c)).map (·.2)

/-- The members declared directly in a class (not inherited). -/
def declaredMembers (P : Program) (c : EntityId) : List Member :=
  (P.class? c).map (·.members) |>.getD []

/-- The member of class `c` declared with name `n`, if any. -/
def declaredMember? (P : Program) (c : EntityId) (n : String) : Option Member :=
  (P.declaredMembers c).find? (·.name == n)

/-- Direct base classes. -/
def directBases (P : Program) (c : EntityId) : List BaseSpec :=
  (P.class? c).map (·.bases) |>.getD []

/-- The class-key of a class; the default for unknown classes is `class`. -/
def key (P : Program) (c : EntityId) : ClassKey :=
  (P.class? c).map (·.key) |>.getD .classKey

/-- Friend declarations of a class. -/
def friends (P : Program) (c : EntityId) : List FriendDecl :=
  (P.class? c).map (·.friends) |>.getD []

/-- `f` is declared a friend class of `c` ([class.friend]/1–2). -/
def isFriendClassOf (P : Program) (f c : EntityId) : Bool :=
  (P.friends c).any fun d => d.isClass && d.target == f

/-- `f` is declared a friend function of `c`. -/
def isFriendFunctionOf (P : Program) (f c : EntityId) : Bool :=
  (P.friends c).any fun d => !d.isClass && d.target == f

/-- Derivation with a fuel: path length bound (the number of classes
suffices for an acyclic base graph). -/
def isDerivedFromF : Nat → Program → EntityId → EntityId → Bool
  | 0, _, _, _ => false
  | k+1, P, d, b => (P.directBases d).any fun s => s.base == b || isDerivedFromF k P s.base b

@[simp] theorem isDerivedFromF_zero (P : Program) (d b : EntityId) : isDerivedFromF 0 P d b = false := rfl

theorem isDerivedFromF_mono_succ (k : Nat) (P : Program) (d b : EntityId)
    (h : isDerivedFromF k P d b = true) : isDerivedFromF (k+1) P d b = true := by
  cases k with
  | zero => simp at h
  | succ k =>
    simp only [isDerivedFromF, List.any_eq_true] at h
    obtain ⟨s, hmem, hs⟩ := h
    simp only [Bool.or_eq_true, beq_iff_eq] at hs
    refine List.any_eq_true.mpr ⟨s, hmem, ?_⟩
    show (s.base == b || isDerivedFromF (k+1) P s.base b) = true
    rcases hs with e | hrec
    · rw [e]; simp
    · rw [isDerivedFromF_mono_succ k P s.base b hrec]; simp

theorem isDerivedFromF_mono (k j : Nat) (P : Program) (d b : EntityId)
    (h : isDerivedFromF k P d b = true) (hj : k ≤ j) : isDerivedFromF j P d b = true := by
  induction j with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp hj
    subst hk
    simp at h
  | succ j ih =>
    rcases Nat.lt_or_ge k (j+1) with hlt | hge
    · exact isDerivedFromF_mono_succ j P d b (ih (by omega))
    · have : k = j + 1 := by omega
      subst this; exact h

/-- The draft's notion, as an inductive relation indexed by derivation depth:
`s.base` is a base class of `dcls` at depth at most `k+1` if `s` is a direct
base specification, or if `s.base` is itself a base of a direct base
([class.derived.general]/2). `lift` lets a derivation count for any larger
depth. -/
inductive DerivedFrom (P : Program) : Nat → EntityId → EntityId → Prop where
  | direct (dcls : EntityId) (s : BaseSpec) : s ∈ P.directBases dcls → DerivedFrom P 1 dcls s.base
  | indirect (d : Nat) (dcls m : EntityId) (s : BaseSpec) : s ∈ P.directBases dcls →
      DerivedFrom P d s.base m → DerivedFrom P (d+1) dcls m
  | lift (d : Nat) (a b : EntityId) : DerivedFrom P d a b → DerivedFrom P (d+1) a b

/-- A derivation counts for any larger depth. -/
theorem DerivedFrom.le {P : Program} {k k' : Nat} {a b : EntityId} (h : DerivedFrom P k a b) (hk : k ≤ k') :
    DerivedFrom P k' a b := by
  induction k' with
  | zero => cases h <;> omega
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k'+1) with hlt | hge
    · exact .lift _ _ _ (ih (by omega))
    · have : k = k' + 1 := by omega
      subst this; exact h

/-- Every positive result of the executable check is a derivation. -/
theorem isDerivedFromF_sound (k : Nat) (P : Program) (d b : EntityId)
    (h : isDerivedFromF (k+1) P d b = true) : DerivedFrom P (k+1) d b := by
  induction k generalizing d with
  | zero =>
    simp only [isDerivedFromF, List.any_eq_true] at h
    obtain ⟨s, hmem, hs⟩ := h
    simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with e | hrec
    · exact e ▸ (DerivedFrom.direct d s hmem).le (by omega)
    · simp at hrec
  | succ k ih =>
    simp only [isDerivedFromF, List.any_eq_true] at h
    obtain ⟨s, hmem, hs⟩ := h
    simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with e | hrec
    · exact e ▸ (DerivedFrom.direct d s hmem).le (by omega)
    · exact .indirect (k+1) d b s hmem (ih _ hrec)

/-- Every derivation of depth at most `k` is found by the check at fuel `k`. -/
theorem isDerivedFromF_complete (P : Program) (k : Nat) (dcls b : EntityId) :
    DerivedFrom P k dcls b → isDerivedFromF k P dcls b = true := by
  intro h
  induction h with
  | direct dcls s hmem =>
    simp only [isDerivedFromF]
    exact List.any_eq_true.mpr ⟨s, hmem, by simp⟩
  | indirect d dcls m s hmem _ ih =>
    simp only [isDerivedFromF]
    exact List.any_eq_true.mpr ⟨s, hmem, by simp [ih]⟩
  | lift d a b _ ih => exact isDerivedFromF_mono_succ _ P _ _ ih

/-- `d` is derived from `b` ([class.derived.general]/2): some finite derivation. -/
def IsDerivedFrom (P : Program) (d b : EntityId) : Prop := ∃ k, DerivedFrom P k d b

theorem DerivedFrom.trans {P : Program} {k k' : Nat} {a b c : EntityId}
    (h1 : DerivedFrom P k a b) (h2 : DerivedFrom P k' b c) : DerivedFrom P (k + k') a c := by
  induction h1 with
  | direct a s hmem => rw [Nat.add_comm 1 k']; exact DerivedFrom.indirect k' a c s hmem h2
  | indirect d a m s hmem _ ih =>
    rw [Nat.add_right_comm d 1 k']
    exact .indirect _ a c s hmem (ih h2)
  | lift d a b _ ih =>
    rw [Nat.add_right_comm d 1 k']
    exact .lift _ _ _ (ih h2)

theorem IsDerivedFrom.trans {P : Program} {a b c : EntityId}
    (h1 : IsDerivedFrom P a b) (h2 : IsDerivedFrom P b c) : IsDerivedFrom P a c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk'⟩ := h2
  exact ⟨_, hk.trans hk'⟩

/-- The executable check with fuel `2 · size + 2`: sound always, complete
for derivations of depth at most the fuel. -/
def isDerivedFrom (P : Program) (d b : EntityId) : Bool := isDerivedFromF (2 * P.size + 1 + 1) P d b

theorem isDerivedFrom_sound (P : Program) (d b : EntityId) (h : P.isDerivedFrom d b = true) :
    IsDerivedFrom P d b := ⟨_, isDerivedFromF_sound _ P d b h⟩

/-- A class with a direct base specification is declared, and so is every class
that derives from another. -/
theorem mem_directBases_declared (P : Program) (c : EntityId) (s : BaseSpec) (h : s ∈ P.directBases c) :
    c ∈ P.allClassIds := by
  simp only [directBases] at h
  cases hc : P.class? c with
  | none =>
    rw [hc] at h
    simp at h
  | some d =>
    rw [hc] at h
    simp only [Option.map_some, Option.getD_some] at h
    obtain ⟨x, hx1, hx2⟩ := (Option.map_eq_some_iff).mp hc
    have hp : (fun x => x.1 == c) x = true := List.find?_some (p := fun x => x.1 == c) (a := x) hx1
    have hxc : x.1 = c := beq_iff_eq.mp (by simpa using hp)
    subst hxc
    subst hx2
    exact mem_allClassIds_of_mem_classes P _ _ (List.mem_of_find?_eq_some hx1)

/-- A class named as a base is in `allClassIds`, and so is every base of a class. -/
theorem mem_allClassIds_of_mem_bases (P : Program) (c : EntityId) (s : BaseSpec) (h : s ∈ P.directBases c) :
    s.base ∈ P.allClassIds := by
  simp only [directBases] at h
  cases hc : P.class? c with
  | none =>
    rw [hc] at h
    simp at h
  | some d =>
    rw [hc] at h
    simp only [Option.map_some, Option.getD_some] at h
    obtain ⟨x, hx1, hx2⟩ := (Option.map_eq_some_iff).mp hc
    have hp : (fun x => x.1 == c) x = true := List.find?_some (p := fun x => x.1 == c) (a := x) hx1
    have hxc : x.1 = c := beq_iff_eq.mp (by simpa using hp)
    subst hxc
    subst hx2
    simp only [allClassIds, List.mem_eraseDups, List.mem_append]
    exact Or.inr (List.mem_flatMap_of_mem (f := fun x => x.2.bases.map BaseSpec.base) (List.mem_of_find?_eq_some hx1) (List.mem_map_of_mem (f := BaseSpec.base) h))

theorem DerivedFrom_base_declared {P : Program} {k : Nat} {d b : EntityId} (h : DerivedFrom P k d b) :
    b ∈ P.allClassIds := by
  induction h with
  | direct dcls s hmem => exact mem_allClassIds_of_mem_bases P dcls s hmem
  | indirect k dcls m s hmem _ ih => exact ih
  | lift k a b _ ih => exact ih

theorem IsDerivedFrom_base_declared {P : Program} {d b : EntityId} (h : IsDerivedFrom P d b) :
    b ∈ P.allClassIds := by
  obtain ⟨k, hk⟩ := h
  exact DerivedFrom_base_declared hk

theorem isDerivedFrom_declared (P : Program) (d b : EntityId) (h : P.isDerivedFrom d b = true) :
    d ∈ P.allClassIds := by
  obtain ⟨k, hk⟩ := isDerivedFrom_sound P d b h
  clear h
  induction hk with
  | direct dcls s hmem => exact mem_directBases_declared P dcls s hmem
  | indirect k dcls m s hmem _ _ => exact mem_directBases_declared P dcls s hmem
  | lift k a b _ ih => exact ih

theorem isDerivedFrom_complete_fuel (P : Program) (d b : EntityId) (k : Nat)
    (h : DerivedFrom P k d b) (hk : k ≤ 2 * P.size + 1 + 1) : P.isDerivedFrom d b = true :=
  isDerivedFromF_mono _ _ P _ _ (isDerivedFromF_complete P k d b h) hk

/-- Direct bases derive from the class. -/
theorem isDerivedFrom_direct (P : Program) (d : EntityId) (s : BaseSpec) (h : s ∈ P.directBases d) :
    P.isDerivedFrom d s.base = true :=
  isDerivedFrom_complete_fuel P d s.base 1 (.direct d s h) (by omega)

end Program

/-! ## Contexts -/

/-- Where a reference `R` occurs, for the access rules of [class.access].
[class.access.general]/2 and its footnote make access transitive and
cumulative to nested and local classes, so a member of a nested class `E::I`
or of a local class of a member function of `E` occurs in a *member of `E`*. -/
inductive Context where
  /-- `R` occurs in a declaration or body that is a member (direct, nested, or
  local) of class `cls`. -/
  | member (cls : EntityId)
  /-- `R` occurs in a non-member function that is a friend of `cls`
  ([class.friend]/1); the function is not a member of `cls`. -/
  | friendFn (cls : EntityId)
  /-- `R` occurs outside any class member, e.g. at namespace scope. -/
  | nonmember
  deriving Repr, DecidableEq, Inhabited

/-- `[class.access.base]/4`: "R occurs in a direct member or friend of class N". -/
def Context.occursInDirectMemberOf (R : Context) (N : EntityId) : Bool :=
  match R with
  | .member C => C == N
  | _ => false

namespace Program


/-- `R` occurs in a friend of `N`: either in a non-member friend function of
`N`, or in a member of a class that is a friend of `N` ([class.friend]/2). -/
def occursInFriendOf (P : Program) (R : Context) (N : EntityId) : Bool :=
  match R with
  | .member C => P.isFriendClassOf C N
  | .friendFn C => C == N
  | .nonmember => false

/-- `R` occurs in a direct member or friend of `N`. -/
def occursInMemberOrFriendOf (P : Program) (R : Context) (N : EntityId) : Bool :=
  R.occursInDirectMemberOf N || P.occursInFriendOf R N

/-! ## Access of an inherited member ([class.access.base]/1, [class.paths]) -/

/-- [class.access.base]/1 with its footnote: how a member of a base class is
accessible as a member of the derived class, given the access of the
base-specifier. `none`: not accessible even to the derived class (a priv
member of the base). -/
def inheritedMemberAccess (baseAccess : Access) (m : Access) : Option Access :=
  match baseAccess, m with
  | pub, pub => some pub
  | pub, prot => some prot
  | pub, priv => none
  | prot, pub => some prot
  | prot, prot => some prot
  | prot, priv => none
  | priv, pub => some priv
  | priv, prot => some priv
  | priv, priv => none

/-- Table of [class.access.base]/1: rows `(base access, member access, access
in the derived class)`. -/
def inventedAccessTable : List (Access × Access × Option Access) :=
  [(pub, pub, some pub), (pub, prot, some prot), (pub, priv, none),
   (prot, pub, some prot), (prot, prot, some prot), (prot, priv, none),
   (priv, pub, some priv), (priv, prot, some priv), (priv, priv, none)]

theorem inventedAccessTable_complete (a b : Access) :
    (a, b, inheritedMemberAccess a b) ∈ inventedAccessTable := by
  cases a <;> cases b <;> decide

theorem inheritedMemberAccess_never_public_unless (a b : Access) (h : inheritedMemberAccess a b = some pub) :
    a = pub ∧ b = pub := by
  cases a with
  | pub => cases b with
    | pub => exact ⟨rfl, rfl⟩
    | _ => simp [inheritedMemberAccess] at h
  | _ => cases b <;> simp [inheritedMemberAccess] at h

theorem inheritedMemberAccess_ne_none (a b : Access) {c : Access} (h : inheritedMemberAccess a b = some c) :
    ∃ x, inheritedMemberAccess a b = some x := ⟨_, h⟩

/-- Access of a member named `n` *as a member of* class `N`: its declared access
if `N` declares it; otherwise the most permissive access ([class.paths]/1)
inherited along the direct base classes ([class.access.base]/1). `none` if
`N` has no such member. -/
def accessAsMemberOfF : Nat → Program → EntityId → String → Option Access
  | 0, _, _, _ => none
  | k+1, P, N, n =>
    match P.declaredMember? N n with
    | some m => some m.access
    | none =>
      (P.directBases N).foldl
        (fun acc s => Access.maxOption acc
          (accessAsMemberOfF k P s.base n >>= inheritedMemberAccess s.access)) none

/-- Access of a member named `n` as a member of `N`. -/
def accessAsMemberOf (P : Program) (N : EntityId) (n : String) : Option Access :=
  accessAsMemberOfF (P.size + 1) P N n

@[simp] theorem accessAsMemberOfF_zero (P : Program) (N : EntityId) (n : String) :
    accessAsMemberOfF 0 P N n = none := rfl

/-! ## Invented members and accessible base classes ([class.access.base]/4) -/

/-- Best (most permissive) access among a list of base specifications, as
`bestAccess l f = some a` when some `f s` is `some a`; `none` if every one is
`none` (or the list is empty). -/
def bestAccess (l : List BaseSpec) (f : BaseSpec → Option Access) : Option Access :=
  match l with
  | [] => none
  | s :: l => Access.maxOption (f s) (bestAccess l f)

theorem bestAccess_ne_none {l : List BaseSpec} {f : BaseSpec → Option Access}
    {a : Access} (h : bestAccess l f = some a) : ∃ s ∈ l, ∃ b, f s = some b := by
  induction l with
  | nil => simp [bestAccess] at h
  | cons s l ih =>
    simp only [bestAccess] at h
    cases hs : f s with
    | none =>
      rw [hs, Access.maxOption_none_left] at h
      obtain ⟨s', hmem, b, hb⟩ := ih h
      exact ⟨s', List.mem_cons_of_mem _ hmem, b, hb⟩
    | some b => exact ⟨s, List.mem_cons_self, b, hs⟩

theorem bestAccess_mono {l : List BaseSpec} {f g : BaseSpec → Option Access}
    (h : ∀ s ∈ l, (f s = none → g s = none) ∧ ∀ a, f s = some a → ∃ b, g s = some b) :
    (bestAccess l f = none → bestAccess l g = none) ∧ ∀ a, bestAccess l f = some a → ∃ b, bestAccess l g = some b := by
  induction l with
  | nil => simp [bestAccess]
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := h s List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih (fun s' hmem => h s' (List.mem_cons_of_mem _ hmem))
    simp only [bestAccess]
    constructor
    · intro hf
      cases hs : f s with
      | none =>
        rw [hs, Access.maxOption_none_left] at hf
        rw [h1 hs, Access.maxOption_none_left, ih1 hf]
      | some a =>
        obtain ⟨b, hb⟩ := h2 a hs
        cases hb2 : bestAccess l f with
        | none => rw [hs, hb2] at hf; simp [Access.maxOption] at hf
        | some c' => rw [hs, hb2] at hf; simp [Access.maxOption] at hf
    · intro a hf
      cases hs : f s with
      | none =>
        rw [hs, Access.maxOption_none_left] at hf
        rw [h1 hs, Access.maxOption_none_left]
        obtain ⟨b, hb⟩ := ih2 a hf
        exact ⟨_, hb⟩
      | some c =>
        obtain ⟨b, hb⟩ := h2 c hs
        rw [hb]
        cases hbf : bestAccess l f with
        | none =>
          rw [hbf, Access.maxOption_none_right] at hf
          rw [ih1 hbf, Access.maxOption_none_right]
          exact ⟨_, rfl⟩
        | some c' =>
          obtain ⟨b', hb'⟩ := ih2 c' hbf
          rw [hb']
          exact ⟨_, rfl⟩

/-- [class.access.base]/4: the access of an *invented public member* of `B`
as a member of `N`: `some a` if `B` is a base of `N` and the invented member
would have access `a` as a member of `N` (the most permissive access over all
paths, [class.paths]); `none` if `B` is not a base of `N`. -/
def inventedAccessF : Nat → Program → EntityId → EntityId → Option Access
  | 0, _, _, _ => none
  | k+1, P, N, B =>
    bestAccess (P.directBases N) fun s =>
      (if s.base == B then some pub else inventedAccessF k P s.base B) >>= inheritedMemberAccess s.access

/-- The access of an invented public member of `B` as a member of `N`. -/
def inventedAccess (P : Program) (N B : EntityId) : Option Access := inventedAccessF (P.size + 1) P N B

@[simp] theorem inventedAccessF_zero (P : Program) (N B : EntityId) : inventedAccessF 0 P N B = none := rfl

/-- `inventedAccessF` returns `some a` only if `B` really is a base of `N`
([class.access.base]/4 speaks of an invented member *of a base class*). -/
theorem inventedAccessF_some_derives (k : Nat) (P : Program) (N B : EntityId) :
    ∀ {a : Access}, inventedAccessF (k+1) P N B = some a → IsDerivedFrom P N B := by
  induction k generalizing N with
  | zero =>
    intro a h
    obtain ⟨s, hmem, x, hx⟩ := bestAccess_ne_none h
    cases hs : s.base == B with
    | true =>
      have e : s.base = B := beq_iff_eq.mp hs
      exact ⟨1, e ▸ DerivedFrom.direct N s hmem⟩
    | false =>
      rw [hs, if_neg (by decide), inventedAccessF_zero] at hx
      cases hx
  | succ k ih =>
    intro a h
    obtain ⟨s, hmem, x, hx⟩ := bestAccess_ne_none h
    cases hs : s.base == B with
    | true =>
      have e : s.base = B := beq_iff_eq.mp hs
      exact ⟨1, e ▸ DerivedFrom.direct N s hmem⟩
    | false =>
      rw [hs, if_neg (by decide)] at hx
      cases hxb : inventedAccessF (k+1) P s.base B with
      | none => rw [hxb] at hx; simp at hx
      | some y =>
        obtain ⟨k', hk'⟩ := ih _ hxb
        exact ⟨_, DerivedFrom.indirect k' N B s hmem hk'⟩

theorem inventedAccess_some_derives (P : Program) (N B : EntityId) {a : Access}
    (h : inventedAccess P N B = some a) : IsDerivedFrom P N B :=
  inventedAccessF_some_derives _ P N B h

/-- An invented public member of `B` that would be a private or protected
member of `N`: `B` is a base of `N` but not a public one along every path.
Such a member of a private base class is inaccessible as inherited but
accessible directly ([class.access.base]/3, note). -/
def inheritedNonPublic (o : Option Access) : Bool := (o != none) && (o != some pub)

theorem inheritedNonPublic_iff {o : Option Access} :
    inheritedNonPublic o = true ↔ ∃ a, o = some a ∧ a ≠ pub := by
  unfold inheritedNonPublic
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    cases o with
    | none => simp at h
    | some a => exact ⟨a, rfl, by simpa using h.2⟩
  · rintro ⟨a, rfl, ha⟩
    have h1 : (some a != none) = true := by simp
    have h2 : (some a != some pub) = true := by
      simp only [bne_iff_ne]
      exact fun h => ha (Option.some.inj h)
    simp [h1, h2]

/-- One step of the definition of "base class `B` of `N` is accessible at
`R`" ([class.access.base]/4), with the fourth bullet's recursive uses given
by `rec`. Bullets: (1) an invented public member of `B` would be a public
member of `N`; (2) `R` occurs in a direct member or friend of `N` and the
invented member would be a private or protected member of `N`; (3) same with a
class `P'` derived from `N` in whose direct member `R` occurs; (4) there is
a class `S` such that `B` is a base of `S` accessible at `R` and `S` is a base
of `N` accessible at `R`. -/
def baseStep (P : Program) (R : Context) (N B : EntityId) (rec : EntityId → EntityId → Bool) : Bool :=
  (inventedAccess P N B == some pub)
  || ((inheritedNonPublic (inventedAccess P N B)) && P.occursInMemberOrFriendOf R N)
  || ((P.allClassIds.any fun P' =>
      inheritedNonPublic (inventedAccess P P' B) && P.isDerivedFrom P' N && R.occursInDirectMemberOf P'))
  || ((P.allClassIds.any fun S => rec S B && rec N S))

@[simp] theorem baseStep_mono (P : Program) (R : Context) (N B : EntityId) (f g : EntityId → EntityId → Bool)
    (h : ∀ x y, f x y = true → g x y = true) (hs : baseStep P R N B f = true) :
    baseStep P R N B g = true := by
  unfold baseStep at hs ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hs ⊢
  rcases hs with ((h1 | ⟨h2, h3⟩) | ⟨h2, h3⟩) | h4
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr ⟨h2, h3⟩))
  · exact Or.inl (Or.inr ⟨h2, h3⟩)
  · obtain ⟨S, hSmem, hS⟩ := h4
    exact Or.inr ⟨S, hSmem, ⟨h S B hS.1, h N S hS.2⟩⟩

/-- The executable check: fuel-indexed least fixed point of `baseStep`. -/
def baseAccessibleF : Nat → Program → Context → EntityId → EntityId → Bool
  | 0, _, _, _, _ => false
  | k+1, P, R, N, B => baseStep P R N B (baseAccessibleF k P R)

@[simp] theorem baseAccessibleF_zero (P : Program) (R : Context) (N B : EntityId) :
    baseAccessibleF 0 P R N B = false := rfl

theorem baseAccessibleF_mono_succ (k : Nat) (P : Program) (R : Context) (N B : EntityId)
    (h : baseAccessibleF k P R N B = true) : baseAccessibleF (k+1) P R N B = true := by
  cases k with
  | zero => simp at h
  | succ k =>
    simp only [baseAccessibleF] at h ⊢
    exact baseStep_mono P R N B _ _ (fun x y hx => baseAccessibleF_mono_succ k P R x y hx) h

theorem baseAccessibleF_mono (k j : Nat) (P : Program) (R : Context) (N B : EntityId)
    (h : baseAccessibleF k P R N B = true) (hj : k ≤ j) : baseAccessibleF j P R N B = true := by
  induction j with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp hj
    subst hk
    simp at h
  | succ j ih =>
    rcases Nat.lt_or_ge k (j+1) with hlt | hge
    · exact baseAccessibleF_mono_succ j P R N B (ih (by omega))
    · have : k = j + 1 := by omega
      subst this; exact h

/-- The draft's definition, as an inductive relation indexed by derivation
depth ([class.access.base]/4); `lift` lets a derivation count for any larger
depth. -/
inductive BaseAccessible (P : Program) : Nat → Context → EntityId → EntityId → Prop where
  /-- First bullet: an invented public member of `B` would be a public member
  of `N`. -/
  | pub (R : Context) (N B : EntityId) : inventedAccess P N B = some pub → BaseAccessible P 1 R N B
  /-- Second bullet: `B` is a non-public base of `N` and `R` occurs in a direct
  member or friend of `N`. -/
  | friendOfN (R : Context) (N B : EntityId) : inheritedNonPublic (inventedAccess P N B) = true →
      P.occursInMemberOrFriendOf R N = true → BaseAccessible P 1 R N B
  /-- Third bullet: `R` occurs in a direct member or friend of a class `P'`
  derived from `N`, and an invented public member of `B` would be a private
  or protected member of `P'`. -/
  | friendOfDerived (R : Context) (N B P' : EntityId) : inheritedNonPublic (inventedAccess P P' B) = true →
      P.isDerivedFrom P' N = true → R.occursInDirectMemberOf P' = true → BaseAccessible P 1 R N B
  /-- Fourth bullet: through a class `S` that is an accessible base of `N`
  and of which `B` is an accessible base. -/
  | via (d : Nat) (R : Context) (N B S : EntityId) : BaseAccessible P d R S B →
      BaseAccessible P d R N S → BaseAccessible P (d+1) R N B
  | lift (d : Nat) (R : Context) (N B : EntityId) : BaseAccessible P d R N B →
      BaseAccessible P (d+1) R N B

/-- A derivation counts for any larger depth. -/
theorem BaseAccessible.le {P : Program} {k k' : Nat} {R : Context} {N B : EntityId}
    (h : BaseAccessible P k R N B) (hk : k ≤ k') : BaseAccessible P k' R N B := by
  induction k' with
  | zero => cases h <;> simp at hk
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k'+1) with hlt | hge
    · exact .lift _ _ _ _ (ih (by omega))
    · have : k = k' + 1 := by omega
      subst this; exact h

/-- Every positive result of the executable check is justified by the
draft's bullets. -/
theorem baseAccessibleF_sound (k : Nat) (P : Program) (R : Context) (N B : EntityId)
    (h : baseAccessibleF (k+1) P R N B = true) : BaseAccessible P (k+1) R N B := by
  induction k generalizing N B with
  | zero =>
    rw [baseAccessibleF] at h
    simp only [baseStep, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    rcases h with ((h1 | ⟨h2, h3⟩) | h3) | h4
    · exact .pub R N B h1
    · exact .friendOfN R N B h2 h3
    · obtain ⟨P', hmem, hP12, hP3⟩ := h3
      obtain ⟨hP1, hP2⟩ := hP12
      exact .friendOfDerived R N B P' hP1 hP2 hP3
    · cases h4 with
      | intro S hS =>
        obtain ⟨-, hb, hm⟩ := hS
        rw [baseAccessibleF_zero] at hb
        exact absurd hb (by simp)
  | succ k ih =>
    rw [baseAccessibleF] at h
    simp only [baseStep, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    rcases h with ((h1 | ⟨h2, h3⟩) | h3) | h4
    · exact (BaseAccessible.pub R N B h1).le (by omega)
    · exact (BaseAccessible.friendOfN R N B h2 h3).le (by omega)
    · obtain ⟨P', hmem, hP12, hP3⟩ := h3
      obtain ⟨hP1, hP2⟩ := hP12
      exact (BaseAccessible.friendOfDerived R N B P' hP1 hP2 hP3).le (by omega)
    · cases h4 with
      | intro S hS =>
        obtain ⟨-, hb, hm⟩ := hS
        exact .via (k+1) R N B S (ih _ _ hb) (ih _ _ hm)

theorem inheritedNonPublic_some {P : Program} {N B : EntityId}
    (h : inheritedNonPublic (inventedAccess P N B) = true) : ∃ a, inventedAccess P N B = some a := by
  obtain ⟨a, h1, -⟩ := inheritedNonPublic_iff.mp h
  exact ⟨a, h1⟩

/-- Every class mentioned by an accessibility derivation (the accessible base
class, and the intermediate class of the fourth bullet) is in `allClassIds`. -/
theorem BaseAccessible_declared {P : Program} {k : Nat} {R : Context} {N B : EntityId}
    (h : BaseAccessible P k R N B) : B ∈ P.allClassIds := by
  induction h with
  | pub R N B h1 => exact IsDerivedFrom_base_declared (inventedAccess_some_derives P N B h1)
  | friendOfN R N B h2 _ =>
    exact IsDerivedFrom_base_declared (inventedAccess_some_derives P N B (inheritedNonPublic_some h2).choose_spec)
  | friendOfDerived R N B P' h2 h3 _ =>
    exact IsDerivedFrom_base_declared (inventedAccess_some_derives P P' B (inheritedNonPublic_some h2).choose_spec)
  | via d R N B S _ _ ih1 _ => exact ih1
  | lift d R N B _ ih => exact ih

/-- Every derivation of depth at most `k` is found by the check at fuel `k`. -/
theorem baseAccessibleF_complete (P : Program) (R : Context) (N B : EntityId) (k : Nat) :
    BaseAccessible P k R N B → baseAccessibleF k P R N B = true := by
  intro h
  induction h with
  | pub R N B h1 =>
    simp only [baseAccessibleF, baseStep, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq, h1]
    exact Or.inl (Or.inl (Or.inl trivial))
  | friendOfN R N B h2 h3 =>
    simp only [baseAccessibleF, baseStep, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq, h2, h3]
    exact Or.inl (Or.inl (Or.inr ⟨trivial, trivial⟩))
  | friendOfDerived R N B P' h2 h3 h4 =>
    simp only [baseAccessibleF, baseStep, Bool.or_eq_true, List.any_eq_true]
    refine Or.inl (Or.inr ⟨P', isDerivedFrom_declared P P' N h3, ?_⟩)
    rw [h2, h3, h4]; rfl
  | via d R N B S hSB hN ih1 ih2 =>
    simp only [baseAccessibleF, baseStep, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
    exact Or.inr ⟨S, BaseAccessible_declared hN, ⟨ih1, ih2⟩⟩
  | lift d R N B _ ih => exact baseAccessibleF_mono_succ _ P R N B ih

/-- Base class `B` of `N` is accessible at `R` ([class.access.base]/4): some
finite derivation according to the four bullets exists. -/
def AccessibleBase (P : Program) (R : Context) (N B : EntityId) : Prop :=
  ∃ k, BaseAccessible P k R N B

/-- The executable check with fuel `4 · size² + 4`: sound for every program
and complete whenever some derivation has depth at most the fuel. -/
def baseAccessible (P : Program) (R : Context) (N B : EntityId) : Bool :=
  baseAccessibleF (4 * P.size * P.size + 4) P R N B

theorem baseAccessible_sound (P : Program) (R : Context) (N B : EntityId)
    (h : baseAccessible P R N B = true) : AccessibleBase P R N B :=
  ⟨_, baseAccessibleF_sound _ P R N B h⟩

theorem baseAccessible_complete_fuel (P : Program) (R : Context) (N B : EntityId) (k : Nat)
    (h : BaseAccessible P k R N B) (hk : k + 1 ≤ 4 * P.size * P.size + 4) :
    baseAccessible P R N B = true := by
  have := baseAccessibleF_complete P R N B (k+1) (h.le (Nat.le_succ k))
  exact baseAccessibleF_mono _ _ P R N B this hk

/-! ## Accessible members ([class.access.base]/5) -/

/-- The bullets of [class.access.base]/5 for a member `m` *declared* in the
designating class `N`: (2) `m` as a member of `N` is public; (3) private and
`R` occurs in a direct member or friend of `N`; (4) protected and `R` occurs in
a direct member or friend of `N`, or in a member of a class `P'` derived from
`N` (the draft's "where `m` as a member of `P'` is public, private, or
protected" holds for every member). -/
def memberStep (P : Program) (R : Context) (N : EntityId) (m : Member) : Bool :=
  (m.access == pub)
  || ((m.access == priv) && P.occursInMemberOrFriendOf R N)
  || ((m.access == prot) && (P.occursInMemberOrFriendOf R N ||
      (P.allClassIds.any fun P' => P.isDerivedFrom P' N && R.occursInDirectMemberOf P')))

/-- The executable check. `memberAccessibleF k P R N n`: fuel `k` for both
the member recursion and the accessible-base check; a member not declared in
`N` is looked up in the direct bases (fifth bullet). -/
def memberAccessibleF : Nat → Program → Context → EntityId → String → Bool
  | 0, _, _, _, _ => false
  | k+1, P, R, N, n =>
    match P.declaredMember? N n with
    | some m => memberStep P R N m
    | none => P.allClassIds.any fun S =>
        baseAccessibleF k P R N S && memberAccessibleF k P R S n

@[simp] theorem memberAccessibleF_zero (P : Program) (R : Context) (N : EntityId) (n : String) :
    memberAccessibleF 0 P R N n = false := rfl

/-- A member declared in `N`: the check is the bullets of [class.access.base]/5
for the declared member. -/
theorem memberAccessibleF_succ_some (k : Nat) (P : Program) (R : Context) (N : EntityId) (n : String)
    (m : Member) (h : P.declaredMember? N n = some m) :
    memberAccessibleF (k+1) P R N n = memberStep P R N m := by
  rw [memberAccessibleF, h]

/-- A member not declared in `N`: look in the accessible direct bases. -/
theorem memberAccessibleF_succ_none (k : Nat) (P : Program) (R : Context) (N : EntityId) (n : String)
    (h : P.declaredMember? N n = none) :
    memberAccessibleF (k+1) P R N n = (P.allClassIds.any fun S =>
        baseAccessibleF k P R N S && memberAccessibleF k P R S n) := by
  rw [memberAccessibleF, h]

theorem memberAccessibleF_mono_succ (k : Nat) (P : Program) (R : Context) (N : EntityId) (n : String)
    (h : memberAccessibleF k P R N n = true) : memberAccessibleF (k+1) P R N n = true := by
  cases k with
  | zero => simp at h
  | succ k =>
    cases hd : P.declaredMember? N n with
    | some m =>
      rw [memberAccessibleF_succ_some k P R N n m hd] at h
      rw [memberAccessibleF_succ_some (k+1) P R N n m hd]
      exact h
    | none =>
      rw [memberAccessibleF_succ_none k P R N n hd] at h
      rw [memberAccessibleF_succ_none (k+1) P R N n hd]
      simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨S, hmem, hb, hm⟩ := h
      refine List.any_eq_true.mpr ⟨S, hmem, ?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨baseAccessibleF_mono_succ k P R N S hb, memberAccessibleF_mono_succ k P R S n hm⟩

theorem memberAccessibleF_mono (k j : Nat) (P : Program) (R : Context) (N : EntityId) (n : String)
    (h : memberAccessibleF k P R N n = true) (hj : k ≤ j) : memberAccessibleF j P R N n = true := by
  induction j with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp hj
    subst hk
    simp at h
  | succ j ih =>
    rcases Nat.lt_or_ge k (j+1) with hlt | hge
    · exact memberAccessibleF_mono_succ j P R N n (ih (by omega))
    · have : k = j + 1 := by omega
      subst this; exact h

/-- The draft's definition, as an inductive relation indexed by derivation
depth ([class.access.base]/5), for a member `n` designated in class `N`;
`m` is the member declared in `N` under that name. -/
inductive MemberAccessible (P : Program) : Nat → Context → EntityId → String → Prop where
  /-- `m` as a member of `N` is public. -/
  | pub (R : Context) (N : EntityId) (n : String) (m : Member) : m.access = pub →
      P.declaredMember? N n = some m → MemberAccessible P 1 R N n
  /-- `m` as a member of `N` is private and `R` occurs in a direct member or
  friend of `N`. -/
  | privateMember (R : Context) (N : EntityId) (n : String) (m : Member) : m.access = priv →
      P.occursInMemberOrFriendOf R N = true →
      P.declaredMember? N n = some m → MemberAccessible P 1 R N n
  /-- `m` as a member of `N` is protected and `R` occurs in a direct member or
  friend of `N`, or in a member of a class `P'` derived from `N`. -/
  | protectedMember (R : Context) (N : EntityId) (n : String) (m : Member) (P' : EntityId) :
      m.access = prot →
      (P.occursInMemberOrFriendOf R N = true ∨ (P.isDerivedFrom P' N = true ∧ R.occursInDirectMemberOf P' = true)) →
      P.declaredMember? N n = some m → MemberAccessible P 1 R N n
  /-- There is a base class `B` of `N` accessible at `R` and `n` is accessible
  at `R` when designated in `B`. -/
  | viaBase (d : Nat) (R : Context) (N B : EntityId) (n : String) : BaseAccessible P d R N B →
      P.declaredMember? N n = none → MemberAccessible P d R B n → MemberAccessible P (d+1) R N n
  /-- A derivation counts for any larger depth. -/
  | lift (d : Nat) (R : Context) (N : EntityId) (n : String) : MemberAccessible P d R N n →
      MemberAccessible P (d+1) R N n

/-- If the member step is false for every class declaring `n`, the check is
false at every fuel (no class makes `n` accessible to `R`). -/
theorem memberAccessibleF_false_of (P : Program) (R : Context) (n : String)
    (h : ∀ N m, P.declaredMember? N n = some m → memberStep P R N m = false) :
    ∀ k N, memberAccessibleF k P R N n = false := by
  intro k
  induction k with
  | zero => intro N; rfl
  | succ k ih =>
    intro N
    cases hd : P.declaredMember? N n with
    | some m => rw [memberAccessibleF_succ_some k P R N n m hd]; exact h N m hd
    | none =>
      rw [memberAccessibleF_succ_none k P R N n hd]
      refine Bool.eq_false_iff.mpr fun hc => ?_
      rw [List.any_eq_true] at hc
      obtain ⟨S, -, hbm⟩ := hc
      rw [Bool.and_eq_true] at hbm
      obtain ⟨-, hm⟩ := hbm
      rw [ih S] at hm
      exact Bool.noConfusion hm

/-- A derivation counts for any larger depth. -/
theorem MemberAccessible.le {P : Program} {k k' : Nat} {R : Context} {N : EntityId} {n : String}
    (h : MemberAccessible P k R N n) (hk : k ≤ k') : MemberAccessible P k' R N n := by
  induction k' with
  | zero => cases h <;> simp at hk
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k'+1) with hlt | hge
    · exact .lift _ _ _ _ (ih (by omega))
    · have : k = k' + 1 := by omega
      subst this; exact h

/-- Every positive result of the executable check is justified by the
draft's bullets. -/
theorem memberAccessibleF_sound (k : Nat) (P : Program) (R : Context) (N : EntityId) (n : String)
    (h : memberAccessibleF (k+1) P R N n = true) : MemberAccessible P (k+1) R N n := by
  induction k generalizing N n with
  | zero =>
    cases hd : P.declaredMember? N n with
    | some m =>
      rw [memberAccessibleF_succ_some 0 P R N n m hd] at h
      simp only [memberStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
      rcases h with (h1 | ⟨h2, h3⟩) | ⟨h2, h3⟩
      · exact .pub R N n m h1 hd
      · exact .privateMember R N n m h2 h3 hd
      · rcases h3 with h3 | ⟨P', -, hP⟩
        · exact .protectedMember R N n m N h2 (Or.inl h3) hd
        · exact .protectedMember R N n m P' h2 (Or.inr hP) hd
    | none =>
      rw [memberAccessibleF_succ_none 0 P R N n hd] at h
      simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨S, -, hb, hm⟩ := h
      rw [baseAccessibleF_zero] at hb
      exact absurd hb (by simp)
  | succ k ih =>
    cases hd : P.declaredMember? N n with
    | some m =>
      rw [memberAccessibleF_succ_some _ P R N n m hd] at h
      simp only [memberStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
      rcases h with (h1 | ⟨h2, h3⟩) | ⟨h2, h3⟩
      · exact (MemberAccessible.pub R N n m h1 hd).le (by omega)
      · exact (MemberAccessible.privateMember R N n m h2 h3 hd).le (by omega)
      · rcases h3 with h3 | ⟨P', -, hP⟩
        · exact (MemberAccessible.protectedMember R N n m N h2 (Or.inl h3) hd).le (by omega)
        · exact (MemberAccessible.protectedMember R N n m P' h2 (Or.inr hP) hd).le (by omega)
    | none =>
      rw [memberAccessibleF_succ_none (k+1) P R N n hd] at h
      simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨S, hmem, hb, hm⟩ := h
      exact .viaBase (k+1) R N S n (baseAccessibleF_sound k P R N S hb) hd (ih _ _ hm)

/-- Every derivation of depth at most `k` is found by the check at fuel `k`. -/
theorem memberAccessibleF_complete (P : Program) (R : Context) (N : EntityId) (n : String) (k : Nat) :
    MemberAccessible P k R N n → memberAccessibleF k P R N n = true := by
  intro h
  induction h with
  | pub R N n m h1 h2 =>
    simp [memberAccessibleF, h2, memberStep, h1]
  | privateMember R N n m h1 h2 h3 =>
    simp [memberAccessibleF, h3, memberStep, h1, h2]
  | protectedMember R N n m P' h1 h2 h3 =>
    simp only [memberAccessibleF, h3, memberStep, h1]
    rcases h2 with h2 | ⟨h2, h4⟩
    · rw [h2]
      rfl
    · simp only [Bool.or_eq_true]
      refine Or.inr ?_
      show ((prot == prot) && (P.occursInMemberOrFriendOf R N ||
        (P.allClassIds.any fun P' => P.isDerivedFrom P' N && R.occursInDirectMemberOf P'))) = true
      rw [show (prot == prot) = true from rfl, Bool.true_and]
      simp only [Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨P', isDerivedFrom_declared P P' N h2, by simp [h2, h4]⟩)
  | viaBase d R N B n hb hn _ ih =>
    simp only [memberAccessibleF, hn, List.any_eq_true, Bool.and_eq_true]
    exact ⟨B, BaseAccessible_declared hb, baseAccessibleF_complete P R N B d hb, ih⟩
  | lift d R N n _ ih => exact memberAccessibleF_mono_succ _ P R N n ih

/-- Member named `n` is accessible at `R` when designated in class `N`
([class.access.base]/5). -/
def AccessibleMember (P : Program) (R : Context) (N : EntityId) (n : String) : Prop :=
  ∃ k, MemberAccessible P k R N n

/-- The executable check with fuel `4 · size² + 4`. -/
def memberAccessible (P : Program) (R : Context) (N : EntityId) (n : String) : Bool :=
  memberAccessibleF (4 * P.size * P.size + 4) P R N n

theorem memberAccessible_sound (P : Program) (R : Context) (N : EntityId) (n : String)
    (h : memberAccessible P R N n = true) : AccessibleMember P R N n :=
  ⟨_, memberAccessibleF_sound _ P R N n h⟩

theorem memberAccessible_complete_fuel (P : Program) (R : Context) (N : EntityId) (n : String) (k : Nat)
    (h : MemberAccessible P k R N n) (hk : k + 1 ≤ 4 * P.size * P.size + 4) :
    memberAccessible P R N n = true := by
  have := memberAccessibleF_complete P R N n (k+1) (h.le (Nat.le_succ k))
  exact memberAccessibleF_mono _ _ P R N n this hk

end Program

/-- How a member is designated: by a splice-expression, or in a class `N`
found by name lookup ([class.access.base]/5). -/
inductive MemberDesignation where
  /-- `m` is designated by a splice-expression ([expr.prim.splice]). -/
  | splice
  /-- `m` is designated in class `N`: the innermost class of which `m` is
  directly a member for a splice; otherwise the class in whose scope name
  lookup found `m`. -/
  | inClass (N : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- `m` is accessible at `R` under the given designation ([class.access.base]/5:
always accessible when designated by a splice; otherwise the definition). -/
def accessible (P : Program) (R : Context) (d : MemberDesignation) (n : String) : Bool :=
  match d with
  | MemberDesignation.inClass N => Program.memberAccessible P R N n
  | MemberDesignation.splice => true

end CppStd.Classes.Part03

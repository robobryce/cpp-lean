import CppStd.Declarations.Part04.Namespace.UdirOrder

/-!
# [namespace.udecl]: using-declarators in a class hierarchy

Paragraphs 4 (note), 12 and 16 (note) of [namespace.udecl] are statements about
a *class hierarchy*: what a using-declarator in a class `C` names, which of
those declarations are hidden by declarations of `C`, whether they suppress
the implicit declaration of a special member function of `C`, and why they
cannot resolve inherited member ambiguities. This module adds a minimal model
of a class hierarchy (a snapshot of the class definitions of a program) and
derives those statements from it; `Namespace/Udecl.lean` states the rules on
declaration lists.

## The model

* `ClassInfo`: a class with its direct bases, the declarations directly
  inhabiting it, and the using-declarators inhabiting it ([namespace.udecl]).
* `declsNamedIn`: name lookup of a member name in a class ([class.member.lookup],
  first cut): the declarations of the class itself, then, for every
  using-declarator naming that member, the declarations that it names in the
  designated base class, recursively.
-/

namespace CppStd.Declarations.Part04

/-- A using-declarator inhabiting a class: it names the member `name` of the
class with index `base` ([namespace.udecl]/3: the nested-name-specifier names a
base class of the current class). -/
structure MemberUsing where
  /-- Index of the designated (base) class. -/
  base : Nat
  /-- The unqualified-id. -/
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- A class in a snapshot of a program: its direct base classes (by index),
the declarations directly inhabiting it, and the using-declarators inhabiting
it. -/
structure ClassInfo where
  name : String := ""
  /-- Direct base classes, by index. -/
  bases : List Nat := []
  /-- Declarations directly inhabiting the class. -/
  members : List Decl := []
  /-- Using-declarators inhabiting the class. -/
  usings : List MemberUsing := []
  deriving Inhabited

/-- A snapshot of the classes of a program, indexed by position. -/
abbrev ClassTable := List ClassInfo

/-- The class with index `i` (the empty class if out of range). -/
def ClassTable.cls (ct : ClassTable) (i : Nat) : ClassInfo := ct.getD i {}

theorem ClassTable.cls_map (ct : ClassTable) (f : ClassInfo → ClassInfo) {i : Nat} (h : i < ct.length) :
    ClassTable.cls (ct.map f) i = f (ClassTable.cls ct i) := by
  induction ct generalizing i with
  | nil => simp at h
  | cons a as ih => cases i with
    | zero => rfl
    | succ n => exact ih (Nat.succ_lt_succ_iff.mp h)

theorem ClassTable.cls_map_default (ct : ClassTable) (f : ClassInfo → ClassInfo) {i : Nat}
    (h : ct.length ≤ i) : ClassTable.cls (ct.map f) i = {} := by
  induction ct generalizing i with
  | nil => rfl
  | cons a as ih => cases i with
    | zero => simp at h
    | succ n => exact ih (Nat.succ_le_succ_iff.mp h)

theorem ClassTable.cls_set_self (ct : ClassTable) (v : ClassInfo) : ∀ c, c < ct.length →
    ClassTable.cls (ct.set c v) c = v := by
  induction ct with
  | nil => intro c h; simp at h
  | cons a as ih => intro c; cases c with
    | zero => intro; rfl
    | succ n => intro h; exact ih n (Nat.succ_lt_succ_iff.mp h)

/-- Lookup of the member name `n` in class `c` ([class.member.lookup], first
cut): the declarations of `c` named `n`, then, for each using-declarator of
`c` naming `n`, the declarations named in the designated base class,
recursively. The fuel bounds the depth of the chain of using-declarators. -/
def declsNamedIn (ct : ClassTable) : Nat → Nat → String → List Decl
  | 0, _, _ => []
  | fuel + 1, c, n =>
    (ct.cls c).members.filter (·.name == n) ++
      ((ct.cls c).usings.filter (·.name == n)).flatMap (fun u => declsNamedIn ct fuel u.base n)

theorem declsNamedIn_direct (ct : ClassTable) (fuel : Nat) (c : Nat) (n : String) :
    (ct.cls c).members.filter (·.name == n) ⊆ declsNamedIn ct (fuel + 1) c n :=
  fun d hd => List.mem_append_left _ hd

theorem declsNamedIn_nil (ct : ClassTable) (c : Nat) (n : String) : declsNamedIn ct 0 c n = [] := rfl

theorem declsNamedIn_throughUsing (ct : ClassTable) (fuel : Nat) {c : Nat} {u : MemberUsing}
    (hu : u ∈ (ct.cls c).usings) (hn : u.name == n) (d : Decl) (hd : d ∈ declsNamedIn ct fuel u.base n) :
    d ∈ declsNamedIn ct (fuel + 1) c n := by
  simp only [declsNamedIn]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, ?_, hd⟩)
  exact List.mem_filter.mpr ⟨hu, by simpa using hn⟩

mutual
  /-- Structural equality of types, as a Boolean (used instead of the string
  codes of `Pre.lean`, which are not kernel-decidable). -/
  def cppTypeEq : CppType → CppType → Bool
    | .fundamental a, .fundamental b => decide (a = b)
    | .pointer a, .pointer b => qualTypeEq a b
    | .reference k a, .reference k' b => decide (k = k') && qualTypeEq a b
    | .array a n, .array b n' => qualTypeEq a b && decide (n = n')
    | .function r ps v cv ref ne, .function r' ps' v' cv' ref' ne' =>
      qualTypeEq r r' && qualListEq ps ps' && (v == v') && decide (cv = cv') &&
        decide (ref = ref') && (ne == ne')
    | .class_ i, .class_ i' => decide (i = i')
    | .enum i, .enum i' => decide (i = i')
    | .memberPointer c m, .memberPointer c' m' => decide (c = c') && qualTypeEq m m'
    | _, _ => false

  /-- Structural equality of (cv-qualified) types, as a Boolean. -/
  def qualTypeEq : QualType → QualType → Bool
    | .mk cv t, .mk cv' t' => decide (cv = cv') && cppTypeEq t t'

  /-- Structural equality of type lists, as a Boolean. -/
  def qualListEq : List QualType → List QualType → Bool
    | [], [] => true
    | a :: as, b :: bs => qualTypeEq a b && qualListEq as bs
    | _, _ => false

  /-- Structural equality of parameter type lists of declarations, as a
  Boolean. -/
  def cppListEq : List CppType → List CppType → Bool
    | [], [] => true
    | a :: as, b :: bs => cppTypeEq a b && cppListEq as bs
    | _, _ => false
end

/-- Structural equality of parameter type lists of declarations. -/
def typeListEq (a b : Decl) : Bool := cppListEq a.params b.params

/-- Removing a reference from a type ([basic.scope.scope]/4: "after removing
references"). -/
def removeReference (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => r
  | _ => q

/-- [basic.scope.scope]/4: two non-static member functions have corresponding
object parameters if both are implicit object member functions and their
object parameter types are the same, or both are explicit and their types are
the same, or exactly one is implicit (with no ref-qualifier) and the types
agree after removing references. -/
def correspondingObjectParameters (a b : ObjectParam) : Bool :=
  match a, b with
  | .implicit x, .implicit y => qualTypeEq x y
  | .explicit x, .explicit y => qualTypeEq x y
  | .implicit x, .explicit y => qualTypeEq (removeReference x) (removeReference y)
  | .explicit x, .implicit y => qualTypeEq (removeReference x) (removeReference y)

/-- A declaration considered as a member of class `c`: an implicit object
parameter is treated as referring to `c` ([namespace.udecl]/12: "when
considered as members of `C`"). -/
def asMemberOf (c : Nat) (d : Decl) : Decl :=
  match d.objParam with
  | some (.implicit _) => { d with objParam := some (.implicit (QualType.unqual (CppType.class_ { id := c }))) }
  | _ => d

/-- [namespace.udecl]/12, [basic.scope.scope]/4: two declarations of functions
correspond as overloads when they have the same non-object parameter type list
and corresponding object parameters. -/
def correspondingOverloadsInClass (a b : Decl) : Bool :=
  typeListEq a b &&
    (match a.objParam, b.objParam with
     | none, none => true
     | some x, some y => correspondingObjectParameters x y
     | _, _ => false)

/-- Same name, or both constructors (which are named after their class). -/
def sameMemberName (a b : Decl) : Bool := a.name == b.name || (a.isConstructor && b.isConstructor)

/-- [namespace.udecl]/12: a declaration `base` named by a using-declarator in
class `c` is hidden by the declaration `m` of `c` if both declare functions
with the same name and, `base` being considered a member of `c`, they
correspond. -/
def hiddenByMember (c : Nat) (base m : Decl) : Bool :=
  sameMemberName base m && (base.isFunction && m.isFunction &&
    correspondingOverloadsInClass (asMemberOf c base) m)

/-- [namespace.udecl]/12: the set of declarations named by the using-declarator
`u` inhabiting class `c`: the declarations it names in the designated base
class, without the member functions and member function templates of the base
class that, considered as members of `c`, correspond to a declaration of a
function or function template in `c`. -/
def namedThroughUsing (ct : ClassTable) (fuel : Nat) (c : Nat) (u : MemberUsing) : List Decl :=
  (declsNamedIn ct fuel u.base u.name).filter
    (fun d => !(ct.cls c).members.any (fun m => hiddenByMember c d m))

/-! ## Paragraph 12: hiding in a class hierarchy -/

/-- Membership in the set of declarations named by a using-declarator: the
declaration is named in the base class and is not hidden by any declaration
of `c`. -/
theorem namedThroughUsing_mem_iff {ct : ClassTable} {fuel : Nat} {c : Nat} {u : MemberUsing}
    {d : Decl} :
    d ∈ namedThroughUsing ct fuel c u ↔
      d ∈ declsNamedIn ct fuel u.base u.name ∧
        ∀ m ∈ (ct.cls c).members, hiddenByMember c d m = false := by
  simp only [namedThroughUsing, List.mem_filter, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm => by simpa using h2 m hm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm => by simpa using h2 m hm⟩

/-- [namespace.udecl]/12: a declaration is excluded from the set named by a
using-declarator of `c` exactly when some declaration in `c` declares a
function to which it, considered as a member of `c`, corresponds. -/
theorem namedThroughUsing_hidden_iff {ct : ClassTable} {fuel : Nat} {c : Nat} {u : MemberUsing}
    {d : Decl} (hd : d ∈ declsNamedIn ct fuel u.base u.name) :
    d ∉ namedThroughUsing ct fuel c u ↔
      d.isFunction = true ∧ ∃ m ∈ (ct.cls c).members, m.isFunction ∧
        sameMemberName d m ∧ correspondingOverloadsInClass (asMemberOf c d) m = true := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => h ?_
    rw [namedThroughUsing_mem_iff]
    refine ⟨hd, fun m hm => ?_⟩
    simp only [hiddenByMember]
    cases hnm : sameMemberName d m <;> cases hf : d.isFunction <;> cases hmf : m.isFunction <;>
      simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true]
    cases hc2 : correspondingOverloadsInClass (asMemberOf c d) m
    · rfl
    · exact absurd ⟨hf, m, hm, hmf ▸ rfl, hnm ▸ rfl, hc2 ▸ rfl⟩ hc
  · intro ⟨hdf, m, hm, hmf, hnm, hc⟩ hmem
    have h := (namedThroughUsing_mem_iff.mp hmem).2 m hm
    simp [hiddenByMember, hmf, hc, hnm, hdf] at h

/-- [namespace.udecl]/12: only functions and function templates are hidden; a
data member, enumerator or type named by a using-declarator of `c` is in the
set of declarations named by it. -/
theorem namedThroughUsing_of_nonFunction {ct : ClassTable} {fuel : Nat} {c : Nat}
    {u : MemberUsing} {d : Decl} (hd : d ∈ declsNamedIn ct fuel u.base u.name)
    (hf : ¬d.isFunction) : d ∈ namedThroughUsing ct fuel c u := by
  rw [namedThroughUsing_mem_iff]
  refine ⟨hd, fun m _ => ?_⟩
  simp [hiddenByMember, hf, Bool.false_and]

/-- [namespace.udecl]/12: hiding is decided by comparing the base declaration,
considered as a member of `c`, with the declarations of `c`. -/
theorem hiddenByMember_spec (c : Nat) (base m : Decl) :
    hiddenByMember c base m = true ↔
      sameMemberName base m ∧ base.isFunction ∧ m.isFunction ∧
        correspondingOverloadsInClass (asMemberOf c base) m = true := by
  simp [hiddenByMember, and_assoc]

/-- A member function of `c` with a different parameter list does not hide a
base member function. -/
theorem hiddenByMember_differs_params {c : Nat} {base m : Decl}
    (h : ¬cppListEq (asMemberOf c base).params m.params) :
    hiddenByMember c base m = false := by
  simp only [hiddenByMember, correspondingOverloadsInClass, typeListEq,
    Bool.eq_false_iff.mpr h]
  simp

/-! ## The example of [namespace.udecl]/12 -/

namespace UdeclClassExamples

/-- A non-static member function `n` of class `cls` with parameter types
`ps`, declaring entity `e`. -/
def memberFn (n : String) (e : Nat) (ps : List CppType) (cls : Nat) : Decl :=
  { name := n, kind := .function false, entity := e, params := ps,
    objParam := some (.implicit (QualType.unqual (CppType.class_ { id := cls }))) }

/-- A non-static member function `n` with an explicit object parameter. -/
def explicitMemberFn (n : String) (e : Nat) (ps : List CppType) (obj : QualType) : Decl :=
  { name := n, kind := .function false, entity := e, params := ps, objParam := some (.explicit obj) }

/-- `struct B { virtual void f(int); virtual void f(char); void g(int); void h(int);
void i(); void j(); };` -/
def classB : ClassInfo :=
  { name := "B", members :=
      [ memberFn "f" 1 [CppType.fundamental .int] 0
      , memberFn "f" 2 [CppType.fundamental .char] 0
      , memberFn "g" 3 [CppType.fundamental .int] 0
      , memberFn "h" 4 [CppType.fundamental .int] 0
      , memberFn "i" 5 [] 0
      , memberFn "j" 6 [] 0 ] }

/-- The reference `B&`. -/
def bRef : QualType := QualType.unqual (CppType.reference .lvalue (CppType.class_ { id := 0 }))
/-- The reference `D&`. -/
def dRef : QualType := QualType.unqual (CppType.reference .lvalue (CppType.class_ { id := 1 }))

/-- `struct D : B { using B::f; void f(int); using B::g; void g(char); using B::h;
void h(int); using B::i; void i(this B&); using B::j; void j(this D&); };` -/
def classD : ClassInfo :=
  { name := "D", bases := [0],
    members :=
      [ memberFn "f" 7 [CppType.fundamental .int] 1
      , memberFn "g" 8 [CppType.fundamental .char] 1
      , memberFn "h" 9 [CppType.fundamental .int] 1
      , explicitMemberFn "i" 10 [] bRef
      , explicitMemberFn "j" 11 [] dRef ],
    usings := [⟨0, "f"⟩, ⟨0, "g"⟩, ⟨0, "h"⟩, ⟨0, "i"⟩, ⟨0, "j"⟩] }

/-- The snapshot with `B` at index 0 and `D` at index 1. -/
def table : ClassTable := [classB, classD]

/-- `D`'s using-declarator for `B::f`. -/
def usingF : MemberUsing := ⟨0, "f"⟩
/-- `D`'s using-declarator for `B::g`. -/
def usingG : MemberUsing := ⟨0, "g"⟩
/-- `D`'s using-declarator for `B::h`. -/
def usingH : MemberUsing := ⟨0, "h"⟩
/-- `D`'s using-declarator for `B::i`. -/
def usingI : MemberUsing := ⟨0, "i"⟩
/-- `D`'s using-declarator for `B::j`. -/
def usingJ : MemberUsing := ⟨0, "j"⟩

-- `using B::f;`: `B::f(int)` is hidden by `D::f(int)`; `B::f(char)` remains.
#guard namedThroughUsing table 2 1 usingF == [memberFn "f" 2 [CppType.fundamental .char] 0]

-- `using B::g;`: `D::g(char)` does not hide `B::g(int)`.
#guard namedThroughUsing table 2 1 usingG == [memberFn "g" 3 [CppType.fundamental .int] 0]

-- `using B::h;`: `D::h(int)` hides `B::h(int)`.
#guard namedThroughUsing table 2 1 usingH == []

-- `using B::i;`: `D::i(this B&)` does not hide `B::i()`.
#guard namedThroughUsing table 2 1 usingI == [memberFn "i" 5 [] 0]

-- `using B::j;`: `D::j(this D&)` hides `B::j()`.
#guard namedThroughUsing table 2 1 usingJ == []

/-- `D::h(int)` hides `B::h(int)`: considered as a member of `D`, the implicit
object parameter of `B::h(int)` is `D&`, so the declarations correspond. -/
theorem h_hides : hiddenByMember 1 (memberFn "h" 4 [CppType.fundamental .int] 0)
    (memberFn "h" 9 [CppType.fundamental .int] 1) = true := by
  decide

/-- `D::j(this D&)` hides `B::j()`: exactly one has an explicit object
parameter and the types agree after removing references. -/
theorem j_hides : hiddenByMember 1 (memberFn "j" 6 [] 0) (explicitMemberFn "j" 11 [] dRef) = true := by
  decide

/-- `D::i(this B&)` does not hide `B::i()`: after removing references the
object parameter types `D&` and `B&` differ. -/
theorem i_doesNotHide : hiddenByMember 1 (memberFn "i" 5 [] 0) (explicitMemberFn "i" 10 [] bRef) = false := by
  decide

/-- `D::g(char)` does not hide `B::g(int)`: the parameter lists differ. -/
theorem g_doesNotHide : hiddenByMember 1 (memberFn "g" 3 [CppType.fundamental .int] 0)
    (memberFn "g" 8 [CppType.fundamental .char] 1) = false := by decide

/-- `D::f(int)` hides `B::f(int)` and overrides it; `B::f(char)` is not hidden. -/
theorem f_hides_int : hiddenByMember 1 (memberFn "f" 1 [CppType.fundamental .int] 0)
    (memberFn "f" 7 [CppType.fundamental .int] 1) = true := by decide
theorem f_keeps_char : hiddenByMember 1 (memberFn "f" 2 [CppType.fundamental .char] 0)
    (memberFn "f" 7 [CppType.fundamental .int] 1) = false := by decide

/-- The calls of the example: `p->f(1)` selects `D::f(int)` and `p->g(1)`
selects `B::g(int)`, since the hidden declarations are not candidates. -/
theorem f_selects_D : resolveOverloaded (namedThroughUsing table 2 1 usingF ++
    (table.cls 1).members.filter (·.name == "f")) [.int] =
    .selected (memberFn "f" 7 [CppType.fundamental .int] 1) := by
  show resolveOverloaded [memberFn "f" 2 [CppType.fundamental .char] 0,
    memberFn "f" 7 [CppType.fundamental .int] 1] [.int] = _
  exact resolveOverloaded_strictMin_selected [memberFn "f" 2 [CppType.fundamental .char] 0]
    (memberFn "f" 7 [CppType.fundamental .int] 1) [] [.int] 0 rfl
    (by
      intro e he
      rcases List.mem_append.mp he with he | he
      · rw [List.mem_singleton.mp he]; exact candidateRank_ne rfl (by decide)
      · simp at he)
    (fun e he s hs => Nat.zero_le s)

theorem g_selects_B : resolveOverloaded (namedThroughUsing table 2 1 usingG ++
    (table.cls 1).members.filter (·.name == "g")) [.int] =
    .selected (memberFn "g" 3 [CppType.fundamental .int] 0) := by
  show resolveOverloaded [memberFn "g" 3 [CppType.fundamental .int] 0,
    memberFn "g" 8 [CppType.fundamental .char] 1] [.int] = _
  exact resolveOverloaded_strictMin_selected [] (memberFn "g" 3 [CppType.fundamental .int] 0)
    [memberFn "g" 8 [CppType.fundamental .char] 1] [.int] 0 rfl
    (by
      intro e he
      rcases List.mem_append.mp he with he | he
      · simp at he
      · rw [List.mem_singleton.mp he]; exact candidateRank_ne rfl (by decide))
    (fun e he s hs => Nat.zero_le s)

/-- The inherited constructors of the example: `struct B1 { B1(int); };
struct B2 { B2(int); }; struct D1 : B1, B2 { using B1::B1; using B2::B2; };` -/
def ctorB1 : Decl := { name := "B1", kind := .constructor, entity := 12, params := [CppType.fundamental .int] }
def ctorB2 : Decl := { name := "B2", kind := .constructor, entity := 13, params := [CppType.fundamental .int] }
def ctorD2 : Decl := { name := "D2", kind := .constructor, entity := 14, params := [CppType.fundamental .int] }

/-- The snapshot: `0 = B1`, `1 = B2`, `2 = D1`, `3 = D2`. -/
def ctorTable : ClassTable :=
  [ { name := "B1", members := [ctorB1] }
  , { name := "B2", members := [ctorB2] }
  , { name := "D1", bases := [0, 1], usings := [⟨0, "B1"⟩, ⟨1, "B2"⟩] }
  , { name := "D2", bases := [0, 1], members := [ctorD2], usings := [⟨0, "B1"⟩, ⟨1, "B2"⟩] } ]

/-- The constructors named in `D1`: `B1(int)` and `B2(int)`. -/
theorem d1_inheritsBoth :
    (((namedThroughUsing ctorTable 2 2 ⟨0, "B1"⟩) ++ (namedThroughUsing ctorTable 2 2 ⟨1, "B2"⟩)).map
      (·.entity)) = [12, 13] := by decide

/-- `D1 d1(0)` is an error: overload resolution over the inherited constructors
is ambiguous. -/
theorem d1_ambiguous :
    ∃ ds, resolveOverloaded ((namedThroughUsing ctorTable 2 2 ⟨0, "B1"⟩) ++
      (namedThroughUsing ctorTable 2 2 ⟨1, "B2"⟩)) [.int] = .ambiguous ds ∧
      ctorB1 ∈ ds ∧ ctorB2 ∈ ds :=
  resolveOverloaded_sameSignature_ambiguous [.int] 0 (by decide) (by decide)

/-- `D2(int)` hides both `B1(int)` and `B2(int)` ([namespace.udecl]/12). -/
theorem d2_hidesBoth :
    namedThroughUsing ctorTable 2 3 ⟨0, "B1"⟩ == [] ∧
      namedThroughUsing ctorTable 2 3 ⟨1, "B2"⟩ == [] := by decide

/-- `D2 d2(0)` calls `D2::D2(int)`: it is the only candidate. -/
theorem d2_callsOwn : resolveOverloaded (namedThroughUsing ctorTable 2 3 ⟨0, "B1"⟩ ++
    (namedThroughUsing ctorTable 2 3 ⟨1, "B2"⟩) ++ (ctorTable.cls 3).members) [.int] =
    .selected ctorD2 := by
  show resolveOverloaded [ctorD2] [.int] = _
  exact resolveOverloaded_strictMin_selected [] ctorD2 [] [.int] 0 rfl
    (by intro e he; rw [List.append_nil] at he; simp at he)
    (fun e he s hs => Nat.zero_le s)

end UdeclClassExamples

/-! ## Paragraph 4 (note): implicit special member declarations -/

/-- Whether a declaration inhabiting a class suppresses the implicit
declaration of the special member function of kind `k` of that class
([class.default.ctor]/1: any user-declared constructor suppresses the implicit
default constructor; [class.dtor]/1: a user-declared destructor suppresses the
destructor; [class.copy.ctor]/1, [class.copy.assign]/1, first cut: any
constructor, destructor or assignment operator suppresses the copy and move
constructors and assignment operators). -/
def suppressesImplicit (k : SpecialMemberKind) (m : Decl) : Bool :=
  match k with
  | .defaultConstructor => m.isConstructor
  | .destructor => m.kind == .destructor
  | .copyConstructor | .moveConstructor | .copyAssignment | .moveAssignment =>
    m.isConstructor || m.kind == .destructor || m.name == "operator="

/-- Whether the implicit declaration of the special member function `k` of
class `c` is suppressed: only the declarations inhabiting `c` itself count;
declarations reached through a using-declarator of `c` name members of a
base class and are not declarations inhabiting `c`. -/
def implicitSuppressed (ct : ClassTable) (c : Nat) (k : SpecialMemberKind) : Bool :=
  ((ct.cls c).members).any (suppressesImplicit k)

/-- [namespace.udecl]/4 note: a using-declarator naming a member function of a
base class does not suppress the implicit declaration of a special member
function in the derived class, even if their signatures are the same: the
suppression depends only on the declarations inhabiting the class, not on its
using-declarators nor on the members they name. -/
theorem implicitSuppressed_congr {ct₁ ct₂ : ClassTable} {c : Nat} {k : SpecialMemberKind}
    (h : (ct₁.cls c).members = (ct₂.cls c).members) :
    implicitSuppressed ct₁ c k = implicitSuppressed ct₂ c k := by
  simp only [implicitSuppressed, h]

/-- Adding a using-declarator to a class never changes whether an implicit
special member function is suppressed. -/
theorem implicitSuppressed_addUsing (ct : ClassTable) (c : Nat) (k : SpecialMemberKind)
    (u : MemberUsing) (hc : c < ct.length) :
    implicitSuppressed (ct.set c { (ct.cls c) with usings := u :: (ct.cls c).usings }) c k =
      implicitSuppressed ct c k := by
  refine implicitSuppressed_congr (c := c) (k := k) ?_
  have h := ClassTable.cls_set_self ct (v := { (ct.cls c) with usings := u :: (ct.cls c).usings }) c
    (by simpa using hc)
  rw [h]

/-- A class whose only constructor-like declarations are using-declarators
naming constructors of a base class still gets an implicitly declared default
constructor ([class.default.ctor]/1, [namespace.udecl]/4 note). -/
theorem inheritedCtor_doesNotSuppressDefaultCtor :
    implicitSuppressed UdeclClassExamples.ctorTable 2 .defaultConstructor = false := by
  decide

/-- `D2` declares a constructor, so its implicit default constructor is
suppressed; its using-declarators play no role in that. -/
theorem ownCtor_suppressesDefaultCtor :
    implicitSuppressed UdeclClassExamples.ctorTable 3 .defaultConstructor = true := by
  decide

/-- `B::f(int)` named by `D`'s using-declarator has the same parameter list as
`D::f(int)`; it is not a declaration of `D`, so it does not suppress anything
that `D::f(int)`'s absence would not suppress. -/
theorem namedBaseMember_notOwnDeclaration :
    ∀ d ∈ namedThroughUsing UdeclClassExamples.table 2 1 UdeclClassExamples.usingG,
      ∀ m ∈ (UdeclClassExamples.table.cls 1).members, m.entity ≠ d.entity := by
  decide

/-! ## Paragraph 16 (note): inherited member ambiguities -/

/-- The chains of base-class edges leading src class `src` to class `target`
(one list per subobject of `target` in an object of `src`), for a base
relation `basesOf`. -/
def subobjectPaths (basesOf : Nat → List Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, src, target =>
    if src == target then [[]]
    else (basesOf src).flatMap (fun b => (subobjectPaths basesOf fuel b target).map (b :: ·))

/-- The number of subobjects of class `target` in an object of class `src`. -/
def subobjectCount (basesOf : Nat → List Nat) (fuel : Nat) (src target : Nat) : Nat :=
  (subobjectPaths basesOf fuel src target).length

/-- The paths depend only on the base relation. -/
theorem subobjectPaths_congr {f g : Nat → List Nat} (h : ∀ i, f i = g i) (fuel : Nat) :
    ∀ src target, subobjectPaths f fuel src target = subobjectPaths g fuel src target := by
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro src target
    simp only [subobjectPaths]
    rw [h src]
    split
    · rfl
    · simp only [ih]

/-- [class.member.lookup]/2: a subobject of class `A` of an object of class `D`
is *ambiguous* if `D` has more than one subobject of `A`. -/
def isAmbiguousBase (basesOf : Nat → List Nat) (fuel : Nat) (src target : Nat) : Bool :=
  1 < subobjectCount basesOf fuel src target

/-- [namespace.udecl]/16 note: a using-declarator designates a base class
member, not a member subobject, so it cannot resolve inherited member
ambiguities: the number of subobjects of the declaring class is a property of
the base relation alone and is unchanged by any using-declarator. -/
theorem isAmbiguousBase_congr {f g : Nat → List Nat} (h : ∀ i, f i = g i) (fuel : Nat)
    (src target : Nat) :
    isAmbiguousBase f fuel src target = isAmbiguousBase g fuel src target := by
  simp only [isAmbiguousBase, subobjectCount, subobjectPaths_congr h fuel]
  rfl

/-- Whether a member declaration was found through a using-declarator or
directly does not change its *declaring class*: the class whose declarations
contain it. -/
def declaringClasses (ct : ClassTable) (d : Decl) : List Nat :=
  (List.range ct.length).filter (fun i => (ct.cls i).members.any (fun m => m.entity == d.entity))

/-- Accessing a member through a class in which the member's declaring class is
an ambiguous base is ill-formed, even if the member was named by a
using-declarator of an unambiguous intermediate class. -/
def memberAccessConformance (basesOf : Nat → List Nat) (fuel : Nat) (objClass : Nat)
    (declaringClass : Nat) : Conformance :=
  if isAmbiguousBase basesOf fuel objClass declaringClass then .illFormed else .wellFormed

namespace UdeclAmbiguityExamples

open UdeclClassExamples (memberFn)

/-- `struct A { int x(); }; struct B : A { }; struct C : A { using A::x; int x(int); };
struct D : B, C { using C::x; int x(double); };` -/
def ambTable : ClassTable :=
  [ { name := "A", members := [memberFn "x" 20 [] 0] }
  , { name := "B", bases := [0] }
  , { name := "C", bases := [0], members := [memberFn "x" 21 [CppType.fundamental .int] 2], usings := [⟨0, "x"⟩] }
  , { name := "D", bases := [1, 2], members := [memberFn "x" 22 [CppType.fundamental .double] 3], usings := [⟨2, "x"⟩] } ]

/-- `A::x`. -/
def aX : Decl := memberFn "x" 20 [] 0

/-- `D`'s using-declarator designates `C`, but the member it names is declared
in `A`: `A::x` is found through `C`'s own using-declarator. -/
theorem aX_in_A : aX ∈ declsNamedIn ambTable 2 0 "x" := by
  show aX ∈ _ ++ _
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by rfl⟩)
  exact List.mem_cons.mpr (Or.inl rfl)

theorem aX_in_C : aX ∈ declsNamedIn ambTable 2 2 "x" :=
  declsNamedIn_throughUsing ambTable 1 (c := 2) (u := ⟨0, "x"⟩) (n := "x") (d := aX)
    (by decide) rfl (by
      show aX ∈ _ ++ _
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by rfl⟩)
      exact List.mem_cons.mpr (Or.inl rfl))

/-- `D`'s using-declarator designates `C`, but the member it names is declared
in `A`: `A::x` is found through `C`'s own using-declarator, and the class
whose declarations contain it is `A`. -/
theorem designated_isC_declared_isA :
    aX ∈ declsNamedIn ambTable 3 3 "x" ∧ declaringClasses ambTable aX = [0] := by
  refine ⟨declsNamedIn_throughUsing ambTable 2 (c := 3) (u := ⟨2, "x"⟩) (n := "x") (d := aX)
    (by decide) rfl aX_in_C, ?_⟩
  decide

/-- `A` is an ambiguous base of `D`: there are two subobjects, through `B` and
through `C`. -/
theorem a_isAmbiguousBase : subobjectCount (fun i => (ambTable.cls i).bases) 4 3 0 = 2 := by decide

/-- The hierarchy stripped of all members and using-declarators. -/
def stripped : ClassTable := ambTable.map (fun c => { name := c.name, bases := c.bases })

/-- `A` is an ambiguous base of `D` whether or not the classes have
using-declarators: the number of subobjects depends only on the base
relation, which the using-declarators do not change. -/
theorem a_isAmbiguousBase_withoutUsings :
    isAmbiguousBase (fun i => (ambTable.cls i).bases) 4 3 0 =
      isAmbiguousBase (fun i => (stripped.cls i).bases) 4 3 0 :=
  isAmbiguousBase_congr (fuel := 4) (by
    intro i
    rcases Nat.lt_or_ge i ambTable.length with h | h
    · rw [stripped, ClassTable.cls_map _ _ h]
    · rw [stripped, ClassTable.cls_map_default _ _ h, ← List.map_id ambTable,
        ClassTable.cls_map_default _ _ h]) 3 0

/-- Thus the access is ill-formed: the using-declarator cannot resolve the
inherited member ambiguity. -/
theorem x_access_illFormed :
    memberAccessConformance (fun i => (ambTable.cls i).bases) 4 3 0 = .illFormed := by
  decide

/-- `A::x` is also an ambiguous base for a class related to `A` by a single
path only through `B`; `A` is not ambiguous there. -/
theorem a_notAmbiguousBase_inC : subobjectCount (fun i => (ambTable.cls i).bases) 4 2 0 = 1 := by
  decide

end UdeclAmbiguityExamples

end CppStd.Declarations.Part04

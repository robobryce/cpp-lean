import CppStd.Classes.Part02.Model
import CppStd.Grammar.Rules

/-!
# [class.conv] Conversions
-/

namespace CppStd.Classes.Part02

/-! ## [class.conv.general] General -/

/-- [class.conv.general]/1: a user-defined conversion is specified by a
constructor or by a conversion function. -/
inductive UserDefinedConversion where
  /-- Conversion by constructor ([class.conv.ctor]): to the class of the
  constructor. -/
  | byConstructor (cls : ClassId) (ctor : ClassMember)
  /-- Conversion by conversion function ([class.conv.fct]): from the class
  of the function to its conversion-type-id. -/
  | byConversionFunction (cls : ClassId) (f : ClassMember)
  deriving Inhabited

/-- The target type of a user-defined conversion. -/
def UserDefinedConversion.target : UserDefinedConversion → QualType
  | .byConstructor cls _ => .unqual (.class_ cls)
  | .byConversionFunction _ f => f.convType.getD (.unqual (.fundamental .void))

/-- The source types of a user-defined conversion: the parameter types of a
constructor (if any), or the class of a conversion function. -/
def UserDefinedConversion.sourceTypes : UserDefinedConversion → List QualType
  | .byConstructor _ c => c.params
  | .byConversionFunction cls _ => [.unqual (.class_ cls)]

/-- Where user-defined conversions are used ([class.conv.general]/1). -/
inductive ConversionUse where
  /-- Implicit type conversions ([conv]). -/
  | implicitTypeConversion
  /-- Initialization ([dcl.init]). -/
  | initialization
  /-- Explicit type conversions ([expr.type.conv], [expr.cast], [expr.static.cast]). -/
  | explicitTypeConversion
  deriving Repr, DecidableEq, Inhabited

/-- A request to convert values of the source types to a target type. -/
structure ConversionRequest where
  source : List QualType
  target : QualType
  use : ConversionUse
  deriving Inhabited

/-- A constructor or conversion function specifies the conversion requested
by `r` if it converts `r`'s source types to `r`'s target. -/
def UserDefinedConversion.specifies (u : UserDefinedConversion) (r : ConversionRequest) : Bool :=
  u.sourceTypes == r.source && u.target == r.target

/-- User-defined conversions are used for implicit type conversions, for
initialization and for explicit type conversions alike: the use does not
restrict which conversions exist ([class.conv.general]/1). -/
theorem UserDefinedConversion.specifies_ignores_use (u : UserDefinedConversion)
    (r r' : ConversionRequest) (h : r.source = r'.source) (h' : r.target = r'.target) :
    u.specifies r = u.specifies r' := by simp [UserDefinedConversion.specifies, h, h']

/-- Every use is served by the same conversions. -/
theorem specifies_all_uses (u : UserDefinedConversion) (s : List QualType) (t : QualType) :
    (∃ use : ConversionUse, u.specifies { source := s, target := t, use }) →
      ∀ use : ConversionUse, u.specifies { source := s, target := t, use } := by
  rintro ⟨use, h⟩ use'
  exact (UserDefinedConversion.specifies_ignores_use u _ _ rfl rfl).symm.trans h |>.trans rfl

/-! ### Ambiguity and access ([class.conv.general]/2) -/

/-- A candidate user-defined conversion for a request. -/
structure Candidate where
  /-- The conversion. -/
  conversion : UserDefinedConversion
  /-- Whether it is viable for the request ([over.match.copy], [over.match.conv]). -/
  viable : Bool
  /-- Whether the conversion is accessible from the point of use ([class.access]). -/
  accessible : Bool := true
  deriving Inhabited

/-- [class.conv.general]/2: user-defined conversions are applied only where
they are unambiguous: at most one viable candidate. -/
def Candidate.unambiguous (cs : List Candidate) : Bool :=
  (cs.filter (·.viable)).length ≤ 1

/-- Number of viable candidates. -/
def Candidate.countViable : List Candidate → Nat
  | [] => 0
  | c :: l => (if c.viable then 1 else 0) + Candidate.countViable l

/-- The first viable candidate, if any. -/
def Candidate.firstViable : List Candidate → Option Candidate
  | [] => none
  | c :: l => if c.viable then some c else Candidate.firstViable l

/-- Outcome of looking for a user-defined conversion. -/
inductive Candidate.Resolution where
  /-- The unique viable conversion, which is accessible. -/
  | ok (c : Candidate)
  /-- No viable conversion. -/
  | noViable
  /-- More than one viable conversion. -/
  | ambiguous
  /-- The selected conversion is not accessible. -/
  | inaccessible (c : Candidate)
  deriving Inhabited

/-- Ambiguity resolution: the first stage of applying a user-defined
conversion ([class.conv.general]/2, [class.member.lookup]). -/
def Candidate.resolve (cs : List Candidate) : Candidate.Resolution :=
  if Candidate.countViable cs = 0 then .noViable
  else if Candidate.countViable cs = 1 then .ok ((Candidate.firstViable cs).getD (default : Candidate))
  else .ambiguous

/-- Access control is applied after ambiguity resolution ([class.conv.general]/2):
accessibility is examined only for the selected conversion. -/
def Candidate.check (cs : List Candidate) : Candidate.Resolution :=
  match Candidate.resolve cs with
  | .ok c => if c.accessible then .ok c else .inaccessible c
  | r => r

/-- Setting the accessibility of every candidate. -/
def Candidate.setAccess (acc : Candidate → Bool) (cs : List Candidate) : List Candidate :=
  cs.map (fun c => { c with accessible := acc c })

theorem Candidate.countViable_setAccess (l : List Candidate) (acc : Candidate → Bool) :
    Candidate.countViable (Candidate.setAccess acc l) = Candidate.countViable l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [Candidate.setAccess] at ih ⊢
    simp only [List.map_cons, Candidate.countViable]
    rw [ih]

theorem Candidate.firstViable_setAccess (l : List Candidate) (acc : Candidate → Bool) :
    Candidate.firstViable (Candidate.setAccess acc l) =
      (Candidate.firstViable l).map (fun c => { c with accessible := acc c }) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [Candidate.setAccess] at ih ⊢
    simp only [List.map_cons, Candidate.firstViable]
    rw [ih]
    cases hc : c.viable <;> simp [hc]

/-- With exactly one viable candidate there is a first viable candidate. -/
theorem Candidate.firstViable_getD : ∀ (l : List Candidate),
    Candidate.countViable l = 1 → ∃ c, Candidate.firstViable l = some c := by
  intro l
  induction l with
  | nil => intro h; simp [Candidate.countViable] at h
  | cons c l ih =>
    intro h
    simp only [Candidate.countViable] at h
    cases hc : c.viable with
    | true => exact ⟨c, by simp [Candidate.firstViable, hc]⟩
    | false =>
      rw [hc] at h
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨c', hc'⟩ := ih (by omega)
      exact ⟨c', by simp [Candidate.firstViable, hc, hc']⟩

/-- The kind of outcome, ignoring the candidate it carries. -/
def Candidate.Resolution.shape : Candidate.Resolution → Nat
  | .ok _ => 0
  | .noViable => 1
  | .ambiguous => 2
  | .inaccessible _ => 3

/-- Changing the accessibility of candidates never changes which kind of
outcome ambiguity resolution produces: access control is applied only
afterwards. -/
theorem Candidate.resolve_independent_of_access (cs : List Candidate) (acc : Candidate → Bool) :
    (Candidate.resolve (Candidate.setAccess acc cs)).shape = (Candidate.resolve cs).shape := by
  have h1 := Candidate.countViable_setAccess cs acc
  have h2 := Candidate.firstViable_setAccess cs acc
  simp only [Candidate.resolve, h1, Candidate.Resolution.shape]
  cases h : Candidate.countViable cs with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨c, hc⟩ := Candidate.firstViable_getD cs h
      rw [hc] at h2
      simp [h2]
    | succ n => simp

/-- With exactly one viable candidate the outcome is `ok` of a candidate. -/
theorem Candidate.resolve_ok_of_unique (cs : List Candidate) (h : Candidate.countViable cs = 1) :
    ∃ c, Candidate.resolve cs = .ok c := by
  obtain ⟨c, hc⟩ := Candidate.firstViable_getD cs h
  exact ⟨c, by simp [Candidate.resolve, h, hc]⟩

/-- The first viable candidate is a member of the list. -/
theorem Candidate.firstViable_mem : ∀ (l : List Candidate) (c : Candidate),
    Candidate.firstViable l = some c → c ∈ l := by
  intro l
  induction l with
  | nil => intro c h; simp [Candidate.firstViable] at h
  | cons d l ih =>
    intro c h
    simp only [Candidate.firstViable] at h
    cases hd : d.viable with
    | false =>
      rw [hd] at h
      simp only [Bool.false_eq_true, ite_false] at h
      exact List.mem_cons_of_mem _ (ih c h)
    | true =>
      rw [hd] at h
      simp only [hd, ite_true, Option.some.injEq] at h
      simp [h]

/-- The first viable candidate is viable. -/
theorem Candidate.firstViable_viable : ∀ (l : List Candidate) (c : Candidate),
    Candidate.firstViable l = some c → c.viable = true := by
  intro l
  induction l with
  | nil => intro c h; simp [Candidate.firstViable] at h
  | cons d l ih =>
    intro c h
    simp only [Candidate.firstViable] at h
    cases hd : d.viable with
    | false =>
      rw [hd] at h
      simp only [Bool.false_eq_true, ite_false] at h
      exact ih c h
    | true =>
      rw [hd] at h
      simp only [hd, ite_true, Option.some.injEq] at h
      rw [← h]
      exact hd

/-- The number of viable candidates is the length of the filtered list. -/
theorem Candidate.filter_length_eq_countViable : ∀ l : List Candidate,
    (l.filter (·.viable)).length = Candidate.countViable l := by
  intro l
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.filter_cons, List.length_cons, Candidate.countViable]
    cases c.viable <;> simp [ih, Nat.add_comm]

/-- For a request with exactly one viable candidate `c`, resolution selects
`c` and then access control decides. -/
theorem Candidate.check_of_unique_viable (cs : List Candidate) (c : Candidate)
    (h : Candidate.firstViable cs = some c) (h1 : Candidate.countViable cs = 1) :
    Candidate.check cs = (if c.accessible then .ok c else .inaccessible c) := by
  simp only [Candidate.check, Candidate.resolve, h1, h, Option.getD_some]
  cases hc : c.accessible <;> simp [hc]

/-- A request with no unique viable conversion is not affected by access
control, and fails. -/
theorem Candidate.check_of_not_unique (cs : List Candidate)
    (h : Candidate.countViable cs ≠ 1) : Candidate.check cs = Candidate.resolve cs := by
  simp only [Candidate.check, Candidate.resolve]
  cases h' : Candidate.countViable cs with
  | zero => rfl
  | succ n => cases n with
    | zero => exact absurd h' h
    | succ n =>
      have h2 : n + 1 + 1 ≠ 1 := by omega
      have h3 : n + 1 + 1 ≠ 0 := by omega
      simp [h2, h3]

/-- A conversion is applied only when the request is unambiguous and the
selected conversion is accessible. -/
def Candidate.applicable (cs : List Candidate) : Bool :=
  cs.any (fun c => c.viable && c.accessible) && Candidate.unambiguous cs

/-- If a request is resolved to an accessible conversion, the candidates are
unambiguous and that conversion is viable and accessible. -/
theorem Candidate.applicable_of_check_ok (cs : List Candidate) (c : Candidate)
    (h : Candidate.check cs = .ok c) : Candidate.applicable cs = true := by
  by_cases h1 : Candidate.countViable cs = 1
  · obtain ⟨c₀, hc₀⟩ := Candidate.firstViable_getD cs h1
    rw [Candidate.check_of_unique_viable cs c₀ hc₀ h1] at h
    cases hacc : c₀.accessible
    · rw [hacc] at h
      exact nomatch h
    · rw [hacc] at h
      simp only [ite_true] at h
      injection h with hc
      subst hc
      show (cs.any fun c' => c'.viable && c'.accessible) && Candidate.unambiguous cs = true
      simp only [Candidate.unambiguous, Candidate.filter_length_eq_countViable, h1, Nat.le_refl,
        Bool.and_true, decide_true, Bool.true_and]
      rw [List.any_eq_true]
      refine ⟨_, Candidate.firstViable_mem _ _ hc₀, ?_⟩
      simp [Candidate.firstViable_viable _ _ hc₀, hacc]
  · rw [Candidate.check_of_not_unique cs h1] at h
    simp only [Candidate.resolve] at h
    split at h
    all_goals first
      | exact nomatch h
      | (have h2 : Candidate.countViable cs = 1 := by assumption
         exact absurd h2 h1)

/-- Conversely, an unambiguous list of candidates with a viable candidate
`c` is resolved to `c` exactly if `c` is accessible. -/
theorem Candidate.check_ok_iff (cs : List Candidate) (c : Candidate)
    (h1 : Candidate.countViable cs = 1) (hf : Candidate.firstViable cs = some c) :
    Candidate.check cs = .ok c ↔ c.accessible = true := by
  rw [Candidate.check_of_unique_viable cs c hf h1]
  cases c.accessible <;> simp

/-- Resolving and checking a request never depends on the accessibility of
candidates other than the selected one. -/
theorem Candidate.check_independent_of_access (cs : List Candidate) (acc : Candidate → Bool)
    (c : Candidate) (h1 : Candidate.countViable cs = 1) (hf : Candidate.firstViable cs = some c)
    (hacc : acc c = c.accessible) :
    Candidate.check (Candidate.setAccess acc cs) = Candidate.check cs := by
  rw [Candidate.check_of_unique_viable cs c hf h1]
  have h1' : Candidate.countViable (Candidate.setAccess acc cs) = 1 := by
    rw [Candidate.countViable_setAccess]; exact h1
  have hf' : Candidate.firstViable (Candidate.setAccess acc cs) = some { c with accessible := acc c } := by
    rw [Candidate.firstViable_setAccess, hf]; rfl
  rw [Candidate.check_of_unique_viable _ _ hf' h1']
  simp only [hacc]

/-! ## [class.conv.general]/4: at most one user-defined conversion -/

/-- One step of an implicit conversion sequence ([conv]/2): a standard
conversion or a user-defined conversion. -/
inductive ConversionStep where
  /-- Standard conversion ([conv], [over.ics.scs]). -/
  | standard (source target : QualType)
  /-- User-defined conversion ([over.match.copy], [class.conv.general]/4). -/
  | userDefined (u : UserDefinedConversion)
  deriving Inhabited

/-- Number of user-defined conversion steps. -/
def ConversionStep.countUserDefined : List ConversionStep → Nat
  | [] => 0
  | .userDefined _ :: s => 1 + ConversionStep.countUserDefined s
  | .standard _ _ :: s => ConversionStep.countUserDefined s

/-- [class.conv.general]/4: an implicit conversion sequence applies at most
one user-defined conversion to a single value. -/
def IsImplicitConversionSequence (s : List ConversionStep) : Prop :=
  ConversionStep.countUserDefined s ≤ 1

instance instConv1 (s : List ConversionStep) : Decidable (IsImplicitConversionSequence s) :=
  inferInstanceAs (Decidable (ConversionStep.countUserDefined s ≤ 1))

/-- Any two user-defined steps in sequence are not an implicit conversion. -/
theorem ConversionStep.countUserDefined_append (l r : List ConversionStep) :
    ConversionStep.countUserDefined (l ++ r) =
      ConversionStep.countUserDefined l + ConversionStep.countUserDefined r := by
  induction l with
  | nil => simp [ConversionStep.countUserDefined]
  | cons a l ih => cases a <;> simp [ConversionStep.countUserDefined, ih, Nat.add_assoc]

/-- Any two user-defined steps in sequence are not an implicit conversion. -/
theorem not_implicit_of_two_user_defined (u v : UserDefinedConversion) (s t : List ConversionStep) :
    ¬ IsImplicitConversionSequence (s ++ [.userDefined u, .userDefined v] ++ t) := by
  intro h
  simp only [IsImplicitConversionSequence] at h
  rw [ConversionStep.countUserDefined_append, ConversionStep.countUserDefined_append] at h
  simp only [ConversionStep.countUserDefined, Nat.reduceAdd] at h
  omega

/-- Standard conversions do not count as user-defined conversions. -/
theorem countUserDefined_cons_standard (s : List ConversionStep) (a b : QualType) :
    ConversionStep.countUserDefined (ConversionStep.standard a b :: s) =
      ConversionStep.countUserDefined s := rfl

/-! ### Example of [class.conv.general]/4 -/

/-- `struct X { operator int(); };` -/
def X : ClassId := ⟨1⟩

/-- `struct Y { operator X(); };` -/
def Y : ClassId := ⟨2⟩

/-- `X::operator int()`. -/
def X_to_int : UserDefinedConversion :=
  .byConversionFunction X { name := "operator int", kind := .function, convType := some (.unqual (.fundamental .int)) }

/-- `Y::operator X()`. -/
def Y_to_X : UserDefinedConversion :=
  .byConversionFunction Y { name := "operator X", kind := .function, convType := some (.unqual (.class_ X)) }

/-- `int b = a;` where `a` is of type `Y`: the only conceivable path uses two
user-defined conversions (`a.operator X().operator int()`), so it is not
considered: no viable conversion. -/
example : ¬ IsImplicitConversionSequence [.userDefined Y_to_X, .userDefined X_to_int] := by decide

/-- `int c = X(a);`: `X(a)` is a direct-initialization (not an implicit
conversion sequence) and the prvalue of type `X` is then converted to `int`
with one user-defined conversion. -/
example : IsImplicitConversionSequence [.userDefined X_to_int] := by decide

/-- The two conversions of the example specify what their declarations say. -/
example : X_to_int.specifies { source := [.unqual (.class_ X)], target := .unqual (.fundamental .int), use := .initialization } := by rfl

example : Y_to_X.specifies { source := [.unqual (.class_ Y)], target := .unqual (.class_ X), use := .implicitTypeConversion } := by rfl
example : !X_to_int.specifies { source := [.unqual (.class_ Y)], target := .unqual (.fundamental .int), use := .initialization } := by decide

/-- A request served by two viable conversions is ambiguous, whatever the
access flags. -/
example : Candidate.check [{ conversion := X_to_int, viable := true }, { conversion := Y_to_X, viable := true }]
    = .ambiguous := by simp [Candidate.check, Candidate.resolve, Candidate.countViable]

/-- A single viable but inaccessible conversion is rejected after resolution. -/
example : Candidate.check [{ conversion := X_to_int, viable := true, accessible := false }]
    = .inaccessible { conversion := X_to_int, viable := true, accessible := false } := by
  simp [Candidate.check, Candidate.resolve, Candidate.countViable, Candidate.firstViable]

/-- The example's `int b = a;` has no viable conversion and `int c = X(a);`
resolves to `X::operator int`. -/
example : Candidate.resolve [{ conversion := Y_to_X, viable := true, accessible := false },
    { conversion := X_to_int, viable := true, accessible := true }] = .ambiguous := by
  simp [Candidate.resolve, Candidate.countViable]

/-! ## [class.conv.ctor] Conversion by constructor -/

/-- A constructor declaration as far as conversions are concerned. -/
structure Constructor where
  /-- The class whose objects it constructs. -/
  cls : ClassId
  /-- Parameter types, including those with default arguments. -/
  params : List QualType := []
  /-- Number of parameters that have no default argument ([dcl.fct.default]). -/
  nRequired : Nat := 0
  /-- Declared `explicit` ([dcl.fct.spec]). -/
  isExplicit : Bool := false
  deriving Inhabited

/-- [class.conv.ctor]/1: a constructor that is not explicit specifies a
conversion from the types of its parameters (if any) to the type of its
class. -/
def Constructor.specifiesConversion (c : Constructor) : Bool := !c.isExplicit

/-- [class.conv.ctor]/1: the constructor can convert the argument types
`args` (at most its parameters, at least those without defaults, matching
the parameter types) to its class. -/
def Constructor.conversionFrom (c : Constructor) (args : List QualType) : Bool :=
  c.nRequired ≤ args.length && args.length ≤ c.params.length &&
    (args.zip c.params).all (fun p => p.1 == p.2)

/-- The user-defined conversion a non-explicit constructor specifies. -/
def Constructor.toUserDefinedConversion (c : Constructor) : UserDefinedConversion :=
  .byConstructor c.cls { name := c.cls.id.repr, kind := .function, params := c.params, isExplicit := c.isExplicit }

/-- A constructor specifies a conversion only if it is not explicit. -/
theorem Constructor.specifies_conversion_iff (c : Constructor) :
    c.specifiesConversion = true ↔ ¬c.isExplicit := by
  simp [Constructor.specifiesConversion]

/-- Copy-initialization of a class from argument types: the unique viable
non-explicit constructor, if any ([dcl.init], [over.match.copy]). -/
def Constructor.forCopyInitialization (cs : List Constructor) (args : List QualType) : Option Constructor :=
  let viable := cs.filter (fun c => !c.isExplicit && c.conversionFrom args)
  match viable with
  | [c] => some c
  | _ => none

/-! ### Example of [class.conv.ctor]/1 -/

/-- `struct X { X(int); X(const char*, int = 0); X(int, int); };` -/
def exampleX : ClassId := ⟨10⟩

/-- `X(int)`. -/
def ctorX1 : Constructor := { cls := exampleX, params := [.unqual (.fundamental .int)], nRequired := 1 }

/-- `X(const char*, int = 0)`. -/
def ctorX2 : Constructor :=
  { cls := exampleX, params := [.unqual (.pointer (.unqual (.fundamental .char))), .unqual (.fundamental .int)],
    nRequired := 1 }

/-- `X(int, int)`. -/
def ctorX3 : Constructor := { cls := exampleX, params := [.unqual (.fundamental .int), .unqual (.fundamental .int)], nRequired := 2 }

/-- The constructors of the example. -/
def ctorsX : List Constructor := [ctorX1, ctorX2, ctorX3]

/-- `X a = 1;` is `a = X(1)`. -/
example : (Constructor.forCopyInitialization ctorsX [.unqual (.fundamental .int)]).map (·.params) == some ctorX1.params := by decide

/-- `X b = "Jessie";` is `b = X("Jessie", 0)`: the default argument makes the
conversion available from one argument. -/
example : (Constructor.forCopyInitialization ctorsX
    [.unqual (.pointer (.unqual (.fundamental .char)))]).map (·.params) == some ctorX2.params := by decide

/-- `a = 2;` converts via `X(int)`. -/
example : (Constructor.forCopyInitialization ctorsX [.unqual (.fundamental .int)]).map (·.params) == some ctorX1.params := by decide

/-- `f(3);` is `f(X(3))`. -/
example : (Constructor.forCopyInitialization ctorsX [.unqual (.fundamental .int)]).map (·.cls)
    == some exampleX := by decide

/-- `f({1, 2});` is `f(X(1,2))`. -/
example : (Constructor.forCopyInitialization ctorsX [.unqual (.fundamental .int), .unqual (.fundamental .int)]).map
    (·.params) == some ctorX3.params := by decide

/-- A constructor with too few arguments or wrong types is not a conversion. -/
example : !ctorX3.conversionFrom [.unqual (.fundamental .int)] := by decide
example : !ctorX2.conversionFrom [.unqual (.fundamental .int)] := by decide
example : !ctorX1.conversionFrom [.unqual (.fundamental .int), .unqual (.fundamental .int)] := by decide

/-- Every conversion of the example is specified by a non-explicit constructor. -/
example : ctorsX.all (fun c => c.specifiesConversion) = true := by decide

/-! ## [class.conv.ctor]/2: explicit constructors -/

/-- The syntactic context of an initialization or cast. -/
inductive InitContext where
  /-- Direct-initialization ([dcl.init.general]): `X(a)`, `X{a}`, `new X(a)`,
  a mem-initializer; also an explicit cast `X(a)`, `(X)a`, `static_cast<X>(a)`
  ([expr.type.conv], [expr.cast], [expr.static.cast]). -/
  | directInit
  /-- Copy-initialization ([dcl.init]/15), including copy-list-initialization
  `X x = {a, b}`. -/
  | copyInit
  /-- Default-initialization `X a;` ([dcl.init.general]/7). -/
  | defaultInit
  /-- Value-initialization `X a;` with `X` having no user-declared constructors,
  or `X()`, `new X()` ([dcl.init]/8). -/
  | valueInit
  deriving Repr, DecidableEq, Inhabited

/-- [class.conv.ctor]/2: an explicit constructor is used only where the
direct-initialization syntax or a cast is used, and for default- or
value-initialization; a non-explicit constructor is used everywhere. -/
def InitContext.usesExplicitConstructor : InitContext → Bool
  | .directInit | .defaultInit | .valueInit => true
  | .copyInit => false

/-- Whether a constructor is considered in a context. -/
def Constructor.consideredIn (c : Constructor) (ctx : InitContext) : Bool :=
  !c.isExplicit || ctx.usesExplicitConstructor

/-- A non-explicit constructor is considered in every context. -/
theorem Constructor.consideredIn_of_not_explicit (c : Constructor) (h : ¬c.isExplicit) (ctx : InitContext) :
    c.consideredIn ctx = true := by
  simp [Constructor.consideredIn, h, InitContext.usesExplicitConstructor]

/-- An explicit constructor is not considered for copy-initialization. -/
theorem Constructor.not_consideredIn_copyInit_of_explicit (c : Constructor) (h : c.isExplicit) :
    c.consideredIn .copyInit = false := by
  simp [Constructor.consideredIn, h, InitContext.usesExplicitConstructor]

/-- An explicit constructor is considered exactly in the direct-initialization,
default-initialization and value-initialization contexts. -/
theorem InitContext.usesExplicitConstructor_iff (ctx : InitContext) :
    ctx.usesExplicitConstructor = true ↔ ctx = .directInit ∨ ctx = .defaultInit ∨ ctx = .valueInit := by
  cases ctx <;> simp [InitContext.usesExplicitConstructor]

/-! ### Example of [class.conv.ctor]/2 -/

/-- `struct Z { explicit Z(); explicit Z(int); explicit Z(int, int); };` -/
def exampleZ : ClassId := ⟨11⟩

/-- `explicit Z();` -/
def ctorZ0 : Constructor := { cls := exampleZ, isExplicit := true }

/-- `explicit Z(int);` -/
def ctorZ1 : Constructor := { cls := exampleZ, params := [.unqual (.fundamental .int)], nRequired := 1, isExplicit := true }

/-- `explicit Z(int, int);` -/
def ctorZ2 : Constructor := { cls := exampleZ, params := [.unqual (.fundamental .int), .unqual (.fundamental .int)], nRequired := 2, isExplicit := true }

/-- `Z a;` default-initialization is performed. -/
example : ctorZ0.consideredIn .defaultInit := by decide

/-- `Z b{};` direct initialization syntax used. -/
example : ctorZ0.consideredIn .directInit := by decide

/-- `Z c = {};` error: copy-list-initialization. -/
example : !ctorZ0.consideredIn .copyInit := by decide

/-- `Z a1 = 1;` error: no implicit conversion. -/
example : !ctorZ1.consideredIn .copyInit := by decide
/-- Hence copy-initialization of `Z` from `int` finds no constructor. -/
example : (Constructor.forCopyInitialization [ctorZ0, ctorZ1, ctorZ2] [.unqual (.fundamental .int)]).isNone := by
  decide

/-- `Z a3 = Z(1);` OK: `Z(1)` is direct initialization; the subsequent copy-initialization
uses a (non-explicit) copy constructor. -/
example : ctorZ1.consideredIn .directInit := by decide

/-- `Z a2(1);`, `Z* p = new Z(1);` direct initialization syntax used. -/
example : ctorZ1.consideredIn .directInit := by decide

/-- `Z a4 = (Z)1;` and `Z a5 = static_cast<Z>(1);` explicit casts used. -/
example : ctorZ1.consideredIn .directInit := by decide

/-- `Z a6 = { 3, 4 };` error: no implicit conversion. -/
example : !ctorZ2.consideredIn .copyInit := by decide

/-! ## [class.conv.fct] Conversion functions -/

/-- The grammar of this subclause ([class.conv.fct]): `conversion-function-id`,
`conversion-type-id` and `conversion-declarator`. -/
example : CppStd.Grammar.rule_classes_17.alts = [[.t "operator", .nt "conversion-type-id"]] := rfl
example : CppStd.Grammar.rule_classes_18.alts = [[.nt "type-specifier-seq", .opt (.nt "conversion-declarator")]] := rfl
example : CppStd.Grammar.rule_classes_19.alts = [[.nt "ptr-operator", .opt (.nt "conversion-declarator")]] := rfl

/-- The `id-expression` of a declarator. -/
inductive IdExpr where
  /-- An unqualified-id; `isConversionFunctionId` records whether it is a
  `conversion-function-id`, and `conversionType` its `conversion-type-id`. -/
  | unqualified (isConversionFunctionId : Bool) (conversionType : Option QualType)
  /-- A `qualified-id` with the given nested-name-specifier and unqualified-id. -/
  | qualified (nestedName : List String) (unqualified : IdExpr)
  deriving Inhabited

/-- [class.conv.fct]/1: the required shape of the declarator of a conversion
function: `noptr-declarator parameters-and-qualifiers` whose
`noptr-declarator` consists solely of an `id-expression`, an optional
`attribute-specifier-seq` and optional surrounding parentheses. -/
inductive DeclaratorShape where
  /-- The `noptr-declarator parameters-and-qualifiers` form; `trailingReturn`
  records a trailing return type, which is not part of this form. -/
  | simple (id : IdExpr) (attributes : Bool) (parens : Bool) (trailingReturn : Bool)
  /-- Any other declarator (with a `ptr-operator`, for instance). -/
  | other
  deriving Inhabited

/-- Where the member-declaration appears. -/
inductive DeclarationContext where
  /-- In the `member-specification` of a class or class template, and not a
  friend declaration ([class.friend]). -/
  | classMember
  /-- Otherwise (a friend declaration, or namespace scope). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [class.conv.fct]/1: does a declaration with this declarator, in this
context, declare a conversion function? -/
def declaresConversionFunction (ctx : DeclarationContext) (d : DeclaratorShape) : Bool :=
  match d with
  | .simple id _ _ trailingReturn =>
      !trailingReturn &&
        (match ctx, id with
        | .classMember, .unqualified isCF _ => isCF
        | .other, .qualified _ (.unqualified isCF _) => isCF
        | _, _ => false)
  | .other => false

/-- In a class member-specification, the `id-expression` is a
`conversion-function-id`. -/
example : declaresConversionFunction .classMember (.simple (.unqualified true (some (.unqual (.fundamental .int)))) false false false) := by
  decide

/-- Elsewhere it is a `qualified-id` whose `unqualified-id` is a
`conversion-function-id`. -/
example : declaresConversionFunction .other (.simple (.qualified ["X"] (.unqualified true none)) false false false) := by
  decide
example : !declaresConversionFunction .other (.simple (.unqualified true none) false false false) := by decide
example : !declaresConversionFunction .other (.simple (.qualified ["X"] (.unqualified false none)) false false false) := by decide

/-- `operator auto() -> short;` has a trailing return type and so is not of
the required form: error. -/
example : !declaresConversionFunction .classMember (.simple (.unqualified true none) false false true) := by
  decide

/-- Attributes and parentheses around the id-expression are immaterial. -/
theorem declaresConversionFunction_simple_ignores_attributes_parens (ctx : DeclarationContext) (id : IdExpr) :
    ∀ a p a' p' : Bool, declaresConversionFunction ctx (.simple id a p false) = declaresConversionFunction ctx (.simple id a' p' false) := by
  intro a p a' p'
  cases ctx <;> cases id <;> simp [declaresConversionFunction]

/-- A conversion function, as far as [class.conv.fct] is concerned. -/
structure ConversionFunction where
  /-- The class or class template `X` of which it is a member. -/
  cls : ClassId
  /-- The `conversion-type-id`, interpreted as a `type-id` ([dcl.name]). -/
  convType : QualType := .unqual (.fundamental .void)
  /-- Declared with a `static` specifier. -/
  isStatic : Bool := false
  /-- Non-object parameter types; a conversion function shall have none. -/
  params : List QualType := []
  /-- The `decl-specifier-seq` contains a `defining-type-specifier`. -/
  hasDefiningTypeSpecifier : Bool := false
  isExplicit : Bool := false
  isVirtual : Bool := false
  isTemplate : Bool := false
  /-- The return type is a placeholder for a deduced type ([dcl.spec.auto]). -/
  hasDeducedReturn : Bool := false
  /-- The declarator has a trailing return type. -/
  trailingReturn : Bool := false
  deriving Inhabited

/-- [class.conv.fct]/2, /5, /8: well-formedness of a conversion function,
as a decision procedure. -/
def ConversionFunction.wellFormed (f : ConversionFunction) : Bool :=
  f.params.isEmpty && !f.isStatic && !f.hasDefiningTypeSpecifier && !f.convType.ty.isFunction &&
    !f.convType.ty.isArray && !f.trailingReturn && !(f.isTemplate && f.hasDeducedReturn)

/-- [class.conv.fct]/2, /5, /8: a conversion function has no non-object
parameters, is a non-static member function of a class or class template,
has no `defining-type-specifier` in its `decl-specifier-seq`, has a
`conversion-type-id` that is neither a function type nor an array type, has
no trailing return type, and (as a template) no deduced return type. -/
def ConversionFunction.IsWellFormed (f : ConversionFunction) : Prop :=
  f.params = [] ∧ ¬f.isStatic ∧ ¬f.hasDefiningTypeSpecifier ∧
    ¬f.convType.ty.isFunction ∧ ¬f.convType.ty.isArray ∧ ¬f.trailingReturn ∧
    ¬(f.isTemplate ∧ f.hasDeducedReturn)

theorem ConversionFunction.wellFormed_iff (f : ConversionFunction) : f.wellFormed = true ↔ f.IsWellFormed := by
  simp only [ConversionFunction.wellFormed, ConversionFunction.IsWellFormed, List.isEmpty_iff,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  cases f.isTemplate <;> simp
  all_goals refine ⟨?_, ?_⟩ <;> intro h <;> obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h <;>
    exact ⟨h1, h2, h3, h4, h5, h6⟩

instance instConv2 (f : ConversionFunction) : Decidable f.IsWellFormed :=
  decidable_of_iff _ (f.wellFormed_iff)

/-- [class.conv.fct]/2: a conversion function specifies a conversion from
`X` to the type specified by its `conversion-type-id`. -/
def ConversionFunction.toUserDefinedConversion (f : ConversionFunction) : UserDefinedConversion :=
  .byConversionFunction f.cls
    { name := "operator T", kind := .function, convType := some f.convType,
      params := f.params, isExplicit := f.isExplicit, isVirtual := f.isVirtual }

/-- The conversion goes from the class to the conversion type. -/
theorem ConversionFunction.specifies_source_target (f : ConversionFunction) :
    f.toUserDefinedConversion.sourceTypes = [.unqual (.class_ f.cls)] ∧
      f.toUserDefinedConversion.target = f.convType := by
  simp [ConversionFunction.toUserDefinedConversion, UserDefinedConversion.sourceTypes,
    UserDefinedConversion.target]

/-- `X::operator int();` of the examples. -/
def convXInt : ConversionFunction := { cls := X, convType := .unqual (.fundamental .int) }

/-- `X::operator auto() -> short;`: error, trailing return type. -/
def convXAutoShort : ConversionFunction :=
  { cls := X, convType := .unqual (.fundamental .short), trailingReturn := true, hasDeducedReturn := true }

example : convXInt.wellFormed := by decide
example : ¬convXAutoShort.wellFormed := by decide

/-- A conversion function shall be a non-static member function of a class
or class template. -/
theorem ConversionFunction.not_static_of_wellFormed {f : ConversionFunction} (h : f.IsWellFormed) : ¬f.isStatic := h.2.1

/-- It has no non-object parameters. -/
theorem ConversionFunction.params_nil_of_wellFormed {f : ConversionFunction} (h : f.IsWellFormed) : f.params = [] := h.1

/-- The `decl-specifier-seq` has no `defining-type-specifier`. -/
theorem ConversionFunction.no_defining_type_specifier_of_wellFormed {f : ConversionFunction} (h : f.IsWellFormed) :
    ¬f.hasDefiningTypeSpecifier := h.2.2.1

/-- The `conversion-type-id` shall not represent a function type nor an array type. -/
theorem ConversionFunction.convType_not_function_of_wellFormed {f : ConversionFunction} (h : f.IsWellFormed) :
    ¬f.convType.ty.isFunction := h.2.2.2.1

theorem ConversionFunction.convType_not_array_of_wellFormed {f : ConversionFunction} (h : f.IsWellFormed) :
    ¬f.convType.ty.isArray := h.2.2.2.2.1

/-- The declarator has no trailing return type. -/
theorem ConversionFunction.no_trailingReturn_of_wellFormed {f : ConversionFunction} (h : f.IsWellFormed) :
    ¬f.trailingReturn := h.2.2.2.2.2.1

/-- A conversion function template shall not have a deduced return type. -/
theorem ConversionFunction.template_not_deduced_of_wellFormed {f : ConversionFunction} (h : f.IsWellFormed)
    (ht : f.isTemplate) : ¬f.hasDeducedReturn := fun hd => h.2.2.2.2.2.2 ⟨ht, hd⟩

/-- `struct S { template<class T> operator auto() const { return 1.2; } };`:
error, conversion function template with deduced return type. -/
example : ¬({ cls := X, isTemplate := true, hasDeducedReturn := true } : ConversionFunction).IsWellFormed := by
  rw [← ConversionFunction.wellFormed_iff]
  decide

/-- [class.conv.fct]/7: conversion functions can be virtual: making a
well-formed conversion function virtual keeps it well-formed. -/
theorem ConversionFunction.wellFormed_of_isVirtual (f : ConversionFunction) (h : f.IsWellFormed) :
    { f with isVirtual := true }.IsWellFormed := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Every well-formed conversion function is a non-static member function of
its class, so it may be virtual. -/
example : convXInt.isVirtual = false := rfl
example : ({ convXInt with isVirtual := true } : ConversionFunction).wellFormed := by decide

/-! ## [class.conv.fct]/3: conversions that never invoke a conversion function -/

/-- [class.conv.fct]/3: a conversion function of a class `s` is never invoked
for a conversion to `t`, where `t` is the same object type (or a reference to
it), a base class of that type (or a reference to it), or cv `void`. -/
def neverInvokedFor (isBaseOf : ClassId → ClassId → Bool) (s : ClassId) : QualType → Bool
  | .mk _ (.class_ c) => c == s || isBaseOf c s
  | .mk _ (.reference _ r) => neverInvokedFor isBaseOf s r
  | .mk _ (.fundamental .void) => true
  | _ => false

/-- Conversion of an object of class `X` to `int` invokes `X::operator int()`
in all three forms of the example. -/
inductive CastForm where
  /-- `int(a)` functional cast. -/
  | functionalCast
  /-- `(int)a` C-style cast. -/
  | cStyleCast
  /-- `i = a` implicit conversion. -/
  | implicit
  deriving Repr, DecidableEq, Inhabited

/-- The conversion function used for a cast of an `X` to a type `t`. -/
def conversionUsed (isBaseOf : ClassId → ClassId → Bool) (s : ClassId) (t : QualType) (f : ConversionFunction) :
    CastForm → Option ConversionFunction
  | _ => if neverInvokedFor isBaseOf s t then none else some f

/-- All three forms use the same conversion function. -/
theorem conversionUsed_all_forms (isBaseOf : ClassId → ClassId → Bool) (s : ClassId) (t : QualType)
    (f : ConversionFunction) (a b : CastForm) : conversionUsed isBaseOf s t f a = conversionUsed isBaseOf s t f b := by
  cases a <;> cases b <;> simp [conversionUsed]

/-- `int` is not `X`, a base of `X` (in the example, `X` has no bases), a
reference to either, or cv `void`: the conversion function is invoked. -/
example : neverInvokedFor (fun _ _ => false) X (.unqual (.fundamental .int)) = false := by decide

/-- A conversion to `X`, to a reference to `X` or to cv `void` never invokes
a conversion function of `X`. -/
example : neverInvokedFor (fun _ _ => false) X (.unqual (.class_ X)) := by decide
example : neverInvokedFor (fun _ _ => false) X (.mk CV.cv (.reference .lvalue (.unqual (.class_ X)))) := by decide
example : neverInvokedFor (fun _ _ => false) X (.mk CV.c (.fundamental .void)) := by decide

/-- A conversion to a base class of `X` never invokes a conversion function of `X`. -/
example : neverInvokedFor (fun c _ => c == ⟨5⟩) X (.unqual (.class_ ⟨5⟩)) := by decide

/-! ## [class.conv.fct]/4: explicit conversion functions -/

/-- The syntactic context in which a conversion of a value is requested. -/
inductive ConversionContext where
  /-- Direct-initialization ([dcl.init]). -/
  | directInit
  /-- Copy-initialization. -/
  | copyInit
  /-- A cast expression ([expr.type.conv], [expr.cast], [expr.static.cast]). -/
  | explicitCast
  /-- Any other use: an arithmetic operand, a condition, a return value, ... -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [class.conv.fct]/4: an explicit conversion function is only considered as
a user-defined conversion for direct-initialization (and for casts, which are
direct-initialization in disguise, [expr.type.conv]); otherwise user-defined
conversions are not restricted to use in assignments and initializations. -/
def ConversionFunction.consideredIn (f : ConversionFunction) (ctx : ConversionContext) : Bool :=
  !f.isExplicit || ctx == .directInit || ctx == .explicitCast

/-- A non-explicit conversion function is considered in every context. -/
theorem ConversionFunction.considered_in_all_of_not_explicit {f : ConversionFunction} (h : ¬f.isExplicit)
    (ctx : ConversionContext) : f.consideredIn ctx = true := by
  simp [ConversionFunction.consideredIn, h]

/-- An explicit conversion function is not considered for copy-initialization
or in other contexts. -/
theorem ConversionFunction.not_considered_of_explicit {f : ConversionFunction} (h : f.isExplicit)
    (ctx : ConversionContext) (h' : ctx = .copyInit ∨ ctx = .other) : f.consideredIn ctx = false := by
  simp only [ConversionFunction.consideredIn, h, Bool.not_true, Bool.false_or]
  cases h' with
  | inl h1 => simp [h1]
  | inr h1 => simp [h1]

/-- `struct Z { explicit operator Y() const; };` -/
def exampleY : ClassId := ⟨12⟩

/-- `explicit operator Y() const;` -/
def convZY : ConversionFunction := { cls := ⟨13⟩, convType := .unqual (.class_ exampleY), isExplicit := true }

/-- `X::operator int();` -/
def convXInt' : ConversionFunction := convXInt

/-- `Y y1(z);` OK, direct-initialization. -/
example : convZY.consideredIn .directInit := by decide

/-- `Y y2 = z;` error: no conversion function candidate for copy-initialization. -/
example : !convZY.consideredIn .copyInit := by decide

/-- `Y y3 = (Y)z;` OK, cast notation. -/
example : convZY.consideredIn .explicitCast := by decide

/-- `int i = (a) ? 1+a : 0;`, `int j = (a&&b) ? a+b : i;`, `if (a) {}`:
the non-explicit `X::operator int()` is used outside assignments and
initializations. -/
example : convXInt.consideredIn .other := by decide
example : convXInt.consideredIn .copyInit := by decide

/-! ## [class.conv.fct]/5: the conversion-type-id -/

/-- One step of the scan for the longest type-id prefix. -/
def longestStep (isTypeId : List String → Bool) (tokens : List String) (best n : Nat) : Nat :=
  if isTypeId (tokens.take n) then max best n else best

/-- [class.conv.fct]/5: the length of the longest prefix of `tokens` that
could form a `conversion-type-id` (`isTypeId` tells whether a token sequence
forms one). The candidates are the lengths `0..tokens.length`. -/
def longestConversionTypeIdLength (isTypeId : List String → Bool) (tokens : List String) : Nat :=
  (List.range (tokens.length + 1)).foldl (longestStep isTypeId tokens) 0

/-- [class.conv.fct]/5: the `conversion-type-id` is the longest sequence of
tokens that could possibly form a `conversion-type-id`. -/
def longestConversionTypeId (isTypeId : List String → Bool) (tokens : List String) : Option (List String) :=
  if longestConversionTypeIdLength isTypeId tokens = 0 then none
  else some (tokens.take (longestConversionTypeIdLength isTypeId tokens))

/-- Invariant of the scan: the running best length is zero or a type-id. -/
theorem longestStep_invariant (isTypeId : List String → Bool) (tokens : List String) :
    ∀ (l : List Nat) (best : Nat), (best = 0 ∨ isTypeId (tokens.take best) = true) →
      (l.foldl (longestStep isTypeId tokens) best = 0 ∨
        isTypeId (tokens.take (l.foldl (longestStep isTypeId tokens) best)) = true) := by
  intro l
  induction l with
  | nil => intro best h; exact h
  | cons n l ih =>
    intro best h
    simp only [List.foldl_cons, longestStep]
    split
    · rename_i hn
      have hmax : max best n = 0 ∨ isTypeId (tokens.take (max best n)) = true := by
        rcases h with h0 | h0
        · rw [h0, Nat.zero_max]; exact Or.inr hn
        · rcases Nat.le_total n best with hle | hlt
          · rw [Nat.max_eq_left hle]; exact Or.inr h0
          · rw [Nat.max_eq_right hlt]; exact Or.inr hn
      exact ih (max best n) hmax
    · exact ih best h

/-- The scan never decreases its running best. -/
theorem longestStep_ge_init (isTypeId : List String → Bool) (tokens : List String) :
    ∀ (l : List Nat) (best : Nat), l.foldl (longestStep isTypeId tokens) best ≥ best := by
  intro l
  induction l with
  | nil => intro best; exact Nat.le_refl best
  | cons n l ih =>
    intro best
    simp only [List.foldl_cons]
    have h1 : longestStep isTypeId tokens best n ≥ best := by
      unfold longestStep; split <;> simp [Nat.le_max_left]
    exact Nat.le_trans h1 (ih _)

/-- Every accepted length is at most the final result. -/
theorem longestStep_ge (isTypeId : List String → Bool) (tokens : List String) :
    ∀ (l : List Nat) (best n : Nat), n ∈ l → isTypeId (tokens.take n) = true →
      l.foldl (longestStep isTypeId tokens) best ≥ n := by
  intro l
  induction l with
  | nil => intro best n h _; simp at h
  | cons m l ih =>
    intro best n h hn
    simp only [List.foldl_cons]
    cases List.mem_cons.1 h with
    | inl h1 =>
      rw [h1] at hn ⊢
      have h2 : longestStep isTypeId tokens best m ≥ m := by
        unfold longestStep; rw [ite_eq_left hn]; exact Nat.le_max_right _ _
      exact Nat.le_trans h2 (longestStep_ge_init isTypeId tokens l _)
    | inr h1 => exact ih _ n h1 hn

/-- The chosen `conversion-type-id` is a prefix of the tokens that forms a
type-id. -/
theorem longestConversionTypeId_spec (isTypeId : List String → Bool) (tokens : List String)
    (h : longestConversionTypeId isTypeId tokens = some p) :
    p = tokens.take (longestConversionTypeIdLength isTypeId tokens) ∧
      isTypeId p = true := by
  unfold longestConversionTypeId at h
  split at h
  · simp at h
  · rename_i hpos
    rw [Option.some.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    show isTypeId (tokens.take ((List.range (tokens.length + 1)).foldl (longestStep isTypeId tokens) 0)) = true
    have inv := longestStep_invariant isTypeId tokens (List.range (tokens.length + 1)) 0 (Or.inl rfl)
    rcases inv with h0 | h0
    · exact absurd h0 hpos
    · exact h0

/-- The chosen prefix is at least as long as any prefix forming a type-id. -/
theorem longestConversionTypeId_maximal (isTypeId : List String → Bool) (tokens : List String)
    (n : Nat) (hn : n ≤ tokens.length) (ht : isTypeId (tokens.take n) = true) :
    n ≤ longestConversionTypeIdLength isTypeId tokens := by
  unfold longestConversionTypeIdLength
  exact longestStep_ge isTypeId tokens _ 0 n (List.mem_range.2 (Nat.lt_succ_of_le hn)) ht

/-- `&ac.operator int*i;` is parsed as `&((ac.operator int*)i)`: the longest
type-id prefix of `int * i` is `int *`, so `*` is a pointer declarator and
not the multiplication operator. -/
example : longestConversionTypeId (fun ts => ts == ["int"] || ts == ["int", "*"]) ["int", "*", "i"]
    = some ["int", "*"] := by
  unfold longestConversionTypeId longestConversionTypeIdLength
  decide

/-- A type-id of length zero is never chosen when any longer one exists, and
`operator int` alone gives `int`. -/
example : longestConversionTypeId (fun ts => ts == ["int"]) ["int"] = some ["int"] := by
  unfold longestConversionTypeId longestConversionTypeIdLength
  decide

/-! ## [class.conv.fct]/6: hiding of conversion functions (note) -/

/-- [class.conv.fct]/6: a conversion function `f` of a derived class hides a
conversion function `g` of a base class only if they convert to the same
type; two templates hide each other only if they correspond
([class.member.lookup]). -/
def ConversionFunction.hides (isDerivedFrom : ClassId → ClassId → Bool) (correspond : ConversionFunction →
    ConversionFunction → Bool) (f g : ConversionFunction) : Bool :=
  isDerivedFrom f.cls g.cls &&
    (if f.isTemplate && g.isTemplate then correspond f g else f.convType == g.convType)

/-- A conversion function in a derived class hides only conversion functions
in base classes that convert to the same type. -/
theorem ConversionFunction.hides_iff_same_type (isDerivedFrom : ClassId → ClassId → Bool)
    (f g : ConversionFunction) (hd : isDerivedFrom f.cls g.cls = true) (hf : ¬f.isTemplate) :
    ConversionFunction.hides isDerivedFrom (fun _ _ => false) f g = true ↔ f.convType == g.convType := by
  simp [ConversionFunction.hides, hd, hf]

/-- `struct X { operator int(); }; struct Y : X { operator char(); };` -/
def convYChar : ConversionFunction := { cls := Y, convType := .unqual (.fundamental .char) }

/-- `Y::operator char()` does not hide `X::operator int()`. -/
example : !ConversionFunction.hides (fun d b => d == Y && b == X) (fun _ _ => false) convYChar convXInt := by
  decide

/-- Hence, for `if (a)` with `a` of type `Y`, both conversion functions are
candidates and the conversion is ambiguous. -/
example : Candidate.resolve [{ conversion := convYChar.toUserDefinedConversion, viable := true },
    { conversion := convXInt.toUserDefinedConversion, viable := true }] = .ambiguous := by
  simp [Candidate.resolve, Candidate.countViable]

/-- A conversion function with the same conversion type in the derived class
hides the base class one. -/
example : ConversionFunction.hides (fun d b => d == Y && b == X) (fun _ _ => false)
    ({ cls := Y, convType := .unqual (.fundamental .int) } : ConversionFunction) convXInt := by decide

end CppStd.Classes.Part02

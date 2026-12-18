import CppStd.Classes.Part04.Basic

/-!
# [class.compare.default] Defaulted comparison operator functions

Paragraphs 1 and 4 (paragraphs 2, 3 and 5 are in `Basic`), and the return
type deduction shared by [class.eq]/1, [class.spaceship]/2 and
[class.compare.secondary]/2.
-/

namespace CppStd.Classes.Part04

/-! ## Declared return types that contain a placeholder type -/

/-- [class.eq]/1, [class.spaceship]/2, [class.compare.secondary]/2: a declared
return type that "contains a placeholder type" (owned by [dcl.spec.auto]):
`auto`, `decltype(auto)`, or `auto` decorated with cv-qualifiers, `*`, `&`,
`&&` (e.g. `auto*`, `const auto&`). -/
inductive PlaceholderType where
  | auto
  | decltypeAuto
  | cvQualified (cv : CV) (p : PlaceholderType)
  | pointer (p : PlaceholderType)
  | lvalueRef (p : PlaceholderType)
  | rvalueRef (p : PlaceholderType)
  deriving Repr, DecidableEq

/-- [class.eq]/1, [class.spaceship]/2, [class.compare.secondary]/2: the
declared return type of a defaulted comparison operator function: a type, or
a type containing a placeholder type. -/
inductive DeclaredReturn where
  | type (t : QualType)
  | placeholder (p : PlaceholderType)

/-- [class.eq]/1 ("deduced as if from `return true;`"), [class.spaceship]/2
("as if from `return Q(std::strong_ordering::equal);`"): placeholder type
deduction ([dcl.type.auto.deduct], [temp.deduct.call]) for a declared type
containing `auto`, restricted to what those rules need: the operand of the
`return` statement is a prvalue of type `A`. `none` when deduction fails
(e.g. `auto*` from a non-pointer; `auto&` cannot bind to a prvalue;
`decltype(auto)` must stand alone). -/
def deduceAuto : PlaceholderType → QualType → Option QualType
  | .auto, A => some A
  | .decltypeAuto, _ => none
  | .cvQualified cv p, A => (deduceAuto p A).map (·.addCV cv)
  | .pointer p, .mk c (.pointer pointee) =>
    (deduceAuto p pointee).map fun t => .mk c (.pointer t)
  | .pointer _, _ => none
  | .lvalueRef p, A =>
    (deduceAuto p A).bind fun t =>
      if t.cv.const && !t.cv.volatile then some (.unqual (.reference .lvalue t)) else none
  | .rvalueRef p, A => (deduceAuto p A).map fun t => .unqual (.reference .rvalue t)

/-- [class.eq]/1, [class.spaceship]/2, [class.compare.secondary]/2: return
type deduction from a prvalue operand of type `A`; `decltype(auto)` deduces
the type of the prvalue itself ([dcl.type.auto.deduct]). -/
def deduceReturn : PlaceholderType → QualType → Option QualType
  | .decltypeAuto, A => some A
  | p, A => deduceAuto p A

/-- [class.eq]/1, [class.compare.secondary]/2: the return type of the function:
the declared type, or, if it contains a placeholder type, the type deduced
"as if from" a `return` statement whose operand is a prvalue of type `A`. -/
def resolveReturn (r : DeclaredReturn) (A : QualType) : Option QualType :=
  match r with
  | .type t => some t
  | .placeholder p => deduceReturn p A

/-- [class.eq]/1, [class.compare.secondary]/2: "its return type is deduced as
if from `return true;`. A defaulted `==` [secondary comparison] operator
function shall have the return type `bool`." -/
def boolReturnConformance (r : DeclaredReturn) : Conformance :=
  match resolveReturn r boolType with
  | some t => if isBool t then .wellFormed else .illFormed
  | none => .illFormed

/-- [class.eq]/1: `auto` and `decltype(auto)` deduce `bool`. -/
theorem boolReturnConformance_auto :
    boolReturnConformance (.placeholder .auto) = .wellFormed ∧
    boolReturnConformance (.placeholder .decltypeAuto) = .wellFormed := by
  constructor <;> rfl

/-- [class.eq]/1: an explicitly declared return type is accepted iff it is
`bool`. -/
theorem boolReturnConformance_type (t : QualType) :
    boolReturnConformance (.type t) = .wellFormed ↔ isBool t = true := by
  simp [boolReturnConformance, resolveReturn]

-- [class.eq]/4 example: `auto* operator==(const E&) const = default;`
-- "error: cannot deduce `auto*` from `true`".
#guard (deduceReturn (.pointer .auto) boolType).isNone
#guard boolReturnConformance (.placeholder (.pointer .auto)) = .illFormed
-- `const auto` deduces `const bool`, which is not the type `bool`.
#guard boolReturnConformance (.placeholder (.cvQualified .c .auto)) = .illFormed
#guard boolReturnConformance (.placeholder (.lvalueRef .auto)) = .illFormed
#guard boolReturnConformance (.type boolType) = .wellFormed
#guard boolReturnConformance (.type (.unqual (.fundamental .int))) = .illFormed

/-! ## Paragraph 1 -/

/-- [class.compare.default]/1: what the rule needs to know when the function
is a member function ([class.mfct]): the class, whether it is static,
whether it has an explicit object parameter ([dcl.fct]), and the
*cv-qualifier-seq* and *ref-qualifier* that determine the type of the
implicit object parameter ([over.match.funcs]). -/
structure MemberFunctionInfo where
  cls : EntityId
  isStatic : Bool := false
  explicitObject : Bool := false
  cv : CV := {}
  ref : RefQualifier := none

/-- [class.compare.default]/1: a comparison operator function ([over.binary])
whose definition is defaulted. -/
structure DefaultedComparison where
  /-- The function itself; it identifies the context of its *function-body*. -/
  id : EntityId
  op : CompOp
  /-- The function is a templated function template (not "a non-template
  function"). -/
  isTemplate : Bool := false
  memberOf : Option MemberFunctionInfo := none
  /-- Classes that declare the function as a friend ([class.friend]). -/
  friendOf : List EntityId := []
  /-- Types of the parameters of the *parameter-declaration-clause*. -/
  params : List QualType
  /-- The class in whose *member-specification* the defaulted definition
  appears, if any. -/
  definedInClass : Option EntityId := none
  /-- Which classes are complete in the context of the defaulted
  definition ([basic.types.general]). -/
  completeAtDefinition : EntityId → Bool
  /-- The defaulted definition is the first declaration of the function. -/
  isFirstDeclaration : Bool := true
  declaredReturn : DeclaredReturn

/-- [over.match.funcs] as used by [class.compare.default]/1: the type of the
implicit object parameter of a non-static member function of `C` declared
with *cv-qualifier-seq* `cv`: "lvalue reference to `cv C`" without a
*ref-qualifier* or with `&`, "rvalue reference to `cv C`" with `&&`. -/
def implicitObjectType (m : MemberFunctionInfo) : QualType :=
  .unqual (.reference (match m.ref with | some .rvalue => .rvalue | _ => .lvalue)
    (.mk m.cv (.class_ m.cls)))

/-- [class.compare.default]/1: the parameters, "where the implicit object
parameter (if any) is considered to be the first parameter". -/
def DefaultedComparison.allParams (d : DefaultedComparison) : List QualType :=
  match d.memberOf with
  | some m => if m.isStatic || m.explicitObject then d.params else implicitObjectType m :: d.params
  | none => d.params

/-- [class.compare.default]/1, third bullet: "either has two parameters of
type `const C&` or two parameters of type `C`". -/
def paramsFor (C : EntityId) : List QualType → Bool
  | [p, q] =>
    (constRefClassOf p == some C && constRefClassOf q == some C) ||
    (classOf p == some C && classOf q == some C)
  | _ => false

/-- [class.compare.default]/1, first bullet: "is a non-static member or friend
of some class `C`". -/
def DefaultedComparison.isMemberOrFriendOf (d : DefaultedComparison) (C : EntityId) : Bool :=
  (match d.memberOf with
   | some m => !m.isStatic && m.cls == C
   | none => false) || d.friendOf.contains C

/-- [class.compare.default]/1, second bullet: "is defined as defaulted in `C`
or in a context where `C` is complete". -/
def DefaultedComparison.definedWhereComplete (d : DefaultedComparison) (C : EntityId) : Bool :=
  d.definedInClass == some C || d.completeAtDefinition C

/-- [class.compare.default]/1: the function satisfies the three bullets for
`C`; if it is also a non-template function it is "a defaulted comparison
operator function for class `C`". -/
def DefaultedComparison.isDefaultedFor (d : DefaultedComparison) (C : EntityId) : Bool :=
  d.isMemberOrFriendOf C && d.definedWhereComplete C && paramsFor C d.allParams

/-- [class.compare.default]/1: the classes of which the function is a member
or friend, the only possible choices of `C`. -/
def DefaultedComparison.candidateClasses (d : DefaultedComparison) : List EntityId :=
  (match d.memberOf with | some m => [m.cls] | none => []) ++ d.friendOf

/-- [class.compare.default]/1: the class `C` for which this is a defaulted
comparison operator function, if there is one. -/
def DefaultedComparison.classFor (d : DefaultedComparison) : Option EntityId :=
  d.candidateClasses.find? d.isDefaultedFor

/-- [class.compare.default]/1: "A defaulted comparison operator function shall
be a non-template function that" satisfies the three bullets for some class
`C`, and "A definition of a comparison operator as defaulted that appears in
a class shall be the first declaration of that function." -/
def DefaultedComparison.conformance (d : DefaultedComparison) : Conformance :=
  if !d.isTemplate && d.classFor.isSome && (d.definedInClass.isNone || d.isFirstDeclaration)
  then .wellFormed else .illFormed

/-- [class.compare.default]/1: the two parameter forms determine `C`. -/
theorem paramsFor_unique {C C' : EntityId} {ps : List QualType}
    (h : paramsFor C ps = true) (h' : paramsFor C' ps = true) : C = C' := by
  match ps with
  | [p, q] =>
    simp only [paramsFor, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h h'
    cases hp : p with | mk pc pt =>
    subst hp
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases h' with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h1] at h2; exact Option.some.inj h2
    · unfold constRefClassOf at h1; unfold classOf at h2; split at h1 <;> split at h2 <;> simp_all
    · unfold classOf at h1; unfold constRefClassOf at h2; split at h1 <;> split at h2 <;> simp_all
    · rw [h1] at h2; exact Option.some.inj h2
  | [] | [_] | _ :: _ :: _ :: _ => simp [paramsFor] at h

/-- [class.compare.default]/1: "a defaulted comparison operator function for
class `C`" — the class is unique. -/
theorem DefaultedComparison.isDefaultedFor_unique (d : DefaultedComparison) {C C' : EntityId}
    (h : d.isDefaultedFor C = true) (h' : d.isDefaultedFor C' = true) : C = C' := by
  simp only [isDefaultedFor, Bool.and_eq_true] at h h'
  exact paramsFor_unique h.2 h'.2

/-- [class.compare.default]/1: `classFor` returns a class satisfying the three
bullets. -/
theorem DefaultedComparison.classFor_spec (d : DefaultedComparison) {C : EntityId}
    (h : d.classFor = some C) : d.isDefaultedFor C = true := by
  unfold classFor at h
  exact List.find?_some h

/-- [class.compare.default]/1: a well-formed defaulted comparison is a
non-template function that is a defaulted comparison operator function for
some class. -/
theorem DefaultedComparison.conformance_wellFormed (d : DefaultedComparison)
    (h : d.conformance = .wellFormed) :
    d.isTemplate = false ∧ ∃ C, d.isDefaultedFor C = true := by
  unfold conformance at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hc
    obtain ⟨⟨ht, C, hC⟩, _⟩ := hc
    exact ⟨ht, C, d.classFor_spec hC⟩
  · cases h

section Examples

private def S : EntityId := ⟨1⟩
private def tS : QualType := .unqual (.class_ S)
private def tConstRefS : QualType := .unqual (.reference .lvalue (.mk .c (.class_ S)))
private def tE : QualType := .unqual (.enum ⟨2⟩)

-- `struct S; bool operator==(S, S) = default;`  // error: S is not complete
-- (a non-member cannot be a friend declared earlier, and `S` is incomplete)
#guard (DefaultedComparison.conformance
  { id := ⟨100⟩, op := .eq, params := [tS, tS], completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = .illFormed
#guard (DefaultedComparison.isDefaultedFor
  { id := ⟨100⟩, op := .eq, params := [tS, tS], friendOf := [S],
    completeAtDefinition := fun _ => false, declaredReturn := .type boolType } S) = false

-- `struct S { friend bool operator==(S, const S&) = default; };`
-- error: parameters of different types
#guard (DefaultedComparison.conformance
  { id := ⟨101⟩, op := .eq, params := [tS, tConstRefS], friendOf := [S],
    definedInClass := some S, completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = .illFormed

-- `enum E { }; bool operator==(E, E) = default;`
-- error: not a member or friend of a class
#guard (DefaultedComparison.conformance
  { id := ⟨102⟩, op := .eq, params := [tE, tE], completeAtDefinition := fun _ => true,
    declaredReturn := .type boolType }) = .illFormed

-- OK: `friend bool operator==(const S&, const S&) = default;` in `S`
#guard (DefaultedComparison.conformance
  { id := ⟨103⟩, op := .eq, params := [tConstRefS, tConstRefS], friendOf := [S],
    definedInClass := some S, completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = .wellFormed
-- OK: `bool operator==(const S&) const = default;` — implicit object parameter first
#guard (DefaultedComparison.classFor
  { id := ⟨104⟩, op := .eq, params := [tConstRefS], memberOf := some { cls := S, cv := .c },
    definedInClass := some S, completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = some S
-- not OK: `bool operator==(const S&) = default;` (non-const member: `S&` and `const S&`)
#guard (DefaultedComparison.conformance
  { id := ⟨105⟩, op := .eq, params := [tConstRefS], memberOf := some { cls := S },
    definedInClass := some S, completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = .illFormed
-- OK: friend declared in `S`, defaulted later at namespace scope where `S` is complete
#guard (DefaultedComparison.conformance
  { id := ⟨106⟩, op := .eq, params := [tS, tS], friendOf := [S],
    completeAtDefinition := fun c => c == S, isFirstDeclaration := false,
    declaredReturn := .type boolType }) = .wellFormed
-- not OK: defaulted in the class but not on the first declaration
#guard (DefaultedComparison.conformance
  { id := ⟨107⟩, op := .eq, params := [tS, tS], friendOf := [S], definedInClass := some S,
    completeAtDefinition := fun _ => false, isFirstDeclaration := false,
    declaredReturn := .type boolType }) = .illFormed
-- not OK: a template
#guard (DefaultedComparison.conformance
  { id := ⟨108⟩, op := .eq, isTemplate := true, params := [tS, tS], friendOf := [S],
    definedInClass := some S, completeAtDefinition := fun _ => false,
    declaredReturn := .type boolType }) = .illFormed

end Examples

/-! ## Paragraph 4: the implicitly declared `==` -/

/-- [class.access]: access of a member declaration, copied by
[class.compare.default]/4. -/
inductive Access where
  | public_ | protected_ | private_
  deriving Repr, DecidableEq

/-- [class.compare.default]/4: name of a member or friend declared in a
*member-specification*: an operator function name for a comparison operator,
or anything else. -/
inductive DeclName where
  | operator (op : CompOp)
  | other (name : String)
  deriving Repr, DecidableEq

/-- [class.compare.default]/4: a member or friend function declaration in a
*member-specification*, with the parts of the *function-definition* that the
implicit declaration of `operator==` copies or replaces. -/
structure MemberDecl where
  /-- The *declarator-id*. -/
  name : DeclName
  access : Access
  returnType : DeclaredReturn
  /-- The *parameter-declaration-clause* (parameter types). -/
  params : List QualType
  /-- Function cv-qualifiers and ref-qualifier. -/
  cv : CV := {}
  ref : RefQualifier := none
  /-- Identity of the trailing *requires-clause*, if any. -/
  requiresClause : Option Nat := none
  isFriend : Bool := false
  isVirtual : Bool := false
  isConstexpr : Bool := false
  isConsteval : Bool := false
  /-- Attributes of the *function-definition* (e.g. `nodiscard`). -/
  attributes : List String := []
  /-- The *function-body* is `= default;`. -/
  isDefaulted : Bool := false
  /-- The declaration is implicit rather than written in the
  *member-specification*. -/
  isImplicit : Bool := false

/-- [class.compare.default]/4: the member is a "three-way comparison operator
function defined as defaulted in the *member-specification*". -/
def MemberDecl.isDefaultedSpaceship (d : MemberDecl) : Bool :=
  d.name == .operator .spaceship && d.isDefaulted

/-- [class.compare.default]/4: the implicitly declared `==` for a defaulted
three-way comparison operator function: "the same access and
*function-definition* and in the same class scope …, except that the return
type is replaced with `bool` and the *declarator-id* is replaced with
`operator==`". -/
def MemberDecl.implicitEq (d : MemberDecl) : MemberDecl :=
  { d with name := .operator .eq, returnType := .type boolType, isImplicit := true }

/-- [class.compare.default]/4: "If the *member-specification* does not
explicitly declare any member or friend named `operator==`, an `==` operator
function is declared implicitly for each three-way comparison operator
function defined as defaulted in the *member-specification*". The result
does not depend on whether a `<=>` is defined as deleted (second note). -/
def implicitEqDecls (ms : List MemberDecl) : List MemberDecl :=
  if ms.any (·.name == .operator .eq) then []
  else (ms.filter (·.isDefaultedSpaceship)).map (·.implicitEq)

/-- [class.compare.default]/4: an explicit `operator==` suppresses all
implicit declarations. -/
theorem implicitEqDecls_of_explicit (ms : List MemberDecl) (d : MemberDecl) (hd : d ∈ ms)
    (h : d.name = .operator .eq) : implicitEqDecls ms = [] := by
  have hany : ms.any (·.name == .operator .eq) = true := by
    simp only [List.any_eq_true]
    exact ⟨d, hd, by simp [h]⟩
  simp [implicitEqDecls, hany]

/-- [class.compare.default]/4: otherwise there is exactly one implicit `==`
for each defaulted `<=>`. -/
theorem implicitEqDecls_length (ms : List MemberDecl)
    (h : ms.any (·.name == .operator .eq) = false) :
    (implicitEqDecls ms).length = (ms.filter (·.isDefaultedSpaceship)).length := by
  simp [implicitEqDecls, h]

/-- [class.compare.default]/4 and its first note: every implicit declaration
is an `operator==` returning `bool`, defined as defaulted, with the access,
*parameter-declaration-clause*, trailing *requires-clause* and
`friend`/`virtual`/`constexpr`/`consteval` of its three-way comparison. -/
theorem implicitEqDecls_spec (ms : List MemberDecl) (e : MemberDecl)
    (he : e ∈ implicitEqDecls ms) :
    ∃ d ∈ ms, d.isDefaultedSpaceship = true ∧ e = d.implicitEq ∧
      e.name = .operator .eq ∧ e.isDefaulted = true ∧
      e.access = d.access ∧ e.params = d.params ∧ e.requiresClause = d.requiresClause ∧
      e.isFriend = d.isFriend ∧ e.isVirtual = d.isVirtual ∧
      e.isConstexpr = d.isConstexpr ∧ e.isConsteval = d.isConsteval ∧
      boolReturnConformance e.returnType = .wellFormed := by
  unfold implicitEqDecls at he
  split at he
  · cases he
  · simp only [List.mem_map, List.mem_filter] at he
    obtain ⟨d, ⟨hd, hs⟩, rfl⟩ := he
    refine ⟨d, hd, hs, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [MemberDecl.isDefaultedSpaceship, Bool.and_eq_true] at hs
    exact hs.2

section Example4

private def X : EntityId := ⟨7⟩
private def tX : QualType := .unqual (.class_ X)
private def tConstRefX : QualType := .unqual (.reference .lvalue (.mk .c (.class_ X)))

/-- The *member-specification* of the example of [class.compare.default]/4. -/
private def exX : List MemberDecl :=
  [ -- friend constexpr std::partial_ordering operator<=>(X, X) requires (sizeof(T) != 1) = default;
    { name := .operator .spaceship, access := .public_, returnType := .type (.unqual (.class_ ⟨900⟩)),
      params := [tX, tX], requiresClause := some 0, isFriend := true, isConstexpr := true,
      isDefaulted := true },
    -- [[nodiscard]] virtual std::strong_ordering operator<=>(const X&) const = default;
    { name := .operator .spaceship, access := .public_, returnType := .type (.unqual (.class_ ⟨902⟩)),
      params := [tConstRefX], cv := .c, isVirtual := true, attributes := ["nodiscard"],
      isDefaulted := true } ]

-- implicitly declares: `friend constexpr bool operator==(X, X) requires (sizeof(T) != 1) = default;`
-- and `[[nodiscard]] virtual bool operator==(const X&) const = default;`
#guard (implicitEqDecls exX).length = 2
#guard (implicitEqDecls exX).map (·.name) = [.operator .eq, .operator .eq]
#guard (implicitEqDecls exX).map (·.isFriend) = [true, false]
#guard (implicitEqDecls exX).map (·.isConstexpr) = [true, false]
#guard (implicitEqDecls exX).map (·.isVirtual) = [false, true]
#guard (implicitEqDecls exX).map (·.requiresClause) = [some 0, none]
#guard (implicitEqDecls exX).map (·.attributes) = [[], ["nodiscard"]]
#guard (implicitEqDecls exX).map (·.cv) = [.none, .c]
#guard (implicitEqDecls exX).map (·.params.length) = [2, 1]
#guard (implicitEqDecls exX).all (·.isDefaulted)
#guard (implicitEqDecls exX).all fun e => boolReturnConformance e.returnType == .wellFormed
-- An explicitly declared `operator==` (member or friend) suppresses the implicit ones.
#guard (implicitEqDecls
  ({ name := .operator .eq, access := .private_, returnType := .type boolType,
     params := [tConstRefX], cv := .c } :: exX)).length = 0

end Example4

end CppStd.Classes.Part04

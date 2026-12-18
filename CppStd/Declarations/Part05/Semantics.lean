import CppStd.Declarations.Part05.Attributes

/-!
# Semantics of the standard attributes and of annotations

Draft: `source/declarations.tex`, subclauses [dcl.attr.assume] …
[dcl.attr.annotation]: the rules beyond argument form and appertainment
(which are in `CppStd.Declarations.Part05.Attributes`).
-/

namespace CppStd.Declarations.Part05

open CppStd

/-! ## [dcl.attr.assume] -/

/-- [dcl.attr.assume]/1: what evaluating the converted expression of an
assumption would do "at the point where the assumption appears"; anything
other than yielding a value (an exception, non-termination) is `other`. -/
inductive WouldEvaluate where
  | toTrue | toFalse | other
  deriving Repr, DecidableEq

/-- [dcl.attr.assume]/1: "If the converted expression would evaluate to
`true` at the point where the assumption appears, the assumption has no
effect. Otherwise, evaluation of the assumption has runtime-undefined
behavior." -/
def assumptionBehavior : WouldEvaluate → BehaviorClass
  | .toTrue => .defined
  | _ => .undefined

/-- [dcl.attr.assume]/1: evaluation of an assumption in program state `s`,
where `cond` says what the expression would evaluate to. "The expression is
not evaluated": the state is returned unchanged; `none` is undefined
behavior. -/
def evalAssumption {σ : Type} (cond : σ → WouldEvaluate) (s : σ) : Option σ :=
  if assumptionBehavior (cond s) = .defined then some s else none

/-- [dcl.attr.assume]/1: an assumption never changes the program state, even
if its expression has side effects. -/
theorem evalAssumption_no_effect {σ : Type} (cond : σ → WouldEvaluate) (s s' : σ)
    (h : evalAssumption cond s = some s') : s' = s := by
  unfold evalAssumption at h
  split at h <;> simp_all

/-- [dcl.attr.assume]/1: evaluation is defined exactly when the expression
would evaluate to `true`. -/
theorem evalAssumption_defined_iff {σ : Type} (cond : σ → WouldEvaluate) (s : σ) :
    (evalAssumption cond s).isSome = true ↔ cond s = .toTrue := by
  unfold evalAssumption
  cases h : cond s <;> simp [assumptionBehavior]

/-- [dcl.attr.assume]/3, example: `int divide_by_32(int x) { [[assume(x >= 0)]];
return x/32; }` — "The instructions produced for the division may omit
handling of negative values": with the assumption, a shift is a correct
implementation of the division on every execution with defined behavior. -/
theorem divide_by_32 (x : Int)
    (h : evalAssumption (fun x : Int => if x ≥ 0 then .toTrue else .toFalse) x = some x) :
    Int.tdiv x 32 = x >>> 5 := by
  have hx : x ≥ 0 := by
    unfold evalAssumption at h
    split at h
    · rename_i h1; by_cases hx : x ≥ 0
      · exact hx
      · simp [hx, assumptionBehavior] at h1
    · cases h
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  rw [Int.shiftRight_eq_div_pow]
  rfl

/- [dcl.attr.assume]/3, example: `[[assume(++y == 43)]];` with `y == 42` —
"y is not incremented"; `f(int y)`: the state stays 42. With `y == 0` the
behavior is undefined. -/
#guard evalAssumption (fun y : Int => if y + 1 == 43 then .toTrue else .toFalse) 42 == some 42
#guard evalAssumption (fun y : Int => if y + 1 == 43 then .toTrue else .toFalse) 0 == none
#guard evalAssumption (fun x : Int => if x ≥ 0 then .toTrue else .toFalse) (-1) == none

/-! ## Marking by redeclaration: [dcl.attr.deprecated]/3, [dcl.attr.unused]/3,
[dcl.attr.nodiscard]/2 -/

/-- One declaration of a name or entity, as the redeclaration rules of
`deprecated`, `maybe_unused` and `nodiscard` see it: whether it has the
attribute and, if so, the unevaluated-string of its argument clause, if any. -/
abbrev Marking := Option (Option String)

/-- [dcl.attr.unused]/3: "An entity is considered marked after the first
declaration that marks it" (likewise the notes in [dcl.attr.deprecated]/3 and
[dcl.attr.nodiscard]/2): the entity is marked after its first `n`
declarations iff one of them has the attribute. "An entity declared without
the attribute can later be redeclared with the attribute and vice-versa", in
any form: no sequence of markings is excluded. -/
def markedAfter (ds : List Marking) (n : Nat) : Bool :=
  (ds.take n).any Option.isSome

/-- Notes in [dcl.attr.deprecated]/3 and [dcl.attr.nodiscard]/2: "after an
entity is marked …, later redeclarations do not un-deprecate the entity". -/
theorem markedAfter_mono (ds : List Marking) {m n : Nat} (hmn : m ≤ n)
    (h : markedAfter ds m = true) : markedAfter ds n = true := by
  unfold markedAfter at *
  rw [List.any_eq_true] at *
  obtain ⟨x, hx, hs⟩ := h
  refine ⟨x, ?_, hs⟩
  have : ds.take m = (ds.take n).take m := by rw [List.take_take, Nat.min_eq_left hmn]
  rw [this] at hx
  exact List.mem_of_mem_take hx

/-- "An entity initially declared without the attribute can be marked … by a
subsequent redeclaration." -/
example : markedAfter [none, some none, none] 1 = false ∧
    markedAfter [none, some none, none] 2 = true ∧
    markedAfter [none, some none, none] 3 = true := by decide

/-- The texts provided within the attribute-argument-clauses of the
attributes applied by the first `n` declarations. -/
def markingTexts (ds : List Marking) (n : Nat) : List String :=
  (ds.take n).filterMap fun m => m.join

/-! ## [dcl.attr.deprecated]/4 -/

/-- [dcl.attr.deprecated]/4 (recommended practice): the diagnostic an
implementation should produce "in case the program refers to a name or entity
other than to declare it, after a declaration that specifies the attribute":
`none` if no diagnostic is called for, otherwise the texts the message
"should include". `n` is the number of declarations of the entity that
precede the reference. -/
def deprecationDiagnostic (ds : List Marking) (n : Nat) : Option (List String) :=
  if markedAfter ds n then some (markingTexts ds n) else none

#guard deprecationDiagnostic [none, some (some "use g"), some none] 1 == none
#guard deprecationDiagnostic [none, some (some "use g"), some none] 2 == some ["use g"]
#guard deprecationDiagnostic [none, some (some "use g"), some (some "obsolete")] 3
  == some ["use g", "obsolete"]

/-! ## [dcl.attr.fallthrough] -/

/-- Statements, as far as [dcl.attr.fallthrough]/1 distinguishes them
([stmt]). -/
inductive Stmt where
  /-- Any statement not listed below. -/
  | other
  /-- `[[fallthrough]];` — a fallthrough statement. -/
  | fallthrough
  /-- A labeled statement ([stmt.label]). -/
  | labeled (l : LabelKind) (s : Stmt)
  /-- A compound statement ([stmt.block]). -/
  | compound (ss : List Stmt)
  /-- An `if` statement with its substatements ([stmt.if]). -/
  | ifElse (thenS elseS : Stmt)
  /-- A `switch` statement with its substatement ([stmt.switch]). -/
  | switch (body : Stmt)
  /-- An iteration statement with its substatement ([stmt.iter]). -/
  | loop (body : Stmt)
  /-- An expansion statement with its substatement ([stmt.expand]). -/
  | expansion (body : Stmt)
  deriving Repr

/-- [dcl.attr.fallthrough]/1: "a labeled statement whose label is a case
label or default label". -/
def Stmt.isCaseLabeled : Stmt → Bool
  | .labeled .case _ | .labeled .default _ => true
  | _ => false

mutual
/-- [dcl.attr.fallthrough]/1: whether every fallthrough statement in a
statement satisfies the rules.

* `depth`: number of enclosing `switch` statements;
* `next`: if the next statement that would be executed after the statement
  completes is a case- or default-labeled statement, the depth of the switch
  the label belongs to; `none` if there is no such statement, or it is not
  part of the same execution of the substatement of the innermost enclosing
  iteration statement;
* `ok`: there is an enclosing `switch`, and the innermost one is contained in
  the innermost enclosing expansion statement, if any.

A fallthrough statement is accepted when `ok` holds and the next statement is
a case/default label "for the same switch statement", read as the innermost
enclosing one. -/
def Stmt.fallthroughOK (depth : Nat) (next : Option Nat) (ok : Bool) : Stmt → Bool
  | .other => true
  | .fallthrough => ok && next == some depth
  | .labeled _ s => s.fallthroughOK depth next ok
  | .compound ss => Stmt.fallthroughOKList depth next ok ss
  | .ifElse t e => t.fallthroughOK depth next ok && e.fallthroughOK depth next ok
  | .switch b => b.fallthroughOK (depth + 1) next true
  | .loop b => b.fallthroughOK depth none ok
  | .expansion b => b.fallthroughOK depth none false
/-- [dcl.attr.fallthrough]/1 for the statements of a compound statement: the
next statement after each is the following one; after the last, whatever
follows the compound statement. -/
def Stmt.fallthroughOKList (depth : Nat) (next : Option Nat) (ok : Bool) : List Stmt → Bool
  | [] => true
  | s :: rest =>
    s.fallthroughOK depth
      (match rest with
       | t :: _ => if t.isCaseLabeled then some depth else none
       | [] => next) ok &&
    Stmt.fallthroughOKList depth next ok rest
end

/-- [dcl.attr.fallthrough]/1: verdict for a function body. -/
def fallthroughConformance (body : Stmt) : Conformance :=
  if body.fallthroughOK 0 none false then .wellFormed else .illFormed

/-- A case-labeled `other` statement. -/
private def case_ (s : Stmt := .other) : Stmt := .labeled .case s

/- [dcl.attr.fallthrough]/3, example, statement by statement. -/
-- `case 1: case 2: g(); [[fallthrough]]; case 3: …` — OK
#guard fallthroughConformance
  (.switch (.compound [case_ (case_ .other), .fallthrough, case_])) == .wellFormed
-- `case 3: do { [[fallthrough]]; } while (false); case 6:` — error: next
-- statement is not part of the same substatement execution
#guard fallthroughConformance
  (.switch (.compound [case_ (.loop (.compound [.fallthrough])), case_])) == .illFormed
-- `case 7: while (false) { [[fallthrough]]; } case 5:` — error
#guard fallthroughConformance
  (.switch (.compound [case_ (.loop (.compound [.fallthrough])), case_])) == .illFormed
-- `case 4: i(); [[fallthrough]]; }` — error: no next case label
#guard fallthroughConformance
  (.switch (.compound [case_, .fallthrough])) == .illFormed
-- the whole example
#guard fallthroughConformance
  (.switch (.compound
    [case_ (case_ .other), .fallthrough,
     case_ (.loop (.compound [.fallthrough])),
     case_ (.loop (.compound [.fallthrough])),
     case_ (.loop (.compound [.fallthrough])),
     case_, case_, .fallthrough])) == .illFormed
/- "A fallthrough statement may only appear within an enclosing switch statement." -/
#guard fallthroughConformance (.compound [.fallthrough, case_]) == .illFormed
/- The next statement may be reached out of nested blocks and `if`s. -/
#guard fallthroughConformance
  (.switch (.compound [case_ (.compound [.other, .ifElse (.compound [.fallthrough]) .other]),
                       .labeled .default .other])) == .wellFormed
/- The next statement must be a case label, not another kind of statement or label. -/
#guard fallthroughConformance
  (.switch (.compound [case_, .fallthrough, .other, case_])) == .illFormed
#guard fallthroughConformance
  (.switch (.compound [case_, .fallthrough, .labeled .identifier case_])) == .illFormed
/- A switch inside a loop is fine; the label must be for the same switch. -/
#guard fallthroughConformance
  (.loop (.switch (.compound [case_, .fallthrough, case_]))) == .wellFormed
#guard fallthroughConformance
  (.switch (.compound [case_ (.switch (.compound [case_, .fallthrough])), case_])) == .illFormed
/- "The innermost enclosing switch statement of a fallthrough statement S
shall be contained in the innermost enclosing expansion statement of S." -/
#guard fallthroughConformance
  (.switch (.compound [case_ (.expansion (.compound [.fallthrough])), case_])) == .illFormed
#guard fallthroughConformance
  (.expansion (.switch (.compound [case_, .fallthrough, case_]))) == .wellFormed

/-- [dcl.attr.fallthrough]/1: "A fallthrough statement may only appear within
an enclosing switch statement", whatever follows it. -/
theorem fallthrough_requires_switch (next : Option Nat) :
    Stmt.fallthroughOK 0 next false .fallthrough = false := by
  simp [Stmt.fallthroughOK]

/-- [dcl.attr.fallthrough]/2 (recommended practice): whether an
implementation should refrain from warning that a case or default label is
reachable from another one: it should when a fallthrough statement is used on
that path; "implementations should issue a warning if a fallthrough statement
is not dynamically reachable". -/
structure FallthroughDiagnostics where
  /-- Whether the path into the label passes through a fallthrough statement. -/
  viaFallthroughStatement : Bool
  /-- Whether the fallthrough statement is dynamically reachable. -/
  dynamicallyReachable : Bool
  deriving Repr, DecidableEq

/-- [dcl.attr.fallthrough]/2: the implicit-fallthrough warning should be suppressed. -/
def FallthroughDiagnostics.suppressImplicitFallthroughWarning (d : FallthroughDiagnostics) : Bool :=
  d.viaFallthroughStatement

/-- [dcl.attr.fallthrough]/2: an unreachable-fallthrough warning should be issued. -/
def FallthroughDiagnostics.warnUnreachable (d : FallthroughDiagnostics) : Bool :=
  d.viaFallthroughStatement && !d.dynamicallyReachable

/-! ## First-declaration rules: [dcl.attr.indet]/2, [dcl.attr.noreturn]/1 -/

/-- One declaration of a function, in program order within its translation
unit: the translation unit, and whether the declaration specifies the
attribute in question (for `indeterminate`: on a given parameter). -/
structure AttrDecl where
  tu : Nat
  specifies : Bool
  deriving Repr, DecidableEq

/-- The first declaration of the function in translation unit `tu`. -/
def firstDeclIn (ds : List AttrDecl) (tu : Nat) : Option AttrDecl :=
  ds.find? (·.tu == tu)

/-- [dcl.attr.noreturn]/1: "The first declaration of a function shall specify
the `noreturn` attribute if any declaration of that function specifies the
`noreturn` attribute"; [dcl.attr.indet]/2: "If a function parameter is
declared with the `indeterminate` attribute, it shall be so declared in the
first declaration of its function." Violated when some declaration specifies
the attribute and the first declaration in its translation unit does not. -/
def firstDeclarationViolated (ds : List AttrDecl) : Bool :=
  ds.any fun d => d.specifies && (firstDeclIn ds d.tu).any (!·.specifies)

/-- [dcl.attr.indet]/2: the parameter is declared with the attribute "in the
first declaration of its function in one translation unit and … without … in
its first declaration in another translation unit". -/
def firstDeclarationsMismatch (ds : List AttrDecl) : Bool :=
  ds.any fun d => ds.any fun e =>
    d.tu != e.tu &&
    (firstDeclIn ds d.tu).any (·.specifies) && (firstDeclIn ds e.tu).any (!·.specifies)

/-- [dcl.attr.noreturn]/1: "a function is declared with the `noreturn`
attribute in one translation unit and the same function is declared without
the `noreturn` attribute in another translation unit". -/
def declarationsMismatch (ds : List AttrDecl) : Bool :=
  ds.any fun d => ds.any fun e => d.tu != e.tu && d.specifies && !e.specifies

/-- [dcl.attr.indet]/2: verdict for the declarations of one function with
respect to one of its parameters: ill-formed if the first-declaration rule is
broken; "ill-formed, no diagnostic required" on a mismatch between first
declarations in different translation units. -/
def indeterminateDeclarationsConformance (ds : List AttrDecl) : Conformance :=
  if firstDeclarationViolated ds then .illFormed
  else if firstDeclarationsMismatch ds then .illFormedNDR
  else .wellFormed

/-- [dcl.attr.noreturn]/1: verdict for the declarations of one function:
ill-formed if the first-declaration rule is broken; "ill-formed, no
diagnostic required" on a mismatch across translation units. -/
def noreturnDeclarationsConformance (ds : List AttrDecl) : Conformance :=
  if firstDeclarationViolated ds then .illFormed
  else if declarationsMismatch ds then .illFormedNDR
  else .wellFormed

#guard indeterminateDeclarationsConformance [⟨1, true⟩, ⟨1, false⟩, ⟨1, true⟩] == .wellFormed
#guard indeterminateDeclarationsConformance [⟨1, false⟩, ⟨1, true⟩] == .illFormed
#guard indeterminateDeclarationsConformance [⟨1, true⟩, ⟨2, false⟩] == .illFormedNDR
#guard indeterminateDeclarationsConformance [⟨1, true⟩, ⟨2, true⟩, ⟨2, false⟩] == .wellFormed
#guard noreturnDeclarationsConformance [⟨1, true⟩, ⟨1, false⟩] == .wellFormed
#guard noreturnDeclarationsConformance [⟨1, false⟩, ⟨1, true⟩] == .illFormed
#guard noreturnDeclarationsConformance [⟨1, true⟩, ⟨2, false⟩] == .illFormedNDR
#guard noreturnDeclarationsConformance [⟨1, false⟩, ⟨2, false⟩] == .wellFormed

/-- [dcl.attr.noreturn]/1, [dcl.attr.indet]/2: in a well-formed program, a
declaration that specifies the attribute is preceded (or is itself) a first
declaration in its translation unit that specifies it. -/
theorem first_specifies_of_wellFormed {ds : List AttrDecl}
    (h : firstDeclarationViolated ds = false) {d : AttrDecl} (hd : d ∈ ds)
    (hs : d.specifies = true) :
    ∃ f, firstDeclIn ds d.tu = some f ∧ f.specifies = true := by
  unfold firstDeclarationViolated at h
  rw [List.any_eq_false] at h
  have h1 := h d hd
  simp only [hs, Bool.true_and] at h1
  cases hf : firstDeclIn ds d.tu with
  | none =>
    unfold firstDeclIn at hf
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf d hd)
  | some f =>
    refine ⟨f, rfl, ?_⟩
    simp [hf] at h1
    exact h1

/-! ## [dcl.attr.indet] -/

/-- [basic.indet] (owned there): the initial state of the bytes of storage
obtained for an object with automatic storage duration. -/
inductive InitialStorage where
  | erroneous | indeterminate
  deriving Repr, DecidableEq

/-- [dcl.attr.indet]/1: "The attribute specifies that the storage of an
object with automatic storage duration is initially indeterminate rather than
erroneous." -/
def initialStorage (hasIndeterminateAttribute : Bool) : InitialStorage :=
  if hasIndeterminateAttribute then .indeterminate else .erroneous

/-- [dcl.attr.indet]/3 (note): "Reading from an uninitialized variable that
is marked `[[indeterminate]]` can cause undefined behavior"; without the
attribute the read has erroneous behavior ([basic.indet]). -/
def uninitializedReadBehavior : InitialStorage → BehaviorClass
  | .indeterminate => .undefined
  | .erroneous => .erroneous

/- [dcl.attr.indet]/3, example: `void f(int); void h() { int d1, d2
[[indeterminate]]; f(d1); f(d2); }` — "f(d1): erroneous behavior; f(d2):
undefined behavior". -/
#guard uninitializedReadBehavior (initialStorage false) == .erroneous
#guard uninitializedReadBehavior (initialStorage true) == .undefined

/-! ## [dcl.attr.unused]/4 -/

/-- What [dcl.attr.unused]/4 looks at for one declared entity or label. -/
structure UnusedSubject where
  /-- Marked `maybe_unused` ([dcl.attr.unused]/3). -/
  marked : Bool
  /-- For a structured binding declaration: whether each of its structured
  bindings is used; `none` for anything else. -/
  bindingsUsed : Option (List Bool) := none
  deriving Repr, DecidableEq

/-- [dcl.attr.unused]/4 (recommended practice): whether an implementation
may still warn that the entity (or its structured bindings, or the label) is
used or unused. "For an entity marked `maybe_unused`, implementations should
not emit a warning …. For a structured binding declaration not marked
`maybe_unused`, implementations should not emit such a warning unless all of
its structured bindings are unused. For a label to which `maybe_unused` is
applied, implementations should not emit a warning". -/
def unusedWarningAppropriate (s : UnusedSubject) : Bool :=
  !s.marked &&
  match s.bindingsUsed with
  | none => true
  | some used => used.all (!·)

/- [dcl.attr.unused]/5, example: `[[maybe_unused]] void f([[maybe_unused]]
bool thing1, [[maybe_unused]] bool thing2) { [[maybe_unused]] bool b = thing1
&& thing2; assert(b); #ifdef NDEBUG goto x; #endif [[maybe_unused]] x: }` —
"Implementations should not warn that b or x is unused, whether or not NDEBUG
is defined." -/
#guard unusedWarningAppropriate ⟨true, none⟩ == false
/- `auto [a, b] = p;` using only `a`: no warning; using neither: a warning is fine. -/
#guard unusedWarningAppropriate ⟨false, some [true, false]⟩ == false
#guard unusedWarningAppropriate ⟨false, some [false, false]⟩ == true
#guard unusedWarningAppropriate ⟨true, some [false, false]⟩ == false

/-! ## [dcl.attr.nodiscard] -/

/-- Types, as far as [dcl.attr.nodiscard]/3–4 distinguishes them. -/
inductive ResultType where
  /-- (Possibly cv-qualified) `void`. -/
  | void
  /-- A (possibly cv-qualified) class or enumeration type; `marked` is its
  `nodiscard` marking in a reachable declaration. -/
  | classOrEnum (marked : Marking)
  /-- Any other type, including references to class types. -/
  | other
  deriving Repr, DecidableEq

/-- [dcl.attr.nodiscard]/3: "A nodiscard type is a (possibly cv-qualified)
class or enumeration type marked `nodiscard` in a reachable declaration." -/
def ResultType.isNodiscard : ResultType → Bool
  | .classOrEnum m => m.isSome
  | _ => false

/-- The expressions [dcl.attr.nodiscard]/3 considers. -/
inductive DiscardCandidate where
  /-- A function call expression ([expr.call]): the called function's
  `nodiscard` marking in a reachable declaration, and its return type. -/
  | functionCall (function : Marking) (returnType : ResultType)
  /-- An explicit type conversion ([expr.type.conv], [expr.static.cast],
  [expr.cast]): the marking of the constructor it constructs the object
  through, if it uses one, and the type of the object it initializes. -/
  | explicitConversion (constructor : Option Marking) (objectType : ResultType)
  /-- Any other expression, with its type. -/
  | otherExpression (type : ResultType)
  deriving Repr, DecidableEq

/-- [dcl.attr.nodiscard]/3: "A nodiscard call is either a function call
expression that calls a function declared `nodiscard` in a reachable
declaration or whose return type is a nodiscard type, or an explicit type
conversion that constructs an object through a constructor declared
`nodiscard` in a reachable declaration, or that initializes an object of a
nodiscard type." -/
def DiscardCandidate.isNodiscardCall : DiscardCandidate → Bool
  | .functionCall f r => f.isSome || r.isNodiscard
  | .explicitConversion c t => (c.any Option.isSome) || t.isNodiscard
  | .otherExpression _ => false

/-- The type of the expression. -/
def DiscardCandidate.type : DiscardCandidate → ResultType
  | .functionCall _ r => r
  | .explicitConversion _ t => t
  | .otherExpression t => t

/-- The context in which an expression appears, for [dcl.attr.nodiscard]/4. -/
structure DiscardContext where
  /-- A discarded-value expression ([expr.prop]). -/
  discardedValue : Bool
  potentiallyEvaluated : Bool
  /-- Explicitly cast to `void`. -/
  castToVoid : Bool
  deriving Repr, DecidableEq

/-- [dcl.attr.nodiscard]/4 (recommended practice): "Appearance of a nodiscard
call as a potentially evaluated discarded-value expression of non-void type
is discouraged unless explicitly cast to `void`. Implementations should issue
a warning in such cases." -/
def discardWarningRecommended (e : DiscardCandidate) (c : DiscardContext) : Bool :=
  e.isNodiscardCall && c.discardedValue && c.potentiallyEvaluated &&
  e.type != .void && !c.castToVoid

/-- [dcl.attr.nodiscard]/4: "The unevaluated-string in a `nodiscard`
attribute-argument-clause should be used in the message of the warning": the
strings attached to whatever makes the expression a nodiscard call. -/
def DiscardCandidate.rationale : DiscardCandidate → List String
  | .functionCall f r =>
    f.join.toList ++ (match r with | .classOrEnum m => m.join.toList | _ => [])
  | .explicitConversion c t =>
    (c.join.join).toList ++ (match t with | .classOrEnum m => m.join.toList | _ => [])
  | .otherExpression _ => []

/-- A discarded statement-expression. -/
private def discarded : DiscardContext := ⟨true, true, false⟩

/- [dcl.attr.nodiscard]/5, example:
`struct [[nodiscard]] my_scopeguard {};`
`struct my_unique { my_unique() = default; [[nodiscard]] my_unique(int fd); };`
`struct [[nodiscard]] error_info {};`
`error_info enable_missile_safety_mode(); void launch_missiles();` -/
-- `my_scopeguard();` — warning encouraged
#guard discardWarningRecommended
  (.explicitConversion (some none) (.classOrEnum (some none))) discarded
-- `(void)my_scopeguard(),` — warning not encouraged, cast to void
#guard !discardWarningRecommended
  (.explicitConversion (some none) (.classOrEnum (some none))) ⟨true, true, true⟩
-- `my_unique(42);` — warning encouraged
#guard discardWarningRecommended
  (.explicitConversion (some (some none)) (.classOrEnum none)) discarded
-- `my_unique();` — warning not encouraged
#guard !discardWarningRecommended
  (.explicitConversion (some none) (.classOrEnum none)) discarded
-- `enable_missile_safety_mode();` — warning encouraged
#guard discardWarningRecommended (.functionCall none (.classOrEnum (some none))) discarded
-- `launch_missiles();`
#guard !discardWarningRecommended (.functionCall none .void) discarded
-- `error_info &foo(); void f() { foo(); }` — warning not encouraged: not a
-- nodiscard call, because neither the (reference) return type nor the
-- function is declared nodiscard
#guard !discardWarningRecommended (.functionCall none .other) discarded
/- A `[[nodiscard("reason")]]` function: the reason is the rationale. -/
#guard (DiscardCandidate.functionCall (some (some "reason")) .other).rationale == ["reason"]
/- An unevaluated operand (e.g. of `decltype`) is not potentially evaluated. -/
#guard !discardWarningRecommended (.functionCall (some none) .other) ⟨true, false, false⟩

/-- [dcl.attr.nodiscard]/2–3 with [dcl.attr.unused]/3: whether the entity is
marked `nodiscard` at a point after `n` of its (reachable) declarations. -/
def nodiscardMarking (ds : List Marking) (n : Nat) : Marking :=
  (ds.take n).find? Option.isSome |>.join

theorem nodiscardMarking_isSome (ds : List Marking) (n : Nat) :
    (nodiscardMarking ds n).isSome = markedAfter ds n := by
  unfold nodiscardMarking markedAfter
  induction ds.take n with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simpa [List.find?] using ih
    | some x => simp [List.find?]

/-! ## [dcl.attr.noreturn]/2 -/

/-- How an invocation of a function ends. -/
inductive InvocationOutcome where
  /-- The invocation eventually returns. -/
  | returns
  /-- The function terminates by throwing an exception. -/
  | throws
  /-- Neither (non-termination, program termination). -/
  | neither
  deriving Repr, DecidableEq

/-- [dcl.attr.noreturn]/2: "If a function `f` is invoked where `f` was
previously declared with the `noreturn` attribute and that invocation
eventually returns, the behavior is runtime-undefined." Note: "The function
can terminate by throwing an exception." -/
def noreturnInvocationBehavior (previouslyDeclaredNoreturn : Bool) :
    InvocationOutcome → BehaviorClass
  | .returns => if previouslyDeclaredNoreturn then .undefined else .defined
  | .throws | .neither => .defined

/- [dcl.attr.noreturn]/4, example: `[[noreturn]] void f() { throw "error"; }`
— OK; `[[noreturn]] void q(int i) { if (i > 0) throw "positive"; }` —
"behavior is undefined if called with an argument <= 0". -/
#guard noreturnInvocationBehavior true .throws == .defined
#guard (fun (i : Int) => noreturnInvocationBehavior true (if i > 0 then .throws else .returns)) 1
  == .defined
#guard (fun (i : Int) => noreturnInvocationBehavior true (if i > 0 then .throws else .returns)) 0
  == .undefined

/-- [dcl.attr.noreturn]/3 (recommended practice): "Implementations should
issue a warning if a function marked `[[noreturn]]` might return." -/
def mayReturnWarningRecommended (markedNoreturn mightReturn : Bool) : Bool :=
  markedNoreturn && mightReturn

/-! ## [dcl.attr.nouniqueaddr] -/

/-- The subobjects of a class object that [intro.object] classifies. -/
inductive SubobjectKind where
  | baseClass
  /-- A non-static data member, with whether it is declared with
  `no_unique_address`. -/
  | member (noUniqueAddress : Bool)
  | arrayElement
  deriving Repr, DecidableEq

/-- [dcl.attr.nouniqueaddr]/1: "The attribute-token `no_unique_address`
specifies that a non-static data member is a potentially-overlapping
subobject" ([intro.object]: a base class subobject, or a non-static data
member declared with the attribute). -/
def SubobjectKind.isPotentiallyOverlapping : SubobjectKind → Bool
  | .baseClass => true
  | .member nua => nua
  | .arrayElement => false

/-- [dcl.attr.nouniqueaddr]/2 (note and example): a member "can share the
address of another non-static data member or that of a base class" — in the
example, `hasher`, `pred` and `alloc` "could have the same address as
`buckets` if their respective types are all empty". Whether two members of
one object may be given the same address by an implementation: one of them
must be potentially-overlapping and of empty class type. (Two subobjects of
the same type never share an address, [intro.object].) -/
def mayShareAddress (a b : SubobjectKind) (aEmpty bEmpty sameType : Bool) : Bool :=
  !sameType && ((a.isPotentiallyOverlapping && aEmpty) || (b.isPotentiallyOverlapping && bEmpty))

/- [dcl.attr.nouniqueaddr]/2, example: `[[no_unique_address]] Hash hasher;
[[no_unique_address]] Pred pred; [[no_unique_address]] Allocator alloc;
Bucket *buckets;`. -/
#guard mayShareAddress (.member true) (.member false) true false false
#guard !mayShareAddress (.member true) (.member false) false false false
#guard !mayShareAddress (.member false) (.member false) true false false

/-! ## [dcl.attr.annotation]/2–4 -/

/-- What [dcl.attr.annotation]/2 delegates to [meta.reflection] and
[expr.const]: for the constant-expression `c` of an annotation, the result of
`std::meta::reflect_constant(c)` if that expression is a constant expression. -/
structure AnnotationEvaluator (E V : Type) where
  reflectConstant : E → Option V

/-- [dcl.attr.annotation]/2: "Let E be the expression
`std::meta::reflect_constant(constant-expression)`. E shall be a constant
expression". -/
def annotationConformance {E V : Type} (R : AnnotationEvaluator E V) (a : Annotation E) :
    Conformance :=
  if (R.reflectConstant a.expr).isSome then .wellFormed else .illFormed

/-- [dcl.attr.annotation]/2: "the result of E is the underlying constant of
the annotation". -/
def underlyingConstant {E V : Type} (R : AnnotationEvaluator E V) (a : Annotation E) : Option V :=
  R.reflectConstant a.expr

/-- [dcl.attr.annotation]/2: a well-formed annotation has an underlying constant. -/
theorem underlyingConstant_isSome {E V : Type} (R : AnnotationEvaluator E V) (a : Annotation E)
    (h : annotationConformance R a = .wellFormed) : (underlyingConstant R a).isSome = true := by
  unfold annotationConformance at h
  split at h
  · assumption
  · cases h

/-- [dcl.attr.annotation]/3: an annotation produced for an entity: identified
by the declaration and the position of the `annotation` (or of its
instantiation) that produced it, carrying its underlying constant. -/
structure ProducedAnnotation (V : Type) where
  declaration : Nat
  position : Nat
  value : V
  deriving Repr, DecidableEq

/-- Annotations produced by one declaration (number `d`), given the
underlying constants of its `annotation`s in order. -/
def producedBy {V : Type} (d : Nat) (vs : List V) : List (ProducedAnnotation V) :=
  vs.zipIdx.map fun (v, i) => ⟨d, i, v⟩

/-- Annotations of an entity from declaration number `d` on. -/
def annotationsFrom {V : Type} : Nat → List (List V) → List (ProducedAnnotation V)
  | _, [] => []
  | d, vs :: rest => producedBy d vs ++ annotationsFrom (d + 1) rest

/-- [dcl.attr.annotation]/3: "Each annotation or instantiation thereof
produces a unique annotation": the annotations of an entity, given for each
of its declarations the underlying constants of the annotations applied
there. Nothing is merged, even among equal constants. -/
def annotationsOf {V : Type} (decls : List (List V)) : List (ProducedAnnotation V) :=
  annotationsFrom 0 decls

theorem length_producedBy {V : Type} (d : Nat) (vs : List V) :
    (producedBy d vs).length = vs.length := by
  simp [producedBy]

theorem length_annotationsFrom {V : Type} : ∀ (d : Nat) (decls : List (List V)),
    (annotationsFrom d decls).length = (decls.map List.length).sum
  | _, [] => rfl
  | d, vs :: rest => by
    simp [annotationsFrom, length_producedBy, length_annotationsFrom (d + 1) rest]

/-- [dcl.attr.annotation]/3: one annotation is produced per `annotation`. -/
theorem length_annotationsOf {V : Type} (decls : List (List V)) :
    (annotationsOf decls).length = (decls.map List.length).sum :=
  length_annotationsFrom 0 decls

/- [dcl.attr.annotation]/3, example: `[[=1]] void f(); [[=2, =3, =2]] void
g(); void g [[=4, =2]] ();` — "f has one annotation and g has five
annotations." -/
#guard (annotationsOf [[1]]).length == 1
#guard (annotationsOf [[2, 3, 2], [4, 2]]).length == 5
#guard (annotationsOf [[2, 3, 2], [4, 2]]).map (·.value) == [2, 3, 2, 4, 2]
#guard (annotationsOf [[2, 3, 2], [4, 2]]).eraseDups.length == 5

/-- Where a substitution failure arises ([temp.deduct]). -/
inductive SubstitutionSite where
  /-- In the immediate context of the function type, template parameter
  types or explicit-specifier. -/
  | immediateContext
  /-- In an `annotation`. -/
  | annotation
  /-- Elsewhere outside the immediate context. -/
  | otherNonImmediate
  deriving Repr, DecidableEq

/-- [dcl.attr.annotation]/4: "Substituting into an annotation is not in the
immediate context." -/
def SubstitutionSite.inImmediateContext : SubstitutionSite → Bool
  | .immediateContext => true
  | .annotation | .otherNonImmediate => false

/-- Result of substituting template arguments into a declaration. -/
inductive SubstitutionResult where
  | success
  /-- Type deduction fails; the candidate is not viable ([temp.deduct]). -/
  | deductionFailure
  /-- The program is ill-formed. -/
  | illFormed
  deriving Repr, DecidableEq

/-- [temp.deduct] with [dcl.attr.annotation]/4: the result of a
substitution, given where (if anywhere) it produces an invalid type or
expression: only in the immediate context is that a deduction failure. -/
def substitutionResult : Option SubstitutionSite → SubstitutionResult
  | none => .success
  | some s => if s.inImmediateContext then .deductionFailure else .illFormed

/- [dcl.attr.annotation]/4, example: `template<class T> [[=T::type()]] void
f(T t); void f(int); void g() { f(0); f('0'); }` — "f(0): OK; f('0'): error,
substituting into the annotation results in an invalid expression". For
`f(0)` the non-template `f(int)` is selected and the annotation is not
instantiated; for `f('0')` substituting `T = char` into the annotation
fails. -/
#guard substitutionResult (some .annotation) == .illFormed
#guard substitutionResult (some .immediateContext) == .deductionFailure

end CppStd.Declarations.Part05

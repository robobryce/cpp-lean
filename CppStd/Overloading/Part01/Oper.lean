import CppStd.Overloading.Part01.Resolve

/-!
# Operators in expressions ([over.match.oper])
-/

namespace CppStd.Overloading.Part01

/-! ## Operators and Table [over.match.oper] -/

/-- The category of an operator that determines which rewritten candidates
exist ([over.match.oper]/3). -/
inductive OperatorCategory where
  /-- `==` ([expr.eq]). -/
  | equality
  /-- `!=` ([expr.eq]). -/
  | inequality
  /-- `<`, `<=`, `>`, `>=` ([expr.rel]). -/
  | relational
  /-- `<=>` ([expr.spaceship]). -/
  | threeWay
  /-- The assignment operators `=`, `+=`, … ([over.assign]). -/
  | assignment
  /-- Any other operator. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- An operator subject to overload resolution: its spelling, arity and
category. -/
structure Operator where
  /-- Spelling, e.g. `"+"`; `"&"` with arity 1 is the unary operator. -/
  name : String := "+"
  /-- Number of operands, 1 or 2. -/
  arity : Nat := 2
  /-- Category. -/
  category : OperatorCategory := .other
  deriving Repr, DecidableEq, Inhabited

/-- The operators `,`, the unary `&` and `->`: no built-in candidates, no
non-member candidates for `->`, and fallback to the built-in operator when no
function is viable ([over.match.oper]/3, /12). -/
def Operator.isCommaOrUnaryAmpOrArrow (op : Operator) : Bool :=
  (op.name == "," && op.arity == 2) || (op.name == "&" && op.arity == 1) || op.name == "->"

/-- The operators `=`, `[]` and `->` have no non-member candidates
([over.match.oper]/3). -/
def Operator.hasNoNonMemberCandidates (op : Operator) : Bool :=
  (op.name == "=" && op.arity == 2) || op.name == "[]" || op.name == "->"

/-- Whether the operator is an assignment operator `=`, `+=`, `-=` …
([over.assign]): spelling ends with `=` and is not a comparison. -/
def Operator.isAssignment (op : Operator) : Bool :=
  op.arity == 2 && op.name != "==" && op.name != "!=" && op.name != "<=" && op.name != ">=" &&
    op.name.endsWith "="

/-- One row of Table [over.match.oper]. -/
structure OperatorNotationRow where
  subclause : String
  expression : String
  asMemberFunction : String
  asNonMemberFunction : Option String
  deriving Repr, DecidableEq

/-- Table [over.match.oper]: relationship between operator and function call
notation. -/
def operatorNotationTable : List OperatorNotationRow :=
  [ { subclause := "over.unary", expression := "@a", asMemberFunction := "(a).operator@ ()",
      asNonMemberFunction := some "operator@(a)" },
    { subclause := "over.binary", expression := "a@b", asMemberFunction := "(a).operator@ (b)",
      asNonMemberFunction := some "operator@(a, b)" },
    { subclause := "over.assign", expression := "a=b", asMemberFunction := "(a).operator= (b)",
      asNonMemberFunction := none },
    { subclause := "over.sub", expression := "a[b]", asMemberFunction := "(a).operator[](b)",
      asNonMemberFunction := none },
    { subclause := "over.ref", expression := "a->", asMemberFunction := "(a).operator->()",
      asNonMemberFunction := none },
    { subclause := "over.inc", expression := "a@", asMemberFunction := "(a).operator@ (0)",
      asNonMemberFunction := some "operator@(a, 0)" } ]

/-- The operator spelling `@` of a row, derived from its expression. -/
def OperatorNotationRow.operator (r : OperatorNotationRow) : String :=
  let s := r.expression.toList
  let rest := if s.head? == some 'a' then s.tail else s
  if rest.take 3 == "[b]".toList then "[]"
  else String.ofList (rest.takeWhile fun c => c != 'a' && c != 'b')

def OperatorNotationRow.hasNonMember (r : OperatorNotationRow) : Bool :=
  r.asNonMemberFunction.isSome

/-! ## [over.match.oper]/1–2: built-in operators and the notation -/

/-- [over.match.oper]/1: if no operand of an operator has a class or
enumeration type, the operator is assumed to be a built-in operator and
interpreted according to [expr.compound]. -/
def operandsAllNonClassOrEnum (operands : List Argument) : Bool :=
  operands.all fun a => !isClassOrEnum a.type

/-- `.`, `.*` and `::` cannot be overloaded: they are always built-in
operators ([over.match.oper]/1 note). -/
def nonOverloadable : List String := [".", ".*", "::"]

/-- `?:` cannot be overloaded, but the rules of this subclause determine the
conversions applied to its second and third operands ([over.match.oper]/1
note, [expr.cond]). -/
def conditionalOperator : Operator := { name := "?:", arity := 3, category := .other }

/-- The function-call notation equivalent to an operator expression, as in
Table [over.match.oper]: `operator@` is written with the operator's own
spelling. -/
def Operator.memberNotation (op : Operator) (operandNames : List String) : String :=
  let args := match operandNames.tail with
    | [b] => b
    | _ => ""
  "(" ++ (operandNames.head?).getD "a" ++ ").operator" ++ op.name ++ " (" ++ args ++ ")"

/-- The non-member function-call notation; `none` where the table has no
entry. -/
def Operator.nonMemberNotation? (op : Operator) (operandNames : List String) : Option String :=
  if op.hasNoNonMemberCandidates && op.name != "[]" && op.name != "->" then none
  else if op.name == "[]" || op.name == "->" then none
  else some ("operator" ++ op.name ++ "(" ++ String.intercalate ", " operandNames ++ ")")

/-! ## [over.match.oper]/3: the four candidate sets -/

/-- The facts about names, built-in candidates and conversions that the
construction of the operator candidate sets needs; each is owned by the
subclause named. -/
structure OperatorLookups where
  /-- Search for `operator@` in a class scope ([over.match.oper]/3) or for
  a name in the scope of a class or namespace ([over.match.oper]/4). -/
  scopeLookup : EntityId → String → List Function
  /-- Result of unqualified lookup for `operator@` in the rewritten function
  call, ignoring all member functions ([basic.lookup.unqual],
  [basic.lookup.argdep]). -/
  nonMemberLookup : String → List Function
  /-- The candidate operator functions defined in [over.built] for an
  operator spelling. -/
  builtIn : String → List Function
  /-- Whether an operand can be converted to a parameter type according to
  [over.best.ics]. -/
  convertible : Argument → QualType → Bool
  /-- Whether a declaration would correspond to `g` if its name were changed
  ([basic.scope.scope]). -/
  corresponds : Function → Function → Bool
  /-- Namespace scope of a non-member function ([over.match.oper]/4). -/
  namespaceScopeOf : Function → EntityId
  /-- Whether a type is a complete class type or a class currently being
  defined ([over.match.oper]/3). -/
  isCompleteClassOrBeingDefined : QualType → Bool
  /-- The type yielded by the user-defined conversion of an operand of class
  type to a parameter ([over.ics.user]); `none` if the operand does not need a
  user-defined conversion. -/
  userDefinedConversionResult : Argument → QualType → Option QualType

/-- The type of the left operand (or `void` if there is none). -/
def leftOperandType (operands : List Argument) : QualType :=
  Option.map (fun a : Argument => a.type) (operands[0]?) |>.getD voidType

/-- Member candidates: if `T₁` is a complete class type or a class currently
being defined, the result of a search for `operator@` in the scope of `T₁`;
otherwise empty ([over.match.oper]/3). -/
def memberCandidates (L : OperatorLookups) (op : Operator) (leftType : QualType) : List Function :=
  if L.isCompleteClassOrBeingDefined leftType then
    (classId? leftType).elim [] (fun c => L.scopeLookup c op.name)
  else []

/-- Whether a function's `i`-th parameter has type `T` or "reference to
`cv T`". -/
def paramIsOrRefersTo (f : Function) (i : Nat) (T : QualType) : Bool :=
  match f.params[i]? with
  | none => false
  | some p => p == T || (p.ty.isReference && referent p == T)

/-- Non-member candidates ([over.match.oper]/3): empty for `=`, `[]` and
`->`; otherwise the result of unqualified lookup ignoring member functions.
If no operand has a class type, only functions whose first parameter has type
`T₁` (or reference to `cv T₁`) when `T₁` is an enumeration type, or whose
second parameter has type `T₂` (or reference to `cv T₂`) when `T₂` is an
enumeration type, are candidates. -/
def nonMemberCandidates (L : OperatorLookups) (op : Operator) (operands : List Argument) :
    List Function :=
  if op.hasNoNonMemberCandidates then []
  else
    let found := L.nonMemberLookup op.name
    let T1 := operands[0]?.map (·.type)
    let T2 := operands[1]?.map (·.type)
    if operands.any (·.type.ty.isClass) then found
    else found.filter fun f =>
      (T1.elim false fun T => T.ty.isEnum && paramIsOrRefersTo f 0 T) ||
      (T2.elim false fun T => T.ty.isEnum && paramIsOrRefersTo f 1 T)

/-- Whether a built-in candidate accepts operand types to which the given
operands can be converted ([over.match.oper]/3). -/
def acceptsOperands (L : OperatorLookups) (b : Function) (operands : List Argument) : Bool :=
  b.params.length == operands.length &&
    (operands.zip b.params).all fun (a, p) => L.convertible a p

/-- Whether two functions have the same parameter-type-list. -/
def sameParameterList (f g : Function) : Bool := QualType.beqList f.params g.params

/-- The built-in candidates ([over.match.oper]/3): empty for `,`, the unary
`&` and `->`; otherwise the candidate operator functions of [over.built]
with the same operator name, accepting the same number of operands, accepting
operand types to which the operands can be converted, and not having the same
parameter-type-list as any non-member or rewritten non-member candidate that is
not a function template specialization. For the first parameter of the built-in
assignment operators only standard conversion sequences are considered
([over.match.oper]/5). -/
def builtInCandidates (L : OperatorLookups) (op : Operator) (nonMembers : List Function)
    (operands : List Argument) : List Candidate :=
  if op.isCommaOrUnaryAmpOrArrow then []
  else
    ((L.builtIn op.name).filter fun b =>
      b.name == op.name && acceptsOperands L b operands &&
        !(nonMembers.any fun f => !f.isTemplate && sameParameterList b f)).map fun b =>
      let c := toCandidate {} false b
      { c with
        origin := .builtIn
        params := c.params.mapIdx fun i p =>
          if i == 0 && op.isAssignment then { p with restriction := .standardOnly } else p }

/-- A synthesized rewritten candidate: the order of the two parameters is
reversed. A candidate synthesized from a member candidate has its object
parameter as the second parameter, so implicit conversions are considered for
the first but not for the second parameter ([over.match.oper]/3 note). -/
def reversedCandidate (c : Candidate) : Candidate :=
  { c with id := 2 * c.id + 1, params := c.params.reverse, origin := .reversed }

/-- Whether the rewritten candidate was synthesized with reversed parameters. -/
def Candidate.isSynthesizedReversed (c : Candidate) : Bool := c.origin == .reversed

/-- [over.match.oper]/4: `F` named `operator==` is a rewrite target with
first operand `o` unless a search for `operator!=` in the scope `S` from the
instantiation context of the operator expression finds a function or function
template that would correspond to `F` if its name were `operator==`, where
`S` is the scope of the class type of `o` if `F` is a class member, and the
namespace scope of which `F` is a member otherwise. -/
def isRewriteTargetWithFirstOperand (L : OperatorLookups) (F : Function) (o : Argument) : Bool :=
  let S := if F.memberOf?.isSome then (classId? o.type).getD default else L.namespaceScopeOf F
  !(L.scopeLookup S "operator!=").any fun g => L.corresponds g F

/-- The non-rewritten candidates (member, non-member and built-in) for the
expression with operator `op` and the given operands. -/
def nonRewrittenCandidates (L : OperatorLookups) (op : Operator) (operands : List Argument) :
    List Candidate :=
  let members := (memberCandidates L op (leftOperandType operands)).map
    (toCandidate { impliedObjectClass := classId? (leftOperandType operands) } true)
  let nonMembers := nonMemberCandidates L op operands
  members ++ nonMembers.map (toCandidate {} false) ++
    builtInCandidates L op nonMembers operands

/-- The rewritten candidate set ([over.match.oper]/3):
- for the relational operators, all non-rewritten candidates for `x <=> y`;
- for the relational and three-way comparison operators, also a synthesized
  candidate with the parameters reversed for each non-rewritten candidate for
  `y <=> x`;
- for `!=`, all non-rewritten candidates for `x == y` that are rewrite
  targets with first operand `x`;
- for the equality operators, also a synthesized reversed candidate for each
  non-rewritten candidate for `y == x` that is a rewrite target with first
  operand `y`;
- for all other operators, empty. -/
def rewrittenCandidates (L : OperatorLookups) (op : Operator) (operands : List Argument) :
    List Candidate :=
  let spaceship := { name := "<=>", arity := 2, category := .threeWay : Operator }
  let eq := { name := "==", arity := 2, category := .equality : Operator }
  let fwd (op' : Operator) := nonRewrittenCandidates L op' operands
  let bwd (op' : Operator) := nonRewrittenCandidates L op' operands.reverse
  let targetsFirst (cs : List Candidate) (o : Argument) :=
    cs.filter fun c => isRewriteTargetWithFirstOperand L c.fn o
  match op.category with
  | .relational => fwd spaceship ++ (bwd spaceship).map reversedCandidate
  | .threeWay => (bwd spaceship).map reversedCandidate
  | .inequality => targetsFirst (fwd eq) (operands[0]?.getD default)
  | .equality =>
      (targetsFirst (bwd eq) (operands[0]?.getD default)).map reversedCandidate
  | _ => []

/-- [over.match.oper]/7: the set of candidate functions for an operator is
the union of the member, non-member, built-in and rewritten candidates, after
the exclusions of [over.match.funcs.general]/9. -/
def operatorCandidates (referenceRelated : QualType → QualType → Bool) (L : OperatorLookups)
    (op : Operator) (operands : List Argument) : List Candidate :=
  let members := (memberCandidates L op (leftOperandType operands)).map
    (toCandidate { impliedObjectClass := classId? (leftOperandType operands) } true)
  let nonMembers := nonMemberCandidates L op operands
  let rw := rewrittenCandidates L op operands
  let rewrittenNonMembers : List Function :=
    (rw.filter fun c : Candidate => c.origin != CandidateOrigin.reversed).map (fun c => c.fn)
  afterExclusions referenceRelated operands
    (members ++ nonMembers.map (toCandidate {} false) ++
      builtInCandidates L op (nonMembers ++ rewrittenNonMembers) operands ++ rw)

/-! ## [over.match.oper]/8–13: selection and interpretation -/

/-- [over.match.oper]/8: the argument list contains all the operands of the
operator; the best function is selected from the candidate set. If the
candidate set is empty, overload resolution is unsuccessful. -/
def operatorResolution (o : Oracles ICS) (referenceRelated : QualType → QualType → Bool)
    (L : OperatorLookups) (op : Operator) (operands : List Argument) : Option Candidate :=
  resolve o ⟨.operator, operatorCandidates referenceRelated L op operands, operands⟩

/-- For `->` the second operand is ignored in selecting the `operator->`
function ([over.match.oper]/12). -/
def arrowOperands (operands : List Argument) : List Argument := operands.take 1

/-- How an operator expression is interpreted once overload resolution has
selected a candidate ([over.match.oper]/9–13). -/
inductive OperatorInterpretation where
  /-- The selected non-rewritten function is called with the operands in the
  function-call notation of Table [over.match.oper]. -/
  | callFunction (c : Candidate)
  /-- A rewritten `operator<=>` candidate `c` was selected for `@`: `x @ y` is
  `0 @ (y <=> x)` when `c` is synthesized with reversed parameters, and
  `(x <=> y) @ 0` otherwise. -/
  | rewrittenSpaceship (c : Candidate) (reversed : Bool)
  /-- A rewritten `operator==` candidate `c` was selected for `@`: `!(y == x)`
  when `@` is `!=` and `c` is reversed, `!(x == y)` when `@` is `!=`, and
  `y == x` when `@` is `==`. -/
  | rewrittenEquality (c : Candidate) (negated : Bool) (reversed : Bool)
  /-- A built-in candidate was selected: the operands of class type are
  converted to the corresponding parameter types and the operator is treated
  as the corresponding built-in operator ([over.match.oper]/11). -/
  | builtIn (c : Candidate) (convertedOperands : List Argument)
  /-- `operator->` was selected; on return, `->` is applied to the returned
  value with the original second operand ([over.match.oper]/12). -/
  | arrow (c : Candidate)
  /-- No viable function for `,`, unary `&` or `->`: the operator is assumed
  to be the built-in operator ([over.match.oper]/13). -/
  | builtInFallback
  deriving Repr

/-- [over.match.oper]/10: if a rewritten `operator==` candidate is selected,
its return type shall be `cv bool`. -/
def rewrittenEqualityReturnTypeRequirement (c : Candidate) : Requirement :=
  { holds := c.fn.returnType.ty == .fundamental .bool, onViolation := .illFormed }

/-- The operands of class type converted to the types of the corresponding
parameters of the selected built-in operation function, except that the
second standard conversion sequence of a user-defined conversion sequence is
not applied ([over.match.oper]/11). -/
def convertedOperands (L : OperatorLookups) (c : Candidate) (operands : List Argument) :
    List Argument :=
  let types : List QualType := c.params.map (fun p : Param => p.type)
  (operands.zip types).map fun (a, p) =>
    if a.type.ty.isClass then { a with type := (L.userDefinedConversionResult a p).getD p } else a

/-- The interpretation of an operator expression. -/
def interpretOperator (o : Oracles ICS) (referenceRelated : QualType → QualType → Bool)
    (L : OperatorLookups) (op : Operator) (operands : List Argument) :
    Option OperatorInterpretation :=
  match operatorResolution o referenceRelated L op operands with
  | none => if op.isCommaOrUnaryAmpOrArrow then some .builtInFallback else none
  | some c =>
      if (rewrittenCandidates L op operands).any fun c' => c'.id == c.id then
        match op.category with
        | .relational | .threeWay => some (.rewrittenSpaceship c c.isSynthesizedReversed)
        | .equality | .inequality => some (.rewrittenEquality c (op.category == .inequality) c.isSynthesizedReversed)
        | _ => none
      else if c.origin == .builtIn then some (.builtIn c (convertedOperands L c operands))
      else if op.name == "->" then some (.arrow c)
      else some (.callFunction c)

/-- If no candidate is viable for `,`, the unary `&` or `->`, the operator is
assumed to be the built-in operator ([over.match.oper]/13). -/
theorem interpretOperator_fallback (o : Oracles ICS) (referenceRelated : QualType → QualType → Bool)
    (L : OperatorLookups) (op : Operator) (operands : List Argument)
    (h : operatorResolution o referenceRelated L op operands = none)
    (hb : op.isCommaOrUnaryAmpOrArrow) :
    interpretOperator o referenceRelated L op operands = some .builtInFallback := by
  simp [interpretOperator, h, hb]

/-- If the candidate set is empty, overload resolution is unsuccessful
([over.match.oper]/8 footnote). -/
theorem operatorResolution_empty (o : Oracles ICS) (referenceRelated : QualType → QualType → Bool)
    (L : OperatorLookups) (op : Operator) (operands : List Argument)
      (h : operatorCandidates referenceRelated L op operands = []) :
    operatorResolution o referenceRelated L op operands = none :=
  resolve_none_of_empty o h

/-- [over.match.oper]/12: applying `operator->` repeatedly until a value of
non-class type is returned, with the original second operand. -/
inductive ArrowChain (o : Oracles ICS) (referenceRelated : QualType → QualType → Bool)
    (L : OperatorLookups) : Argument → Argument → Prop where
  /-- The value has non-class type: the operator is applied to it as a
  built-in. -/
  | done (v second : Argument) (h : !v.type.ty.isClass) :
      ArrowChain o referenceRelated L v second
  /-- An `operator->` function `f` is selected for the value `v` (ignoring the
  second operand); it returns `r`, and the process continues with `r`. -/
  | step (v second : Argument) (c : Candidate) (r : Argument)
      (h : operatorResolution o referenceRelated L { name := "->", arity := 2 } [v, second] = some c)
      (hr : c.fn.returnType = r.type) :
      ArrowChain o referenceRelated L r second → ArrowChain o referenceRelated L v second

/-! ## [over.match.oper]/14: lookup in operator expressions and in function calls -/

/-- If some operand has class type, every non-member function found by
unqualified lookup is a non-member candidate. -/
theorem nonMemberCandidates_of_classOperand (L : OperatorLookups) (op : Operator)
    (operands : List Argument) (h : operands.any (fun a => a.type.ty.isClass) = true)
    (hn : !op.hasNoNonMemberCandidates) :
    nonMemberCandidates L op operands = L.nonMemberLookup op.name := by
  simp only [nonMemberCandidates]
  simp only [show op.hasNoNonMemberCandidates = false from by simpa using hn, h, ite_true]
  simp
end CppStd.Overloading.Part01

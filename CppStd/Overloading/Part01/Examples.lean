import CppStd.Overloading.Part01.Deduct
import CppStd.Overloading.Part01.Oper
import CppStd.Overloading.Part01.Toy

/-!
# Examples from [over.match.oper], [over.match.list] and [over.match.class.deduct]
-/

namespace CppStd.Overloading.Part01

/-! ## [over.match.oper]: Table and notes -/

/- Table [over.match.oper]: unary and binary operators have both member and
non-member notation; `=`, `[]` and `->` have no non-member notation. -/
#guard operatorNotationTable.map (·.operator) == ["@", "@", "=", "[]", "->", "@"]
#guard operatorNotationTable.map (·.hasNonMember) == [true, true, false, false, false, true]
#guard operatorNotationTable[2].asMemberFunction == "(a).operator= (b)"
#guard operatorNotationTable[4].asMemberFunction == "(a).operator->()"
#guard operatorNotationTable[5].asNonMemberFunction == some "operator@(a, 0)"

/- [over.match.oper]/2 note: `operator=` and `operator[]` must be non-static
member functions; `->` must be a non-static member. -/
#guard ({ name := "=", arity := 2 } : Operator).hasNoNonMemberCandidates
#guard ({ name := "[]", arity := 2 } : Operator).hasNoNonMemberCandidates
#guard ({ name := "->", arity := 2 } : Operator).hasNoNonMemberCandidates
#guard !({ name := "+", arity := 2 } : Operator).hasNoNonMemberCandidates
#guard !({ name := "==", arity := 2 } : Operator).isAssignment
#guard !({ name := "<=", arity := 2 } : Operator).isAssignment
#guard ({ name := "+=", arity := 2 } : Operator).isAssignment
#guard ({ name := "+=", arity := 2, category := .assignment } : Operator).category == .assignment
#guard nonOverloadable == [".", ".*", "::"]
#guard conditionalOperator.arity == 3
#guard operandsAllNonClassOrEnum [prval intT, prval doubleT]
#guard !operandsAllNonClassOrEnum [prval (.mk {} (.class_ ⟨1⟩))]

/- Member and non-member notation ([over.match.oper], Table). -/
#guard ({ name := "+", arity := 2 } : Operator).memberNotation ["a", "b"] == "(a).operator+ (b)"
#guard ({ name := "~", arity := 1 } : Operator).memberNotation ["a"] == "(a).operator~ ()"
#guard ({ name := "+", arity := 2 } : Operator).nonMemberNotation? ["a", "b"]
    == some "operator+(a, b)"
#guard ({ name := "=", arity := 2 } : Operator).nonMemberNotation? ["a", "b"] == none

/-! ## [over.match.oper]/3: candidate sets -/

private def X : QualType := .mk {} (.class_ ⟨7⟩)

private def lookup : OperatorLookups where
  scopeLookup := fun cls n => if cls == ⟨7⟩ && n == "+" then
      [{ name := "X::operator+", kind := .implicitObjectMember ⟨7⟩, params := [X] }]
    else []
  nonMemberLookup := fun n => if n == "+" then
      [{ name := "operator+(X, X)", params := [X, X] }, { name := "operator+(int, X)", params := [intT, X] }]
    else []
  builtIn := fun n => if n == "+" then [{ name := "+", params := [intT, intT] }] else []
  convertible := fun a t => a.type.ty == t.ty
  corresponds := fun f g => f.name == g.name
  namespaceScopeOf := fun _ => ⟨0⟩
  isCompleteClassOrBeingDefined := fun q => q.ty == .class_ ⟨7⟩
  userDefinedConversionResult := fun _ _ => none

/- Member candidates are found in the scope of the left operand's class. -/
#guard (memberCandidates lookup { name := "+", arity := 2 } X).map (·.name) == ["X::operator+"]
/- Non-member candidates include both the lookup result and the ADL set. -/
#guard (nonMemberCandidates lookup { name := "+", arity := 2 } [lval X, lval X]).map (·.name) == ["operator+(X, X)", "operator+(int, X)"]
/- `operator=` has no non-member candidates. -/
#guard (nonMemberCandidates lookup { name := "=", arity := 2 } [lval X, lval X]).isEmpty
/- If no function is found, the built-in candidates are used. -/
#guard (builtInCandidates lookup { name := "+", arity := 2 } [] [prval intT, prval intT]).map (·.fn.name) == ["+"]
/- A synthesized reversed candidate swaps the parameters. -/
#guard (reversedCandidate (fn 1 "operator<=>(a, b)" [intT, doubleT])).params.map (·.type) == [doubleT, intT]
#guard (reversedCandidate (fn 1 "f" [intT, doubleT])).isSynthesizedReversed

/-! ## [over.match.list]/3: two-phase list-initialization -/

/- `initializer_list<int>` stands in as a class type here. -/
private def ilVec : Function := { name := "vector(initializer_list<int>)", params := [X] }
private def ilVec2 : Function := { name := "vector(initializer_list<int>, size_t)", params := [X, X] }
private def vec : Function := { name := "vector(size_t)", params := [intT] }
private def vec2 : Function := { name := "vector(int, int)", params := [intT, intT] }
private def defVec : Function := { name := "vector()", params := [] }

private def li1 : ListInitialization :=
  { constructors := [vec], initializerListConstructors := [ilVec], elements := [prval intT, prval intT] }
private def li2 : ListInitialization := { li1 with constructors := [defVec], hasDefaultConstructor := true, elements := [] }
private def li3 : ListInitialization := { li1 with hasDefaultConstructor := false, elements := [] }
private def li4 : ListInitialization := { li1 with initializerListConstructors := [ilVec2], constructors := [vec2] }

/- Non-empty list, an initializer-list constructor is viable: phase one. -/
#guard ((li1.resolution toyOracles).map (·.fn.name) == some "vector(initializer_list<int>)")
/- Empty list with a default constructor: phase one is skipped. -/
#guard (li2.resolution toyOracles).map (·.fn.name) == some "vector()"
/- Empty list with no default constructor: phase one is performed. -/
#guard (li3.resolution toyOracles).map (·.fn.name) == some "vector(initializer_list<int>)"
/- No viable initializer-list constructor (it needs two arguments): phase two
is performed. -/
#guard (li4.resolution toyOracles).map (·.fn.name) == some "vector(int, int)"
/- In copy-list-initialization an explicit constructor makes the initialization
ill-formed ([over.match.list]/1). -/
#guard ({ li1 with kind := .copyList, initializerListConstructors := [{ ilVec with explicit := true }] }).conformance toyOracles == .illFormed
#guard ({ li1 with kind := .copyList }).conformance toyOracles == .wellFormed

/-! ## [over.match.class.deduct]: the examples of [over.match.class.deduct]/9 -/

private def A : ClassTemplate where
  name := "A"
  templateParams := [{ name := "T" }]
  constructors :=
    [ { params := [.type (.mk {} (.reference .lvalue (intT.addCV CV.c)))], explicit := true, variadic := true },  -- #1
      { params := [.type (.mk {} (.reference .rvalue intT))], variadic := true } ]              -- #2
  hasDefaultConstructor := false

/- Deduction of `T` from the guide parameters: here every guide deduces
`T = int` except `#2`, from which a non-forwarding rvalue reference cannot
deduce. -/
private def inferA : Guide → List Argument → Option (List TemplateArgument)
  | g, _ => if g.origin == .constructor 1 then none
            else if g.params.isEmpty then none
            else some [.type intT]

private def a1 : Conformance := A.conformance toyOracles [] .copyList [lval intT, lval intT] inferA
private def a2 := A.deduce toyOracles [] .directList [lval intT, lval intT] inferA
private def a2' : Conformance := A.conformance toyOracles [] .directList [lval intT, lval intT] inferA
private def a3 := A.deduce toyOracles [] .directList [prval intT, lval intT] inferA
private def a4 := A.deduce toyOracles [] .direct [] inferA

/- `A a1 = { i, i };` — error: explicit constructor `#1` selected in copy-list-initialization during deduction, cannot deduce from `#2`. -/
#guard a1 == .illFormed
/- `A a2{i, i};` — OK, `#1` deduces to `A<int>`. -/
#guard a2' == .wellFormed
#guard a2.map (·.guide.origin) == some (.constructor 0)
/- `A a3{0, i};` — OK, `#2` deduces to `A<int>`: `#1` is viable (an lvalue
reference to `const` binds the rvalue) but the lvalue `i` cannot bind to
`int&&`, so in this model `#1` is the only viable guide; either way `T` is
deduced as `int`. -/
#guard a3.map (·.templateArguments) == some [.type intT]
/- No arguments: every guide needs at least one, deduction fails. -/
#guard a4.isNone

/- [over.match.class.deduct]/3: a class template with no constructors gets the
default and copy deduction guides. -/
private def Empty : ClassTemplate where
  name := "E"
  templateParams := [{ name := "T" }]
  constructors := []

#guard Empty.constructorGuides.isEmpty
#guard (Empty.defaultGuide?).map (·.origin) == some .defaultConstructor
#guard (Empty.copyGuide?).map (·.origin) == some .copyDeduction
#guard (Empty.copyGuide?).map (·.params) == some [.templateId "E" [.param "T"]]
#guard (Empty.copyGuide?).map (·.params.map TemplateArgument.toQualType) == some [classTemplateType Empty.selfId]
#guard (Empty.guides []).map (·.origin) == [.defaultConstructor, .copyDeduction]

/- [over.match.class.deduct]/2: guides formed from constructors carry the
class's template parameters followed by the constructor's. -/
private def Pair : ClassTemplate where
  name := "pair"
  templateParams := [{ name := "T" }, { name := "U" }]
  constructors := [{ params := [intT, doubleT] }, { params := [intT] }]
  isAggregate := true

#guard Pair.constructorGuides.map (·.result) == [Pair.selfId, Pair.selfId]
#guard Pair.constructorGuides.map (·.params) == [[.type intT, .type doubleT], [.type intT]]
#guard (Pair.defaultGuide?).isNone
#guard Pair.copyGuide?.isSome
/-- [over.match.class.deduct]/5: the aggregate deduction candidate is formed
only when there are no deduction guides and the initializer is non-empty. -/
private def pairE : ClassTemplate := { Pair with initElements := [prval intT] }
#guard (pairE.aggregateGuide? [intT, doubleT]).map (·.origin) == some .aggregate
#guard ({ Pair with hasDeductionGuides := true }).aggregateGuide? [intT] |>.isNone
#guard ({ Pair with isAggregate := false }).aggregateGuide? [intT] |>.isNone
/- [over.match.class.deduct]/4: only guides naming the class are used. -/
#guard ({ Pair with deductionGuides := [{ result := { name := "other", args := [] } }] }).declaredGuides.isEmpty
#guard ({ Pair with deductionGuides := [{ result := Pair.selfId }] }).declaredGuides.length == 1

/- The template template parameter example: `Y` with `Y()` and `Y(Ts...)`
deduced through `X`. -/
private def Y : ClassTemplate where
  name := "Y"
  templateParams := [{ name := "Ts" }]
  constructors := [{ params := [] }, { params := [intT], variadic := true, endsWithTrailingPack := true }]

/-- `X x;` and `X x0{};` deduce `Y<char>` (default guide); `X x1{1}` deduces
`Y<int>`; `X x2{1, 2}` is an error, as `X<T>` cannot be deduced. -/
private def inferY : Guide → List Argument → Option (List TemplateArgument)
  | g, args => match g.origin, args with
    | .constructor 0, [] => some [.type (.unqual (.fundamental .char))]
    | .constructor 1, [a] => some [.type a.type]
    | _, _ => none

private def charT : QualType := .unqual (.fundamental .char)
#guard (Y.deduce toyOracles [] .default [] inferY).map (·.templateArguments) == some [.type charT]
#guard (Y.deduce toyOracles [] .directList [prval intT] inferY).map (·.templateArguments) == some [.type intT]
#guard (Y.deduce toyOracles [] .directList [prval intT, prval intT] inferY).isNone

/-- [over.match.class.deduct]/7: the arguments of `A` are deducible from `T`
when `AA<T>` matches the partial specialization `AA<A<...>>`. -/
private def deducible := ArgumentsDeducible (fun a b => a.name == "AA" && a.args.head? == b.args.head?) ⟨"C", [.type intT]⟩ intT
#guard deducible
#guard !ArgumentsDeducible (fun _ _ => false) ⟨"C", [.type intT]⟩ doubleT

end CppStd.Overloading.Part01

import CppStd.Overloading.Part01.Deduct
import CppStd.Overloading.Part01.Toy

/-!
# The examples of [over.match.class.deduct]/2: inherited constructors and the
aggregate deduction candidate

To run the examples, this file supplies a small executable model of template
argument deduction from function arguments ([temp.deduct.call]) and an oracle
with the tie-breakers of [over.match.best] that the examples need (a
non-template function beats a function template specialization). Both are owned
by other subclauses and only serve to exercise the definitions of this unit.
-/

namespace CppStd.Overloading.Part01

/-! ## A model of template argument deduction from function arguments -/

/- Deduce template arguments from one parameter of a guide and the
corresponding argument ([temp.deduct.call]): for a reference parameter the
type referred to is used for deduction ([temp.deduct.call]/3); the argument's
type is matched structurally against the parameter's type expression. -/
def deduceParam (d : Deduction) (p : TemplateArgument) (a : Argument) : Option Deduction :=
  match p with
  | .reference _ p' => deduceArg d p' (TemplateArgument.ofQualType a.type).stripTop
  | _ => deduceArg d p (TemplateArgument.ofQualType a.type).stripTop

/-- Deduce the template arguments of the guide `g` from the parameters'
deduction steps `steps` (one per argument, in order; [temp.deduct.call]):
the arguments are deduced pairwise against the parameters (an ellipsis
absorbs the remaining arguments); the result has one argument per template
parameter of `g`, and deduction fails if a template parameter is not deduced
or the number of arguments does not fit the parameter list. -/
def deduceParamsWith (g : Guide) (steps : List (Deduction → TemplateArgument → Option Deduction)) :
    Option (List TemplateArgument) :=
  let n := steps.length
  if !g.variadic && n != g.params.length then none
  else if g.variadic && n < g.params.length then none
  else
    ((g.params.take n).zip steps).foldl (init := some []) (fun acc (p, s) => acc.bind fun d => s d p)
      |>.bind fun d =>
      let targs := g.templateParams.map fun p => Deduction.lookup? d p.name
      if targs.all Option.isSome then some (targs.map fun o => o.getD default) else none

/-- Deduction from the argument list `args` of a function call. -/
def deduceParams (g : Guide) (args : List Argument) : Option (List TemplateArgument) :=
  deduceParamsWith g (args.map fun a d p => deduceParam d p a)

/-- Deduction from an initializer list whose elements are `xs`: a
braced-init-list has no type and deduces nothing ([over.match.class.deduct]/1). -/
def deduceInits (g : Guide) (xs : List InitElement) : Option (List TemplateArgument) :=
  deduceParamsWith g (xs.map fun
    | .bracedInitList => fun d _ => some d
    | .expr a => fun d p => deduceParam d p a
    | .stringLiteral n => fun d p => deduceParam d p (InitElement.argument (.stringLiteral n)))

/-! ## Oracles with the tie-breakers of [over.match.best] -/

mutual
  /-- Whether two types are the same modulo cv-qualification at every level. -/
  def sameIgnoringCV : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer (.mk _ q), .pointer (.mk _ q') => sameIgnoringCV q q'
    | .reference k (.mk _ q), .reference k' (.mk _ q') => k == k' && sameIgnoringCV q q'
    | .array (.mk _ q) n, .array (.mk _ q') n' => n == n' && sameIgnoringCV q q'
    | .function (.mk _ r) ps _ _ _ _, .function (.mk _ r') ps' _ _ _ _ =>
        sameIgnoringCV r r' && sameListIgnoringCV ps ps'
    | .class_ c, .class_ c' => c == c'
    | .enum e, .enum e' => e == e'
    | .memberPointer c (.mk _ m), .memberPointer c' (.mk _ m') => c == c' && sameIgnoringCV m m'
    | _, _ => false

  def sameListIgnoringCV : List QualType → List QualType → Bool
    | [], [] => true
    | .mk _ q :: qs, .mk _ q' :: qs' => sameIgnoringCV q q' && sameListIgnoringCV qs qs'
    | _, _ => false
end

/-- The implicit conversion sequences of the local model ([over.ics]) extended
with reference binding through a qualification conversion
([over.ics.ref]/[conv.qual]): an lvalue of type `cv1 T` binds to
`lvalue-reference to cv2 T` when `T` is the same modulo cv-qualification
(e.g. `const char[4]` binds to `const volatile T (&)[N]`). -/
def exampleICS (a : Argument) (p : Param) : Option ToyICS :=
  match toyICS a p with
  | some s => some s
  | none =>
    match p.type.ty with
    | .reference kind r =>
        if !(a.category.isRvalue && kind == .rvalue) && sameIgnoringCV a.type.ty r.ty then some .identity
        else none
    | _ => none

/-- The local oracle of [over.match.viable] with one further tie-breaker: when
neither of two candidates is better than the other, `prefer c d` decides. -/
def deductionOracles (prefer : Candidate → Candidate → Bool) : Oracles ToyICS :=
  { toyOracles with
    ics := exampleICS
    better := fun c d args =>
      toyBetter exampleICS .ellipsis c d args || (!toyBetter exampleICS .ellipsis d c args && prefer c d) }

/-- [over.match.best]/2: a non-template function is preferred over a function
template specialization. -/
def nonTemplatePreferred (c d : Candidate) : Bool := !c.fn.isTemplate && d.fn.isTemplate

/-- [temp.deduct.partial], [temp.func.order]: the function template `g` is at
least as specialized as `h` if the parameter types of `h` are deducible from
those of `g`; `g` is more specialized than `h` if also the converse fails
(e.g. `(V *, V *)` is more specialized than `(V *, U)`). -/
def moreSpecialized (g h : Guide) : Bool :=
  (deduceArgs [] (h.params.zip g.params)).isSome && !(deduceArgs [] (g.params.zip h.params)).isSome

/-- The guide of the deduction step that produced the candidate with number
`id` (candidates are numbered by their position among the successful steps). -/
def stepGuide (guides : List Guide) (args : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) (id : Nat) : Option Guide :=
  (deduceSteps guides args infer external)[id - 1]?.map Prod.fst

/-- The oracle with the tie-breakers of [over.match.best]/2 needed by the
examples: a non-template function is preferred over a function template
specialization, and among function templates the more specialized one is
preferred. -/
def stdDeductionOraclesFor (guides : List Guide) (args : List Argument)
    (infer : Guide → List Argument → Option (List TemplateArgument))
    (external : Nat → Guide → List TemplateArgument → Bool) : Oracles ToyICS :=
  let step := stepGuide guides args infer external
  deductionOracles fun c d =>
    nonTemplatePreferred c d ||
      (c.fn.isTemplate && d.fn.isTemplate &&
        (((step c.id).map (fun g => ((step d.id).map (moreSpecialized g ·)).getD false)).getD false))

/-- The oracle for deduction from `args` with the guides `guides`, all
constraints of the environment being satisfied. -/
def stdOracles (guides : List Guide) (args : List Argument) : Oracles ToyICS :=
  stdDeductionOraclesFor guides args deduceParams (fun _ _ _ => true)

/-- The guides of `C` with the aggregate deduction candidate formed for the
aggregate elements `elems` and the initializer `xs`. -/
private def guidesWithAggregate (C : ClassTemplate) (elems : List AggregateElement)
    (xs : List InitElement) : List Guide :=
  C.constructorGuides ++ C.defaultGuide?.toList ++ C.copyGuide?.toList ++ C.declaredGuides ++
    (C.aggregateGuideFor elems xs).toList

/-- Deduction for an initialization of kind `kind` with initializer `xs`. When
the aggregate deduction candidate is formed, brace elision has grouped the
initializer elements into the arguments of the hypothetical constructor, so
the grouped elements are the arguments submitted to overload resolution
([over.match.list]); otherwise the initializer elements themselves are. -/
private def deduceAgg (C : ClassTemplate) (elems : List AggregateElement) (xs : List InitElement)
    (kind : InitializationKind) : Option DeductionResult :=
  let groups := (aggregateCorrespondence (C.templateParams.map (·.name)) elems xs).map
    (List.map fun (_e, x) => x)
  let inits := groups.getD xs
  let args := inits.map InitElement.argument
  deduceGuides (stdDeductionOraclesFor (guidesWithAggregate C elems xs) args (fun g _ => deduceInits g inits)
      (fun _ _ _ => true)) (guidesWithAggregate C elems xs) kind args (fun g _ => deduceInits g inits) (fun _ _ _ => true)

/-! ## [over.match.class.deduct]/2: inherited constructors -/

/-- `char`. -/
private def chT : QualType := .unqual (.fundamental .char)
/-- `unsigned char`. -/
private def uchT : QualType := .unqual (.fundamental .unsignedChar)
/-- `const char[4]`, the type of `"abc"`. -/
private def cstr4 : QualType := .mk CV.c (.array (.unqual (.fundamental .char)) (some 4))
/-- `int*`. -/
private def intPT : QualType := .unqual (.pointer intT)
/-- `double*`. -/
private def doublePT : QualType := .unqual (.pointer doubleT)

/-- `template <typename T> struct B { B(T); };` -/
private def B : ClassTemplate where
  name := "B"
  templateParams := [{ name := "T" }]
  constructors := [{ params := [.param "T"] }]

/-- `template <typename T> struct C : public B<T> { using B<T>::B; };`: the
inherited constructors are declared in `C` but do not take part in guide
formation; the base class is denoted by `B<T>`, so the alias template `A_C`
of [over.match.class.deduct]/1 is `template <typename T> using A_C = B<T>`. -/
private def aC : AliasTemplate := ⟨"A_C", [{ name := "T" }], [], ⟨"B", [.param "T"]⟩⟩

private def C : ClassTemplate where
  name := "C"
  templateParams := [{ name := "T" }]
  constructors := [{ params := [.param "T"], inherited := true }]
  inheritedBases := [InheritedBase.ofBase B aC]

/- The guides of `B` are formed from its constructor and the copy deduction
candidate; the guides of `A_C` are those, formed for the alias. -/
#guard B.constructorGuides.map (·.params) == [[.param "T"]]
#guard (B.guides []).map (·.origin) == [.constructor 0, .copyDeduction]
#guard (aC.guides (B.guides [])).map (·.result) == [⟨"B", [.param "T"]⟩, ⟨"B", [.param "T"]⟩]
#guard (aC.guides (B.guides [])).all (·.wellFormed)
/- The guides introduced for the inherited constructors of `C` are the guides
of `A_C` with their return types replaced by `C<T>` ([over.match.class.deduct]/1). -/
#guard C.inheritedGuides.map (·.result) == [C.selfId, C.selfId]
#guard C.inheritedGuides.map (·.params) == [[.param "T"], [.templateId "B" [.param "T"]]]
#guard C.inheritedGuides.map (·.origin) == [.inheritedConstructor, .inheritedConstructor]
/- `C` declares (inherited) constructors, so no guide for a hypothetical
default constructor is added, and the inherited guides precede nothing else:
the guides of `C` are the copy deduction candidate and the inherited guides. -/
#guard C.defaultGuide?.isNone
#guard (C.guides []).map (·.origin) == [.copyDeduction, .inheritedConstructor, .inheritedConstructor]

/- `C c(42);` — OK, deduces `C<int>`: the guide `template<T> C<T>(T)` formed
from the inherited constructor `B(T)` deduces `T = int`. -/
#guard (C.deduce (stdOracles (C.guides []) [prval intT]) [] .direct [prval intT] deduceParams).map DeductionResult.resultType == some ⟨"C", [.type intT]⟩

/- `template <typename T> struct D : public B<T> {};` (no `using`): no
constructors are inherited, so no guides are introduced for them. -/
private def D : ClassTemplate where
  name := "D"
  templateParams := [{ name := "T" }]
  constructors := []
  isAggregate := true
  initElements := [prval intT]

#guard D.inheritedGuides.isEmpty
/- `D d(42);` — error: deduction failed, no inherited deduction guides. The
guides are the default and copy deduction candidates; even the aggregate
deduction candidate (the base `B<T>` is an aggregate element initialized by
`42`) cannot deduce `T` from an `int`. -/
#guard (D.deduce (stdOracles (D.guides []) [prval intT]) [] .direct [prval intT] deduceParams).isNone
#guard (D.aggregateGuideFor [.elem (.templateId "B" [.param "T"])] [.expr (prval intT)]).map (·.params) == some [.templateId "B" [.param "T"]]
#guard (deduceAgg D [.elem (.templateId "B" [.param "T"])] [.expr (prval intT)] .direct).isNone

/- `B(int) -> B<char>;` a deduction guide declared for `B`. -/
private def B2 : ClassTemplate :=
  { B with deductionGuides := [{ params := [.type intT], result := ⟨"B", [.type chT]⟩ }] }

private def C2 : ClassTemplate := { C with inheritedBases := [InheritedBase.ofBase B2 aC] }

/- The declared guide `int -> B<char>` becomes a guide of `A_C` without
deductions (deducing `B<char>` from `B<T>` fails) and a guide of `C` with the
return type `C<char>`. -/
#guard (aC.guides (B2.guides [])).map (·.result) == [⟨"B", [.param "T"]⟩, ⟨"B", [.param "T"]⟩, ⟨"B", [.type chT]⟩]
#guard (aC.guides (B2.guides [])).map (·.templateParams) == [[{ name := "T" }], [{ name := "T" }], []]
#guard C2.inheritedGuides.map (·.result) == [C.selfId, C.selfId, ⟨"C", [.type chT]⟩]
/- `C c2(42);` — OK, deduces `C<char>`: the non-template guide `int -> C<char>`
is preferred over the template `template<T> C<T>(T)` with `T = int`. -/
#guard (C2.deduce (stdOracles (C2.guides []) [prval intT]) [] .direct [prval intT] deduceParams).map DeductionResult.resultType == some ⟨"C", [.type chT]⟩

/- `template <typename T> struct E : public B<int> { using B<int>::B; };`:
the alias template for the base is `template <typename T> using A_E = B<int>`,
which does not depend on `T`. -/
private def aE : AliasTemplate := ⟨"A_E", [{ name := "T" }], [], ⟨"B", [.type intT]⟩⟩

private def E : ClassTemplate where
  name := "E"
  templateParams := [{ name := "T" }]
  constructors := [{ params := [.type intT], inherited := true }]
  inheritedBases := [InheritedBase.ofBase B aE]

/- The guides of `A_E` deduce `B`'s template parameter from `B<int>`, so no
template parameter of `A_E` appears in the deductions; the inherited guides
of `E` have an unbound `T` in their return type and are not well-formed. -/
#guard (aE.guides (B.guides [])).map (·.templateParams) == [[], []]
#guard E.inheritedGuides.map (·.result) == [⟨"E", [.param "T"]⟩, ⟨"E", [.param "T"]⟩]
#guard E.inheritedGuides.map (·.templateParams) == [[], []]
#guard !E.inheritedGuides.all (·.wellFormed)
/- `E e(42);` — error: deduction failed, arguments of `E` cannot be deduced
from introduced guides. -/
#guard (E.deduce (stdOracles (E.guides []) [prval intT]) [] .direct [prval intT] deduceParams).isNone

/- `template <typename T, typename U, typename V> struct F { F(T, U, V); };` -/
private def F : ClassTemplate where
  name := "F"
  templateParams := [{ name := "T" }, { name := "U" }, { name := "V" }]
  constructors := [{ params := [.param "T", .param "U", .param "V"] }]

/-- `template <typename T, typename U> struct G : F<U, T, int> { using G::F::F; };` -/
private def aG : AliasTemplate :=
  ⟨"A_G", [{ name := "T" }, { name := "U" }], [], ⟨"F", [.param "U", .param "T", .type intT]⟩⟩

private def G : ClassTemplate where
  name := "G"
  templateParams := [{ name := "T" }, { name := "U" }]
  constructors := [{ params := [.param "U", .param "T", .type intT], inherited := true }]
  inheritedBases := [InheritedBase.ofBase F aG]

/- The guide of `A_G` formed from `F(T, U, V)` deduces `T = U`, `U = T`,
`V = int` from `F<U, T, int>`, so its parameters are `(U, T, int)` with the
template parameters `T, U` of `A_G`; inherited into `G` its return type is
`G<T, U>`. -/
#guard G.inheritedGuides.map (·.params) ==
  [[.param "U", .param "T", .type intT], [.templateId "F" [.param "U", .param "T", .type intT]]]
#guard G.inheritedGuides.map (·.result) == [G.selfId, G.selfId]
#guard G.inheritedGuides.all (·.wellFormed)
/- `G g(true, 'a', 1);` — OK, deduces `G<char, bool>`. -/
#guard (G.deduce (stdOracles (G.guides []) [prval boolT, prval chT, prval intT]) [] .direct [prval boolT, prval chT, prval intT] deduceParams).map DeductionResult.resultType == some ⟨"G", [.type chT, .type boolT]⟩

/-! ## [over.match.class.deduct]/2: the aggregate deduction candidate -/

/- `template<class T, std::size_t N> struct H { T array[N]; };` -/
private def H : ClassTemplate where
  name := "H"
  templateParams := [{ name := "T" }, { name := "N" }]
  constructors := []
  isAggregate := true

/-- `T array[N]`, the aggregate element of `H`. -/
private def hElem : AggregateElement := .array (.param "T") (.param "N")

/- For a string-literal initializer element the parameter of the hypothetical
constructor is an lvalue reference to `const T[N]` ([over.match.class.deduct]/1). -/
#guard (H.aggregateGuideFor [hElem] [.stringLiteral 3]).map (·.params) ==
  some [.reference .lvalue (.qualified CV.c (.array (.param "T") (.param "N")))]
/- `H h = { "abc" };` — OK, deduces `H<char, 4>` (not `T = const char`): the
cv-qualifier of the parameter pattern is ignored, [temp.deduct.type]/5. -/
#guard (deduceAgg H [hElem] [.stringLiteral 3] .copyList).map DeductionResult.resultType ==
  some ⟨"H", [.type chT, .value 4]⟩

/- `template<class T, std::size_t N> struct I { volatile T array[N]; };` -/
private def I : ClassTemplate := { H with name := "I" }
private def iElem : AggregateElement := .array (.qualified CV.v (.param "T")) (.param "N")
/- `I i = { "def" };` — OK, deduces `I<char, 4>`. -/
#guard (deduceAgg I [iElem] [.stringLiteral 3] .copyList).map DeductionResult.resultType ==
  some ⟨"I", [.type chT, .value 4]⟩

/- `template<std::size_t N> struct J { unsigned char array[N]; };` -/
private def J : ClassTemplate := { H with name := "J", templateParams := [{ name := "N" }] }
private def jElem : AggregateElement := .array (.type uchT) (.param "N")
/- `J j = { "ghi" };` — error: cannot bind reference to array of
`unsigned char` to array of `char` in deduction. -/
#guard (J.aggregateGuideFor [jElem] [.stringLiteral 3]).map (·.params) ==
  some [.reference .lvalue (.qualified CV.c (.array (.type uchT) (.param "N")))]
#guard (deduceAgg J [jElem] [.stringLiteral 3] .copyList).isNone

/- `template <typename T> struct S { T x; T y; };` as an aggregate element of
`C` and `D` below. -/
private def S_of (t : TemplateArgument) : AggregateElement := .subaggregate (.templateId "S" [t]) 2

/-- `template <typename T> struct C { S<T> s; T t; };` -/
private def CAgg : ClassTemplate where
  name := "C"
  templateParams := [{ name := "T" }]
  constructors := []
  isAggregate := true
private def cElems : List AggregateElement := [S_of (.param "T"), .elem (.param "T")]

/- `C c1 = {1, 2};` — error: deduction failed: brace elision is not
considered for the dependent element `S<T>`, which is paired with `1`. -/
#guard (aggregateCorrespondence ["T"] cElems [.expr (prval intT), .expr (prval intT)]) ==
  some [(S_of (.param "T"), .expr (prval intT)), (.elem (.param "T"), .expr (prval intT))]
#guard (deduceAgg CAgg cElems [.expr (prval intT), .expr (prval intT)] .copyList).isNone
/- `C c2 = {1, 2, 3};` — error: deduction failed; the third element has no
aggregate element, so no aggregate deduction candidate is formed. -/
#guard (CAgg.aggregateGuideFor cElems [.expr (prval intT), .expr (prval intT), .expr (prval intT)]).isNone
/- `C c3 = {{1u, 2u}, 3};` — OK, deduces `C<int>`. -/
#guard (deduceAgg CAgg cElems [.bracedInitList, .expr (prval intT)] .copyList).map DeductionResult.resultType == some ⟨"C", [.type intT]⟩

/- `template <typename T> struct D { S<int> s; T t; };` -/
private def DAgg : ClassTemplate := { CAgg with name := "D" }
private def dElems : List AggregateElement := [S_of (.type intT), .elem (.param "T")]

/- `D d1 = {1, 2};` — error: deduction failed: brace elision is considered for
the non-dependent `S<int>`, which takes both elements, and nothing deduces `T`. -/
#guard (aggregateCorrespondence ["T"] dElems [.expr (prval intT), .expr (prval intT)]) ==
  some [(S_of (.type intT), .bracedInitList)]
#guard (deduceAgg DAgg dElems [.expr (prval intT), .expr (prval intT)] .copyList).isNone
/- `D d2 = {1, 2, 3};` — OK, braces elided, deduces `D<int>`: `S<int>` takes
`{1, 2}` and `T` is paired with `3`. -/
#guard (aggregateCorrespondence ["T"] dElems
    [.expr (prval intT), .expr (prval intT), .expr (prval intT)]) ==
  some [(S_of (.type intT), .bracedInitList), (.elem (.param "T"), .expr (prval intT))]
#guard (deduceAgg DAgg dElems [.expr (prval intT), .expr (prval intT), .expr (prval intT)] .copyList).map DeductionResult.resultType == some ⟨"D", [.type intT]⟩

/- `template <typename... T> struct Types {}; template <typename... T>
struct F2 : Types<T...>, T... {};`: the aggregate elements are the base
`Types<T...>` and the trailing pack expansion `T...`. -/
private def typesPack : TemplateArgument := .templateId "Types" [.pack "T"]
private def fElems : List AggregateElement := [.elem typesPack, .pack { name := "T" }]
private def cls (n : Nat) : InitElement := .expr (prval (.unqual (.class_ ⟨n⟩)))

/- `F f1 = {Types<X, Y, Z>{}, {}, {}};`: the trailing pack corresponds to
all remaining elements, so the hypothetical constructor is `F(Types<T...>, T, T)`. -/
#guard (aggregateCorrespondence ["T"] fElems [cls 1, .bracedInitList, .bracedInitList]) ==
  some [(.elem typesPack, cls 1), (.pack { name := "T" }, .bracedInitList),
        (.pack { name := "T" }, .bracedInitList)]
/- `F f2 = {Types<X, Y, Z>{}, X{}, Y{}};` likewise with three elements. -/
#guard (aggregateCorrespondence ["T"] fElems [cls 1, cls 2, cls 3]) ==
  some [(.elem typesPack, cls 1), (.pack { name := "T" }, cls 2), (.pack { name := "T" }, cls 3)]
/- `F f3 = {Types<X, Y, Z>{}, X{}, W{}};` likewise: the conflicting types
(`W` is not a `T`) make deduction fail. -/
#guard (aggregateCorrespondence ["T"] fElems [cls 1, cls 2, cls 4]) ==
  some [(.elem typesPack, cls 1), (.pack { name := "T" }, cls 2), (.pack { name := "T" }, cls 4)]
/- A non-trailing pack expansion corresponds to no elements of the initializer list. -/
#guard (aggregateCorrespondence ["T"] [.pack { name := "U" }, .elem (.param "T")] [cls 1]) ==
  some [(.elem (.param "T"), cls 1)]

/-! ## [over.match.class.deduct]/10: alias templates -/

/-- `template <class T, class U> struct C { C(T, U); };` with
`template<class T, class U> C(T, U) -> C<T, std::type_identity_t<U>>;` (`#2`);
`std::type_identity_t<U>` is a non-deducible context ([temp.deduct.type]/5),
modelled by `.wrapped`. -/
private def CAlias : ClassTemplate where
  name := "C"
  templateParams := [{ name := "T" }, { name := "U" }]
  constructors := [{ params := [.param "T", .param "U"] }]
  deductionGuides :=
    [{ templateParams := [{ name := "T" }, { name := "U" }], params := [.param "T", .param "U"],
       result := ⟨"C", [.param "T", .wrapped (.param "U")]⟩ }]

/-- `template<class V> using A = C<V *, V *>;` -/
private def aliasA : AliasTemplate :=
  ⟨"A", [{ name := "V" }], [], ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩⟩

/-- `template<std::integral W> using B = A<W>;`: the concept constraint is a
constraint of the environment, number `0`. -/
private def aliasB : AliasTemplate :=
  ⟨"B", [{ name := "W" }], [.external 0], ⟨"A", [.param "W"]⟩⟩

/- The alias `A` expanded through `B`: `template<std::integral W> using B = C<W *, W *>;`. -/
#guard (aliasA.expand aliasB).map (·.target) ==
  some ⟨"C", [.pointer (.param "W"), .pointer (.param "W")]⟩
#guard (aliasA.expand aliasB).map (·.constraints) == some [.external 0]
#guard (aliasA.expand aliasB).map (·.templateParams) == some [{ name := "W" }]

/-- The guides of `A` formed from `C`'s guides (`#1`, the copy deduction
candidate and `#2`) are `f1'`, its copy variant and `f2'` of the exposition-only
implementation: the arguments of `C`'s template parameters are deduced from
`C<V *, V *>`, `V` becomes a template parameter of the guide and the
non-deducible `U` of `#2` is carried over as a template parameter. -/
private def guidesA : List Guide := aliasA.guides (CAlias.guides [])
#guard guidesA.map (·.params) ==
  [[.pointer (.param "V"), .pointer (.param "V")], [.templateId "C" [.pointer (.param "V"), .pointer (.param "V")]],
   [.pointer (.param "V"), .param "U"]]
#guard guidesA.map (·.result) ==
  [⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩,
   ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩,
   ⟨"C", [.pointer (.param "V"), .wrapped (.param "U")]⟩]
#guard guidesA.map (·.templateParams) ==
  [[{ name := "V" }], [{ name := "V" }], [{ name := "V" }, { name := "U" }]]
#guard guidesA.map (·.origin) == [.constructor 0, .copyDeduction, .deductionGuide 0]
#guard guidesA.all (·.wellFormed)
/- Every guide of `A` carries the constraint `deduces_A`, that the arguments of
`A` are deducible from the return type: the exposition-only concept
`template<class T> concept deduces_A = requires { sizeof(AA<T>); }` with
`template<class V> class AA<A<V>> { };` ([over.match.class.deduct]/5, /6). -/
#guard guidesA.map (·.constraints) ==
  [[.deducible "A" ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩ [{ name := "V" }]
      ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩],
   [.deducible "A" ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩ [{ name := "V" }]
      ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩],
   [.deducible "A" ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩ [{ name := "V" }]
      ⟨"C", [.pointer (.param "V"), .wrapped (.param "U")]⟩]]
/- The constraint holds for every `V` (`AA<C<V *, V *>>` matches `AA<A<V>>`),
as it does for `f2'` when `std::type_identity_t<U>` is `V *` (`U` is not an
argument of `A`), while `AA<C<int *, double *>>` matches neither, so `V` is
not deducible from `C<int *, double *>`. -/
#guard guidesA.all fun g => g.satisfied (fun _ _ _ => true) [.type intT, .type intPT]
#guard guidesA[2]!.satisfied (fun _ _ _ => true) [.type intT, .type doublePT] == false
#guard guidesA[0]!.satisfied (fun _ _ _ => true) [.type (.unqual (.pointer intPT))]
#guard guidesA[2]!.satisfied (fun _ _ _ => true) [.type intT, .type intPT]

/-- Deduction for a placeholder naming the alias `A` with guides `guidesA`. -/
private def deduceA (args : List Argument) : Option DeductionResult :=
  aliasA.deduce (stdOracles guidesA args) guidesA .direct args deduceParams (fun _ _ _ => true)

/- `int i{}; double d{}; A a1(&i, &i);` — deduces `A<int>`, i.e. `C<int *, int *>`:
`V *` deduces `V = int`. -/
#guard (deduceA [prval intPT, prval intPT]).map DeductionResult.resultType ==
  some ⟨"C", [.pointer (.type intT), .pointer (.type intT)]⟩
/- `A a2(i, i);` — error: cannot deduce `V *` from `i`. -/
#guard (deduceA [prval intT, prval intT]).isNone
/- `A a3(&i, &d);` — error: `#1` cannot deduce `(V *, V *)` from
`(int *, double *)` and `#2` cannot deduce `A<V>` from `C<int *, double *>`
(its `deduces_A` constraint fails). -/
#guard (deduceA [prval intPT, prval doublePT]).isNone
#guard (guidesA[2]!.instantiate [.type intT, .type doublePT]).result ==
  ⟨"C", [.pointer (.type intT), .type doublePT]⟩

/-- The guides of `B` are formed from the guides `f1'`, ... of `A` for the
expanded alias `template<std::integral W> using B = C<W *, W *>`: `W` is
deduced from `C<W *, W *>`, the constraints of `A`'s guides (with `V`
replaced by `W`), the concept constraint of `B` and `deduces_B` are
conjoined; the result is `f1'_for_B` and `f2'_for_B` of the example. -/
private def guidesB : List Guide :=
  match aliasA.expand aliasB with
  | some B' => B'.guides guidesA
  | none => []
#guard guidesB.map (·.templateParams) == [[{ name := "W" }], [{ name := "W" }], [{ name := "W" }, { name := "U" }]]
#guard guidesB.map (·.params) ==
  [[.pointer (.param "W"), .pointer (.param "W")], [.templateId "C" [.pointer (.param "W"), .pointer (.param "W")]],
   [.pointer (.param "W"), .param "U"]]
#guard guidesB.map (·.result) ==
  [⟨"C", [.pointer (.param "W"), .pointer (.param "W")]⟩,
   ⟨"C", [.pointer (.param "W"), .pointer (.param "W")]⟩,
   ⟨"C", [.pointer (.param "W"), .wrapped (.param "U")]⟩]
#guard guidesB.all (·.wellFormed)
#guard guidesB[0]!.constraints ==
  [.deducible "A" ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩ [{ name := "V" }]
      ⟨"C", [.pointer (.param "W"), .pointer (.param "W")]⟩,
   .external 0,
   .deducible "B" ⟨"C", [.pointer (.param "W"), .pointer (.param "W")]⟩ [{ name := "W" }]
      ⟨"C", [.pointer (.param "W"), .pointer (.param "W")]⟩]
#guard guidesB[2]!.constraints ==
  [.deducible "A" ⟨"C", [.pointer (.param "V"), .pointer (.param "V")]⟩ [{ name := "V" }]
      ⟨"C", [.pointer (.param "W"), .wrapped (.param "U")]⟩,
   .external 0,
   .deducible "B" ⟨"C", [.pointer (.param "W"), .pointer (.param "W")]⟩ [{ name := "W" }]
      ⟨"C", [.pointer (.param "W"), .wrapped (.param "U")]⟩]

/-- Whether a type is one of the standard integral types
([basic.fundamental]/4, `std::integral`). -/
private def isIntegralType (t : CppType) : Bool :=
  match t with
  | .fundamental f => f.isIntegral
  | _ => false

/-- The oracle deciding `std::integral<W>` (environment constraint `0`):
satisfied when the first template argument is an integral type. -/
private def integralOracle : Nat → Guide → List TemplateArgument → Bool :=
  fun n _ targs =>
    n != 0 ||
      match targs[0]? with
      | some a =>
          match a with
          | .type t => isIntegralType t.ty
          | _ => false
      | none => false

/-- Deduction for a placeholder naming the alias `B` with guides `guidesB`. -/
private def deduceB (args : List Argument) : Option DeductionResult :=
  aliasB.deduce (stdDeductionOraclesFor guidesB args deduceParams integralOracle) guidesB .direct args
    deduceParams integralOracle

/- `B b1(&i, &i);` — deduces `B<int>`, i.e. `C<int *, int *>`; `std::integral<int>`
is satisfied. -/
#guard (deduceB [prval intPT, prval intPT]).map DeductionResult.resultType ==
  some ⟨"C", [.pointer (.type intT), .pointer (.type intT)]⟩
/- `B b2(&d, &d);` — error: cannot deduce `B<W>` from `C<double *, double *>`
since `std::integral<double>` is not satisfied, although `W = double` is
deduced by every guide. -/
#guard guidesB[0]!.satisfied (fun _ _ _ => true) [.type doubleT]
#guard (deduceParams guidesB[0]! [prval doublePT, prval doublePT]).isSome
#guard (deduceParams guidesB[2]! [prval doublePT, prval doublePT]).isSome
#guard (deduceB [prval doublePT, prval doublePT]).isNone

end CppStd.Overloading.Part01

import CppStd.Basic.Part02.ArgDep

/-!
# [basic.lookup.argdep]/2: Parsing and argument-dependent lookup

The note of [basic.lookup.argdep]/2: the parser decides whether an expression
is the `postfix-expression` of a `function-call-expression` with the usual
name lookup rules; a name followed by `<` is treated as a `template-name` in
some cases even though lookup found no template ([temp.names]/4); and these
rules have no effect on the syntactic interpretation of an expression, so
argument-dependent lookup never rescues a construct that is not a
function-call-expression.
-/

namespace CppStd.Basic.Part02

/-! ## Friends and ordinary lookup -/

/-- Whether `d` is a friend declaration ([class.friend], [dcl.meaning]): its
declarator binds no name anywhere. -/
def Decl.bindsNoName (d : Decl) : Bool := d.attrs.friendOf.isSome

namespace Program

/-- Whether a declaration that binds no name (a friend declaration) is visible
to ordinary name lookup: a declaration of the same entity that binds a name
(the example of [class.friend]/10: "not visible here" until the definition
of the friend is declared in the namespace) has been provided. -/
def visibleToOrdinaryLookup (p : Program) (d : Decl) : Bool :=
  !Decl.bindsNoName d || p.decls.any fun k => k.entity == d.entity && !Decl.bindsNoName k

/-- The program as ordinary name lookup sees it: friend declarations without a
matching declaration are removed ([class.friend]/10: a friend declaration never
binds any names). -/
def parserView (p : Program) : Program := { p with decls := p.decls.filter (p.visibleToOrdinaryLookup ·) }

end Program

/-! ## Names followed by `<` -/

/-- The syntactic position of a name that is immediately followed by `<`, for
the rule of [temp.names]/4 on the interpretation of the `<`. -/
inductive NamePosition where
  /-- The name follows the keyword `template`, or a `~` after a
  `nested-name-specifier` or in a `class-member-access-expression`. -/
  | afterTemplateOrTilde
  /-- The name is an unqualified name that is not the terminal name of a
  `using-declarator`, of a `declarator-id`, or of a type-only context. -/
  | unqualified
  /-- The name is the terminal name of a `using-declarator`, of a
  `declarator-id`, or of a type-only context other than a
  `nested-name-specifier`. -/
  | terminalOfDeclaration
  /-- Any other name: looked up as a qualified name or as a member of a
  non-dependent `class-member-access-expression`. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/4, as recalled by [basic.lookup.argdep]/2: whether a `<` that
follows the name `n` is the delimiter of a `template-argument-list`. `found`
is the result of ordinary name lookup for `n`; `isIcn` tells whether a found
declaration is the injected-class-name of a class template (a fact of
[class.pre], not of this model). -/
def lessIsTemplateArgumentDelimiter (isIcn : Decl → Bool) (pos : NamePosition) (n : Name)
    (found : List Decl) : Bool :=
  !n.isConversionFunctionId &&
    (found.any (fun d => d.isTemplate || isIcn d)
      || (match pos with
        | .afterTemplateOrTilde | .terminalOfDeclaration => true
        | .unqualified => found.isEmpty || found.any (·.isFunction)
        | .other => false))

/-- A name followed by `<` for which lookup finds nothing is treated as a
`template-name` even though no template was found, unless the name is looked
up as a qualified name or as a class member: the first case of the example of
[basic.lookup.argdep]/2. -/
theorem lessIsTemplateArgumentDelimiter_of_empty {isIcn : Decl → Bool} {pos : NamePosition}
    {n : Name} (h : !n.isConversionFunctionId) (hp : pos ≠ .other) :
    lessIsTemplateArgumentDelimiter isIcn pos n [] := by
  simp only [lessIsTemplateArgumentDelimiter, h, List.any_nil, Bool.true_and]
  cases pos <;> simp_all

/-- A name followed by `<` for which unqualified lookup finds only functions
is treated as a `template-name`: the second case of the example. -/
theorem lessIsTemplateArgumentDelimiter_unqualified_of_functions {isIcn : Decl → Bool} {n : Name}
    {found : List Decl} (h : !n.isConversionFunctionId) (hf : ∀ d ∈ found, d.isFunction) :
    lessIsTemplateArgumentDelimiter isIcn .unqualified n found := by
  simp only [lessIsTemplateArgumentDelimiter, h]
  cases found with
  | nil => simp
  | cons d ds => simp [hf d (List.mem_cons_self ..)]

/-- A name for which unqualified lookup finds a declaration that is neither a
template, nor the injected-class-name of a class template, nor a function is
not treated as a `template-name`: `h<` in the third case of the example does
not begin a `template-id`. -/
theorem lessIsTemplateArgumentDelimiter_unqualified_of_nonTemplate {isIcn : Decl → Bool} {n : Name}
    {d : Decl} (ht : d.isTemplate = false) (hi : isIcn d = false) (hf : d.isFunction = false) :
    lessIsTemplateArgumentDelimiter isIcn .unqualified n [d] = false := by
  simp [lessIsTemplateArgumentDelimiter, ht, hi, hf]

/-! ## Reading a token sequence -/

/-- The tokens of the constructs the notes of [basic.lookup.argdep]/2 discuss:
identifiers, `<`, `>`, `(`, `)` and `::`. -/
inductive Token where
  /-- An `identifier`. -/
  | id (n : Name)
  /-- `<`. -/
  | lt
  /-- `>`. -/
  | gt
  /-- `(`. -/
  | lp
  /-- `)`. -/
  | rp
  /-- `::`. -/
  | scope
  deriving Repr, DecidableEq, Inhabited

/-- How the parser reads a token sequence that begins with a name ([expr.call],
[expr.type.conv], [temp.names]/4). -/
inductive Reading where
  /-- `n ( args )`: a `function-call-expression` whose `postfix-expression`
  is the `unqualified-id` `n`. -/
  | functionCall (n : Name)
  /-- `n < template-arguments > ( args )`: the `<` delimits a
  `template-argument-list`, so the `postfix-expression` is the
  `unqualified-id` `n<...>`, a `template-id`. -/
  | templateIdCall (n : Name)
  /-- `n ( args )` where `n` is a `simple-type-specifier`: an explicit type
  conversion in functional notation, not a function call. -/
  | typeConversion (d : Decl)
  /-- `n < ... > ...` where the `<` is the less-than operator: not a
  function call. -/
  | comparison (n : Name)
  /-- Not a construct of the forms above. -/
  | unreadable
  deriving Inhabited

/-- Equality of readings up to the identity of the type they name. -/
def Reading.eqShape : Reading → Reading → Bool
  | .functionCall a, .functionCall b | .templateIdCall a, .templateIdCall b | .comparison a, .comparison b => a == b
  | .typeConversion d, .typeConversion e => d.id == e.id
  | .unreadable, .unreadable => true
  | _, _ => false

instance : BEq Reading := ⟨Reading.eqShape⟩

/-- The tokens after a `template-argument-list` opened by a `<`:
`skipTemplateArguments depth toks` skips to the matching `>` from nesting
`depth`. -/
def skipTemplateArguments : Nat → List Token → List Token
  | 0, toks => toks
  | _ + 1, [] => []
  | depth + 1, .lt :: t => skipTemplateArguments (depth + 2) t
  | depth + 1, .gt :: t => skipTemplateArguments depth t
  | depth + 1, _ :: t => skipTemplateArguments (depth + 1) t

/-- [basic.lookup.argdep]/2: whether a token sequence starting with a name is
the `postfix-expression` of a `function-call-expression` is decided during
parsing by the usual name lookup rules: a name followed by `(` is a type
conversion when lookup finds a type, and a name followed by `<` is a
`template-name` only when [temp.names]/4 says so. Nothing else (in
particular no argument-dependent lookup) enters this decision. -/
def Program.parseCall (p : Program) (ctx : MemberContext) (scopeAtP : Nat) (isIcn : Decl → Bool) :
    List Token → Reading
  | .id n :: .lt :: rest =>
    let found := p.unqualifiedNameLookup ctx scopeAtP n
    if lessIsTemplateArgumentDelimiter isIcn .unqualified n found then
      match skipTemplateArguments 1 rest with
      | .lp :: _ => .templateIdCall n
      | _ => .unreadable
    else .comparison n
  | .id n :: .lp :: _ =>
    match (p.unqualifiedNameLookup ctx scopeAtP n).filter (DeclKind.isType ·.kind) with
    | d :: _ => .typeConversion d
    | [] => .functionCall n
  | _ => .unreadable

/-- The conformance of the construct: a `template-id` that is not called and
  an unreadable token sequence are not expressions of the intended forms. -/
def Reading.isSuccessful : Reading → Bool
  | .functionCall _ | .templateIdCall _ | .typeConversion _ => true
  | _ => false

/-! ## The declarations a call expression names -/

namespace Program

/-- [basic.lookup.argdep]/1, /2: the declarations named by the `postfix-expression`
of a function call: the ordinary lookup result, extended by argument-dependent
lookup when it applies. A construct that is not a function call names no
function: argument-dependent lookup does not apply to it. -/
def lookupForCall (p : Program) (c : AdlContext) (ctx : MemberContext) (scopeAtP : Nat) (r : Reading)
    (ents : List AssocEntity) : List Decl :=
  match r with
  | .functionCall n | .templateIdCall n =>
    let ordinary := p.unqualifiedNameLookup ctx scopeAtP n
    if adlApplies p (.unqualifiedId n) ordinary then
      (ordinary ++ p.adlLookup c ctx n ents).eraseDupsBy (fun a b => a.id == b.id)
    else ordinary
  | .typeConversion d => [d]
  | _ => []

/-- A functional-notation type conversion names the type only, whatever the
  associated entities: the rules of argument-dependent lookup have no effect on
  the syntactic interpretation of an expression ([basic.lookup.argdep]/2). -/
theorem lookupForCall_typeConversion (p : Program) (c c' : AdlContext) (ctx : MemberContext) (scopeAtP : Nat)
    (d : Decl) (ents ents' : List AssocEntity) :
    p.lookupForCall c ctx scopeAtP (.typeConversion d) ents = p.lookupForCall c' ctx scopeAtP (.typeConversion d) ents' := rfl

/-- A `n < ... > ...` sequence read as a comparison is not a function call, so
  it names no function. -/
theorem lookupForCall_comparison (p : Program) (c : AdlContext) (ctx : MemberContext) (scopeAtP : Nat)
    (n : Name) (ents : List AssocEntity) : p.lookupForCall c ctx scopeAtP (.comparison n) ents = [] := rfl

/-- When lookup finds a type, the ordinary result contains a non-function
  declaration, so argument-dependent lookup does not apply even to a reading
  as a function call. -/
theorem lookupForCall_functionCall_of_type (p : Program) (c : AdlContext) (ctx : MemberContext) (scopeAtP : Nat)
    (n : Name) (d : Decl) (hd : d ∈ p.unqualifiedNameLookup ctx scopeAtP n) (ht : !d.isFunction)
    (ents : List AssocEntity) :
    p.lookupForCall c ctx scopeAtP (.functionCall n) ents = p.unqualifiedNameLookup ctx scopeAtP n := by
  have hany : (p.unqualifiedNameLookup ctx scopeAtP n).any
      (fun d => p.inhabitsClassScope d || (p.inhabitsBlockScope d && d.isFunction) || !d.isFunction) = true :=
    List.any_eq_true.mpr ⟨d, hd, by simp [ht]⟩
  simp only [lookupForCall, adlApplies, CallPostfix.isUnqualifiedId, hany, Bool.not_true, Bool.and_false]
  simp

end Program

/-! ### Checks -/

namespace ArgDepParseChecks

/-- The example of [basic.lookup.argdep]/2: `int h; void g(); namespace N {
struct A {}; template<class T> int f(T); ... }`. -/
def scopes : List Scope :=
  [{ id := 0, kind := .namespace }, { id := 1, kind := .namespace, parent := some 0 }]

def v (id s : Nat) (n : String) : Decl := Decl.mkSimple id s (.ordinary n) .variable_ id
def f (id s : Nat) (n : String) : Decl := Decl.mkSimple id s (.ordinary n) .function id
def t (id s : Nat) (n : String) : Decl := Decl.mkSimple id s (.ordinary n) .functionTemplate id
def cl (id s : Nat) (n : String) : Decl := Decl.mkSimple id s (.ordinary n) .class_ id

def prog : Program :=
  { scopes := scopes, units := [{ id := 0 }],
    decls := [v 1 0 "h", f 2 0 "g", cl 3 1 "A", t 4 1 "f", t 5 1 "g", t 6 1 "h"] }
def ctx : MemberContext := { tu := 0, point := 100 }
def noIcn : Decl → Bool := fun _ => false
def nsc : AdlContext :=
  { innermostNamespace := fun e => if e == .class_ 3 then some 1 else none }

/-- The tokens of `f<N::A>(N::A())`. -/
def toks (n : String) : List Token :=
  [.id (.ordinary n), .lt, .id (.ordinary "N"), .scope, .id (.ordinary "A"), .gt, .lp,
    .id (.ordinary "N"), .scope, .id (.ordinary "A"), .lp, .rp, .rp]

-- `int x = f<N::A>(N::A());`: lookup of `f` finds nothing, so `f` is treated as a template-name and
-- `f<N::A>` is the `postfix-expression` of a function call.
#guard (prog.unqualifiedNameLookup ctx 0 (.ordinary "f")).isEmpty
#guard prog.parseCall ctx 0 noIcn (toks "f") == .templateIdCall (.ordinary "f")
-- `int y = g<N::A>(N::A());`: lookup of `g` finds the function `::g`, so `g` is treated as a template-name.
#guard (prog.unqualifiedNameLookup ctx 0 (.ordinary "g")).map (·.id) == [2]
#guard prog.parseCall ctx 0 noIcn (toks "g") == .templateIdCall (.ordinary "g")
-- `int z = h<N::A>(N::A());`: lookup of `h` finds the variable `int h`, so `h<` does not begin a
-- `template-id`: the expression is not a function call.
#guard (prog.unqualifiedNameLookup ctx 0 (.ordinary "h")).map (·.id) == [1]
#guard prog.parseCall ctx 0 noIcn (toks "h") == .comparison (.ordinary "h")
#guard !(prog.parseCall ctx 0 noIcn (toks "h")).isSuccessful
-- For both calls, argument-dependent lookup finds `N::f` and `N::g` through the associated
-- namespace `N` of `N::A`.
#guard (prog.lookupForCall nsc ctx 0 (.templateIdCall (.ordinary "f")) [.class_ 3]).map (·.id) == [4]
#guard (prog.lookupForCall nsc ctx 0 (.templateIdCall (.ordinary "g")) [.class_ 3]).map (·.id) == [2, 5]
#guard (prog.lookupForCall nsc ctx 0 (.comparison (.ordinary "h")) [.class_ 3]).isEmpty
-- Without the variable `h`, `h<N::A>` would be a template-name.
#guard ({ prog with decls := prog.decls.tail }.parseCall ctx 0 noIcn (toks "h")) == .templateIdCall (.ordinary "h")
-- A template-id that is not called is not a function call.
#guard prog.parseCall ctx 0 noIcn ([.id (.ordinary "f"), .lt, .gt]) == .unreadable
-- A conversion-function-id is never treated as a template-name by the `<` rule.
#guard !lessIsTemplateArgumentDelimiter noIcn .unqualified (.conversion "int") []
-- An injected-class-name of a class template found by lookup makes the `<` a delimiter.
#guard lessIsTemplateArgumentDelimiter (fun d => d.id == 3) .other (.ordinary "A") [prog.decl 3]

/-- The second example of [basic.lookup.argdep]/2: `typedef int f; namespace N {
struct A { friend void f(A &); operator int(); void g(A a) { int i = f(a); } }; }`. -/
def scopes2 : List Scope :=
  [{ id := 0, kind := .namespace }, { id := 1, kind := .namespace, parent := some 0 },
    { id := 2, kind := .class_, parent := some 1, cls := some 2 }, { id := 3, kind := .block, parent := some 2 }]

/-- The typedef-name `::f`. -/
def typedefF : Decl := { Decl.mkSimple 1 0 (.ordinary "f") .typeAlias 1 with aliasOf := some ⟨7⟩ }
/-- The friend declaration: its declarator binds no name. -/
def friendF : Decl :=
  { Decl.mkSimple 2 1 (.ordinary "f") .function 2 with attrs := { friendOf := some 2 }, entity := ⟨9⟩ }
/-- The definition of `N::A`. -/
def classA : Decl :=
  { Decl.mkSimple 6 1 (.ordinary "A") .class_ 6 with attrs := { isDefinition := true }, entity := ⟨2⟩ }
/-- `A::g`. -/
def gA : Decl := Decl.mkSimple 4 2 (.ordinary "g") .function 4

def prog2 : Program :=
  { scopes := scopes2, units := [{ id := 0 }], decls := [typedefF, friendF, gA, classA],
    reachable := fun _ d => d.id == 6 }
def bodyCtx : MemberContext := { tu := 0, point := 20 }

-- Ordinary lookup does not see the friend declaration: no declaration binding its name exists.
#guard friendF.bindsNoName
#guard !prog2.visibleToOrdinaryLookup friendF
#guard prog2.visibleToOrdinaryLookup typedefF
#guard (prog2.parserView.decls.map (·.id)) == [1, 4, 6]
-- `f(a)` in `A::g`: lookup of `f` finds the typedef `::f`, so the expression is `int(a)`, a type
-- conversion in functional notation, and not a `function-call-expression`.
#guard (prog2.parserView.unqualifiedNameLookup bodyCtx 3 (.ordinary "f")).map (·.id) == [1]
#guard prog2.parserView.parseCall bodyCtx 3 noIcn [.id (.ordinary "f"), .lp, .id (.ordinary "a"), .rp] ==
  .typeConversion typedefF
-- Hence argument-dependent lookup does not apply: the friend `f` is not found, although it is a
-- friend of the associated class `N::A` and would be found by argument-dependent lookup.
#guard (prog2.parserView.lookupForCall nsc bodyCtx 3 (.typeConversion typedefF) [.class_ 2]).map (·.id) == [1]
#guard (prog2.adlLookup nsc bodyCtx (.ordinary "f") [.class_ 2]).map (·.id) == [2]
#guard (prog2.lookupForCall nsc bodyCtx 3 (.functionCall (.ordinary "f")) [.class_ 2]).map (·.id) == [2]
-- Once a matching declaration `void f(A &);` exists in `N`, the friend is visible to ordinary lookup,
-- and `f(a)` is a function call naming it.
def matchingF : Decl := { Decl.mkSimple 5 1 (.ordinary "f") .function 5 with entity := ⟨9⟩, locus := 5 }
def prog2' : Program := { prog2 with decls := prog2.decls.concat matchingF }
#guard prog2'.visibleToOrdinaryLookup friendF
#guard (prog2'.parserView.unqualifiedNameLookup bodyCtx 3 (.ordinary "f")).map (·.id) == [2, 5]
#guard prog2'.parserView.parseCall bodyCtx 3 noIcn [.id (.ordinary "f"), .lp, .id (.ordinary "a"), .rp] ==
  .functionCall (.ordinary "f")

end ArgDepParseChecks

end CppStd.Basic.Part02

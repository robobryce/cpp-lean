import CppStd.Templates.Part01.Names

/-!
# [temp.names] Name lookup, the `<` disambiguator, constrained template-ids and concept-ids

`Names.lean` models lookup by a name-environment function. This file replaces
that by real scope-stack lookup with hiding, states the rule of [temp.names]/7
on the token `<` as a decision over what precedes it and what lookup finds,
and formalizes the rules on the `template` keyword ([temp.names]/9–12), the
satisfaction rule for constrained template-ids ([temp.names]/14) and the
value of a concept-id ([temp.names]/15).
-/

namespace CppStd.Templates.Part01

/-! ## Grammar ([temp.names]/1) -/

open CppStd.Grammar

private def t (s : String) : Sym := .t s
private def nt (n : String) : Sym := .nt n
private def opt (s : Sym) : Sym := .opt s

/-- The productions of [temp.names]/1 as grammar data. -/
def tempNamesGrammar : Grammar :=
  [ ⟨"simple-template-id", "temp.names",
      [[nt "template-name", t "<", opt (nt "template-argument-list"), t ">"]]⟩,
   ⟨"template-id", "temp.names",
      [[nt "simple-template-id"], [nt "operator-function-id", t "<", opt (nt "template-argument-list"), t ">"],
       [nt "literal-operator-id", t "<", opt (nt "template-argument-list"), t ">"]]⟩,
   ⟨"template-name", "temp.names", [[nt "simple-template-name"], [nt "pack-index-template-name"]]⟩,
   ⟨"pack-index-template-name", "temp.names",
      [[nt "simple-template-name", t "...", t "[", nt "constant-expression", t "]"]]⟩,
   ⟨"simple-template-name", "temp.names", [[nt "identifier"]]⟩,
   ⟨"template-argument-list", "temp.names",
      [[nt "template-argument", opt (t "...")], [nt "template-argument-list", t ",", nt "template-argument", opt (t "...")]]⟩,
   ⟨"template-argument", "temp.names",
      [[nt "template-argument-name"], [nt "constant-expression"], [nt "type-id"], [nt "braced-init-list"]]⟩,
   ⟨"template-argument-name", "temp.names",
      [[opt (nt "nested-name-specifier"), nt "identifier"], [nt "nested-name-specifier", t "template", nt "identifier"]]⟩]

#guard (tempNamesGrammar.find? "template-id").map (·.alts.length) = some 3
#guard (tempNamesGrammar.find? "template-name").map (·.alts.length) = some 2
#guard tempNamesGrammar.duplicates = []

/-! ## Names and component names ([temp.names]/1–2) -/

/-- A template-name: a simple-template-name or a pack-index-template-name. -/
inductive TemplateName where
  /-- An identifier. -/
  | simple (id : String)
  /-- `P...[V]`. -/
  | packIndex (pack : String) (index : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The kinds of template-id ([temp.names]/1). -/
inductive TemplateIdForm where
  /-- template-name `<` args `>`. -/
  | simple (n : TemplateName) (args : List TArg)
  /-- operator-function-id `<` args `>`. -/
  | operator (op : String) (args : List TArg)
  /-- literal-operator-id `<` args `>`. -/
  | literalOperator (op : String) (args : List TArg)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/2: the component name of a template-id, simple-template-id or
template-name is the first name in it: the template-name, or the operator
name. -/
def TemplateIdForm.componentName : TemplateIdForm → String
  | .simple n _ => match n with | .simple id => id | .packIndex p _ => p
  | .operator o _ => o
  | .literalOperator o _ => o

/-- [temp.names]/2 for a template-name. -/
def TemplateName.componentName : TemplateName → String
  | .simple id => id
  | .packIndex p _ => p

theorem TemplateIdForm.componentName_simple (n : TemplateName) (args : List TArg) :
    (TemplateIdForm.simple n args).componentName = n.componentName := by
  cases n <;> rfl

/-- [temp.names]/3: the simple-template-name `P` of a pack-index-template-name
shall denote a pack. -/
def packIndexNameRequirement (denotesPack : Bool) : CppStd.Requirement :=
  { holds := denotesPack = true, onViolation := .illFormed }

/-- [temp.names]/5: a pack-index-template-name is a pack expansion. -/
def TemplateName.isPackExpansion : TemplateName → Bool
  | .simple _ => false
  | .packIndex _ _ => true

/-- [temp.names]/4: the constant-expression is a converted constant expression
of type `std::size_t` whose value `V` satisfies `0 ≤ V < sizeof...(P)`; a
natural number is already of that form, so only the upper bound remains. -/
def packIndexExpressionOk (packSize : Nat) (V : Nat) : Bool := V < packSize

theorem packIndexExpressionOk_eq_packIndexValid (packSize : Nat) (p : String) (V : Nat) :
    packIndexExpressionOk packSize V = packIndexValid packSize ⟨p, V⟩ := rfl

/-- [temp.names]/6 note: the pack-index-template-name denotes the `V`-th
template-name of the pack. -/
def TemplateName.packIndexDenotation (pack : List String) : TemplateName → Option String
  | .simple id => some id
  | .packIndex _ V => pack[V]?

theorem packIndexDenotation_of_lt (pack : List String) (V : Nat) (h : V < pack.length) :
    (TemplateName.packIndex "P" V).packIndexDenotation pack = some pack[V] :=
  List.getElem?_eq_getElem h

-- A pack `P` with three names; `P...[1]` denotes the second.
example : (TemplateName.packIndex "P" 1).packIndexDenotation ["a", "b", "c"] = some "b" := rfl
-- `P...[3]` denotes nothing: the index is out of range and the name is
-- ill-formed ([temp.names]/4).
example : (TemplateName.packIndex "P" 3).packIndexDenotation ["a", "b", "c"] = none := rfl

/-! ## Name lookup -/

/-- What a declaration declares a name as. -/
inductive DeclKind where
  /-- A class, alias, function or variable template; `true` for a template
  that names a type or concept. -/
  | template (namesType : Bool)
  /-- A concept. -/
  | concept
  /-- The injected-class-name of a class template ([temp.local]). -/
  | injectedClassName
  /-- A non-template function. -/
  | function
  /-- A class, enumeration or typedef-name. -/
  | type
  /-- A variable. -/
  | variable
  /-- A namespace. -/
  | namespace
  /-- A using-declarator. -/
  | usingDeclarator
  deriving Repr, DecidableEq, Inhabited

/-- A scope: the names it binds, each to the declarations found there. -/
abbrev Scope := List (String × List DeclKind)

/-- Scopes from innermost to outermost. -/
abbrev ScopeStack := List Scope

/--
Unqualified name lookup ([basic.lookup.unqual]): the innermost scope that
binds the name wins, and all declarations of that name in that scope are
found (so an overload set is returned); a name hidden by an inner scope is
not found.
-/
def lookup : ScopeStack → String → Option (List DeclKind)
  | [], _ => none
  | s :: rest, n =>
      match s.filter (·.1 == n) with
      | [] => lookup rest n
      | ds => some (ds.flatMap Prod.snd)

theorem lookup_cons_of_mem (s : Scope) (rest : ScopeStack) (n : String)
    (h : ∃ d, (n, d) ∈ s) : lookup (s :: rest) n = some ((s.filter (·.1 == n)).flatMap Prod.snd) := by
  simp only [lookup]
  have hf : (s.filter (·.1 == n)) ≠ [] := by
    rcases h with ⟨d, hd⟩
    intro hc
    have hm : (n, d) ∈ s.filter (·.1 == n) := List.mem_filter.mpr ⟨hd, by simp⟩
    rw [hc] at hm
    simp at hm
  cases h2 : s.filter (·.1 == n) with
  | nil => exact absurd h2 hf
  | cons _ _ => rfl

theorem lookup_cons_of_not_mem (s : Scope) (rest : ScopeStack) (n : String)
    (h : ∀ d, (n, d) ∉ s) : lookup (s :: rest) n = lookup rest n := by
  simp only [lookup]
  cases h2 : s.filter (·.1 == n) with
  | nil => rfl
  | cons a as =>
      have hm : a ∈ s.filter (·.1 == n) := h2 ▸ List.mem_cons_self
      rcases a with ⟨a1, a2⟩
      have hn : a1 = n := by simpa using (List.mem_filter.mp hm).2
      exact absurd (hn ▸ (List.mem_filter.mp hm).1) (h a2)

/-- Names hidden by an inner scope are not found: `N::f` does not take part in
unqualified lookup of `f`. -/
theorem lookup_hides (inner : Scope) (n : String) (d : DeclKind) (outer : ScopeStack)
    (hi : ∀ d', (n, d') ∉ inner) : lookup (inner :: outer) n = lookup outer n :=
  lookup_cons_of_not_mem inner outer n hi

/-- The example of [temp.pre]/7 note: `void f() {}`, `class f {}` and
`using N::f;` in namespace scope, `void f(int)` in `N`. -/
def exampleScopes : ScopeStack :=
  [ [("f", [.function, .type, .usingDeclarator])],
    [("N", [.namespace]), ("f", [.function])] ]

-- unqualified `f` finds the outermost declarations of `f`, not `N::f`.
#guard lookup exampleScopes "f" = some [.function, .type, .usingDeclarator]
#guard lookup exampleScopes "g" = none

/-- What lookup finds, classified for the rule of [temp.names]/7. -/
inductive LookupResult where
  /-- Nothing. -/
  | notFound
  /-- The injected-class-name of a class template. -/
  | injectedClassName
  /-- A template; `true` if it names a type (class, alias) or concept. -/
  | template (namesType : Bool)
  /-- A concept. -/
  | concept
  /-- A type. -/
  | type
  /-- A variable or namespace. -/
  | objectOrNamespace
  /-- One or more functions, with or without function templates. -/
  | functions (hasTemplates : Bool)
  /-- A using-declarator. -/
  | usingDeclarator
  /-- Something else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Classify the declarations lookup found. -/
def classify : List DeclKind → LookupResult
  | [] => .notFound
  | [.injectedClassName] => .injectedClassName
  | [.template b] => .template b
  | [.concept] => .concept
  | [.type] => .type
  | [.variable] | [.namespace] => .objectOrNamespace
  | [.usingDeclarator] => .usingDeclarator
  | ks => if ks.all (fun k => k == .function || k == .template false) then
            .functions (ks.any (· == .template false))
          else .other

/-- Lookup and classification together. -/
def lookupResult (scopes : ScopeStack) (n : String) : LookupResult :=
  (lookup scopes n).map classify |>.getD .notFound

/-- A lookup that finds nothing is classified as not found. -/
theorem lookupResult_of_none (scopes : ScopeStack) (n : String) (h : lookup scopes n = none) :
    lookupResult scopes n = .notFound := by
  simp [lookupResult, h]

-- An overload set of non-template functions and function templates is
-- classified as a set of functions containing templates.
example : lookupResult [[("f", [.function, .template false])]] "f" = .functions true := by decide

/-! ## When `<` starts a template-argument-list ([temp.names]/7) -/

/--
What precedes a `<` token, for the rule of [temp.names]/7.
- `splice`: the `<` follows a splice-specifier `[:r:]`; `typeOnly` says that
  the splice appears in a type-only context and `precededByTemplateOrTypename`
  that it is preceded by `template` or `typename`.
- `packIndex`: the `<` follows a pack-index-template-name.
- `name`: the `<` follows a name that is not a conversion-function-id, with
  `followsTemplateOrTilde`: the name follows the keyword `template`, or a `~`
  after a nested-name-specifier or in a class-member-access-expression;
  `isUnqualified`: the name is unqualified; `isTerminal`: the name is a
  terminal name in a using-declarator, a declarator-id or a type-only context
  other than a nested-name-specifier; and what lookup finds.
-/
inductive Preceding where
  | splice (typeOnly precededByTemplateOrTypename : Bool)
  | packIndex
  | name (followsTemplateOrTilde isUnqualified isTerminal : Bool) (found : LookupResult)
  deriving Repr, DecidableEq, Inhabited

/-- The part of [temp.names]/7 that depends on lookup: lookup finds the
injected-class-name of a class template or any declaration of a template; or
the name is unqualified and lookup finds one or more functions or nothing. -/
def foundMakesTemplate (unqualified : Bool) (found : LookupResult) : Bool :=
  match found with
  | .injectedClassName | .template _ | .concept => true
  | .functions _ | .notFound => unqualified
  | _ => false

/-- [temp.names]/7: whether the `<` is the delimiter of a
template-argument-list. -/
def lessIsDelimiter : Preceding → Bool
  | .splice typeOnly preceded => typeOnly || preceded
  | .packIndex => true
  | .name follows unqualified terminal found =>
      follows || terminal || foundMakesTemplate unqualified found

-- Lookup finds a template or the injected-class-name of a class template:
-- `X<int>` (and `X` used as the injected-class-name) is a template-id.
#guard lessIsDelimiter (.name false false false (.template true)) = true
#guard lessIsDelimiter (.name false false false .injectedClassName) = true
#guard lessIsDelimiter (.name false false false (.functions true)) = false
-- an unqualified name for which lookup finds one or more functions or nothing.
#guard lessIsDelimiter (.name false true false (.functions false)) = true
#guard lessIsDelimiter (.name false true false .notFound) = true
-- a qualified dependent name without `template`: `<` means less than.
#guard lessIsDelimiter (.name false false false .notFound) = false
-- a variable: `f < T` is a relational expression.
#guard lessIsDelimiter (.name false true false .objectOrNamespace) = false
-- a terminal name in a declarator-id or type-only context.
#guard lessIsDelimiter (.name false false true .notFound) = true
-- a splice-specifier.
#guard lessIsDelimiter (.splice true false) = true
#guard lessIsDelimiter (.splice false true) = true
#guard lessIsDelimiter (.splice false false) = false
#guard lessIsDelimiter .packIndex = true

/-- What the token following the `<` is parsed as. -/
inductive AngleUse where
  /-- `template < template-argument-list >`. -/
  | templateArgumentList
  /-- `less-than-expression`. -/
  | lessThan
  deriving Repr, DecidableEq, Inhabited

/-- Parsing decision for `<`. -/
def angleUse (p : Preceding) : AngleUse :=
  if lessIsDelimiter p then .templateArgumentList else .lessThan

theorem angleUse_iff (p : Preceding) : angleUse p = .templateArgumentList ↔ lessIsDelimiter p = true := by
  simp [angleUse]

/-- The example of [temp.names]/7: inside `template<class T> void f(T* p)`,
with `T` an unknown specialization, `p->alloc<200>()` and `T::adjust<100>()`
are errors (`<` means less than), while the `template`-prefixed forms start
a template-argument-list, and so does `template [:r:]<200>()` but not
`[:r:]<200>()`. -/
def dependentLookup : ScopeStack := []

-- `p->alloc<200>`: name in a class-member-access-expression, no `template`, lookup finds nothing.
#guard angleUse (.name false false false (lookupResult dependentLookup "alloc")) = .lessThan
-- `p->template alloc<200>`: OK.
#guard angleUse (.name true false false (lookupResult dependentLookup "alloc")) = .templateArgumentList
-- `T::adjust<100>`: error; `T::template adjust<100>`: OK.
#guard angleUse (.name false false false (lookupResult dependentLookup "adjust")) = .lessThan
#guard angleUse (.name true false false (lookupResult dependentLookup "adjust")) = .templateArgumentList
-- `[:r:]<200>`: error; `template [:r:]<200>`: OK.
#guard angleUse (.splice false false) = .lessThan
#guard angleUse (.splice false true) = .templateArgumentList

/-- [temp.names]/7 note: if the name is an identifier, it is then interpreted
as a template-name. -/
def interpretedAsTemplateName (p : Preceding) : Bool :=
  match p with
  | .name _ _ _ (.template _) => true
  | _ => false

/-- A name followed by a template-argument-list, where lookup found a
template, is a template-name and the construct a template-id. -/
theorem angleUse_template_of_template (follows u tr : Bool) (b : Bool) :
    angleUse (.name follows u tr (.template b)) = .templateArgumentList := by
  simp [angleUse, lessIsDelimiter, foundMakesTemplate]

/-! ## The `template` keyword ([temp.names]/9–12) -/

/-- Where a `template` keyword appears. -/
inductive TemplateKeywordPosition where
  /-- After a declarative nested-name-specifier (`T::template ...`): not
  permitted. -/
  | declarativeNestedNameSpecifier
  /-- Immediately before a `~` token: not permitted. -/
  | beforeTilde
  /-- Prefixing a name in an expression where a dependent name might denote a
  template. -/
  | prefix
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/9: the keyword `template` shall not appear immediately after
a declarative nested-name-specifier ([expr.prim.id.qual]). -/
def templatePositionOk : TemplateKeywordPosition → Bool
  | .declarativeNestedNameSpecifier => false
  | _ => true

def templatePositionRequirement (pos : TemplateKeywordPosition) : CppStd.Requirement :=
  { holds := templatePositionOk pos = true, onViolation := .illFormed }

/-- [temp.names]/12: the keyword `template` shall not appear immediately
before a `~` token. -/
def templateBeforeTildeOk : TemplateKeywordPosition → Bool
  | .beforeTilde => false
  | _ => true

def templateBeforeTildeRequirement (pos : TemplateKeywordPosition) : CppStd.Requirement :=
  { holds := templateBeforeTildeOk pos = true, onViolation := .illFormed }

#guard templatePositionOk .declarativeNestedNameSpecifier = false
#guard templatePositionOk .prefix = true
#guard templateBeforeTildeOk .beforeTilde = false
#guard templateBeforeTildeOk .prefix = true

/-- [temp.names]/10: the constant-expression of a template-argument shall not
be an unparenthesized splice-expression. -/
def templateArgumentSpliceOk (isSpliceExpression parenthesized : Bool) : Bool :=
  !isSpliceExpression || parenthesized

def templateArgumentSpliceRequirement (isSpliceExpression parenthesized : Bool) : CppStd.Requirement :=
  { holds := templateArgumentSpliceOk isSpliceExpression parenthesized = true, onViolation := .illFormed }

-- `S<[:r:]>` is an error; `S<([:r:])>` and `S<[:r:] + 1>` are well-formed.
#guard templateArgumentSpliceOk true false = false
#guard templateArgumentSpliceOk true true = true
#guard templateArgumentSpliceOk false false = true

/--
What follows a name prefixed by `template`, for [temp.names]/12.
-/
inductive TemplatePrefixFollow where
  /-- A template-argument-list follows. -/
  | argumentList
  /-- No argument list; the name denotes the given declarations. -/
  | noArgumentList (found : List DeclKind)
  deriving Repr, DecidableEq, Inhabited

/-- [temp.names]/12: a name prefixed by `template` shall be followed by a
template-argument-list or refer to a class template or an alias template; the
latter case is deprecated ([depr.template.template]). -/
def templatePrefixedNameOk : TemplatePrefixFollow → Bool
  | .argumentList => true
  | .noArgumentList ks => ks.all fun k => k == .template true

/-- Whether the use of the `template` prefix is deprecated: it refers to a
class or alias template without an argument list. -/
def templatePrefixDeprecated : TemplatePrefixFollow → Bool
  | .argumentList => false
  | .noArgumentList ks => (ks.all fun k => k == .template true) && !ks.isEmpty

def templatePrefixedNameRequirement (f : TemplatePrefixFollow) : CppStd.Requirement :=
  { holds := templatePrefixedNameOk f = true, onViolation := .illFormed }

-- `a.template f<>(t)`: OK, calls the template.
#guard templatePrefixedNameOk .argumentList = true
-- `a.template f(t)`: error, not a template-id and `f` is a function.
#guard templatePrefixedNameOk (.noArgumentList [.function, .template false]) = false
-- `T::template C` naming a class template as a default template template argument:
-- well-formed but deprecated.
#guard templatePrefixedNameOk (.noArgumentList [.template true]) = true
#guard templatePrefixDeprecated (.noArgumentList [.template true]) = true
#guard templatePrefixDeprecated .argumentList = false
#guard templatePrefixDeprecated (.noArgumentList []) = false

/-- [temp.names]/12 note: the `template` prefix is well-formed even when
lookup for the name would already find a template. -/
theorem templatePrefixedNameOk_of_templates (ks : List DeclKind)
    (h : ks.all fun k => k == .template true) :
    templatePrefixedNameOk (.noArgumentList ks) = true := by
  simp [templatePrefixedNameOk, h]

/-- [temp.names]/12 note: the keyword `template` cannot be applied to
non-template members of class templates. -/
def templateAppliesTo (found : List DeclKind) : Bool := found.any fun k =>
  k == .template true || k == .template false || k == .concept

#guard templateAppliesTo [.function] = false
#guard templateAppliesTo [.function, .template false] = true

/-- [temp.names]/12: the component names of a template-argument-name are those
of its nested-name-specifier (if any) and its identifier. -/
def templateArgumentNameComponents (nestedNameSpecifier : List String) (id : String) : List String :=
  nestedNameSpecifier ++ [id]

#guard templateArgumentNameComponents ["A", "B"] "C" = ["A", "B", "C"]
#guard templateArgumentNameComponents [] "C" = ["C"]

/-! ## Constrained template-ids ([temp.names]/13–14) -/

/-- [temp.names]/13: whether the template designated by a template-id is a
function template, for which the argument list may be deduced ([temp.deduct]). -/
structure TemplateIdFacts where
  /-- The template designated by the template-name (or splice-specifier). -/
  designatesFunction : Bool
  /-- The associated constraints of the designated template, if any. -/
  associated : Option Constraint := none
  /-- The template is a template template parameter (`isParameter`) or a
  declared template. -/
  isParameter : Bool := false
  deriving Repr, Inhabited

/-- [temp.names]/14: when the template-name designates a constrained
non-function template and all arguments are non-dependent, the associated
constraints shall be satisfied; inside a template (before instantiation) the
program is ill-formed, no diagnostic required. -/
def constrainedTemplateIdRequirement (inTemplate : Bool) (env : SatEnv) (f : TemplateIdFacts)
    (args : List TArg) : CppStd.Requirement :=
  match f.associated, f.designatesFunction, args.any TArg.isDependent with
  | none, _, _ | _, true, _ | _, _, true => { holds := True, onViolation := .illFormed }
  | some c, false, false =>
      { holds := satisfied env c = true, onViolation := if inTemplate then .illFormedNDR else .illFormed }

/-- An unconstrained template is not subject to the rule. -/
theorem constrainedTemplateIdRequirement_of_unconstrained (inTemplate : Bool) (env : SatEnv)
    (f : TemplateIdFacts) (args : List TArg) (h : f.associated.isNone = true) :
    (constrainedTemplateIdRequirement inTemplate env f args).holds := by
  rw [constrainedTemplateIdRequirement]
  split <;> simp_all

/-- A function template is not subject to the rule. -/
theorem constrainedTemplateIdRequirement_of_function (inTemplate : Bool) (env : SatEnv)
    (f : TemplateIdFacts) (args : List TArg) (h : f.designatesFunction = true) :
    (constrainedTemplateIdRequirement inTemplate env f args).holds := by
  rw [constrainedTemplateIdRequirement]
  split <;> simp_all

/-- Satisfaction is not required when some argument is dependent. -/
theorem constrainedTemplateIdRequirement_of_dependent (inTemplate : Bool) (env : SatEnv)
    (f : TemplateIdFacts) (args : List TArg) (h : args.any TArg.isDependent = true) :
    (constrainedTemplateIdRequirement inTemplate env f args).holds := by
  rw [constrainedTemplateIdRequirement]
  split <;> simp_all

/-- For a constrained non-function template with non-dependent arguments the
rule is exactly the satisfaction of the constraints. -/
theorem constrainedTemplateIdRequirement_holds_iff (inTemplate : Bool) (env : SatEnv)
    (f : TemplateIdFacts) (args : List TArg) (c : Constraint) (hc : f.associated = some c)
    (hf : f.designatesFunction = false) (hd : args.any TArg.isDependent = false) :
    (constrainedTemplateIdRequirement inTemplate env f args).holds ↔ satisfied env c = true := by
  rw [constrainedTemplateIdRequirement]
  split <;> simp_all

/-- The example of [temp.names]/14: `template<typename T> concept C1 = sizeof(T) != sizeof(int);`
and `template<C1 T> using Ptr = T*;`. `Ptr<int>` is ill-formed. -/
def c1Env : ConceptEnv := [⟨1, ⟨[⟨"T", false⟩], .atom 1 ["T"]⟩⟩]

/-- `sizeof(T) != sizeof(int)`: false for `int`, true for `char[2]` and `double`. -/
def namesSatEnv : SatEnv where
  concepts := c1Env
  args := fun _ => []
  packs := fun _ => false
  atomic := fun e m => match e with
    | .atom 1 _ => some (mappingApply m "T" != .base 0) -- `int` is type 0
    | _ => none

/-- The associated constraint of `Ptr` is the immediately-declared constraint `C1<T>`. -/
def ptrFacts (T : TArg) : TemplateIdFacts :=
  { designatesFunction := false, associated := some (.conceptDep ⟨.named 1, [.param "T"]⟩ [("T", T)]) }

-- `Ptr<int>`: constraints not satisfied (so the requirement's `holds` is false,
-- by `constrainedTemplateIdRequirement_holds_iff`).
#guard satisfied namesSatEnv (.conceptDep ⟨.named 1, [.param "T"]⟩ [("T", .base 0)]) = false
#guard (constrainedTemplateIdRequirement true namesSatEnv (ptrFacts (.base 0)) [.base 0]).onViolation =
  CppStd.Conformance.illFormedNDR

-- `Ptr<char[2]>`: satisfied.
#guard satisfied namesSatEnv (.conceptDep ⟨.named 1, [.param "T"]⟩ [("T", .base 1)]) = true

-- `Ptr<T>` inside `S3`: the argument is dependent, satisfaction is not required.
example : (constrainedTemplateIdRequirement false namesSatEnv (ptrFacts (.param "T")) [.param "T"]).holds :=
  constrainedTemplateIdRequirement_of_dependent false namesSatEnv _ _ (by decide)

-- a function template is never subject to the rule.
example : (constrainedTemplateIdRequirement false namesSatEnv { designatesFunction := true } [.base 0]).holds :=
  constrainedTemplateIdRequirement_of_function false namesSatEnv _ _ rfl

-- the requirement on `Ptr<int>` is exactly the (false) satisfaction statement.
example : (constrainedTemplateIdRequirement false namesSatEnv (ptrFacts (.base 0)) [.base 0]).holds ↔
    satisfied namesSatEnv (.conceptDep ⟨.named 1, [.param "T"]⟩ [("T", .base 0)]) = true :=
  constrainedTemplateIdRequirement_holds_iff false namesSatEnv _ _ _ rfl rfl rfl

/-! ## Concept-ids ([temp.names]/15) -/

/-- A concept-id ([temp.names]/15): a simple-template-id whose template-name
is a concept-name. -/
structure ConceptIdExpr where
  /-- The concept-name. -/
  concept : ConceptId
  /-- The template arguments. -/
  args : List TArg
  deriving Repr, DecidableEq, Inhabited

/-- Whether a template-id is a concept-id: its component name denotes a
concept. -/
def isConceptId (scopes : ScopeStack) (id : TemplateIdForm) : Bool :=
  lookupResult scopes id.componentName == .concept

/-- [temp.names]/15: a concept-id is a prvalue of type `bool` and does not name
a template specialization. -/
def ConceptIdExpr.valueCategory : CppStd.ValueCategory := .prvalue

def ConceptIdExpr.type : CppStd.QualType := .mk {} (.fundamental .bool)

/-- A concept-id does not name a template specialization: it is not a
template-id in the sense of designating one. -/
def ConceptIdExpr.namesSpecialization : Bool := false

/-- The constraint of a concept-id: a concept-dependent constraint. -/
def ConceptIdExpr.constraint (ci : ConceptIdExpr) : Constraint :=
  .conceptDep ⟨ci.concept, ci.args⟩ (identityMapping (ci.args.flatMap TArg.params))

/-- [temp.names]/15: a concept-id evaluates to `true` if the concept's
normalized constraint-expression is satisfied by the arguments, and to `false`
otherwise. -/
def ConceptIdExpr.value (env : SatEnv) (ci : ConceptIdExpr) : Bool := satisfied env ci.constraint

/-- A concept-id whose arguments are all non-dependent concrete types. -/
def concreteSatEnv (concepts : ConceptEnv) : SatEnv where
  concepts := concepts
  args := fun _ => []
  packs := fun _ => false
  atomic := fun e m => match e with | .lit b => some b | _ => none

/-- The example of [temp.names]/15: `template<typename T> concept C = true;`
`C<int>` evaluates to `true`. -/
def trueConceptEnv : ConceptEnv := [⟨7, ⟨[⟨"T", false⟩], .lit true⟩⟩]

#guard ({ concept := .named 7, args := [.base 0] } : ConceptIdExpr).value (concreteSatEnv trueConceptEnv) = true
-- a concept whose constraint is `false` is not satisfied by any arguments.
#guard ({ concept := .named 8, args := [.base 0] } : ConceptIdExpr).value
    (concreteSatEnv [⟨8, ⟨[⟨"T", false⟩], .lit false⟩⟩]) = false
-- an undeclared concept is not satisfied.
#guard ({ concept := .named 9, args := [.base 0] } : ConceptIdExpr).value (concreteSatEnv trueConceptEnv) = false

theorem ConceptIdExpr.value_eq_true_iff (env : SatEnv) (ci : ConceptIdExpr) :
    ci.value env = true ↔ satisfied env ci.constraint = true := Iff.rfl

end CppStd.Templates.Part01

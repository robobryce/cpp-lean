import CppStd.Core
import CppStd.LibIntro.Part02.Common

/-!
# [conforming] Conforming implementations
-/

namespace CppStd.LibIntro.Part02

/-! ## [conforming.overview] -/

/-- [conforming.overview]/2: the topics of [conforming], each discussed in the
named subclause. -/
inductive ImplementationTopic where
  /-- Headers ([res.on.headers]). -/
  | headers
  /-- Macros ([res.on.macro.definitions]). -/
  | macros
  /-- Non-member functions ([global.functions]). -/
  | nonMemberFunctions
  /-- Member functions ([member.functions]). -/
  | memberFunctions
  /-- Data race avoidance ([res.on.data.races]). -/
  | dataRaces
  /-- Access specifiers ([protection.within.classes]). -/
  | accessSpecifiers
  /-- Class derivation ([derivation]). -/
  | classDerivation
  /-- Exceptions ([res.on.exception.handling]). -/
  | exceptions
  /-- Contract assertions ([res.contract.assertions]). -/
  | contractAssertions
  deriving Repr, DecidableEq

/-- The subclause that discusses each topic. -/
def ImplementationTopic.subclause : ImplementationTopic → String
  | .headers => "res.on.headers"
  | .macros => "res.on.macro.definitions"
  | .nonMemberFunctions => "global.functions"
  | .memberFunctions => "member.functions"
  | .dataRaces => "res.on.data.races"
  | .accessSpecifiers => "protection.within.classes"
  | .classDerivation => "derivation"
  | .exceptions => "res.on.exception.handling"
  | .contractAssertions => "res.contract.assertions"

/-! ## Declarations, headers and libraries -/

/-- The kind of a declaration a header provides. -/
inductive DeclKind where
  /-- A non-member function. -/
  | nonMemberFunction (defaultArgs : Nat)
  /-- A (non-virtual) member function. -/
  | memberFunction (defaultArgs : Nat)
  /-- A type. -/
  | type
  /-- An object-like macro. -/
  | objectLikeMacro
  /-- A friend function declaration. -/
  | friendFunction
  deriving Repr, DecidableEq

/-- A declaration or definition provided by a header. -/
structure Decl where
  /-- The declared name. -/
  name : String
  kind : DeclKind
  /-- Whether it is a definition. -/
  isDefinition : Bool
  /-- Whether the function is declared `constexpr`. -/
  isConstexpr : Bool
  /-- The parameter types of a function signature. -/
  argTypes : List String := []
  deriving Repr, DecidableEq

/-- Whether a declaration is a non-member function. -/
def DeclKind.isNonMemberFunction : DeclKind → Bool
  | .nonMemberFunction _ => true
  | _ => false

/-- Whether a declaration is a member function. -/
def DeclKind.isMemberFunction : DeclKind → Bool
  | .memberFunction _ => true
  | _ => false

/-- The number of default arguments of a function declaration. -/
def Decl.defaultArgsOf : Decl → Nat
  | ⟨_, .nonMemberFunction n, _, _, _⟩ => n
  | ⟨_, .memberFunction n, _, _, _⟩ => n
  | _ => 0

/-- A header of the implementation: its synopsis and the headers it is shown to include. -/
structure Header where
  name : String
  /-- The declarations and definitions appearing in its synopsis. -/
  synopsis : List Decl
  /-- The headers it is shown to include. -/
  includes : List String
  deriving Repr, DecidableEq

/-- An implementation of the library: the headers it ships and what each provides. -/
structure Library where
  /-- The headers provided as part of the implementation. -/
  headers : List Header
  /-- The declarations and definitions a header actually provides. -/
  provides : Header → List Decl

/-! ## [res.on.headers] Headers -/

/-- [res.on.headers]/1: a C++ header may include other C++ headers; a header
shall provide the declarations and definitions that appear in its synopsis; a
header shown in its synopsis as including other headers shall provide the
declarations and definitions that appear in the synopses of those headers. -/
structure HeadersConforming (L : Library) : Prop where
  /-- Each header provides its synopsis. -/
  providesSynopsis : ∀ h ∈ L.headers, h.synopsis ⊆ L.provides h
  /-- Each header provides the synopses of the headers it includes. -/
  providesIncluded : ∀ h ∈ L.headers, ∀ inc ∈ h.includes, ∀ d ∈ h.synopsis,
      ∃ h' ∈ L.headers, h'.name = inc ∧ d ∈ L.provides h'

/-- A library with one header `a` whose synopsis declares `f`, which provides its synopsis. -/
def singleHeaderLibrary : Library :=
  { headers := [{ name := "a", synopsis := [{ name := "f", kind := .nonMemberFunction 0, isDefinition := false, isConstexpr := false }], includes := [] }],
    provides := fun h => h.synopsis }

/-- A header that provides its own synopsis conforms to [res.on.headers]/1. -/
theorem headersConforming_single : HeadersConforming singleHeaderLibrary := by
  refine ⟨?_, ?_⟩
  · intro h hh d hd
    simp only [singleHeaderLibrary, List.mem_singleton] at hh
    subst hh; exact hd
  · intro h hh inc hinc d hd
    simp only [singleHeaderLibrary, List.mem_singleton] at hh
    subst hh; simp at hinc

/-- [res.on.headers]/2: certain types and macros are defined in more than one
header; every such entity shall be defined such that any header that defines
it may be included after any other header that also defines it ([basic.def.odr]). -/
def ConsistentlyDefined (L : Library) (definition : Decl → String) : Prop :=
  ∀ h₁ ∈ L.headers, ∀ h₂ ∈ L.headers, ∀ d₁ ∈ L.provides h₁, d₁.isDefinition →
    d₁.kind = .type ∨ d₁.kind = .objectLikeMacro →
      ∀ d₂ ∈ L.provides h₂, d₂.name = d₁.name → d₂.isDefinition → definition d₁ = definition d₂

/-- If no header defines a type or macro, the rule holds vacuously. -/
theorem consistentlyDefined_of_none (L : Library) (definition : Decl → String)
    (h : ∀ h ∈ L.headers, ∀ d ∈ L.provides h, d.isDefinition →
      d.kind ≠ .type ∧ d.kind ≠ .objectLikeMacro) :
    ConsistentlyDefined L definition := by
  intro h₁ hh₁ _ _ d₁ hd₁ hdef hkind
  exact hkind.elim (fun hk => ((h h₁ hh₁ d₁ hd₁ hdef).1 hk).elim)
    (fun hk => ((h h₁ hh₁ d₁ hd₁ hdef).2 hk).elim)

/-- [res.on.headers]/3: the C standard library headers shall include only their
corresponding C++ standard library header ([headers]). -/
structure CHeadersConforming (L : Library) (counterpart : String → String) (cHeaders : List String) : Prop where
  /-- Each C header includes only its counterpart. -/
  onlyCounterpart : ∀ c ∈ cHeaders, ∀ h ∈ L.headers, h.name = c → h.includes = [counterpart c]

/-- A library shipping `<cstdio>` and `<iostream>`. -/
def cExampleLibrary : Library :=
  { headers := [{ name := "cstdio", synopsis := [], includes := ["iostream"] },
      { name := "iostream", synopsis := [], includes := [] }], provides := fun _ => [] }

/-- A C header that includes its counterpart and nothing else conforms. -/
theorem cExample_onlyCounterpart : ∀ c ∈ (["cstdio"] : List String), ∀ h ∈ cExampleLibrary.headers,
    h.name = c → h.includes = ["iostream"] := by
  intro c hc h hh hname
  have hc' : c = "cstdio" := by simpa using hc
  subst hc'
  simp only [cExampleLibrary, List.mem_cons, List.not_mem_nil, or_false, true_or, List.mem_singleton] at hh
  rcases hh with hh | hh
  · subst hh; simp
  · subst hh; simp at hname

/-- A C header that includes its counterpart and nothing else conforms. -/
theorem cHeadersConforming_example : CHeadersConforming cExampleLibrary (fun _ => "iostream") ["cstdio"] :=
  { onlyCounterpart := cExample_onlyCounterpart }

/-! ## [res.on.macro.definitions] Restrictions on macro definitions -/

/-- [res.on.macro.definitions]/1: the names and global function signatures
described in [contents] are reserved to the implementation. -/
structure ReservedContents (reservedToImplementation : String → Prop) where
  /-- Names described in [contents]. -/
  names : List String
  /-- Global function signatures described in [contents]. -/
  functionSignatures : List String
  /-- Every such name and signature is reserved to the implementation. -/
  reserved : (∀ n ∈ names, reservedToImplementation n) ∧ ∀ s ∈ functionSignatures, reservedToImplementation s

/-- What an object-like macro of the C standard library expands to. -/
inductive MacroExpansion where
  /-- An integral constant expression ([expr.const]), with its value. -/
  | integralConstantExpression (value : Int)
  /-- Something else. -/
  | other (spelling : String)
  deriving Repr, DecidableEq

/-- Whether a macro expansion is an integral constant expression. -/
def MacroExpansion.isIntegralConstantExpression : MacroExpansion → Bool
  | .integralConstantExpression _ => true
  | .other _ => false

/-- An object-like macro defined by the C standard library. -/
structure CMacro where
  name : String
  /-- Its expansion. -/
  expansion : MacroExpansion
  /-- Whether the library explicitly states otherwise. -/
  otherwise : Bool
  deriving Repr, DecidableEq

/-- [res.on.macro.definitions]/2: all object-like macros defined by the C
standard library and described in this Clause as expanding to integral constant
expressions are also suitable for use in `#if` preprocessing directives, unless
explicitly stated otherwise. -/
def suitableForIfDirective (m : CMacro) : Bool :=
  match m.expansion with
  | .integralConstantExpression _ => !m.otherwise
  | .other _ => false

/-- An integral-constant-expression macro is suitable for `#if` unless stated otherwise. -/
theorem suitableForIfDirective_ice {m : CMacro} {v : Int} (h : m.expansion = MacroExpansion.integralConstantExpression v) :
    suitableForIfDirective m = !m.otherwise := by simp only [suitableForIfDirective, h]

/-- A macro expanding to something else is not made suitable by this rule. -/
theorem suitableForIfDirective_other {m : CMacro} (h : m.expansion = .other "x") :
    suitableForIfDirective m = false := by simp only [suitableForIfDirective, h]

#guard suitableForIfDirective { name := "CHAR_BIT", expansion := .integralConstantExpression 8, otherwise := false }
#guard !suitableForIfDirective { name := "FOO", expansion := .integralConstantExpression 8, otherwise := true }
#guard !suitableForIfDirective { name := "BAR", expansion := .other "x", otherwise := false }

/-! ## [global.functions] Non-member functions -/

/-- A call: the name and the (single, in this model) candidate selected. -/
structure Call where
  name : String
  /-- The argument types, used to pick an overload. -/
  argTypes : List String
  deriving Repr, DecidableEq

/-- Overload resolution in this model: the unique declaration with the name and
parameter types, if any. -/
def resolveCall (ds : List Decl) (c : Call) : Option Decl :=
  let vs := ds.filter (fun d => d.name == c.name)
  if vs.length = 1 then vs[0]? else none

/-- [global.functions]/1: it is unspecified whether any non-member functions in
the C++ standard library are defined as `inline`; an implementation chooses. -/
structure NonMemberInlineChoice (L : Library) where
  /-- The implementation's choice per function. -/
  inline : Decl → Bool

/-- [global.functions]/2–3: a call to a non-member function signature shall
behave as if the implementation declared no additional non-member function
signatures, and an implementation shall not declare a non-member function
signature with additional default arguments. -/
structure NonMemberSignaturesConforming (L : Library) (described additional : List Decl) : Prop where
  /-- Every declared non-member signature is described or additional. -/
  declared : ∀ h ∈ L.headers, ∀ d ∈ L.provides h, d.kind.isNonMemberFunction = true → d ∈ described ++ additional
  /-- No additional default arguments on a described signature. -/
  noAdditionalDefaultArguments : ∀ h ∈ L.headers, ∀ d ∈ L.provides h,
      ∀ d' ∈ described, d'.name = d.name → d'.argTypes = d.argTypes → d.defaultArgsOf ≤ d'.defaultArgsOf
  /-- Calls behave as if no additional non-member signatures were declared. -/
  behavesAsIfNone : ∀ c : Call, resolveCall (described ++ additional) c = resolveCall described c

/-- Declaring exactly the described signatures (and nothing else) is conforming. -/
theorem nonMemberSignaturesConforming_describedOnly (L : Library) (described : List Decl)
    (hprovides : ∀ h ∈ L.headers, L.provides h = described) (hdef : ∀ d ∈ described, ∀ d' ∈ described,
      d'.name = d.name → d'.argTypes = d.argTypes → d.defaultArgsOf ≤ d'.defaultArgsOf) :
    NonMemberSignaturesConforming L described [] :=
  {
    declared h hh d hd hnm := by rw [hprovides h hh] at hd; simp only [List.append_nil]; exact hd
    noAdditionalDefaultArguments h hh d hd d' hd' hn ha := by
      rw [hprovides h hh] at hd
      exact hdef d hd d' hd' hn ha
    behavesAsIfNone c := by simp }

/-- [global.functions]/4: unless otherwise specified, calls made by functions in
the standard library to non-operator, non-member functions do not use functions
from another namespace found through argument-dependent name lookup. -/
structure InternalCall where
  /-- Whether the callee is an overloaded operator. -/
  isOperator : Bool
  /-- Whether the callee is a member function. -/
  isMember : Bool
  /-- Whether the lookup for the call considers ADL. -/
  usesAdl : Bool
  /-- Whether the library explicitly specifies otherwise for this call. -/
  otherwiseSpecified : Bool
  deriving Repr, DecidableEq

/-- The rule of [global.functions]/4. -/
def internalCallConforming (c : InternalCall) : Bool :=
  !c.isOperator && !c.isMember → (c.usesAdl → c.otherwiseSpecified)

-- The exception for overloaded operators: `ostream_iterator::operator=` may
-- use ADL for `*out_stream << value`.
#guard internalCallConforming { isOperator := true, isMember := false, usesAdl := true, otherwiseSpecified := false }
-- The "unless otherwise specified": the `swap` calls of the swappable-with
-- requirements use ADL.
#guard internalCallConforming { isOperator := false, isMember := false, usesAdl := true, otherwiseSpecified := true }
-- An ordinary internal call to a non-member, non-operator function does not use ADL.
#guard internalCallConforming { isOperator := false, isMember := false, usesAdl := false, otherwiseSpecified := false }
#guard !internalCallConforming { isOperator := false, isMember := false, usesAdl := true, otherwiseSpecified := false }

/-- [global.functions]/4: an internal non-member, non-operator call that uses ADL must be explicitly specified. -/
theorem internalCall_noAdl {c : InternalCall} (h : internalCallConforming c = true) (nop : c.isOperator = false)
    (nm : c.isMember = false) (adl : c.usesAdl = true) : c.otherwiseSpecified = true := by
  have h' : c.usesAdl = true → c.otherwiseSpecified = true := by
    intro adl
    simpa [internalCallConforming, nop, nm, adl] using h
  exact h' adl

/-! ## [member.functions] Member functions -/

/-- [member.functions]/1–2: it is unspecified whether member functions are
defined as `inline`; for a non-virtual member function described in the library,
an implementation may declare a different set of member function signatures,
provided that any call that would select an overload from the described set
behaves as if that overload were selected. -/
structure MemberSignaturesConforming (described declared : List Decl)
    (behavesLike : Decl → Call → Prop) where
  /-- Member functions declared by the implementation. -/
  isMember : Decl → Bool
  /-- A call that selects an overload of the described set behaves as if that
  overload were selected: either the same overload is declared, or the selected
  one behaves like it (`behavesLike d c`). -/
  behavesAsDescribed : ∀ c : Call, ∀ d ∈ described, resolveCall described c = some d →
    resolveCall declared c = some d ∨ ∃ d' ∈ declared, resolveCall declared c = some d' ∧ behavesLike d c

/-- [member.functions]/1: the implementation's choice of which member functions
are defined as `inline` (unspecified). -/
def MemberInlineChoice := Decl → Bool

/-! ## [hidden.friends] Friend functions -/

/-- Where a function is declared. -/
inductive DeclContext where
  /-- A namespace-scope declaration. -/
  | namespaceScope
  /-- A friend declaration inside a class or class template definition. -/
  | friend
  deriving Repr, DecidableEq

/-- The kinds of name lookup ([basic.lookup]). -/
inductive LookupKind where
  /-- Unqualified lookup ([basic.lookup.unqual]). -/
  | unqualified
  /-- Qualified lookup ([basic.lookup.qual]). -/
  | qualified
  deriving Repr, DecidableEq

/-- A friend declaration is visible neither to ordinary unqualified lookup nor
to qualified lookup (it is a *hidden friend*). -/
def DeclContext.visibleTo : DeclContext → LookupKind → Bool
  | .namespaceScope, _ => true
  | .friend, _ => false

/-- [hidden.friends]/1: whenever the draft specifies a friend declaration of a
function or function template within a class or class template definition,
that declaration shall be the only declaration of that function or function
template provided by an implementation. -/
structure HiddenFriendsConforming (L : Library) (specifiedAsFriend : Decl → Bool) where
  /-- The declaration contexts the implementation provides for each function. -/
  declarations : Decl → List DeclContext
  /-- A specified friend declaration is the only declaration provided. -/
  onlyDeclaration : ∀ h ∈ L.headers, ∀ d ∈ L.provides h, specifiedAsFriend d → declarations d = [.friend]

/-- A hidden friend is found by neither unqualified nor qualified lookup. -/
theorem hiddenFriend_not_visible {L : Library} {specifiedAsFriend : Decl → Bool}
    (C : HiddenFriendsConforming L specifiedAsFriend) {h : Header} (hh : h ∈ L.headers)
    {d : Decl} (hd : d ∈ L.provides h) (hf : specifiedAsFriend d) (k : LookupKind) :
    (C.declarations d).all (fun ctx => ctx.visibleTo k) = false := by
  rw [C.onlyDeclaration h hh d hd hf]; simp [DeclContext.visibleTo]

/-! ## [constexpr.functions] Constexpr functions and constructors -/

/-- [constexpr.functions]/1: an implementation shall not declare any standard
library function signature as `constexpr` except for those where it is
explicitly required; within any header that provides any non-defining
declarations of constexpr functions an implementation shall provide
corresponding definitions. -/
structure ConstexprConforming (L : Library) (requiredConstexpr : Decl → Bool) : Prop where
  /-- [constexpr.functions]/1: no function signature is declared `constexpr` except
  those explicitly required. -/
  noExtra : ∀ h ∈ L.headers, ∀ d ∈ L.provides h, d.kind.isNonMemberFunction = true ∨ d.kind.isMemberFunction = true →
      d.isConstexpr = true → requiredConstexpr d = true
  /-- Non-defining declarations of constexpr functions come with definitions. -/
  definitionsProvided : ∀ h ∈ L.headers, ∀ d ∈ L.provides h, d.isConstexpr = true → d.isDefinition = false →
      ∃ d' ∈ L.provides h, d'.name = d.name ∧ d'.isDefinition = true

/-- A library whose header `x` declares a constexpr function `f` only non-defining. -/
def missingDefinitionLibrary : Library :=
  { headers := [{ name := "x", synopsis := [], includes := [] }],
    provides := fun _ => [{ name := "f", kind := .nonMemberFunction 0, isDefinition := false, isConstexpr := true }] }

/-- Such a library is not conforming. -/
theorem not_constexprConforming_of_missing_definition :
    ¬ ConstexprConforming missingDefinitionLibrary (fun _ => true) := by
  intro C
  have hmem : ({ name := "x", synopsis := [], includes := [] } : Header) ∈ missingDefinitionLibrary.headers := by
    simp [missingDefinitionLibrary]
  have hmemf : ({ name := "f", kind := .nonMemberFunction 0, isDefinition := false, isConstexpr := true } : Decl) ∈
      missingDefinitionLibrary.provides ⟨"x", [], []⟩ := by simp [missingDefinitionLibrary]
  obtain ⟨d', hd', _, hdef⟩ := C.definitionsProvided _ hmem _ hmemf rfl rfl
  simp [missingDefinitionLibrary] at hd'
  cases hd'
  exact absurd hdef (by simp)

end CppStd.LibIntro.Part02

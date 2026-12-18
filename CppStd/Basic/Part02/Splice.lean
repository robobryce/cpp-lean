import CppStd.Basic.Part02.Elab
import CppStd.Grammar

/-!
# [basic.splice]: splice specifiers
-/

namespace CppStd.Basic.Part02

-- The grammar of [basic.splice].
#guard (CppStd.Grammar.rules.find? "splice-specifier").map (·.alts) ==
  some [[.t "[:", .nt "constant-expression", .t ":]"]]
#guard (CppStd.Grammar.rules.find? "splice-specialization-specifier").map (·.alts) ==
  some [[.nt "splice-specifier", .t "<", .opt (.nt "template-argument-list"), .t ">"]]

/-- A construct that a reflection of kind `std::meta::info` can represent
([basic.splice]/1, [expr.const.reflect]). -/
inductive Construct where
  /-- An entity, with its underlying entity ([basic.pre]) and whether it is a template. -/
  | entity (id : CppStd.EntityId) (underlying : CppStd.EntityId) (isTemplate : Bool)
  /-- A type or type alias. -/
  | type_ (t : CppType)
  /-- A value. -/
  | value (v : Int)
  /-- An annotation ([dcl.attr.annotation]). -/
  | annotation
  /-- A direct base class relationship `(D, B)` ([class.derived.general]). -/
  | baseClassRelation (d b : Nat)
  /-- A data member description `(T, N, A, W, NUA, ANN)` ([class.mem.general]). -/
  | dataMemberDescription (t : CppType)

instance : Inhabited Construct := ⟨.annotation⟩

/-- Whether a construct is the entity `u` (by identity) with template-ness `t`. -/
def Construct.isEntityOf : Construct → CppStd.EntityId → Bool → Bool
  | .entity i _ t', u, t => i == u && t' == t
  | _, _, _ => false

/-- Distinguishes the kinds of construct. -/
def Construct.kindTag : Construct → Nat
  | .entity _ _ _ => 0 | .type_ _ => 1 | .value _ => 2 | .annotation => 3
  | .baseClassRelation _ _ => 4 | .dataMemberDescription _ => 5

def constructRepr : Construct → Nat → Std.Format
  | .entity i u t, _ => toString ("entity " ++ toString (i.id, u.id, t))
  | .type_ _, _ => "type"
  | .value v, _ => toString ("value " ++ toString v)
  | .annotation, _ => "annotation"
  | .baseClassRelation d b, _ => toString ("base " ++ toString (d, b))
  | .dataMemberDescription _, _ => "data member description"

instance : Repr Construct := ⟨constructRepr⟩

/-- Whether the construct is an entity. -/
def Construct.isEntity : Construct → Bool
  | .entity _ _ _ => true
  | _ => false

/-- [basic.splice]/1: a `splice-specifier` whose converted `constant-expression`
represents a construct `X` designates the underlying entity of `X` if `X` is
an entity, and `X` otherwise. -/
def Construct.designated : Construct → Construct
  | .entity _ u t => .entity u u t
  | X => X

/-- A `splice-specifier` `[: constant-expression :]`. -/
structure SpliceSpecifier where
  /-- The value of the `constant-expression` after conversion, when it is a
  converted constant expression of type `std::meta::info` ([expr.const.const]). -/
  converted : Option Construct := none
  /-- Whether the `constant-expression` is value-dependent ([temp.dep.splice]). -/
  dependent : Bool := false
  deriving Repr, Inhabited

/-- [basic.splice]/1: the `constant-expression` of a `splice-specifier` shall be
a converted constant expression of type `std::meta::info`. -/
def SpliceSpecifier.wellFormed (s : SpliceSpecifier) : Bool := s.converted.isSome

/-- [basic.splice]/1: what the specifier designates. -/
def SpliceSpecifier.designates (s : SpliceSpecifier) : Option Construct := s.converted.map (·.designated)

/-- [basic.splice]/1 note: a `splice-specifier` is dependent if the converted
`constant-expression` is value-dependent. -/
def SpliceSpecifier.isDependent (s : SpliceSpecifier) : Bool := s.dependent

/-- A `splice-specialization-specifier` `splice-specifier < template-argument-list_opt >`. -/
structure SpliceSpecializationSpecifier where
  /-- The `splice-specifier`. -/
  splice : SpliceSpecifier := {}
  /-- The template argument list, if present. -/
  args : List Nat := []
  deriving Repr, Inhabited

/-- [basic.splice]/2: a non-dependent `splice-specifier` of a
`splice-specialization-specifier` shall designate a template. -/
def SpliceSpecializationSpecifier.wellFormed (s : SpliceSpecializationSpecifier) : Bool :=
  match s.splice.designates with
  | some (.entity _ _ true) => true
  | _ => s.splice.isDependent

/-- [basic.splice]/3: a `<` following a `splice-specifier` is interpreted as the
delimiter of a `template-argument-list` when the specifier is preceded by the
keyword `template` or `typename`, or when it appears in a type-only context. -/
def lessThanIsTemplateArgumentDelimiter (precededByTemplateKeyword precededByTypename typeOnlyContext : Bool) : Bool :=
  precededByTemplateKeyword || precededByTypename || typeOnlyContext

/-! ### Checks -/

namespace SpliceChecks

def tc : Construct := .type_ (.fundamental .int)
def fn : Construct := .entity ⟨1⟩ ⟨7⟩ false
def tmpl : Construct := .entity ⟨2⟩ ⟨9⟩ true

-- The underlying entity of an entity, the construct itself otherwise.
#guard fn.designated.isEntityOf ⟨7⟩ false
#guard !fn.designated.isEntityOf ⟨1⟩ false
#guard tmpl.designated |>.isEntityOf ⟨9⟩ true
#guard tc.designated.kindTag == 1
#guard ((Construct.value (3 : Int)).designated).kindTag == 2
-- A non-constant expression makes the splice-specifier ill-formed.
#guard SpliceSpecifier.wellFormed { converted := some fn }
#guard !SpliceSpecifier.wellFormed {}
-- `[: ^^TCls:]<...>`: `TCls` is a template.
#guard SpliceSpecializationSpecifier.wellFormed { splice := { converted := some tmpl } }
-- A non-dependent splice-specifier of a specialization that designates a function is ill-formed.
#guard !SpliceSpecializationSpecifier.wellFormed { splice := { converted := some fn } }
-- A dependent one may designate a template after instantiation.
#guard SpliceSpecializationSpecifier.wellFormed { splice := { dependent := true } }
#guard ({ splice := { converted := some tmpl, dependent := true } } : SpliceSpecializationSpecifier).splice.isDependent
-- [basic.splice]/3: `typename [:^^TCls:]<([:^^v:])>();` is a specialization; without `typename`, `<` is less than.
#guard lessThanIsTemplateArgumentDelimiter false true false
#guard lessThanIsTemplateArgumentDelimiter true false false
#guard lessThanIsTemplateArgumentDelimiter false false true
#guard !lessThanIsTemplateArgumentDelimiter false false false

end SpliceChecks

end CppStd.Basic.Part02

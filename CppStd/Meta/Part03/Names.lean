/-
Copyright (c) 2026, Elijah GRACIOUS
SPDX-License-Identifier: CC-BY-NC-SA-4.0
-/
/-
# [meta.reflection.names] ([meta.reflection.names])

Source: working draft, [meta.reflection.names], paragraphs 1–8.

| pnum | content | captured by |
|------|---------|-------------|
| 1 | `has_identifier(r)` | `Program.hasIdentifier` |
| 2 | `display_string_of`, `u8display_string_of` (implementation-defined) | `MetaImpl.displayStringOf`, `Program.displayStringOf` |
| 3 | `identifier_of<E>(r)`, its cases, its throws | `Program.identifierOf` |
| 4 | names introduced by declarations ([basic.scope.prop]) | `Program.parameterName` |
| 5 | `display_string_of` (recommended) | `MetaImpl.displayStringOf` docstring |
| 6 | `source_location_of` | `Program.sourceLocationOf` |
| 7 | `identifier_of` throwing (encoding) | `Program.identifierOf_none`, `Program.identifierOf_ascii` |
| 8 | `has_identifier` definition | `Program.hasIdentifier` |

-/

import CppStd.Meta.Part03.Queries.Member

namespace CppStd.Meta.Part03

/-- [meta.reflection.names]/4: the name introduced by the declarations in
`ds` for their `i`-th parameter, if every such declaration introduces the
same name and at least one introduces a name; `none` otherwise. -/
def Program.parameterName (ds : List FunctionDecl) (i : Nat) : Option String :=
  match Program.nthParameters ds i with
  | [] => none
  | p :: ps => if ps.all (fun q => q.name = p.name) then p.name else none

/-- [meta.reflection.names]/1,8: `has_identifier(^^T)` for a type `T`:
`true` if `T` is a cv-unqualified class type or enumeration type without
template arguments ([dcl.typedef] typedef names for linkage purposes aside),
otherwise `false`. -/
def Program.hasIdentifierOfType (_P : Program) (q : QualType) : Bool :=
  match q with
  | .mk { const := false, volatile := false } (.class_ _)
  | .mk { const := false, volatile := false } (.enum _) => true
  | _ => false

/-- [meta.reflection.names]/1,8: `has_identifier(r)`.

* an entity with a typedef name for linkage purposes ([basic.link]): `true`;
* an unnamed entity: `false`;
* a type alias: `!has_template_arguments(r)`;
* a type: a cv-unqualified class type or a cv-unqualified enumeration type,
  unless it has template arguments;
* a function: `!has_template_arguments(r)` and not a constructor,
  destructor, conversion function or operator function;
* a template: not a constructor template, operator function template or
  conversion function template;
* the `i`-th parameter of a function that is a specialization of a templated
  function `T`, if the `i`-th parameter of the instantiated declaration of
  `T` with those template arguments would be instantiated from a pack:
  `false`;
* the `i`-th parameter of a function `F`: whether some declaration of `F`
  (or of the templated function of which `F` is a specialization) reachable
  from a point in the evaluation context, ignoring explicit instantiations,
  introduces a name for its `i`-th parameter and no such declaration
  introduces a different name;
* a variable or structured binding instantiated from a function parameter
  pack: `false`; otherwise a variable: `!has_template_arguments(r)`, and a
  structured binding: `true`;
* an enumerator, a non-static data member, a namespace or a namespace alias:
  `true`;
* a direct base class relationship: `has_identifier(type_of(r))`;
* a data member description: its name is not `⊥`;
* otherwise: `false`. -/
def Program.hasIdentifier (P : Program) (C : EvalContext) (r : Reflection) : Bool :=
  match r with
  | .base _ b => P.hasIdentifierOfType b.base
  | .type_ q => P.hasIdentifierOfType q
  | .dataMemberDescription d => d.N.isSome
  | .parameter fn i =>
      match Program.nthParameters (P.parameterDecls C fn) i with
      | [] => false
      | p :: ps => !p.fromPack && p.name.isSome && ps.all (fun q => !q.fromPack && q.name = p.name)
  | .paramVariable _ _ =>
      match P.representedEntity? r with
      | some (.variable v) => !v.fromParameterPack && !P.hasTemplateArguments r
      | some (.structuredBinding b) => !b
      | _ => false
  | .specialization _ _ =>
      match P.representedEntity? r with
      | some (.variable v) => !v.fromParameterPack && !P.hasTemplateArguments r
      | some (.structuredBinding b) => !b
      | _ => false
  | .entity id =>
      match P.entity? id with
      | some e =>
          match e.typedefNameForLinkage? with
          | some _ => true
          | none =>
              match e with
              | .class_ c => c.name.isSome
              | .enum_ en => en.name.isSome
              | .namespace _ _ s => s != .global && e.identifier?.isSome
              | .function f =>
                  e.identifier?.isSome && match f.kind with
                    | .constructor | .destructor | .conversion | .operator _ => false
                    | _ => true
              | .template n k _ _ => n.isSome && match k with
                | .constructor | .conversionFunction | .operatorFunction _ => false
                | _ => true
              | .variable v => !v.fromParameterPack && v.name.isSome
              | .structuredBinding b => !b
              | .enumerator _ _ _ | .dataMember _ | .typeAlias _ _ _ _ | .namespaceAlias _ _ _
              | .concept _ _ => true
      | none => false
  | _ => false

/-- [meta.reflection.names]/8: a direct base class relationship has an
identifier iff the type of the base class does. -/
theorem Program.hasIdentifier_base (P : Program) (C : EvalContext) (d : EntityId) (b : BaseSpec) :
    P.hasIdentifier C (.base d b) = match P.typeOf C (.base d b) with
      | some t => P.hasIdentifier C t
      | none => false := rfl

/-- [meta.reflection.names]/1,8: `has_identifier(r)` is `true` for a cv-unqualified
class type or enumeration type and `false` for other types. -/
theorem Program.hasIdentifier_type (P : Program) (C : EvalContext) (q : QualType) :
    P.hasIdentifier C (.type_ q) = P.hasIdentifierOfType q := by
  simp only [Program.hasIdentifier]

/-- [meta.reflection.names]/3: the identifier introduced by the declaration of
the entity represented by `r`: its typedef name for linkage purposes, if any;
the ud-suffix of a literal operator or literal operator template; otherwise
the identifier introduced by its declaration. -/
def Program.entityIdentifier (P : Program) (r : Reflection) : Option String :=
  match r with
  | .entity id =>
      match P.entity? id with
      | some e =>
          match e.typedefNameForLinkage? with
          | some n => some n
          | none =>
              match e with
              | .function f => match f.kind with
                | .literalOperator s => some s
                | _ => e.identifier?
              | .template _ (.literalOperator s) _ _ => some s
              | _ => e.identifier?
      | none => none
  | .specialization T args =>
      match P.instantiate T args >>= P.entity? with
      | some (.function f) => match f.kind with
        | .literalOperator s => some s
        | _ => none
      | _ => none
  | _ => none

/-- [meta.reflection.names]/3: the identifier that `identifier_of<E>` yields, as
a sequence of translation characters, before transcoding:

* an entity with a typedef name for linkage purposes: that name;
* a literal operator or literal operator template: its ud-suffix;
* the `i`-th parameter of a function: the name introduced for it by
  declarations ([meta.reflection.names]/4);
* otherwise an entity: the identifier introduced by its declaration;
* a type, or a direct base class relationship: the identifier of the class or
  enumeration type;
* a data member description: its name.

`none` if `has_identifier(r)` is `false`. -/
def Program.identifierChars (P : Program) (C : EvalContext) (r : Reflection) : Option String :=
  if P.hasIdentifier C r then
    match r with
    | .base _ b => match b.base.ty with
      | .class_ id | .enum id => P.entityIdentifier (.entity id)
      | _ => none
    | .type_ q => match q.ty with
      | .class_ id | .enum id => P.entityIdentifier (.entity id)
      | _ => none
    | .dataMemberDescription d => d.N
    | .parameter fn i => Program.parameterName (P.parameterDecls C fn) i
    | _ => P.entityIdentifier r
  else none

/-- [meta.reflection.names]/3: a direct base class relationship has the
identifier of the base class type. -/
theorem Program.identifierChars_base (P : Program) (C : EvalContext) (d : EntityId) (b : BaseSpec) :
    P.identifierChars C (.base d b) = P.identifierChars C (.type_ b.base) := by
  simp only [Program.identifierChars, Program.hasIdentifier_base, Program.typeOf,
    Program.hasIdentifier_type]

/-- [meta.reflection.names]/3: `identifier_of<E>(r)`: the identifier of the
entity represented by `r`, transcoded to `E` ([lex.charset]), if
`has_identifier(r)` and the identifier is representable in `E`; otherwise
throws `meta::exception` (`none`). -/
def Program.identifierOf (P : Program) (C : EvalContext) (E : Encoding) (r : Reflection) :
    Option (List Char) :=
  match P.identifierChars C r with
  | none => none
  | some s => E.toOrdinary s.toList

/-- [meta.reflection.names]/7: `identifier_of<E>(r)` throws `meta::exception` if
`r` does not represent an entity with an identifier. -/
theorem Program.identifierOf_none (P : Program) (C : EvalContext) (E : Encoding) (r : Reflection)
    (h : P.hasIdentifier C r = false) : P.identifierOf C E r = none := by
  simp [Program.identifierOf, Program.identifierChars, h]

/-- [meta.reflection.names]/3: `identifier_of<E>(r)` throws `meta::exception` if
the identifier is not representable in `E`. -/
theorem Program.identifierOf_notEncodable (P : Program) (C : EvalContext) (E : Encoding)
    (r : Reflection) (n : String) (h : P.identifierChars C r = some n)
    (hE : E.toOrdinary n.toList = none) : P.identifierOf C E r = none := by
  simp only [Program.identifierOf, h, hE]

/-- An identifier consisting of basic source characters is representable in
the ordinary literal encoding ([lex.charset]/1), so `identifier_of` yields it
unchanged. -/
theorem Program.identifierOf_ascii (P : Program) (C : EvalContext) (E : Encoding)
    (r : Reflection) (s : String)
    (hcs : s.toList.all (fun c => c.toNat < 128))
    (h : P.identifierChars C r = some s) :
    P.identifierOf C E r = some s.toList := by
  simp only [Program.identifierOf, h, E.asciiOrdinary _ hcs]

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for a value. -/
theorem Program.hasIdentifier_value (P : Program) (C : EvalContext) (ty : QualType) (v : Value) :
    P.hasIdentifier C (.value ty v) = false := rfl

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for an object. -/
theorem Program.hasIdentifier_object (P : Program) (C : EvalContext) (o : Object) :
    P.hasIdentifier C (.object o) = false := rfl

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for a template
parameter object. -/
theorem Program.hasIdentifier_paramVariable (P : Program) (C : EvalContext) (r : Reflection)
    (i : Nat) : P.hasIdentifier C (.paramVariable r i) = false := rfl

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for an annotation,
an unnamed bit-field and an implementation-specific reflection. -/
theorem Program.hasIdentifier_annotation (P : Program) (C : EvalContext) (r : Reflection) :
    P.hasIdentifier C (.annotation r) = false := rfl

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for an
implementation-specific reflection. -/
theorem Program.hasIdentifier_implSpecific (P : Program) (C : EvalContext) (i : Nat) :
    P.hasIdentifier C (.implSpecific i) = false := rfl

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for an unnamed bit-field. -/
theorem Program.hasIdentifier_unnamedBitField (P : Program) (C : EvalContext) (o : EntityId)
    (w : Nat) (t : QualType) : P.hasIdentifier C (.unnamedBitField o w t) = false := rfl

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for a data member
description without a name and `true` for one with a name. -/
theorem Program.hasIdentifier_dataMemberDescription (P : Program) (C : EvalContext)
    (d : DataMemberDesc) : P.hasIdentifier C (.dataMemberDescription d) = d.N.isSome := rfl

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for a parameter whose
declarations introduce no name, and `true` if they all introduce the same name. -/
theorem Program.hasIdentifier_parameter (P : Program) (C : EvalContext) (fn : Reflection)
    (i : Nat) (p : Parameter) (ps : List Parameter)
    (h : Program.nthParameters (P.parameterDecls C fn) i = p :: ps) :
    P.hasIdentifier C (.parameter fn i) =
      (!p.fromPack && p.name.isSome && ps.all (fun q => !q.fromPack && q.name = p.name)) := by
  simp only [Program.hasIdentifier, h]

/-- [meta.reflection.names]/1: `has_identifier(r)` is `false` for the global
namespace. -/
theorem Program.hasIdentifier_global (P : Program) (C : EvalContext) (l : Option Linkage)
    (h : P.entity? P.global = some (.namespace true l .global)) :
    P.hasIdentifier C (.entity P.global) = false := by
  simp only [Program.hasIdentifier, h]
  rfl

/-! ## Display strings and source locations -/

/-- [meta.reflection.names]/2,5: `display_string_of(r)` and `u8display_string_of(r)` are
implementation-defined ([meta.reflection.names]/2). It is recommended that the
result be a human-readable representation of `r` that is not `identifier_of(r)` where
that is not a valid identifier ([meta.reflection.names]/5). -/
def Program.displayStringOf (impl : MetaImpl) (r : Reflection) : StringView :=
  impl.displayStringOf r

/-- [meta.reflection.names]/2: `u8display_string_of(r)` yields `display_string_of(r)`
transcoded to UTF-8, if representable; otherwise the result is implementation-defined. -/
def Program.u8displayStringOf (impl : MetaImpl) (E : Encoding) (r : Reflection) : StringView :=
  { impl.displayStringOf r with
    elements := match E.toUtf8 (impl.displayStringOf r).elements with
      | some cs => cs
      | none => impl.displayStringOf r |>.elements }

/-- [meta.reflection.names]/6: `source_location_of(r)`.

* If `r` represents a value, a type other than a class or enumeration type,
  the global namespace, or a data member description, `source_location{}`.
* Otherwise an implementation-defined `source_location` value that is
  intended to represent the location of a declaration of the entity
  represented by `r` ([impl.defs]).

It is recommended that `source_location_of` return the location of the
declaration of the entity, if available. -/
def Program.sourceLocationOf (P : Program) (impl : MetaImpl) (r : Reflection) : SourceLocation :=
  match r with
  | .value _ _ | .object _ | .dataMemberDescription _ | .annotation _ | .implSpecific _ =>
      SourceLocation.none
  | .type_ (.mk _ (.class_ _)) | .type_ (.mk _ (.enum _)) | .base _ _ | .parameter _ _
  | .paramVariable _ _ | .unnamedBitField _ _ _ | .specialization _ _ => impl.sourceLocationOf r
  | .type_ _ => SourceLocation.none
  | .entity id =>
      match P.entity? id with
      | some (.namespace true _ .global) => SourceLocation.none
      | some _ => impl.sourceLocationOf r
      | none => SourceLocation.none

/-- [meta.reflection.names]/6: `source_location_of` of a value or an object is
`source_location{}`. -/
theorem Program.sourceLocationOf_value (P : Program) (impl : MetaImpl) (v : Value)
    (ty : QualType) : P.sourceLocationOf impl (.value ty v) = SourceLocation.none := rfl

/-- [meta.reflection.names]/6: `source_location_of` of the global namespace is
`source_location{}`. -/
theorem Program.sourceLocationOf_global (P : Program) (impl : MetaImpl) (l : Option Linkage)
    (s : Scope) (h : P.entity? P.global = some (.namespace true l s)) (hs : s = .global) :
    P.sourceLocationOf impl (.entity P.global) = SourceLocation.none := by
  simp only [Program.sourceLocationOf, h, hs]

/-- [meta.reflection.names]/6: `source_location_of` of a class type is
implementation-defined. -/
theorem Program.sourceLocationOf_class (P : Program) (impl : MetaImpl) (id : EntityId) :
    P.sourceLocationOf impl (.type_ (QualType.mk CV.none (CppType.class_ id))) =
      impl.sourceLocationOf (.type_ (QualType.mk CV.none (CppType.class_ id))) := rfl

/-- [meta.reflection.names]/2: for an ASCII display string, `u8display_string_of`
equals `display_string_of`. -/
theorem Program.u8displayStringOf_ascii (impl : MetaImpl) (E : Encoding) (r : Reflection)
    (h : (impl.displayStringOf r).elements.all (fun c => c.toNat < 128)) :
    Program.u8displayStringOf impl E r = impl.displayStringOf r := by
  simp only [Program.u8displayStringOf, E.asciiUtf8 _ h]

end CppStd.Meta.Part03

import CppStd.Core
import CppStd.Templates.Part03.Syntax

/-!
# A minimal name-lookup model ([basic.lookup], [basic.lookup.qual])

Scopes and declarations as flat data; lookup searches scopes in a given
order. Used to check the examples of [temp.res.general], [temp.local] and
[temp.dep.type].
-/

namespace CppStd.Templates.Part03

/-- Kinds of entity a name can denote, as far as this unit needs. -/
inductive EntityKind where
  /-- A variable or data member. -/
  | variable
  /-- A function or member function. -/
  | function
  /-- A class type (or injected-class-name used as a type-name). -/
  | classType
  /-- A typedef-name. -/
  | typedef
  /-- A class template (template-name). -/
  | classTemplate
  /-- A namespace alias. -/
  | namespaceAlias
  /-- A namespace. -/
  | namespace
  /-- A template parameter. -/
  | templateParam
  deriving Repr, DecidableEq, Inhabited

/-- A declared entity: it belongs to the scope named by `owner`. -/
structure Entity where
  /-- Name of the enclosing scope (`""` for the global scope). -/
  owner : Name
  name : Name
  kind : EntityKind
  deriving Repr, DecidableEq, Inhabited

/-- A scope with its entities. -/
structure Scope where
  name : Name
  entities : List Entity
  deriving Repr, DecidableEq, Inhabited

namespace Scope

/-- Look for a name in one scope. -/
def find? (s : Scope) (n : Name) : Option Entity :=
  s.entities.find? (·.name == n)

/-- A scope with a single entity. -/
def one (owner : Name) (n : Name) (k : EntityKind) : Scope :=
  { name := owner, entities := [{ owner := owner, name := n, kind := k }] }

end Scope

/-- Unqualified lookup: the first scope, in the given search order, that
contains the name ([basic.lookup.unqual]/1-2). -/
def unqualifiedLookup (scopes : List Scope) (n : Name) : Option Entity :=
  match scopes.find? (fun s => (s.find? n).isSome) with
  | some s => s.find? n
  | none => none

/-- Qualified lookup for `N₁::…::Nₖ::x`: the innermost scope `N₁::…::Nₖ`
(that name, anywhere in the list) is searched ([basic.lookup.qual]). -/
def qualifiedLookup (scopes : List Scope) (path : List Name) (n : Name) :
    Option Entity :=
  let ctx := path.foldl (fun acc p => if acc = "" then p else acc ++ "::" ++ p) ""
  match scopes.find? (·.name == ctx) with
  | some s => s.find? n
  | none => none

/-- The result of a lookup that may find declarations in several base
classes ([class.member.lookup]): an ambiguity when more than one distinct
entity is found. -/
inductive LookupResult where
  /-- Nothing found. -/
  | none
  /-- Exactly one entity found. -/
  | one (e : Entity)
  /-- Several distinct entities found. -/
  | ambiguous (found : List Entity)
  deriving Repr, Inhabited

/-- Collect every entity of that name in the given scopes. -/
def lookupAll (scopes : List Scope) (n : Name) : List Entity :=
  scopes.flatMap (·.entities.filter (·.name == n))

/-- Summarise a lookup over the scopes of a set (e.g., base classes). -/
def resultOf (found : List Entity) : LookupResult :=
  match found with
  | [] => .none
  | [e] => .one e
  | es => .ambiguous es

end CppStd.Templates.Part03

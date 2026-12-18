import CppStd.Basic.Part02.Qual

/-!
# [basic.lookup.elab]: elaborated type specifiers
-/

namespace CppStd.Basic.Part02

/-- The keyword introducing an `elaborated-type-specifier`. -/
inductive ElabKeyword where
  /-- `class`, `struct` or `union`. -/
  | classKey
  /-- `enum`. -/
  | enum
  deriving Repr, DecidableEq, Inhabited

/-- An `elaborated-type-specifier` as far as lookup is concerned. -/
structure ElaboratedTypeSpecifier where
  /-- The keyword. -/
  keyword : ElabKeyword := .classKey
  /-- The `identifier` following the keyword. -/
  identifier : Name := .ordinary ""
  /-- Whether the terminal name is a qualified name. -/
  qualified : Bool := false
  /-- Whether the `identifier` is followed by `::`. -/
  followedByScopeResolution : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [basic.lookup.elab]/1: if the class-key or `enum` keyword is followed by an
`identifier` that is not followed by `::`, lookup for the identifier is
type-only ([basic.lookup.general]/4). -/
def ElaboratedTypeSpecifier.lookupIsTypeOnly (e : ElaboratedTypeSpecifier) : Bool :=
  !e.followedByScopeResolution

/-- What an `elaborated-type-specifier` does with its name. -/
inductive ElabOutcome where
  /-- Lookup found the previously declared type; `ds` are the declarations found. -/
  | found (ds : List Nat)
  /-- The unqualified name was not found and the specifier introduces the type
  in the nearest enclosing namespace or block scope ([dcl.type.elab]). -/
  | introducesType
  /-- A qualified name that was not found: the specifier is ill-formed ([basic.lookup.elab]/2]). -/
  | illFormed
  deriving Repr, DecidableEq, Inhabited

/-- [basic.lookup.elab]/2: if the terminal name of an `elaborated-type-specifier`
is a qualified name, lookup for it is type-only; if it does not find a
previously declared `type-name`, the specifier is ill-formed. -/
def ElaboratedTypeSpecifier.outcome (e : ElaboratedTypeSpecifier) (found : List Decl) : ElabOutcome :=
  let types := applyRestriction (fun _ => true) true found
  if types.isEmpty then if e.qualified then .illFormed else .introducesType
  else .found (types.map (·.id))

/-! ### Checks -/

namespace ElabChecks

/-- `struct Data; struct Base; struct A {};` at namespace scope `0`, with nested `Base::Data`. -/
def prog : Program :=
  { scopes := [{ id := 0, kind := .namespace }, { id := 1, kind := .class_, parent := some 0, cls := some 1 }],
    units := [{ id := 0 }],
    decls := [Decl.mkSimple 1 0 (.ordinary "Data") .class_ 1, Decl.mkSimple 2 0 (.ordinary "Base") .class_ 2,
      Decl.mkSimple 3 0 (.ordinary "A") .class_ 3, Decl.mkSimple 4 1 (.ordinary "Data") .class_ 4,
      Decl.mkSimple 5 0 (.ordinary "a") .variable_ 5] }
def ctx : MemberContext := { tu := 0, point := 100 }
def search (s : Nat) (n : String) : List Decl := prog.qualifiedNamespaceLookup 0 100 s (.ordinary n)

-- `struct Node* Next;` inside `Node` refers to the injected-class-name: the lookup is type-only and finds it.
#guard (ElaboratedTypeSpecifier.outcome { identifier := .ordinary "Data" } (search 0 "Data")) == .found [1]
-- A variable of the same name does not satisfy an elaborated-type-specifier.
#guard (ElaboratedTypeSpecifier.outcome { identifier := .ordinary "a" } (search 0 "a")) == .introducesType
-- `friend struct ::Glob;`: `Glob` is not declared and a qualified type cannot be introduced.
#guard (ElaboratedTypeSpecifier.outcome { identifier := .ordinary "Glob", qualified := true } (search 0 "Glob")) ==
  .illFormed
-- `friend struct Glob;`: refers to the as-yet undeclared `Glob` at global scope.
#guard (ElaboratedTypeSpecifier.outcome { identifier := .ordinary "Glob" } (search 0 "Glob")) == .introducesType
-- `struct Base::Datum;`: `Datum` is undefined.
#guard (ElaboratedTypeSpecifier.outcome { identifier := .ordinary "Datum", qualified := true } (search 1 "Datum")) ==
  .illFormed
-- `struct Base::Data;` finds the nested `Data`.
#guard (ElaboratedTypeSpecifier.outcome { identifier := .ordinary "Data", qualified := true } (search 1 "Data")) ==
  .found [4]
-- `struct ::Data;` is ill-formed for a different reason ([dcl.type.elab]): it cannot introduce a type, but finds one.
#guard (ElaboratedTypeSpecifier.outcome { identifier := .ordinary "Data", qualified := true } (search 0 "Data")) ==
  .found [1]
-- [basic.lookup.elab]/1: the lookup is type-only unless the identifier is followed by `::`.
#guard ElaboratedTypeSpecifier.lookupIsTypeOnly { identifier := .ordinary "Data" }
#guard !ElaboratedTypeSpecifier.lookupIsTypeOnly { identifier := .ordinary "Data", followedByScopeResolution := true }

end ElabChecks

end CppStd.Basic.Part02

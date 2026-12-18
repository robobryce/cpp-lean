import CppStd.Ifndr.Part01.Model
import CppStd.Lex.Token

/-! # [ifndr.module]: Modules -/

namespace CppStd.Ifndr.Part01

/-! ## [module.unit.reserved.identifiers] -/

/-- Whether an identifier is reserved ([lex.token], [lex.name], [lex.key]/2):
a keyword, an alternative representation, an identifier with special
meaning (`module`, `import`, ...), or an identifier reserved by
[lex.name]/3. -/
def isReservedIdentifier (s : String) : Bool :=
  CppStd.Lex.keywords.contains s || CppStd.Lex.alternativeRepresentations.contains s ||
    CppStd.Lex.specialIdentifiers.contains s ||
    CppStd.Lex.isReservedAnyUse s || CppStd.Lex.isReservedGlobal s

/-- `std` followed by zero or more digits. -/
def isStdFollowedByDigits (s : String) : Bool :=
  s = "std" || (s.startsWith "std" && (s.drop 3).length > 0 && (s.drop 3).all CppStd.Lex.isDigit)

/-- [module.unit]/2, [ifndr.module]/1: a `module-name` whose first component
does not begin with an identifier `std` followed by digits, and no component
of which is a reserved identifier. -/
def validModuleName (parts : List String) : Bool :=
  !(parts[0]?.any isStdFollowedByDigits) && parts.all (fun p => !isReservedIdentifier p) && parts.length > 0

/-- A module declaration ([module.module], [module.import]). -/
structure ModuleDecl where
  /-- Components of the `module-name`. -/
  name : List String := []
  /-- `export module`. -/
  exported : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.module]/1 [module.unit.reserved.identifiers]: a module-declaration
specifies a module name beginning with `std` followed by digits, or
containing a reserved identifier. -/
def moduleNameViolation (decls : List ModuleDecl) : Bool :=
  decls.any fun d => !validModuleName d.name

/-- [module.unit.reserved.identifiers]: ill-formed, no diagnostic required. -/
def moduleNameRule (decls : List ModuleDecl) : Requirement := noDiagRule (moduleNameViolation decls)

/-- Example [ifndr.module]/2. -/
def moduleNameExample : List ModuleDecl :=
  [ { name := ["std"] }, { name := ["module"] }, { name := ["std0"] }, { exported := true, name := ["_Test"] },
    { exported := true, name := ["te__st"] } ]

#guard moduleNameViolation moduleNameExample = true
#guard moduleNameExample.map (fun d => validModuleName d.name) = [false, false, false, false, false]
#guard validModuleName ["stdx"] = true
#guard validModuleName ["M", "A"] = true
#guard validModuleName ["M", "std"] = true
#guard validModuleName [] = false
#guard isReservedIdentifier "module" = true
#guard isReservedIdentifier "and" = true
#guard isReservedIdentifier "import" = true

/-! ## [module.unit.named.module.no.partition] -/

/-- The primary module interface units of module `m` ([module.interface]/1). -/
def primaryInterfaceUnits (units : List ModuleUnit) (m : String) : List ModuleUnit :=
  units.filter fun u => u.module == some m && u.isInterface && u.partition.isNone

/-- [ifndr.module]/3 [module.unit.named.module.no.partition]: a named module
has more than one primary module interface unit. -/
def multiplePrimaryUnitsViolation (units : List ModuleUnit) : Bool :=
  (units.filterMap (·.module)).eraseDups.any fun m => (primaryInterfaceUnits units m).length > 1

/-- [module.unit.named.module.no.partition]: ill-formed, no diagnostic
required. -/
def multiplePrimaryUnitsRule (units : List ModuleUnit) : Requirement := noDiagRule (multiplePrimaryUnitsViolation units)

#guard multiplePrimaryUnitsViolation
    [ { module := some "A", isInterface := true }, { module := some "A", isInterface := true, partition := some "Internals" } ] = false
#guard multiplePrimaryUnitsViolation [ { module := some "A", isInterface := true } ] = false
#guard multiplePrimaryUnitsViolation
    [ { module := some "A", isInterface := true }, { module := some "A", isInterface := true } ] = true
#guard multiplePrimaryUnitsViolation
    [ { module := some "A", isInterface := true }, { module := some "A", isInterface := true, partition := some "P" }, { module := some "A" } ] = false

/-! ## [module.unit.conflicting.module.partitions] -/

/-- [ifndr.module]/4 [module.unit.conflicting.module.partitions]: more than
one module partition has the same module-partition (module and partition
name). -/
def conflictingPartitionsViolation (units : List ModuleUnit) : Bool :=
  ((units.filter fun u => u.partition.isSome).map fun u => (u.module, u.partition)).eraseDups.any fun p =>
    (units.filter fun u => (u.module, u.partition) == p).length > 1

/-- [module.unit.conflicting.module.partitions]: ill-formed, no diagnostic
required. -/
def conflictingPartitionsRule (units : List ModuleUnit) : Requirement :=
  noDiagRule (conflictingPartitionsViolation units)

/-- Example [ifndr.module]/5. -/
def conflictingPartitionsExample : List ModuleUnit :=
  [ { module := some "M", isInterface := true, partition := some "oops" },
    { module := some "M", isInterface := true, partition := some "oops" } ]

#guard conflictingPartitionsViolation conflictingPartitionsExample = true
#guard conflictingPartitionsViolation
    [ { module := some "M", isInterface := true, partition := some "oops" },
      { module := some "M", isInterface := true, partition := some "oops2" } ] = false

/-! ## [module.unit.unexported.module.partition] -/

/-- The partitions of module `m` directly or indirectly exported by the
primary module interface unit of `m` ([module.import]/...): the reflexive
closure of `exports` starting from the primary's exports. -/
def exportedPartitions (units : List ModuleUnit) (m : String) : List String :=
  let rec go (fuel : Nat) (todo : List String) (done : List String) : List String :=
    match fuel, todo with
    | 0, _ => done
    | _ + 1, [] => done
    | k + 1, p :: rest =>
      if done.contains p then go k rest done
      else
        let more := (units.find? fun u => u.module == some m && u.partition == some p).map (·.exports) |>.getD []
        go k (rest ++ more) (p :: done)
  go (units.length + 1) ((units.find? fun u => u.module == some m && u.isInterface && u.partition.isNone).map (·.exports) |>.getD []) []

/-- [ifndr.module]/6 [module.unit.unexported.module.partition]: a module
partition that is a module interface unit but is not directly or indirectly
exported by the primary module interface unit of its module. -/
def unexportedPartitionViolation (units : List ModuleUnit) : Bool :=
  units.any fun u =>
    u.module.isSome && u.isInterface && u.partition.isSome && !(exportedPartitions units u.module.get!).contains u.partition.get!

/-- [module.unit.unexported.module.partition]: ill-formed, no diagnostic
required. -/
def unexportedPartitionRule (units : List ModuleUnit) : Requirement :=
  noDiagRule (unexportedPartitionViolation units)

/-- Example [ifndr.module]/7: `:A` is directly exported, `:B` indirectly,
`:C` not at all. -/
def unexportedPartitionExample : List ModuleUnit :=
  [ { module := some "M", isInterface := true, exports := ["A"] },
    { module := some "M", isInterface := true, partition := some "A", exports := ["B"] },
    { module := some "M", isInterface := true, partition := some "B" },
    { module := some "M", isInterface := true, partition := some "C" } ]

#guard (exportedPartitions unexportedPartitionExample "M").length == 2 && (exportedPartitions unexportedPartitionExample "M").contains "B" = true
#guard unexportedPartitionViolation unexportedPartitionExample = true
#guard unexportedPartitionViolation (unexportedPartitionExample.take 3) = false
#guard unexportedPartitionViolation
    [ { module := some "M", isInterface := true, exports := ["A"] },
      { module := some "M", partition := some "C" } ] = false

/-! ## [module.private.frag.other.module.units] -/

/-- [ifndr.module]/8 [module.private.frag.other.module.units]: a module has
a unit with a private module fragment and another module unit of that
module. -/
def privateFragmentViolation (units : List ModuleUnit) : Bool :=
  units.zipIdx.any fun (u, i) =>
    u.module.isSome && u.privateStart.isSome &&
      units.zipIdx.any fun (v, j) => j ≠ i && v.module == u.module

/-- [module.private.frag.other.module.units]: ill-formed, no diagnostic
required. -/
def privateFragmentRule (units : List ModuleUnit) : Requirement := noDiagRule (privateFragmentViolation units)

/-- Example [ifndr.module]/9. -/
def privateFragmentExample : List ModuleUnit :=
  [ { module := some "M", isInterface := true, privateStart := some 5 },
    { module := some "M", isInterface := true, partition := some "A" } ]

#guard privateFragmentViolation privateFragmentExample = true
#guard privateFragmentViolation [privateFragmentExample[0]!] = false
#guard privateFragmentViolation
    [ { module := some "M", isInterface := true, privateStart := some 5 },
      { module := some "N", isInterface := true, partition := some "A" } ] = false

end CppStd.Ifndr.Part01

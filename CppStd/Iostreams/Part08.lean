import CppStd.Iostreams.Part08.Allocator
import CppStd.Iostreams.Part08.SyncBuf
import CppStd.Iostreams.Part08.SyncBufOps
import CppStd.Iostreams.Part08.Atomic
import CppStd.Iostreams.Part08.SyncBufAlloc
import CppStd.Iostreams.Part08.SyncBufLock
import CppStd.Iostreams.Part08.OSyncStream
import CppStd.Iostreams.Part08.Filesystem

/-!
# Unit `iostreams-08`: [syncstream] (Synchronized output streams) and the
front matter of [filesystems] (File systems)

Draft file `iostreams.tex`, lines 12542–13533. The subclauses and the helper
modules that formalize them:

| subclause | module |
|---|---|
| [syncstream.syn], [syncstream.syncbuf.overview], [syncstream.syncbuf.cons] | `CppStd.Iostreams.Part08.SyncBuf` |
| [syncstream.syncbuf.assign], [syncstream.syncbuf.virtuals], [syncstream.syncbuf.special] | `CppStd.Iostreams.Part08.SyncBufOps` |
| [syncstream.syncbuf.members]/1–2 (atomicity of `emit()`) | `CppStd.Iostreams.Part08.Atomic` |
| [syncstream.syncbuf.cons]/4 (allocation of the internal buffers with a copy of the allocator) | `CppStd.Iostreams.Part08.SyncBufAlloc` |
| [syncstream.syncbuf.members]/5 (the lock uniquely associated with the wrapped buffer) | `CppStd.Iostreams.Part08.SyncBufLock` |
| [syncstream.osyncstream.overview], [syncstream.osyncstream.cons], [syncstream.osyncstream.members] | `CppStd.Iostreams.Part08.OSyncStream` |
| [fs.general] … [fs.err.report] | `CppStd.Iostreams.Part08.Filesystem` |
| allocator requirements used by the library ([allocator.requirements.general]) | `CppStd.Iostreams.Part08.Allocator` |
-/

namespace CppStd.Iostreams.Part08

/-- The clauses of the unit: [syncstream] provides a mechanism to synchronize
execution agents writing to the same stream ([syncstream.syn]/1), and
[filesystems] describes operations on file systems and their components
([fs.general]/1). -/
inductive Clause where
  /-- [syncstream]: Synchronized output streams. -/
  | syncstream
  /-- [filesystems]: File systems. -/
  | filesystems
  deriving Repr, DecidableEq, Inhabited

/-- The header of each clause. -/
def Clause.header : Clause → String
  | .syncstream => "<syncstream>"
  | .filesystems => "<filesystem>"

/-- What each clause provides, in one sentence of the draft. -/
def Clause.provides : Clause → String
  | .syncstream => "a mechanism to synchronize execution agents writing to the same stream"
  | .filesystems => "operations on file systems and their components, such as paths, regular files, and directories"

/-- The class templates of [syncstream], with their member `sb`/base kinds. -/
def syncstreamClasses : List String := ["basic_syncbuf", "basic_osyncstream"]

/-- The convenience aliases of [syncstream.syn]. -/
def syncstreamAliases : List String := ["syncbuf", "wsyncbuf", "osyncstream", "wosyncstream"]

/- [syncstream.syn]: the header includes `<ostream>` ([ostream.syn]). -/
#guard ((Clause.header .syncstream) == "<syncstream>")
#guard ((Clause.header .filesystems) == "<filesystem>")
#guard ((syncstreamAliases.length) == 4)
#guard ((syncstreamClasses.length) == 2)

/-- The Lean model of each member of `basic_syncbuf` listed in its synopsis:
every synopsis entry has a specification in this unit. -/
def syncBufMemberModel : SyncBufMember → String
  | .defaultCtor => "defaultConstruct"
  | .ctorBuf => "constructDefaultAlloc"
  | .ctorBufAlloc => "construct"
  | .moveCtor => "moveConstruct"
  | .dtor => "destroy"
  | .moveAssign => "moveAssign"
  | .swap => "swap"
  | .emit => "emit"
  | .getWrapped => "SyncBufState.get_wrapped"
  | .getAllocator => "SyncBufState.get_allocator"
  | .setEmitOnSync => "SyncBufState.set_emit_on_sync"
  | .sync => "sync"

/-- The Lean model of each member of `basic_osyncstream` listed in its
synopsis. -/
def oSyncStreamMemberModel : OSyncStreamMember → String
  | .ctorBufAlloc => "oSyncConstruct"
  | .ctorBuf => "oSyncConstructDefaultAlloc"
  | .ctorOstreamAlloc => "oSyncConstructFromOstream"
  | .ctorOstream => "oSyncConstructFromOstreamDefaultAlloc"
  | .moveCtor => "oSyncMoveConstruct"
  | .dtor => "destroy (on sb)"
  | .moveAssign => "moveAssign (on sb), oSyncMoveConstruct"
  | .emit => "oSyncEmit"
  | .getWrapped => "OSyncStream.get_wrapped"
  | .rdbuf => "OSyncStream.rdbuf"

/- Every member of both synopses has a model. -/
#guard ((syncBufMembers.map syncBufMemberModel).all (fun s => s.length > 0))
#guard ((oSyncStreamMembers.map oSyncStreamMemberModel).all (fun s => s.length > 0))
#guard ((syncBufMembers.map syncBufMemberModel).eraseDups.length == syncBufMembers.length)

end CppStd.Iostreams.Part08

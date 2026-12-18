import CppStd.Iostreams.Part09.Generic
import CppStd.Iostreams.Part09.OS
import CppStd.Iostreams.Part09.Path
import CppStd.Iostreams.Part09.PathOps
import CppStd.Iostreams.Part09.PathMore
import CppStd.Iostreams.Part09.Enums
import CppStd.Iostreams.Part09.FileStatus
import CppStd.Iostreams.Part09.Cvt
import CppStd.Iostreams.Part09.Req
import CppStd.Iostreams.Part09.Obs
import CppStd.Iostreams.Part09.Gen

/-!
# Unit `iostreams-09`: class `path`, `filesystem_error`, the enumerations and `file_status`

Draft file `iostreams.tex`, lines 13534–16017: the part of [filesystems]
that defines class `path` ([fs.class.path.general] … [fs.path.hash]), class
`filesystem_error`, the enumerations `path::format`, `file_type`,
`copy_options`, `perms`, `perm_options` and `directory_options`, and class
`file_status`. The subclauses and the helper modules that formalize them:

| subclause | module |
|---|---|
| [fs.class.path.general]/1-3 (synopsis, members), [fs.path.generic] (generic pathname format) | `CppStd.Iostreams.Part09.Generic` |
| [fs.path.fmt.cvt], [fs.path.type.cvt] (POSIX and Windows operating system models) | `CppStd.Iostreams.Part09.OS` |
| [fs.path.construct], [fs.path.assign], [fs.path.append], [fs.path.concat], [fs.path.modifiers], [fs.path.native.obs], [fs.path.generic.obs], [fs.path.compare], [fs.path.decompose], [fs.path.query], [fs.enum.path.format] | `CppStd.Iostreams.Part09.Path` |
| [fs.path.generic]/8 (normal form), [fs.path.gen], [fs.path.itr], [fs.path.io], [fs.path.nonmember], [fs.path.fmtr], [fs.path.hash] | `CppStd.Iostreams.Part09.PathOps` |
| [fs.class.path.general]/4, [fs.path.fmt.cvt]/5, /7-8, [fs.path.type.cvt]/2, [fs.path.req], [fs.path.assign], [fs.path.native.obs], [fs.path.generic.obs]/4, /6, worked examples of [fs.path.append], [fs.path.modifiers], [fs.path.query], iterator laws | `CppStd.Iostreams.Part09.PathMore` |
| [fs.path.fmt.cvt]/1, /3, /4, /6, /8 (Windows `G(N(g)) = g`, no-conversion and disambiguation remarks, store model, unspecified conversions), [fs.path.type.cvt]/3 | `CppStd.Iostreams.Part09.Cvt` |
| [fs.path.req]/2-3 (source requirements and conversion), object identity of move construction and assignment ([fs.path.construct]/2-3, [fs.path.assign]/3, /5), locale constructor ([fs.path.construct]/6), constant-time `swap` ([fs.path.modifiers]/15) | `CppStd.Iostreams.Part09.Req` |
| allocator-based `string()`/`generic_string()` ([fs.path.native.obs]/5-7, [fs.path.generic.obs]/3-7), `stem() + extension()` ([fs.path.decompose]/13) | `CppStd.Iostreams.Part09.Obs` |
| Windows forms of the modifier and generation examples, path equality versus equivalence ([fs.path.nonmember]/4, [fs.path.gen]/6, /9), iterator invalidation ([fs.path.itr]/3) | `CppStd.Iostreams.Part09.Gen` |
| [fs.class.filesystem.error.general], [fs.filesystem_error.members], [fs.class.file.status.general], [fs.file.status.cons], [fs.file.status.obs], [fs.file.status.mods] | `CppStd.Iostreams.Part09.FileStatus` |

## Model

A `path` object is modelled by its generic format pathname, a `GenPath`
(root-name, root-directory, filenames and a trailing directory-separator);
the native format pathname is derived from it by the operating system
conversion `N` (`PathOS.native_of`), and a character sequence is turned
into a path by the generic grammar (`PathOS.parse`), see [fs.path.fmt.cvt].
Two operating system models are provided, POSIX and Windows.

-/

namespace CppStd.Iostreams.Part09

/-- The clauses of the unit: [filesystems] describes operations on file
systems and their components ([fs.general]/1). -/
inductive Clause where
  /-- [filesystems]: File systems. -/
  | filesystems
  deriving Repr, DecidableEq, Inhabited

/-- The header of the clause. -/
def Clause.header : Clause → String
  | .filesystems => "<filesystem>"

/-- What the clause provides, in one sentence of the draft. -/
def Clause.provides : Clause → String
  | .filesystems => "operations on file systems and their components, such as paths, regular files, and directories"

/-- The members of class `path` listed in its synopsis
([fs.class.path.general]/1). Constructors and assignment from a character
sequence share the `Source`/`InputIterator` forms; the observers with
encoding conversions are grouped. -/
inductive PathMember where
  /-- `path()`, copy and move constructors. -/
  | defaultCtor
  /-- `path(const Source& source, format fmt = auto_format)` and the iterator range form. -/
  | ctorSource
  /-- Constructors with a `locale` argument. -/
  | ctorLocale
  /-- `~path()`. -/
  | dtor
  /-- `operator=` and `assign` from a path or a character sequence. -/
  | assign
  /-- `operator/=` and `append`. -/
  | append
  /-- `operator+=` and `concat`. -/
  | concat
  /-- `clear()`. -/
  | clear
  /-- `make_preferred()`. -/
  | makePreferred
  /-- `remove_filename()`. -/
  | removeFilename
  /-- `replace_filename(const path&)`. -/
  | replaceFilename
  /-- `replace_extension(const path& = path())`. -/
  | replaceExtension
  /-- `swap(path&)`. -/
  | swap
  /-- `operator==`, `operator<=>`. -/
  | compareOps
  /-- `operator/(const path&, const path&)`. -/
  | operatorDiv
  /-- `native()`, `c_str()`, `operator string_type()`. -/
  | nativeObservers
  /-- `string<EcharT>()`, `display_string()`, `native_encoded_string()`, `wstring()`, `u8string()`, … -/
  | nativeConversions
  /-- `generic_string()` and its converted forms. -/
  | genericObservers
  /-- `compare`. -/
  | compare
  /-- `root_name()` … `extension()`. -/
  | decomposition
  /-- `empty()` … `is_relative()`. -/
  | query
  /-- `lexically_normal()`, `lexically_relative()`, `lexically_proximate()`. -/
  | generation
  /-- `class iterator`, `begin()`, `end()`. -/
  | iterators
  /-- `operator<<`, `operator>>`. -/
  | streamOps
  deriving Repr, DecidableEq, Inhabited

/-- The Lean declaration(s) modelling each synopsis member of `path`. -/
def pathMemberModel : PathMember → String
  | .defaultCtor => "PathOS.default, default_isEmpty, default_Wf"
  | .ctorSource => "PathOS.ofFormat, matchesGeneric, PathOS.detectedFormat"
  | .ctorLocale => "PathOS.ofFormat (the locale argument selects no conversion in this model)"
  | .dtor => "PathOS.default (no resources are owned by the model)"
  | .assign => "PathOS.ofFormat"
  | .append => "GenPath.appendG, GenPath.appendSource, GenPath.appendG_Wf"
  | .concat => "GenPath.concatG, GenPath.concatChar"
  | .clear => "GenPath.clear"
  | .makePreferred => "GenPath.makePreferred, GenPath.makePreferredNative"
  | .removeFilename => "GenPath.removeFilename"
  | .replaceFilename => "GenPath.replaceFilename"
  | .replaceExtension => "GenPath.replaceExtension"
  | .swap => "GenPath.swap"
  | .compareOps => "PathOS.pathEq, PathOS.pathCmp"
  | .operatorDiv => "GenPath.appendG"
  | .nativeObservers => "GenPath.native"
  | .nativeConversions => "GenPath.EncodingConv, GenPath.displayString"
  | .genericObservers => "GenPath.genericString"
  | .compare => "GenPath.compareG, GenPath.compareSource"
  | .decomposition => "GenPath.rootNamePath, GenPath.rootDirectoryPath, GenPath.rootPath, GenPath.relativePath, GenPath.parentPath, GenPath.filenamePath, GenPath.stemPath, GenPath.extensionPath"
  | .query => "GenPath.isEmpty, GenPath.hasRootName, GenPath.hasRootDirectory, GenPath.hasRootPath, GenPath.hasRelativePath, GenPath.hasParentPath, GenPath.hasFilename, GenPath.hasStem, GenPath.hasExtension, GenPath.isAbsolute, GenPath.isRelative"
  | .generation => "GenPath.lexicallyNormal, PathOS.lexicallyRelative, PathOS.lexicallyProximate"
  | .iterators => "GenPath.Iterator, GenPath.Iterator.begin, GenPath.Iterator.end"
  | .streamOps => "PathOS.insertPath, PathOS.extractPath"

/-- Every synopsis member of `path` has a model. -/
def pathMembers : List PathMember :=
  [.defaultCtor, .ctorSource, .ctorLocale, .dtor, .assign, .append, .concat, .clear, .makePreferred,
    .removeFilename, .replaceFilename, .replaceExtension, .swap, .compareOps, .operatorDiv,
    .nativeObservers, .nativeConversions, .genericObservers, .compare, .decomposition, .query,
    .generation, .iterators, .streamOps]

#guard (pathMembers.map pathMemberModel).all (fun s => s.length > 0)

/-- The enumerations of [fs.enum]. -/
def filesystemEnums : List String :=
  ["path::format", "file_type", "copy_options", "perms", "perm_options", "directory_options"]

#guard (filesystemEnums.length == 6)

/-- The classes other than `path` defined by this part of [filesystems]. -/
def filesystemClasses : List String := ["filesystem_error", "file_status"]

#guard (filesystemClasses.length == 2)

end CppStd.Iostreams.Part09

import CppStd.Core

/-!
# Paths: a minimal local model of `std::filesystem::path`

The operation functions of [fs.op.funcs] take and return `path` objects and
are specified through the lexical operations of [fs.path.nonmember]
(`operator/=`, `lexically_normal`, `lexically_relative`,
`lexically_proximate`) and the generic pathname format of [fs.path.generic].
Class `path` is owned by [fs.class.path] (another unit), so this file gives
only what this unit needs, in the namespace of this unit.

A pathname in the generic format ([fs.path.generic]/1) is modelled
structurally: an optional root-name, an optional root-directory and the
sequence of filenames of the relative-path. A trailing empty filename
represents a trailing directory-separator (`"foo/"` has `["foo", ""]`), as in
the iteration defined by [fs.path.itr].
-/

namespace CppStd.Iostreams.Part11

/-- A generic-format pathname ([fs.path.generic]/1). -/
structure Path where
  /-- The root-name, if any (operating system dependent). -/
  rootName : Option String := none
  /-- Whether there is a root-directory. -/
  rootDirectory : Bool := false
  /-- The filenames of the relative-path; an empty string is a trailing
  directory-separator. -/
  entries : List String := []
  deriving Repr, DecidableEq, Inhabited

namespace Path

/-- The empty path `path()`. -/
def nil : Path := {}

/-- The path `"."`. -/
def dot : Path := { entries := ["."] }

/-- Root directory alone, `"/"`. -/
def root : Path := { rootDirectory := true }

/-- `has_root_name()`. -/
def hasRootName (p : Path) : Bool := p.rootName.isSome
/-- `has_root_directory()`. -/
def hasRootDirectory (p : Path) : Bool := p.rootDirectory
/-- `has_root_path()`. -/
def hasRootPath (p : Path) : Bool := p.hasRootName || p.rootDirectory
/-- `has_relative_path()`. -/
def hasRelativePath (p : Path) : Bool := p.entries != []

/-- The last filename, `none` if there is none (the path is empty, `"/"`, or
ends in a directory-separator). -/
def filename? (p : Path) : Option String :=
  match p.entries.getLast? with
  | some "" => none
  | x => x

/-- `has_filename()`. -/
def hasFilename (p : Path) : Bool := (p.filename?).isSome

/-- `filename()` as a string; empty if there is none. -/
def filename (p : Path) : String := (p.filename?).getD ""

/-- `is_empty()`. -/
def isEmpty (p : Path) : Bool := !p.hasRootPath && p.entries = []

/-- The elements yielded by iteration ([fs.path.itr]): the root-directory
(`"/"`) if any, then each filename. Root-names are not yielded as separate
elements in this model. -/
def elements (p : Path) : List String :=
  (if p.rootDirectory then ["/"] else []) ++ p.entries

/-- Interior and trailing separators cleaned from a split of a string on `/`:
interior empty components are dropped, a trailing empty component is kept as a
trailing directory-separator. -/
def cleanParts : List String → List String
  | l =>
    let l' := l.dropWhile (· = "")
    if l' = [] then [] else
    (l'.take (l'.length - 1)).filter (· ≠ "") ++ [l'.getLast!]

/-- Parse a pathname in the POSIX generic format: `/` is both the
preferred-separator and the root-directory; there are no root-names. -/
def ofString (s : String) : Path :=
  let parts := s.splitOn "/"
  if "/".isPrefixOf s then
    { rootDirectory := true, entries := cleanParts parts.tail }
  else
    { entries := cleanParts parts }

/-- Render in the POSIX generic format (inverse of `ofString` for paths
without a root-name). -/
def toString (p : Path) : String :=
  (p.rootName.getD "") ++ (if p.rootDirectory then "/" else "") ++ String.intercalate "/" p.entries

/-- Every filename is non-empty except possibly a trailing one. -/
def wellFormed (p : Path) : Bool :=
  !(p.entries.take (p.entries.length - 1)).contains ""

/-- Remove a trailing directory-separator, if any. -/
def dropTrailingSep (p : Path) : Path :=
  if p.entries.getLast? = some "" then { p with entries := p.entries.dropLast } else p

/-- Append entries `es` after `base`, collapsing a trailing separator of
`base` when `es` is non-empty. -/
def joinEntries (base es : List String) : List String :=
  if base.getLast? = some "" && es != [] then base.dropLast ++ es else base ++ es

/-- The paths consisting of the leading filenames of `p`: `e₁`, `e₁/e₂`, …,
`e₁/…/eₙ`, without a root-directory or root-name. -/
def prefixes (p : Path) : List Path :=
  let rec go (acc : List String) : List String → List (List String)
    | [] => []
    | e :: rest => (acc ++ [e]) :: go (acc ++ [e]) rest
  (go [] p.entries).map fun es => { entries := es }

/-- The path consisting of the first `n` filenames of `p`. -/
def take (p : Path) (n : Nat) : Path := { p with entries := p.entries.take n }

/-- The path consisting of the filenames of `p` after the first `n`. -/
def drop (p : Path) (n : Nat) : Path := { rootName := none, rootDirectory := false, entries := p.entries.drop n }

end Path

/-! ## Operating system dependent pathname semantics -/

/-- The operating-system-dependent parts of pathname semantics
([fs.conform.os], [fs.path.generic]/3: the elements that determine whether a
path is absolute are operating system dependent). -/
structure PathOS where
  /-- Whether a root-directory without a root-name (e.g. `\foo`) makes a path
  absolute: true on POSIX (there are no root-names), false on Windows. -/
  bareRootDirIsAbsolute : Bool
  /-- Whether a filename can be interpreted as a root-name (the fourth
  case of `lexically_relative`, [fs.path.nonmember]); false on POSIX. -/
  canBeRootName : String → Bool := fun _ => false

/-- POSIX semantics. -/
def PathOS.posix : PathOS := { bareRootDirIsAbsolute := true }

/-- Windows-like semantics: a root-directory without a root-name is not
absolute, and `X:` is a root-name. -/
def PathOS.windows : PathOS :=
  { bareRootDirIsAbsolute := false, canBeRootName := fun s => (s.drop 1).startsWith ":" }

namespace PathOS

/-- `is_absolute()` ([fs.path.generic]/4: unambiguously identifies a location
without reference to an additional starting location). -/
def isAbsolute (os : PathOS) (p : Path) : Bool :=
  p.rootDirectory && (p.rootName.isSome || os.bareRootDirIsAbsolute)

/-- `is_relative()`. -/
def isRelative (os : PathOS) (p : Path) : Bool := !os.isAbsolute p

/-- `operator/=` ([fs.path.nonmember], `path::operator/=`): if `p` is absolute,
or has a different root-name, the result is `p`; otherwise a
preferred-separator is appended if needed and `p`'s pathname is appended
without its root-name. -/
def append (os : PathOS) (p q : Path) : Path :=
  if os.isAbsolute q || (q.hasRootName && q.rootName != p.rootName) then q
  else if q.hasRootDirectory then ⟨p.rootName, true, q.entries⟩
  else
    let sep : List String :=
      if (!p.hasRootDirectory && os.isAbsolute p) || p.hasFilename then [""] else []
    ⟨p.rootName, p.rootDirectory, Path.joinEntries (p.entries ++ sep) q.entries⟩

/-- `operator/` ([fs.path.nonmember]). -/
def appendPath (os : PathOS) (p : Path) (q : Path) : Path := os.append p q

/-- Append one element as `lexically_relative` does ([fs.path.nonmember]):
a root-directory element replaces the whole path by the root-directory of
the same root-name, any other element is appended by `operator/=`. -/
def appendElement (os : PathOS) (p : Path) (s : String) : Path :=
  if s = "/" then ⟨p.rootName, true, []⟩ else os.append p { entries := [s] }

/-- The number of filename elements of `b` that are not dot, dot-dot or
empty, minus the number that are dot-dot ([fs.path.nonmember],
`lexically_relative`). -/
def countToParent : List String → Int
  | [] => 0
  | s :: rest =>
    if s = ".." then countToParent rest - 1
    else if s = "." || s = "" then countToParent rest
    else countToParent rest + 1

/-- The longest common prefix of two element lists and their remainders. -/
def mismatch (a b : List String) : List String × List String :=
  match a, b with
  | x :: a', y :: b' => if x = y then mismatch a' b' else (a, b)
  | _, _ => (a, b)

/-- `lexically_relative(base)` ([fs.path.nonmember]/4–7): `*this` made
relative to `base`, lexically; `path()` if that is impossible. -/
def lexicallyRelative (os : PathOS) (p base : Path) : Path :=
  if p.rootName != base.rootName || os.isAbsolute p != os.isAbsolute base
      || (!p.hasRootDirectory && base.hasRootDirectory)
      || p.entries.any os.canBeRootName || base.entries.any os.canBeRootName then Path.nil
  else
    let (a, b) := mismatch p.elements base.elements
    if a = [] && b = [] then Path.dot
    else
      let n := countToParent b
      if n < 0 then Path.nil
      else if n = 0 && (a = [] || a.head? = some "") then Path.dot
      else
        let ups : Path := (List.replicate n.toNat "..").foldl (fun q _ => os.appendElement q "..") Path.nil
        a.foldl os.appendElement ups

/-- `lexically_proximate(base)` ([fs.path.nonmember]/9): the result of
`lexically_relative(base)` if it is not empty, otherwise `*this`. -/
def lexicallyProximate (os : PathOS) (p base : Path) : Path :=
  let r := os.lexicallyRelative p base
  if r != Path.nil then r else p

end PathOS

/-! ## Normal form ([fs.path.generic]/6) -/

/-- One pass of normalization steps 4, 5 and 7 over the filenames: dot is
removed; a dot-dot removes a preceding non-dot-dot filename together with
the directory-separator following it, the separator preceding the pair
remaining as a trailing directory-separator if anything precedes it. The
output list is in order. -/
def normGo (acc : List String) (trailing : Bool) : List String → List String × Bool
  | [] => (acc.reverse, trailing)
  | "." :: rest => normGo acc trailing rest
  | "" :: rest => if rest = [] then normGo acc true rest else normGo acc trailing rest
  | ".." :: rest =>
      match acc with
      | x :: acc' => if x != ".." then normGo acc' (acc' != []) rest else normGo (".." :: acc) trailing rest
      | [] => normGo [".."] trailing rest
  | s :: rest => normGo (s :: acc) trailing rest

/-- `lexically_normal()` ([fs.path.nonmember]/1): the normal form of the
generic format pathname, by steps 1–8 of [fs.path.generic]/6. Slashes in a
root-name (step 2) and separator characters (step 3) have no separate
representation in this model. -/
def Path.lexicallyNormal (p : Path) : Path :=
  if p.entries = [] && !p.rootDirectory then p
  else
    let (es, tr) := normGo [] false p.entries
    let es1 := if p.rootDirectory then es.filter (· ≠ "..") else es
    let tr1 := tr && es1.getLast? != some ".."
    let es2 := if tr1 then es1 ++ [""] else es1
    if es2 = [] && !p.rootDirectory then { rootName := p.rootName, entries := ["."] }
    else ⟨p.rootName, p.rootDirectory, es2⟩

/-- A path is in normal form ([fs.path.generic]/6) if normalization leaves it
unchanged. -/
def Path.isNormal (p : Path) : Bool := p.lexicallyNormal = p

/-! ### Examples of [fs.path.nonmember] -/

-- operator/= on POSIX
#guard PathOS.posix.append (Path.ofString "foo") (Path.ofString "") == Path.ofString "foo/"
#guard PathOS.posix.append (Path.ofString "foo") (Path.ofString "/bar") == Path.ofString "/bar"
#guard PathOS.posix.append (Path.ofString "/") (Path.ofString "foo") == Path.ofString "/foo"
#guard PathOS.posix.append (Path.ofString "foo/") (Path.ofString "") == Path.ofString "foo/"
#guard PathOS.posix.append Path.nil (Path.ofString "foo") == Path.ofString "foo"
#guard PathOS.posix.append Path.root (Path.ofString "") == Path.root
-- operator/= on Windows (the preferred separator is rendered as `/` here)
#guard PathOS.windows.append (Path.ofString "foo") (Path.ofString "") == Path.ofString "foo/"
#guard PathOS.windows.append { rootName := some "c:" } (Path.ofString "") == { rootName := some "c:" }
#guard PathOS.windows.append (Path.ofString "foo") (Path.ofString "/bar") == Path.ofString "/bar"
#guard PathOS.windows.append { rootName := some "c:", entries := ["foo"] } (Path.ofString "/bar") ==
  { rootName := some "c:", rootDirectory := true, entries := ["bar"] }
#guard PathOS.windows.append { rootName := some "c:", entries := ["foo"] } { rootName := some "c:", entries := ["bar"] } ==
  { rootName := some "c:", entries := ["foo", "bar"] }
#guard PathOS.windows.isAbsolute (Path.ofString "/a") == false
#guard PathOS.posix.isAbsolute (Path.ofString "/a") == true

-- lexically_normal
#guard (Path.ofString "foo/./bar/..").lexicallyNormal == Path.ofString "foo/"
#guard (Path.ofString "foo/.///bar/../").lexicallyNormal == Path.ofString "foo/"
#guard Path.nil.lexicallyNormal == Path.nil
#guard (Path.ofString "foo/..").lexicallyNormal == Path.dot
#guard (Path.ofString "/a/../b/./c").lexicallyNormal == Path.ofString "/b/c"
#guard (Path.ofString "a/b/../..").lexicallyNormal == Path.dot
#guard (Path.ofString "../a/..").lexicallyNormal == Path.ofString ".."

-- lexically_relative
#guard PathOS.posix.lexicallyRelative (Path.ofString "/a/d") (Path.ofString "/a/b/c") == Path.ofString "../../d"
#guard PathOS.posix.lexicallyRelative (Path.ofString "/a/b/c") (Path.ofString "/a/d") == Path.ofString "../b/c"
#guard PathOS.posix.lexicallyRelative (Path.ofString "a/b/c") (Path.ofString "a") == Path.ofString "b/c"
#guard PathOS.posix.lexicallyRelative (Path.ofString "a/b/c") (Path.ofString "a/b/c/x/y") == Path.ofString "../.."
#guard PathOS.posix.lexicallyRelative (Path.ofString "a/b/c") (Path.ofString "a/b/c") == Path.dot
#guard PathOS.posix.lexicallyRelative (Path.ofString "a/b") (Path.ofString "c/d") == Path.ofString "../../a/b"
#guard PathOS.posix.lexicallyRelative (Path.ofString "a/b") (Path.ofString "/a/b") == Path.nil
#guard PathOS.windows.lexicallyRelative { rootName := some "c:", entries := ["a"] } { rootName := some "d:", entries := ["a"] } == Path.nil

-- lexically_proximate
#guard PathOS.posix.lexicallyProximate (Path.ofString "a") (Path.ofString "a") == Path.dot
#guard PathOS.posix.lexicallyProximate (Path.ofString "/a") (Path.ofString "b") == Path.ofString "/a"

-- parsing and printing round-trip for the POSIX generic format
#guard (Path.ofString "a/b/c").toString == "a/b/c"
#guard (Path.ofString "/a/b/").toString == "/a/b/"
#guard (Path.ofString "a//b").toString == "a/b"
#guard (Path.ofString "").toString == ""
#guard (Path.ofString "/").toString == "/"

end CppStd.Iostreams.Part11

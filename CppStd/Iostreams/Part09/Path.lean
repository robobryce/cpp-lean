import CppStd.Iostreams.Part09.Generic
import CppStd.Iostreams.Part09.OS

/-!
# [fs.path.member]: the members of class `path`

A `path` object stores a native format pathname and acts as if it also
stored a generic format pathname ([fs.path.fmt.cvt]/5). The model takes the
generic format pathname, a `GenPath`, as the state of the object; the native
format pathname is derived from it by the implementation's conversion `N`
(`PathOS.native_of`). Operations that the draft specifies on the native
pathname (`operator+=`, `make_preferred`) are modelled by converting the
modified native pathname back with `G`; when the modified native pathname is
not in the image of `N`, the generic value is "otherwise unspecified"
([fs.path.fmt.cvt]/8) and the model chooses `G` of it.

Well-formedness (`GenPath.Wf`) is an invariant of every path constructed from
a character sequence; the theorems below state it where it holds.
-/

namespace CppStd.Iostreams.Part09

/-! ## Formats and construction, [fs.enum.path.format], [fs.path.cvt], [fs.path.construct] -/

/-- `path::format`: constants identifying the format of a character
sequence ([fs.enum.path.format]). -/
inductive PathFormat where
  /-- `native_format`: the native pathname format. -/
  | native_format
  /-- `generic_format`: the generic pathname format. -/
  | generic_format
  /-- `auto_format`: the implementation determines the format, possibly by
  inspecting the character sequence. -/
  | auto_format
  deriving Repr, DecidableEq, Inhabited

/-- The interpretation of `auto_format` for the operating systems of this
model ([fs.path.fmt.cvt]/2): a detected-format argument is in the generic
format if and only if it matches the generic format and is not acceptable to
the operating system as a native path. -/
def PathOS.detectedFormat (os : PathOS) (s : List Char) : PathFormat :=
  if os.isNative s = true then .native_format else .generic_format

/-- A sequence matches the generic format if parsing it yields a well-formed
generic path. -/
def matchesGeneric (os : PathOS) (s : List Char) : Prop := (os.parse s).Wf os

/-- The generic representation of a path constructed from a character
sequence with a given format ([fs.path.construct]/4, [fs.path.assign]/4). -/
def PathOS.ofFormat (os : PathOS) (s : List Char) (fmt : PathFormat) : GenPath :=
  match fmt with
  | .native_format => os.generic_of s
  | .generic_format => os.parse s
  | .auto_format =>
      match os.detectedFormat s with
      | .native_format => os.generic_of s
      | .generic_format => os.parse s
      | .auto_format => os.generic_of s

/-- `path()`, `path(const path&)`, `path(path&&)` ([fs.path.construct]/1-2):
the default constructor yields the empty path; copy and move construct a path
with the same pathname. -/
def PathOS.default : GenPath := ⟨[], false, [], false⟩

/-- The empty path has an empty pathname ([fs.path.construct]/1). -/
theorem default_isEmpty : (PathOS.default : GenPath).isEmpty = true := rfl

/-- The default path is well-formed. -/
theorem default_Wf (os : PathOS) : (PathOS.default : GenPath).Wf os := by
  refine ⟨fun _ hp => (List.not_mem_nil hp).elim, fun _ => rfl, fun h => ?_⟩
  exact absurd rfl h

/-! ## Decomposition, [fs.path.decompose] -/

namespace GenPath

/-- `root_name()` ([fs.path.decompose]/1). -/
def rootNamePath (g : GenPath) : GenPath :=
  if g.rootName = [] then PathOS.default else ⟨g.rootName, false, [], false⟩

/-- `root_directory()` ([fs.path.decompose]/2). -/
def rootDirectoryPath (g : GenPath) : GenPath :=
  if g.rootDir then ⟨[], true, [], false⟩ else PathOS.default

/-- `root_path()` ([fs.path.decompose]/3): `root_name() / root_directory()`. -/
def rootPath (g : GenPath) : GenPath := ⟨g.rootName, g.rootDir, [], false⟩

/-- `relative_path()` ([fs.path.decompose]/4): the path beginning with the
first filename after the root path, or `path()` if empty. -/
def relativePath (g : GenPath) : GenPath :=
  if g.isEmpty then PathOS.default else ⟨[], false, g.names, g.trailing⟩

/-- `parent_path()` ([fs.path.decompose]/5): `*this` if it has no relative
path, otherwise the longest prefix producing one fewer element in iteration. -/
def parentPath (g : GenPath) : GenPath :=
  if g.relElems = [] then g
  else if g.trailing then ⟨g.rootName, g.rootDir, g.names, false⟩
  else ⟨g.rootName, g.rootDir, g.names.dropLast, !g.names.dropLast.isEmpty⟩

/-- The last element of the iteration, `*--end()` ([fs.path.decompose]/6). -/
def lastElem (g : GenPath) : List Char := (g.relElems.getLast?).getD []

/-- The path consisting of a single iteration element (used for appending
elements in `lexically_relative` and for `filename()`); the element `/` is
the root-directory and the empty element is the empty path. -/
def ofElem (e : List Char) : GenPath :=
  if e = ['/'] then ⟨[], true, [], false⟩
  else if e = [] then PathOS.default
  else ⟨[], false, [e], false⟩

/-- `filename()` ([fs.path.decompose]/6): `relative_path().empty() ? path() : *--end()`. -/
def filenamePath (g : GenPath) : GenPath :=
  if g.relElems = [] then PathOS.default else ofElem (g.relElems.getLast?.getD [])

/-- The index of the last period of a filename. -/
def lastPeriodIdx (n : List Char) : Option Nat :=
  ((n.zipIdx).filter (fun p => p.1 == '.')).getLast? |>.map Prod.snd

/-- The `stem()` of a filename ([fs.path.decompose]/7): `f` if it contains
no periods other than a leading period or consists solely of one or two
periods; otherwise the prefix of `f` ending before its last period. -/
def stemStr (n : List Char) : List Char :=
  if n = GenPath.dot ∨ n = GenPath.dotDot then n
  else match lastPeriodIdx n with
    | none => n
    | some 0 => n
    | some i => n.take i

/-- The `extension()` of a filename ([fs.path.decompose]/8): the suffix of
`filename()` not included in `stem()`. -/
def extensionStr (n : List Char) : List Char :=
  if n = GenPath.dot ∨ n = GenPath.dotDot then []
  else match lastPeriodIdx n with
    | some (i + 1) => n.drop (i + 1)
    | _ => []

/-- `stem()` ([fs.path.decompose]/7). -/
def stemPath (g : GenPath) : GenPath :=
  let f := g.lastElem
  if g.relElems = [] then PathOS.default else ofElem (stemStr f)

/-- `extension()` ([fs.path.decompose]/8). -/
def extensionPath (g : GenPath) : GenPath :=
  let f := g.lastElem
  if g.relElems = [] then PathOS.default else ofElem (extensionStr f)

/-! ## Query, [fs.path.query] -/

/-- `empty()` ([fs.path.query]/1). -/
def hasRootName (g : GenPath) : Bool := !g.rootNamePath.isEmpty
/-- `has_root_directory()` ([fs.path.query]/4). -/
def hasRootDirectory (g : GenPath) : Bool := g.rootDir
/-- `has_root_path()` ([fs.path.query]/2). -/
def hasRootPath (g : GenPath) : Bool := !g.rootPath.isEmpty
/-- `has_relative_path()` ([fs.path.query]/5). -/
def hasRelativePath (g : GenPath) : Bool := !g.relElems.isEmpty
/-- `has_parent_path()` ([fs.path.query]/6). -/
def hasParentPath (g : GenPath) : Bool := !g.parentPath.isEmpty
/-- `has_filename()` ([fs.path.query]/7). -/
def hasFilename (g : GenPath) : Bool := !g.filenamePath.isEmpty
/-- `has_stem()` ([fs.path.query]/8). -/
def hasStem (g : GenPath) : Bool := !g.stemPath.isEmpty
/-- `has_extension()` ([fs.path.query]/9). -/
def hasExtension (g : GenPath) : Bool := !g.extensionPath.isEmpty

/-- `is_relative()` ([fs.path.query]/12): `!is_absolute()`. -/
def isRelative (os : PathOS) (g : GenPath) : Bool := !g.isAbsolute os

/-- The empty path has no filename. -/
theorem default_hasFilename : PathOS.default.hasFilename = false := by rfl

/-- The empty path is relative on every operating system. -/
theorem default_isRelative (os : PathOS) (h : os.isAbsolute [] = false)
    (hn : os.native_of PathOS.default = []) : PathOS.default.isRelative os = true := by
  simp [isRelative, isAbsolute, hn, h]

end GenPath

/-! ## The draft's decomposition examples, [fs.path.decompose]/6-8 -/

section ExamplesPOSIX

open GenPath

/-- Parses a POSIX pathname into the model. -/
def pp (s : String) : GenPath := posix.parse s.toList

example : (pp "/foo/bar.txt").filenamePath = pp "bar.txt" := by rfl
example : (pp "/foo/bar").filenamePath = pp "bar" := by rfl
example : (pp "/foo/bar/").filenamePath = pp "" := by rfl
example : (pp "/").filenamePath = pp "" := by rfl
-- The draft's `path("//host").filename()` example applies to systems that
-- take `//host` for a root-name; on POSIX (no root-names) the filename of
-- `//host` is `host`.
example : (pp "//host").filenamePath = pp "host" := by rfl
example : (pp ".").filenamePath = pp "." := by rfl
example : (pp "..").filenamePath = pp ".." := by rfl

example : (pp "/foo/bar.txt").stemPath = pp "bar" := by rfl
example : (pp "foo.bar.baz.tar").extensionPath = pp ".tar" := by rfl
example : (pp "foo.bar.baz").extensionPath = pp ".baz" := by rfl
example : (pp "foo.bar").extensionPath = pp ".bar" := by rfl
example : (pp "/foo/bar.txt").extensionPath = pp ".txt" := by rfl
example : (pp "/foo/bar.txt").stemPath = pp "bar" := by rfl
example : (pp "/foo/bar").extensionPath = pp "" := by rfl
example : (pp "/foo/bar").stemPath = pp "bar" := by rfl
example : (pp "/foo/.profile").extensionPath = pp "" := by rfl
example : (pp "/foo/.profile").stemPath = pp ".profile" := by rfl
example : (pp ".bar").extensionPath = pp "" := by rfl
example : (pp ".bar").stemPath = pp ".bar" := by rfl
example : (pp "..bar").extensionPath = pp ".bar" := by rfl
example : (pp "..bar").stemPath = pp "." := by rfl

example : (pp "/a/d").rootPath = pp "/" := by rfl
example : (windows.parse "c:/a".toList).rootPath = windows.parse "c:/".toList := by rfl
example : (pp "/a/d").relativePath = pp "a/d" := by rfl
example : (pp "/a/d").parentPath = pp "/a/" := by rfl
example : (pp "/a/d/").parentPath = pp "/a/d" := by rfl
example : (pp "/").parentPath = pp "/" := by rfl
example : (pp "a").parentPath = pp "" := by rfl
example : (pp "a/b/c").relativePath = pp "a/b/c" := by rfl

end ExamplesPOSIX

/-! ## Laws of decomposition -/

namespace GenPath

/-- The stem and the extension of a filename recompose it
([fs.path.decompose]/8: "the suffix of `filename()` not included in `stem()`"). -/
theorem stem_append_extension (n : List Char) : stemStr n ++ extensionStr n = n := by
  by_cases hd : n = GenPath.dot ∨ n = GenPath.dotDot
  · simp [stemStr, extensionStr, hd]
  cases h : lastPeriodIdx n with
  | none => simp [stemStr, extensionStr, hd, h]
  | some i =>
    cases i with
    | zero => simp [stemStr, extensionStr, hd, h]
    | succ i =>
      simp only [stemStr, extensionStr, hd, h, ite_false]
      exact List.take_append_drop (i + 1) n

end GenPath

/-! ## Appends, [fs.path.append] -/

namespace GenPath

/-- The condition under which `p /= q` has the effect of `p = q`
([fs.path.append]/1.1: `p.is_absolute() || (p.has_root_name() && p.root_name() != root_name())`). -/
def appendReplaces (os : PathOS) (p q : GenPath) : Bool :=
  q.isAbsolute os || (q.hasRootName && q.rootName ≠ p.rootName)

/-- The first step of `operator/=` ([fs.path.append]/1.2.1): if `p` has a root
directory, any root directory and relative path is removed (keeping the
root-name); otherwise, if `*this` has no root directory but is absolute, or
has a filename, the preferred separator is appended. -/
def appendPrefix (os : PathOS) (p q : GenPath) : GenPath :=
  if q.rootDir then ⟨p.rootName, false, [], false⟩
  else if (!p.rootDir && p.isAbsolute os) || p.hasFilename then ⟨p.rootName, p.rootDir, p.names, true⟩
  else p

/-- `operator/=` ([fs.path.append]/1): the generic format pathname is modified
as if by first removing any root directory and relative path when `p` has a
root directory (keeping the root-name), or appending the preferred separator
when `*this` has no root directory but is absolute or has a filename, then
appending the native format pathname of `p` omitting its root-name. -/
def appendG (os : PathOS) (p q : GenPath) : GenPath :=
  if appendReplaces os p q then q
  else
    let p1 := appendPrefix os p q
    let names := p1.names ++ q.names
    let rd := p1.rootDir || q.rootDir || (p1.trailing && names = [])
    -- A separator appended before the filenames of `q` is not a trailing
    -- separator; the result ends with a directory-separator only when `q`
    -- does, or when `q` has no filenames and `*this` ended with one.
    let trailing := if q.names.isEmpty then (p1.trailing || q.trailing) && !names.isEmpty else q.trailing
    ⟨p1.rootName, rd, names, trailing⟩

/-- `operator/=` on the character-sequence forms ([fs.path.append]/2-3) is
equivalent to `operator/=(path(source))`. -/
def appendSource (os : PathOS) (p : GenPath) (s : List Char) : GenPath := appendG os p (os.ofFormat s .auto_format)

/-- `operator+(const path&)`, `concat` ([fs.path.concat]/1-2): appends
`path(x).native()` to the native format pathname; the generic representation
is then chosen by `G`. -/
def concatG (os : PathOS) (g : GenPath) (s : List Char) : GenPath :=
  os.generic_of (os.native_of g ++ s)

/-- `operator+=(value_type x)` ([fs.path.concat]/3). -/
def concatChar (os : PathOS) (g : GenPath) (c : Char) : GenPath := concatG os g [c]

/-! ## Modifiers, [fs.path.modifiers] -/

/-- `clear()` ([fs.path.modifiers]/1). -/
def clear (g : GenPath) : GenPath := PathOS.default

/-- `make_preferred()` ([fs.path.modifiers]/2): each directory-separator of
the generic format pathname is converted to the preferred separator. The
generic format pathname is unchanged (it uses `/`, which `native()` maps to
the preferred separator). -/
def makePreferred (g : GenPath) : GenPath := g

/-- The native format pathname after `make_preferred()`. -/
def makePreferredNative (os : PathOS) (s : List Char) : List Char :=
  s.map (fun c => if os.isSep c then os.preferred else c)

/-- `remove_filename()` ([fs.path.modifiers]/3). -/
def removeFilename (g : GenPath) : GenPath :=
  if g.trailing then g
  else ⟨g.rootName, g.rootDir, g.names.dropLast, !g.names.dropLast.isEmpty⟩

/-- `replace_filename()` ([fs.path.modifiers]/4). -/
def replaceFilename (os : PathOS) (g : GenPath) (r : GenPath) : GenPath :=
  appendG os (removeFilename g) r

/-- Whether the generic pathname of `g` ends with a filename that has an
extension. -/
def hasExtensionStr (g : GenPath) : Bool := !g.trailing && !g.names.isEmpty && extensionStr g.lastElem ≠ []

/-- Apply a function to the last element of a list. -/
def updateLast {α : Type _} (f : α → α) : List α → List α
  | [] => []
  | [x] => [f x]
  | x :: xs => x :: updateLast f xs

/-- The path with the extension of its filename removed. -/
def removeExtension (g : GenPath) : GenPath :=
  if hasExtensionStr g then
    ⟨g.rootName, g.rootDir, updateLast (fun n => n.take (stemStr n).length) g.names, g.trailing⟩
  else g

/-- `replace_extension()` ([fs.path.modifiers]/5). -/
def replaceExtension (os : PathOS) (g : GenPath) (r : GenPath) : GenPath :=
  let g1 := removeExtension g
  if r.isEmpty then g1
  else if r.lastElem.head? = some '.' then concatG os g1 (os.native_of r)
  else concatG os (concatG os g1 ['.']) (os.native_of r)

/-- `swap(lhs, rhs)` ([fs.path.modifiers]/6): swaps the contents. -/
def swap (lhs rhs : GenPath) : GenPath × GenPath := (rhs, lhs)

/-! ## Observers, [fs.path.native.obs], [fs.path.generic.obs] -/

/-- `native()`, `c_str()`, `operator string_type()`, `string()`,
`native_encoded_string()`, `wstring()`, ... ([fs.path.native.obs]): the
pathname in the native format, converted to the requested value type and
encoding by [fs.path.type.cvt]. -/
def native (os : PathOS) (g : GenPath) : List Char := os.native_of g

/-- `generic_string()`, ... ([fs.path.generic.obs]): the pathname in the
generic format with `/` as directory-separator. -/
def genericString (g : GenPath) : List Char := GenPath.text g

/-- The value type and encoding conversions of [fs.path.type.cvt]/2: `char`
arguments and results use the native ordinary encoding, `wchar_t` the native
wide encoding, `char8_t` UTF-8, `char16_t` UTF-16, `char32_t` UTF-32; the
method of conversion is unspecified (operating system dependent). -/
structure EncodingConv (os : PathOS) where
  /-- Conversion of a `path::value_type` sequence to the value type `t`. -/
  to : CppStd.Fundamental → List Char → List Char
  /-- No conversion when the value type is `path::value_type`. -/
  to_id : ∀ s, to os.valueType s = s

/-- `display_string()`: `std::format("{}", *this)` ([fs.path.native.obs]/9). -/
def displayString (os : PathOS) (g : GenPath) : List Char :=
  ['"'] ++ (os.native_of g).flatMap (fun c => if c == '"' then ['\\', '"'] else [c]) ++ ['"']

/-! ## Compare, [fs.path.compare] -/

/-- Lexicographic comparison of lists, element-wise. -/
def lexCompareBy {α : Type _} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs =>
      match cmp a b with
      | .eq => lexCompareBy cmp as bs
      | o => o

/-- Comparison of characters by their code units. -/
def cmpChar (a b : Char) : Ordering := if a.val < b.val then .lt else if b.val < a.val then .gt else .eq

/-- Lexicographic comparison of character sequences (the `native()` values of
the elements are compared as character sequences). -/
def lexCompare : List Char → List Char → Ordering := lexCompareBy cmpChar

/-- `compare(const path&)` ([fs.path.compare]/1). -/
def compareG (os : PathOS) (p q : GenPath) : Ordering :=
  let c := lexCompare (os.native_of p.rootNamePath) (os.native_of q.rootNamePath)
  if c ≠ .eq then c
  else if !p.rootDir && q.rootDir then .lt
  else if p.rootDir && !q.rootDir then .gt
  else lexCompareBy lexCompare (relElems p) (relElems q)

/-- `compare(const string_type&)` etc. ([fs.path.compare]/2). -/
def compareSource (os : PathOS) (p : GenPath) (s : List Char) : Ordering :=
  compareG os p (os.ofFormat s .auto_format)

/-- `operator==` ([fs.path.nonmember]/3). -/
def equals (os : PathOS) (p q : GenPath) : Bool := compareG os p q == .eq

/-- `operator<=>` ([fs.path.nonmember]/4). -/
def ordering (os : PathOS) (p q : GenPath) : Ordering := compareG os p q

end GenPath

/-! ## Laws and examples of `operator/=` -/

namespace GenPath

/-- If `p.is_absolute() || (p.has_root_name() && p.root_name() != root_name())`,
then `p /= q` has the effect of `p = q`. -/
theorem appendG_of_replaces (os : PathOS) {p q : GenPath} (h : appendReplaces os p q = true) :
    appendG os p q = q := by
  simp only [appendG, h, if_true]

/-- The first step of `operator/=` preserves well-formedness. -/
theorem appendPrefix_Wf (os : PathOS) {p q : GenPath} (hp : p.Wf os) (ha : os.AbsHasRootDir) :
    (appendPrefix os p q).Wf os := by
  rw [appendPrefix]
  split
  · exact ⟨fun n hn => (List.not_mem_nil hn).elim, fun _ => rfl, fun h => hp.2.2 h⟩
  · split
    · have hn : p.names ≠ [] := by
        intro h
        have ht : p.trailing = false := hp.2.1 h
        rename_i hf
        rw [Bool.or_eq_true_iff, Bool.and_eq_true] at hf
        rcases hf with hf | hf
        · rw [Bool.not_eq_true'] at hf
          have h2 := ha p hp hf.2
          rw [hf.1] at h2
          exact Bool.noConfusion h2
        · simp [hasFilename, filenamePath, relElems, h, ht, default_hasFilename, default_isEmpty] at hf
      exact ⟨fun n hn => hp.1 n (by simpa using hn), fun h => absurd h hn, fun h => hp.2.2 h⟩
    · exact hp

/-- Appending is well-formedness preserving. -/
theorem appendG_Wf (os : PathOS) {p q : GenPath} (hp : p.Wf os) (hq : q.Wf os) (ha : os.AbsHasRootDir) :
    (appendG os p q).Wf os := by
  rw [appendG]
  split
  · exact hq
  · have h1 := appendPrefix_Wf os (q := q) hp ha
    simp only [GenPath.Wf] at h1 ⊢
    refine ⟨?_, ?_, fun h => h1.2.2 h⟩
    · intro n hn
      rcases List.mem_append.mp hn with h | h
      · exact h1.1 n h
      · exact hq.1 n h
    · intro h
      obtain ⟨hp1, hq'⟩ := List.append_eq_nil_iff.mp h
      simp only [hq', if_pos rfl, hp1, h1.2.1 hp1, Bool.or_false, hq.2.1 hq', Bool.false_or,
        Bool.and_false]
      simp

end GenPath

import CppStd.Compatibility.Part02.Diff
import CppStd.Compatibility.Part02.Cpp03Dcl
import CppStd.Lex.Token

/-!
# [diff.cpp03.library] and its subclauses: differences from ISO C++03 in the
library
-/

namespace CppStd.Compatibility.Part02

/-! ## [diff.cpp03.library]/1: new reserved identifiers -/

/-- The identifiers of the library: the ISO C++03 names and those added by
later revisions (the Index of Library Names lists them all; a sample of the
well-known additions is given here). -/
structure LibraryNames where
  /-- Identifiers reserved by the ISO C++03 library. -/
  cpp03Names : List String
  /-- Identifiers added since (a sample). -/
  addedNames : List String
  /-- The additions are new. -/
  disjoint : ∀ n ∈ addedNames, n ∉ cpp03Names
  deriving Repr

/-- A sample of identifiers added to the library since ISO C++03. -/
def sampleLibraryNames : LibraryNames :=
  { cpp03Names := ["vector", "sort", "string", "cout", "swap"]
    addedNames := ["move", "forward", "tuple", "to_string", "begin", "end"]
    disjoint := by decide }

/-- [namespace.std]: a declaration of a name in namespace `std` (or a
conflict through a using-directive) is ill-formed when the name is
reserved to the library; ISO C++03 code using an added name as its own
identifier may fail to compile here. -/
def identifierReserved (lang : Lang) (L : LibraryNames) (n : String) : Bool :=
  match lang with
  | .cpp03 => n ∈ L.cpp03Names
  | _ => n ∈ L.cpp03Names || n ∈ L.addedNames

/-- [namespace.user]: declaring a reserved name in namespace `std`, or using
it where a using-directive makes the library's declaration visible
([namespace.udir]: ambiguous lookup). -/
def userDeclarationConformance (lang : Lang) (L : LibraryNames) (inStd : Bool) (name : String) :
    Conformance :=
  if (inStd || true) && identifierReserved lang L name then .illFormed else .wellFormed

#guard identifierReserved .cpp03 sampleLibraryNames "move" == false
#guard identifierReserved .cpp sampleLibraryNames "move" == true
#guard userDeclarationConformance .cpp03 sampleLibraryNames false "move" == .wellFormed
#guard userDeclarationConformance .cpp sampleLibraryNames false "move" == .illFormed

/-- Entry [diff.cpp03.library]/1. Rationale: required by new features. -/
def cpp03LibraryNames : DiffEntry :=
  { label := "diff.cpp03.library", affected := ["library"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.library]/2 ([headers]): new headers -/

/-- The C++ headers new since ISO C++03 ([diff.cpp03.library]/2). -/
def newCppHeaders : List String :=
  ["array", "atomic", "chrono", "condition_variable", "forward_list", "future",
   "initializer_list", "mutex", "random", "ratio", "regex", "scoped_allocator",
   "system_error", "thread", "tuple", "typeindex", "type_traits", "unordered_map", "unordered_set"]

/-- The C compatibility headers new since ISO C++03 ([diff.cpp03.library]/2). -/
def newCHeaders : List String := ["cfenv", "cinttypes", "cstdint", "cuchar"]

/-- The headers of the ISO C++03 library ([headers] there). -/
def cpp03Headers : List String :=
  ["algorithm", "bitset", "complex", "deque", "exception", "fstream", "functional", "iomanip",
   "ios", "iosfwd", "iostream", "istream", "iterator", "limits", "list", "locale", "map",
   "memory", "new", "numeric", "ostream", "queue", "set", "sstream", "stack", "stdexcept",
   "streambuf", "string", "typeinfo", "utility", "valarray", "vector",
   "cassert", "cctype", "cerrno", "cfloat", "ciso646", "climits", "clocale", "cmath",
   "csetjmp", "csignal", "cstdarg", "cstddef", "cstdio", "cstdlib", "cstring", "ctime",
   "cwchar", "cwctype"]

/-- No header new in this revision was provided by the ISO C++03 library. -/
theorem newHeaders_not_cpp03 :
    (∀ h ∈ newCppHeaders, h ∉ cpp03Headers) ∧ (∀ h ∈ newCHeaders, h ∉ cpp03Headers) := by
  decide

/-- ISO C++03 code including a header with one of these names referred to
its own header; here it gets the standard one, which is valid ([headers]). -/
def includeConformance (lang : Lang) (ownHeader : Bool) (h : String) : Conformance :=
  if lang == .cpp03 || ownHeader then .wellFormed
  else if h ∈ newCppHeaders ++ newCHeaders then .wellFormed else .wellFormed

/-- Entry [diff.cpp03.library]/3 ([headers]). Rationale: new functionality. -/
def cpp03LibraryHeaders : DiffEntry :=
  { label := "diff.cpp03.library", affected := ["headers"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.library]/3 ([swappable.requirements]): `swap` moved -/

/-- The header in which `std::swap` is declared. -/
def swapHeader (lang : Lang) : String :=
  match lang with
  | .cpp03 => "algorithm"
  | _ => "utility"

/-- ISO C++03 code that relied on `<algorithm>` to provide `swap` may need
to include `<utility>` instead. -/
def needsUtilityInclude (lang : Lang) (includes : List String) : Bool :=
  swapHeader lang ∉ includes && swapHeader .cpp03 ∈ includes

#guard swapHeader .cpp03 == "algorithm" && swapHeader .cpp == "utility"
#guard needsUtilityInclude .cpp ["algorithm"] == true
#guard needsUtilityInclude .cpp ["algorithm", "utility"] == false

/-- Entry [diff.cpp03.library]/4 ([swappable.requirements]). Rationale:
remove dependency on `<algorithm>` for `swap`. -/
def cpp03LibrarySwap : DiffEntry :=
  { label := "diff.cpp03.library", affected := ["swappable.requirements"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.library]/4 ([namespace.posix]): reserved namespace `posix` -/

/-- Namespaces at global scope reserved to the implementation and the library
([namespace.posix], [namespace.std]). -/
def reservedTopLevelNamespaces (lang : Lang) : List String :=
  match lang with
  | .cpp03 => ["std"]
  | _ => ["std", "posix"]

/-- A user's top-level namespace with a reserved name is reserved for the
implementation: valid ISO C++03 code may be invalid here. -/
def namespaceDeclarationConformance (lang : Lang) (name : String) : Conformance :=
  if name ∈ reservedTopLevelNamespaces lang then .illFormedNDR else .wellFormed

#guard namespaceDeclarationConformance .cpp03 "posix" == .wellFormed
#guard namespaceDeclarationConformance .cpp "posix" == .illFormedNDR
#guard namespaceDeclarationConformance .cpp "myns" == .wellFormed

/-- Entry [diff.cpp03.library]/5 ([namespace.posix]). Rationale: new
functionality. -/
def cpp03LibraryPosix : DiffEntry :=
  { label := "diff.cpp03.library", affected := ["namespace.posix"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.library]/5 ([macro.names]): attribute identifiers as
macro names -/

/-- The attribute-tokens specified in this document ([dcl.attr.grammar]);
a subset is listed here. -/
def attributeIdentifiers (lang : Lang) : List String :=
  match lang with
  | .cpp03 => []
  | _ => ["noreturn", "carries_dependency"]

/-- [dcl.attr.grammar]: an attribute-token specified in this document
cannot be used as a macro name ([cpp.replace.general]); ISO C++03 had no
attributes, so `#define noreturn …` was valid. -/
def macroNameConformance (lang : Lang) (name : String) : Conformance :=
  if name ∈ attributeIdentifiers lang then .illFormed else .wellFormed

#guard macroNameConformance .cpp03 "noreturn" == .wellFormed
#guard macroNameConformance .cpp "noreturn" == .illFormed
#guard macroNameConformance .cpp "x" == .wellFormed

/-- Entry [diff.cpp03.library]/6 ([macro.names]). Rationale: avoid hard to
diagnose or non-portable constructs. -/
def cpp03LibraryMacros : DiffEntry :=
  { label := "diff.cpp03.library", affected := ["macro.names"], effect := .becomesIllFormed }

/-- The `\pnum` of [diff.cpp03.library] ("Affected: library – last library
chapter"): the reserved identifiers added by later revisions. -/
def cpp03LibraryGeneral : DiffEntry :=
  { label := "diff.cpp03.library", affected := ["library"], effect := .mayFailToCompileOrDiffer }

/-- All entries of [diff.cpp03.library]. -/
def cpp03LibraryEntries : List DiffEntry :=
  [cpp03LibraryGeneral, cpp03LibraryHeaders, cpp03LibrarySwap, cpp03LibraryPosix, cpp03LibraryMacros]

/-! ## [diff.cpp03.language.support]/1 ([new.delete.single]): `operator new` -/

/-- The exception specification of the replaceable global allocation
functions ([new.delete.single]). -/
def operatorNewSpec (lang : Lang) : ExceptionSpec :=
  match lang with
  | .cpp03 => .dynamic ["bad_alloc"]
  | _ => .noexcept false

/-- Code that assumes global `operator new` only throws `std::bad_alloc` may
execute differently here ([diff.cpp03.language.support]). -/
def mayThrowOtherThanBadAlloc (spec : ExceptionSpec) (e : String) : Bool :=
  throwOutcome spec e == .propagates && e != "bad_alloc"

#guard mayThrowOtherThanBadAlloc (operatorNewSpec .cpp03) "E" == false
#guard mayThrowOtherThanBadAlloc (operatorNewSpec .cpp) "E" == true

/-- A replacement of the global `operator new` ([new.delete.single]) shall
have the same exception specification as the function it replaces
([except.spec]/[basic.def.odr] for replaceable functions); a dynamic
specification `throw(std::bad_alloc)` is ill-formed here since dynamic
exception specifications were removed ([except.spec]). -/
def replacementConformance (lang : Lang) (declared : ExceptionSpec) : Conformance :=
  match lang with
  | .cpp03 => if declared == .dynamic ["bad_alloc"] then .wellFormed else .illFormed
  | _ => match declared with
    | .dynamic _ => .illFormed
    | spec => if spec == operatorNewSpec .cpp then .wellFormed else .illFormedNDR

#guard replacementConformance .cpp03 (.dynamic ["bad_alloc"]) == .wellFormed
#guard replacementConformance .cpp (.dynamic ["bad_alloc"]) == .illFormed
#guard replacementConformance .cpp (.noexcept false) == .wellFormed

/-- Entry [diff.cpp03.language.support]/1. Rationale: consistent
application of `noexcept`. -/
def cpp03LangSupportNew : DiffEntry :=
  { label := "diff.cpp03.language.support", affected := ["new.delete.single"], effect := .semanticsChanged }

/-! ## [diff.cpp03.diagnostics]/1 ([errno]): thread-local `errno` -/

/-- The storage of `errno` ([errno]): one object shared by all threads in the
ISO C++03 implementation-defined case, a separate object per thread here. -/
def errnoSharedAcrossThreads (lang : Lang) : Bool :=
  match lang with
  | .cpp03 => true
  | _ => false

/-- The storage duration a thread-local `errno` has ([basic.stc.thread]). -/
def errnoStorageDuration (lang : Lang) : Option StorageDuration :=
  match lang with
  | .cpp03 => none
  | _ => some .thread

#guard errnoSharedAcrossThreads .cpp03 == true
#guard errnoSharedAcrossThreads .cpp == false
#guard errnoStorageDuration .cpp == some .thread

/-- Entry [diff.cpp03.diagnostics]/1. Rationale: support for new thread
facilities. -/
def cpp03DiagnosticsErrno : DiffEntry :=
  { label := "diff.cpp03.diagnostics", affected := ["errno"], effect := .semanticsChanged }

/-! ## [diff.cpp03.utilities]/1: function object base classes -/

/-- The standard function object types ([refwrap], [arithmetic.operations],
[comparisons], [logical.operations], [bitwise.operations]). -/
inductive FunctionObject where
  | plus | minus | multiplies | divides | modulus | negate
  | equal_to | not_equal_to | greater | less | greater_equal | less_equal
  | logical_and | logical_or | logical_not
  | bit_and | bit_or | bit_xor | bit_not
  | reference_wrapper
  deriving Repr, DecidableEq, Inhabited

/-- The base classes of each function object type: ISO C++03 derived the
function object types from `unary_function`/`binary_function`; this revision
does not define those templates and the types have no such base. -/
def functionObjectBases (lang : Lang) (f : FunctionObject) : List String :=
  match lang with
  | .cpp03 =>
    match f with
    | .negate | .logical_not | .bit_not => ["unary_function"]
    | .plus | .minus | .multiplies | .divides | .modulus => ["binary_function"]
    | .equal_to | .not_equal_to | .greater | .less | .greater_equal | .less_equal =>
      ["binary_function"]
    | .logical_and | .logical_or | .bit_and | .bit_or | .bit_xor => ["binary_function"]
    | .reference_wrapper => []
  | _ => []

/-- No standard function object type derives from `unary_function` or
`binary_function` in this revision. -/
theorem functionObjectBases_cpp (f : FunctionObject) : functionObjectBases .cpp f = [] := by
  cases f <;> rfl

/- Some ISO C++03 function object derived from `binary_function`. -/
#guard functionObjectBases .cpp03 .plus == ["binary_function"]
#guard functionObjectBases .cpp03 .negate == ["unary_function"]

/-- Entry [diff.cpp03.utilities]/1. Rationale: superseded by new feature;
`unary_function` and `binary_function` are no longer defined. -/
def cpp03UtilitiesBases : DiffEntry :=
  { label := "diff.cpp03.utilities", affected := ["refwrap", "arithmetic.operations", "comparisons",
      "logical.operations", "bitwise.operations"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.containers]/1 ([container.requirements]): constant `size()` -/

/-- Complexity bounds as the library states them ([complexity]). -/
inductive Complexity where
  /-- Constant. -/
  | constant
  /-- Logarithmic in the size of the container. -/
  | logarithmic
  /-- Linear in the size of the container. -/
  | linear
  /-- Not specified. -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- The complexity of `size()` for a container: unspecified in ISO C++03
(which led to linear implementations such as `std::list`), constant here
([container.requirements]/? table "size() constant"). -/
def sizeComplexity (lang : Lang) : Complexity :=
  match lang with
  | .cpp03 => .unspecified
  | _ => .constant

/-- The containers of ISO C++03 whose `size()` implementations had to change
to meet the constant requirement. -/
def containersAdjustedForSize : List String := ["list"]

/-- The complexity of `swap()` for each container ([container.requirements],
`forward_list` and `array` are not in ISO C++03). -/
def swapComplexity (_lang : Lang) (container : String) : Complexity :=
  match container with
  | "array" => .linear
  | _ => .constant

/-- Entry [diff.cpp03.containers]/1. Rationale: lack of specification
resulted in divergent implementations. -/
def cpp03ContainersSize : DiffEntry :=
  { label := "diff.cpp03.containers", affected := ["container.requirements"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.containers]/2 ([container.requirements]): relaxation of the
requirements -/

/-- Properties a container may or may not have ([container.requirements]). -/
structure ContainerProfile where
  /-- Provides `size()`. -/
  hasSize : Bool
  /-- Is empty after construction. -/
  emptyAfterConstruction : Bool
  /-- Complexity of `swap()`. -/
  swapComplexity : Complexity
  deriving Repr, DecidableEq

/-- The profile of each container added since ISO C++03 and of those whose
ISO C++03 requirements were relaxed. -/
def containerProfiles : List (String × ContainerProfile) :=
  [("forward_list", ⟨false, true, .constant⟩),
   ("array", ⟨true, false, .linear⟩),
   ("vector", ⟨true, true, .constant⟩),
   ("list", ⟨true, true, .constant⟩)]

/-- The ISO C++03 requirements implied all three properties; code that
attempted to be portable across containers by relying on them may need
adjustment ([diff.cpp03.containers]/2). -/
def portableAcrossContainers (p : ContainerProfile) : Bool :=
  p.hasSize && p.emptyAfterConstruction && p.swapComplexity == .constant

/-- [container.requirements]: use `empty()` rather than `size() == 0`; do
not assume a container is empty after construction or that `swap()` is
constant. -/
def containerRequirementsRelaxed (c : String) : Bool :=
  (containerProfiles.lookup c).map (fun p => !portableAcrossContainers p) |>.getD false

#guard containerRequirementsRelaxed "forward_list" == true
#guard containerRequirementsRelaxed "array" == true
#guard containerRequirementsRelaxed "vector" == false

/-- Entry [diff.cpp03.containers]/2. Rationale: clarification. -/
def cpp03ContainersRelaxation : DiffEntry :=
  { label := "diff.cpp03.containers", affected := ["container.requirements"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.containers]/3 ([container.requirements]): default
constructibility -/

/-- [container.requirements]: a container's `value_type` need not be default
constructible for the container to be explicitly instantiated; ISO C++03
required it for the default constructor of the container. -/
def explicitInstantiationConformance (lang : Lang) (valueTypeDefaultConstructible : Bool) : Conformance :=
  match lang with
  | .cpp03 => if valueTypeDefaultConstructible then .wellFormed else .illFormed
  | _ => .wellFormed

#guard explicitInstantiationConformance .cpp03 false == .illFormed
#guard explicitInstantiationConformance .cpp false == .wellFormed

/-- Entry [diff.cpp03.containers]/3. Rationale: clarification of container
requirements. -/
def cpp03ContainersDefaultCtor : DiffEntry :=
  { label := "diff.cpp03.containers", affected := ["container.requirements"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.containers]/4 ([sequence.reqmts], [associative.reqmts]):
signature changes from `void` -/

/-- A member function whose return type changed from `void` ([diff.cpp03.containers]/4). -/
structure SignatureChange where
  /-- The containers providing the member. -/
  containers : List String
  /-- The member, with its parameters in words. -/
  member : String
  /-- The return type in ISO C++03. -/
  oldReturn : String
  /-- The return type here. -/
  newReturn : String
  deriving Repr, DecidableEq, Inhabited

/-- The members whose return type changed from `void` to an iterator. -/
def voidToIteratorChanges : List SignatureChange :=
  [{ containers := ["set", "multiset", "map", "multimap"], member := "erase(iter)",
     oldReturn := "void", newReturn := "iterator" },
   { containers := ["set", "multiset", "map", "multimap"], member := "erase(begin, end)",
     oldReturn := "void", newReturn := "iterator" },
   { containers := ["vector", "deque", "list", "forward_list"], member := "insert(pos, num, val)",
     oldReturn := "void", newReturn := "iterator" },
   { containers := ["vector", "deque", "list", "forward_list"], member := "insert(pos, beg, end)",
     oldReturn := "void", newReturn := "iterator" }]

/-- Every listed change is from `void`. -/
theorem voidToIteratorChanges_old_void : ∀ c ∈ voidToIteratorChanges, c.oldReturn = "void" := by
  decide

/-- A pointer to member function formed against the ISO C++03 signature
does not match ([diff.cpp03.containers]/4). -/
def memberPointerMatches (lang : Lang) (expectedReturn : String) (c : SignatureChange) : Bool :=
  expectedReturn == (if lang == .cpp03 then c.oldReturn else c.newReturn)

#guard memberPointerMatches .cpp03 "void" voidToIteratorChanges[0]! == true
#guard memberPointerMatches .cpp "void" voidToIteratorChanges[0]! == false

/-- Entry [diff.cpp03.containers]/4. Rationale: old signature threw away
useful information. -/
def cpp03ContainersVoidReturn : DiffEntry :=
  { label := "diff.cpp03.containers", affected := ["sequence.reqmts", "associative.reqmts"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.containers]/5 ([sequence.reqmts], [associative.reqmts]):
`iterator` to `const_iterator` parameters -/

/-- The members whose parameter type changed from `iterator` to
`const_iterator` ([diff.cpp03.containers]/5). -/
def iteratorParamChanges : List (List String × String) :=
  [(["vector", "deque", "list", "set", "multiset", "map", "multimap"], "insert(iter, val)"),
   (["vector", "deque", "list", "forward_list"], "insert(pos, beg, end)"),
   (["set", "multiset", "map", "multimap"], "erase(begin, end)"),
   (["list"], "splice (all forms)"),
   (["list"], "merge (all forms)")]

/-- The parameter type of these members. -/
def positionParameterType (lang : Lang) : String :=
  match lang with
  | .cpp03 => "iterator"
  | _ => "const_iterator"

#guard positionParameterType .cpp03 == "iterator"
#guard positionParameterType .cpp == "const_iterator"

/-- Entry [diff.cpp03.containers]/5. Rationale: overspecification. -/
def cpp03ContainersConstIter : DiffEntry :=
  { label := "diff.cpp03.containers", affected := ["sequence.reqmts", "associative.reqmts"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.containers]/6 ([sequence.reqmts]): `resize` -/

/-- The declarations of `resize` ([sequence.reqmts]): ISO C++03 passed the
fill value by value; here it is passed by reference and a one-argument
overload is added. -/
def resizeSignatures (lang : Lang) : List (List String) :=
  match lang with
  | .cpp03 => [["size_type", "value_type"]]
  | _ => [["size_type"], ["size_type", "const value_type &"]]

#guard resizeSignatures .cpp03 == [["size_type", "value_type"]]
#guard resizeSignatures .cpp == [["size_type"], ["size_type", "const value_type &"]]

/-- Entry [diff.cpp03.containers]/6. Rationale: performance, compatibility
with move semantics. -/
def cpp03ContainersResize : DiffEntry :=
  { label := "diff.cpp03.containers", affected := ["sequence.reqmts", "associative.reqmts"], effect := .becomesIllFormed }

/-- All entries of [diff.cpp03.containers]. -/
def cpp03ContainersEntries : List DiffEntry :=
  [cpp03ContainersSize, cpp03ContainersRelaxation, cpp03ContainersDefaultCtor,
   cpp03ContainersVoidReturn, cpp03ContainersConstIter, cpp03ContainersResize]

/-! ## [diff.cpp03.algorithms]/1 ([algorithms.general]): result state of inputs -/

/-- `std::remove` ([alg.remove]): the returned sequence of length
`n - (count of removed)` holds the kept elements in order; the tail is in a
valid but unspecified state. Two implementations may leave different tails. -/
def removeKeepOriginal (p : α → Bool) (xs : List α) : Nat × List α :=
  let kept := xs.filter (fun x => !p x)
  let n := kept.length
  (n, kept ++ (xs.drop n))

/-- A second conforming implementation: the tail keeps the removed elements'
positions unchanged in a different way (it fills with copies of the first
kept element, or leaves the original tail). -/
def removeShift (p : α → Bool) (xs : List α) : Nat × List α :=
  let kept := xs.filter (fun x => !p x)
  let n := kept.length
  (n, kept ++ (xs.take (xs.length - n)))

/-- The postcondition of `remove` ([alg.remove]): the first `result - first`
elements are the kept elements in order and the rest is valid. -/
def RemovePostcondition (p : α → Bool) (xs : List α) (r : Nat × List α) : Prop :=
  r.1 = (xs.filter fun x => !p x).length ∧
    r.2.take r.1 = xs.filter (fun x => !p x) ∧ r.2.length = xs.length

/-- The first implementation satisfies the postcondition of `std::remove`. -/
theorem removeKeepOriginal_postcondition (p : α → Bool) (xs : List α) :
    RemovePostcondition p xs (removeKeepOriginal p xs) := by
  simp only [removeKeepOriginal, RemovePostcondition]
  rw [List.take_append, List.take_of_length_le (Nat.le_refl _), List.length_append, List.length_drop,
    Nat.sub_self, List.take_zero]
  refine ⟨trivial, ?_, ?_⟩
  · simp
  · have h := List.length_filter_le (fun x => !p x) xs
    exact Nat.add_sub_cancel' h

/-- The second implementation satisfies the same postcondition. -/
theorem removeShift_postcondition (p : α → Bool) (xs : List α) :
    RemovePostcondition p xs (removeShift p xs) := by
  simp only [removeShift, RemovePostcondition]
  rw [List.take_append, List.take_of_length_le (Nat.le_refl _), Nat.sub_self, List.take_zero,
    List.append_nil]
  refine ⟨trivial, ?_, ?_⟩
  · simp
  · rw [List.length_append]
    have h := List.length_filter_le (fun x => !p x) xs
    have hle : xs.length - (List.filter (fun x => !p x) xs).length ≤ xs.length :=
      Nat.sub_le xs.length _
    rw [List.length_take_of_le hle]
    exact Nat.add_sub_cancel' h

/- The two implementations produce different tails on an example: an ISO
C++03 program may detect a different valid but unspecified state here. -/
#guard (removeKeepOriginal (· == 1) [1, 2, 1, 3]).2 == [2, 3, 1, 3]
#guard (removeShift (· == 1) [1, 2, 1, 3]).2 == [2, 3, 1, 2]
#guard (removeKeepOriginal (· == 1) [1, 2, 1, 3]).1 == 2

/-- Entry [diff.cpp03.algorithms]/1. Rationale: required by new feature. -/
def cpp03Algorithms : DiffEntry :=
  { label := "diff.cpp03.algorithms", affected := ["algorithms.general"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.strings]/1 ([string.classes]): no reference-counted strings -/

/-- The implementation choices of a `basic_string` that the invalidation
rules constrain ([string.require]). -/
structure StringImplementation where
  /-- Copies share the character buffer until a write (copy-on-write). -/
  sharesBufferOnCopy : Bool
  /-- Non-const `operator[]` invalidates iterators, pointers and references
  to the elements. -/
  indexInvalidates : Bool
  /-- Writes through `operator[]` are visible through the original string
  and not through other strings sharing a buffer. -/
  writesAreVisible : Bool
  deriving Repr, DecidableEq

/-- [string.require]: a conforming implementation does not invalidate on
non-const `operator[]`, `at`, `data`, `front`, `back`, `begin`, `rbegin`,
`end` or `rend`. -/
def conformsInvalidationRules (I : StringImplementation) : Prop := I.indexInvalidates = false

/-- A copy-on-write implementation whose writes are visible must unshare the
buffer on a write through `operator[]`, which invalidates references. -/
def cowForcesInvalidation (I : StringImplementation) : Prop :=
  I.sharesBufferOnCopy ∧ I.writesAreVisible → I.indexInvalidates = true

/-- Consequently no copy-on-write implementation satisfies the
invalidation rules: the requirements no longer allow reference-counted
strings ([diff.cpp03.strings]/1). -/
theorem cow_not_conforming (I : StringImplementation) (h : cowForcesInvalidation I)
    (hs : I.sharesBufferOnCopy = true) (w : I.writesAreVisible = true) :
    ¬ conformsInvalidationRules I := by
  intro hc
  have h1 := h ⟨hs, w⟩
  simp [conformsInvalidationRules] at hc
  rw [h1] at hc
  exact Bool.noConfusion hc

/-- The invalidation requirements of ISO C++03 did not rule this out. -/
def stringInvalidationConformance (lang : Lang) (I : StringImplementation) : Conformance :=
  match lang with
  | .cpp03 => .wellFormed
  | _ => if I.indexInvalidates then .illFormedNDR else .wellFormed

#guard stringInvalidationConformance .cpp03 ⟨true, true, true⟩ == .wellFormed
#guard stringInvalidationConformance .cpp ⟨true, true, true⟩ == .illFormedNDR
#guard stringInvalidationConformance .cpp ⟨false, false, true⟩ == .wellFormed

/-- Entry [diff.cpp03.strings]/1. Rationale: invalidation is subtly
different with reference-counted strings. -/
def cpp03StringsRefcount : DiffEntry :=
  { label := "diff.cpp03.strings", affected := ["string.classes"], effect := .semanticsChanged }

/-! ## [diff.cpp03.strings]/2 ([string.require]): const members do not invalidate -/

/-- Whether a const member function of `basic_string` invalidates iterators
([string.require]). -/
def constMemberInvalidates (lang : Lang) (member : String) : Bool :=
  match lang with
  | .cpp03 => member == "data" || member == "c_str"
  | _ => false

#guard constMemberInvalidates .cpp03 "data" == true
#guard constMemberInvalidates .cpp "data" == false
#guard constMemberInvalidates .cpp "c_str" == false

/-- Entry [diff.cpp03.strings]/2. Rationale: allow small-string
optimization. -/
def cpp03StringsInvalidation : DiffEntry :=
  { label := "diff.cpp03.strings", affected := ["string.require"], effect := .semanticsChanged }

/-- All entries of [diff.cpp03.strings]. -/
def cpp03StringsEntries : List DiffEntry := [cpp03StringsRefcount, cpp03StringsInvalidation]

/-! ## [diff.cpp03.locale]/1 ([facet.num.get.virtuals]): hexadecimal floating-point -/

/-- The optional sign and digits of an exponent. -/
def isSignedDigits : List Char → Bool
  | [] => false
  | s => (s.dropWhile (fun c => c == '+' || c == '-' || c.isDigit)) == [] &&
      (s.dropWhile (fun c => c == '+' || c == '-')).any (fun c => c.isDigit)

/-- [facet.num.get.virtuals]: the grammar of a hexadecimal floating-point
literal ([lex.fcon]): `0x` hex-digits with an optional point, then a binary
exponent `p` with a sign and digits. -/
def isHexFloat : List Char → Bool
  | '0' :: x :: rest =>
    if x == 'x' || x == 'X' then
      let mantissa := rest.takeWhile (fun c => c.isHexDigit || c == '.')
      mantissa.any (fun c => c.isHexDigit) &&
        match rest.dropWhile (fun c => c.isHexDigit || c == '.') with
        | 'p' :: exp => isSignedDigits exp
        | 'P' :: exp => isSignedDigits exp
        | _ => false
    else false
  | _ => false

/-- A decimal floating-point input: digits with optional point and optional
`e` exponent. -/
def isDecimalFloat : List Char → Bool
  | s => s.any (fun c => c.isDigit) &&
      !(s.dropWhile (fun c => c.isDigit || c == '.')).any (fun c => c != 'e' && c != 'E' && !c.isDigit
        && c != '+' && c != '-')

/-- Whether the `num_get` facet accepts the input as a `float` value
([facet.num.get.virtuals]): ISO C++03 read only decimal floating-point; here
hexadecimal floating-point values are recognized too. -/
def numGetAccepts (lang : Lang) (input : List Char) : Bool :=
  match lang with
  | .cpp03 => isDecimalFloat input
  | _ => isDecimalFloat input || isHexFloat input

#guard numGetAccepts .cpp03 "0x1p3".toList == false
#guard numGetAccepts .cpp "0x1p3".toList == true
#guard numGetAccepts .cpp03 "12.5".toList == true
#guard numGetAccepts .cpp "12.5".toList == true

/-- Entry [diff.cpp03.locale]/1. Rationale: required by new feature. -/
def cpp03Locale : DiffEntry :=
  { label := "diff.cpp03.locale", affected := ["facet.num.get.virtuals"], effect := .semanticsChanged }

/-! ## [diff.cpp03.numerics]/1 ([complex.numbers]): representation -/

/-- The value of `std::complex<T>` ([complex.numbers.general]/4): the pair of
its real and imaginary parts, which is also its representation as
`T[2]`. -/
structure Complex (T : Type) where
  re : T
  im : T
  deriving Repr, DecidableEq, Inhabited

/-- [complex.numbers.general]/4: `reinterpret_cast<T(&)[2]>(z)[0]` designates
the real part and `[1]` the imaginary part. -/
def Complex.toRep {T : Type} (z : Complex T) : T × T := (z.re, z.im)

/-- The representation is faithful: reading through the array yields the
members, and the array determines the value. -/
theorem Complex.toRep_injective {T : Type} (z₁ z₂ : Complex T) (h : z₁.toRep = z₂.toRep) :
    z₁ = z₂ := by
  cases z₁; cases z₂; simp [toRep] at h; simp [h.1, h.2]

/-- `std::real(z)` and `std::imag(z)` agree with the members
([complex.ops]). -/
def Complex.real {T : Type} (z : Complex T) : T := z.re
/-- `std::imag(z)` is the imaginary member ([complex.ops]). -/
def Complex.imag {T : Type} (z : Complex T) : T := z.im

/-- The index of the real and imaginary part of `a[i]` in the `T` array of
a `complex<T>` array ([complex.numbers.general]/4). -/
def complexElementIndex (i : Nat) : Nat := 2 * i
/-- The index of the imaginary part of `a[i]`. -/
def complexImagIndex (i : Nat) : Nat := 2 * i + 1

#guard complexElementIndex 3 == 6 && complexImagIndex 3 == 7

/-- ISO C++03 code that relies on an implementation-specific binary layout
may not be compatible with the specified one ([diff.cpp03.numerics]). -/
def representationConformance (lang : Lang) (layoutMatches : Bool) : Conformance :=
  match lang with
  | .cpp03 => .wellFormed
  | _ => if layoutMatches then .wellFormed else .illFormedNDR

/-- Entry [diff.cpp03.numerics]/1. Rationale: compatibility with C99. -/
def cpp03Numerics : DiffEntry :=
  { label := "diff.cpp03.numerics", affected := ["complex.numbers"], effect := .mayFailToCompileOrDiffer }

/-! ## [diff.cpp03.input.output]/1: `explicit` boolean conversion -/

/-- The classes whose boolean conversion function became `explicit`
([istream.sentry], [ostream.sentry], [iostate.flags] via `basic_ios`). -/
def explicitBooleanConversions : List String :=
  ["istream::sentry", "ostream::sentry", "basic_ios"]

/-- The conversion kind of `operator bool` of these classes. -/
inductive ConversionKind where
  /-- `operator bool()` without `explicit`: usable as an implicit conversion. -/
  | implicit
  /-- `explicit operator bool()`: only direct-initialization and contexts. -/
  | explicit
  deriving Repr, DecidableEq, Inhabited

/-- [istream.sentry]/[ostream.sentry]/[ios.base]: the boolean conversion
functions are `explicit` here. -/
def booleanConversion (lang : Lang) (cls : String) : ConversionKind :=
  match lang with
  | .cpp03 => .implicit
  | _ => if cls ∈ explicitBooleanConversions then .explicit else .implicit

/-- The contexts of the draft's list, which all relied on an implicit
conversion. -/
inductive BoolContext where
  /-- Passing a value to a function taking `bool`. -/
  | passToBoolParameter
  /-- `operator==` comparing to `false` or `true`. -/
  | compareWithBool
  /-- Returning a value from a function returning `bool`. -/
  | returnBool
  /-- Aggregate-initializing a `bool` member. -/
  | aggregateInitBoolMember
  /-- Initializing a `const bool&` bound to a temporary. -/
  | bindConstBoolRef
  deriving Repr, DecidableEq, Inhabited

/-- Whether an object with this conversion kind can be used in the context:
every listed context needs a copy-initialization, which an `explicit`
conversion does not serve ([over.match.copy], [dcl.init.ref]). -/
def usableInContext (kind : ConversionKind) (_ctx : BoolContext) : Bool :=
  kind == .implicit

/- All five contexts fail to compile here and worked in ISO C++03. -/
#guard [BoolContext.passToBoolParameter, .compareWithBool, .returnBool,
    .aggregateInitBoolMember, .bindConstBoolRef].all
      (fun c => usableInContext (booleanConversion .cpp "basic_ios") c == false)
#guard [BoolContext.passToBoolParameter, .compareWithBool, .returnBool,
    .aggregateInitBoolMember, .bindConstBoolRef].all
      (fun c => usableInContext (booleanConversion .cpp03 "basic_ios") c == true)

/-- Entry [diff.cpp03.input.output]/1. Rationale: clarify intentions, avoid
workarounds. -/
def cpp03IOExplicit : DiffEntry :=
  { label := "diff.cpp03.input.output", affected := ["istream.sentry", "ostream.sentry", "iostate.flags"],
    effect := .becomesIllFormed }

/-! ## [diff.cpp03.input.output]/2 ([ios.failure]): base class of `failure` -/

/-- The classes of the example. -/
inductive IoClass where
  | failure
  | systemError
  | runtimeError
  | exception
  deriving Repr, DecidableEq, Inhabited

/-- The direct base class of `std::ios_base::failure`. -/
def failureDirectBase (lang : Lang) : IoClass :=
  match lang with
  | .cpp03 => .exception
  | _ => .systemError

/-- The rest of the hierarchy ([syserr], <stdexcept>). -/
def directBase : IoClass → Option IoClass
  | .systemError => some .runtimeError
  | .runtimeError => some .exception
  | _ => none

/-- The direct-base chain of a class, itself first. -/
def ancestors : IoClass → List IoClass
  | .failure => [.failure, .systemError, .runtimeError, .exception]
  | .systemError => [.systemError, .runtimeError, .exception]
  | .runtimeError => [.runtimeError, .exception]
  | .exception => [.exception]

/-- Whether `a` is a (proper or improper) base of `c`: `a` is in the
direct-base chain of `c`. -/
def isBaseOf (a c : IoClass) : Bool := a ∈ ancestors c

/-- The chain is consistent with the direct-base relation. -/
theorem ancestors_directBase (c : IoClass) (b : IoClass) (h : directBase c = some b) :
    b ∈ ancestors c := by
  cases c <;> simp [ancestors, directBase] at h ⊢ <;> simp [h]

/- In this revision `failure` is still derived from `std::exception`, but
indirectly. -/
#guard failureDirectBase .cpp03 == .exception
#guard failureDirectBase .cpp == .systemError
#guard isBaseOf .exception .failure == true

/-- The derived-from relation is reflexive and transitive. -/
theorem isBaseOf_refl (c : IoClass) : isBaseOf c c = true := by
  cases c <;> simp [isBaseOf, ancestors]
/-- The derived-from relation is transitive. -/
theorem isBaseOf_trans (a b c : IoClass) (h₁ : isBaseOf a b = true) (h₂ : isBaseOf b c = true) :
    isBaseOf a c = true := by
  cases c <;> cases b <;> simp [isBaseOf, ancestors] at h₁ h₂ ⊢ <;> simp_all

/-- Entry [diff.cpp03.input.output]/2. Rationale: more detailed error
messages. -/
def cpp03IOFailure : DiffEntry :=
  { label := "diff.cpp03.input.output", affected := ["ios.failure"], effect := .semanticsChanged }

/-! ## [diff.cpp03.input.output]/3 ([ios.base]): flag types are bitmasks -/

/-- The types of the `ios_base` flag members. -/
inductive IosFlagType where
  /-- `std::ios_base::fmtflags` etc.: a bitmask type. -/
  | bitmask
  /-- ISO C++03 implementations: an integer type or `std::bitset`. -/
  | integer | bitset
  deriving Repr, DecidableEq, Inhabited

/-- The type of `ios_base::hex` and the other flag constants. -/
def flagMemberType (lang : Lang) : IosFlagType :=
  match lang with
  | .cpp03 => .integer
  | _ => .bitmask

/-- The overloads of `setf` ([ios.base]): `setf(fmtflags)` and
`setf(fmtflags, fmtflags)`. -/
def setfParameterTypes (lang : Lang) : List (List IosFlagType) :=
  match lang with
  | .cpp03 => [[.integer], [.integer, .integer]]
  | _ => [[.bitmask], [.bitmask, .bitmask]]

/-- Whether `setf(arg)` is viable for an argument of type `t`. -/
def setfViable (lang : Lang) (t : IosFlagType) : Bool :=
  [t] ∈ setfParameterTypes lang

/- The example: `int flag = std::ios_base::hex; std::cout.setf(flag);` is an
error here. -/
#guard setfViable .cpp03 .integer == true
#guard setfViable .cpp .integer == false
#guard setfViable .cpp .bitmask == true

/-- The flag constants are `constexpr` static members of type `fmtflags`. -/
def flagConstantType (lang : Lang) (name : String) : IosFlagType :=
  if name ∈ ["hex", "dec", "oct", "adjustfield", "basefield", "floatfield", "skipws", "unitbuf",
    "uppercase", "showbase", "showpoint", "showpos", "left", "right", "internal", "boolalpha"] then
    flagMemberType lang else .integer

#guard flagConstantType .cpp "hex" == .bitmask
#guard flagConstantType .cpp03 "hex" == .integer

/-- Entry [diff.cpp03.input.output]/3. Rationale: required for new features. -/
def cpp03IOFlags : DiffEntry :=
  { label := "diff.cpp03.input.output", affected := ["ios.base"], effect := .becomesIllFormed }

/-- All entries of [diff.cpp03.input.output]. -/
def cpp03IOEntries : List DiffEntry := [cpp03IOExplicit, cpp03IOFailure, cpp03IOFlags]

end CppStd.Compatibility.Part02

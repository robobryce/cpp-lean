import CppStd.Compatibility.Part01.Core

/-!
# Headers added and removed by edition ([diff.cppNN.library], [diff.cppNN.depr])
-/

namespace CppStd.Compatibility.Part01

/-- The headers of C++ 2003 that this annex mentions because a later edition
removed them ([diff.cpp17.library], [diff.cpp23.depr]). -/
def removedHeaders : List (Revision × List String) :=
  [ ⟨.cpp17, ["ccomplex", "ciso646", "cstdalign", "cstdbool", "ctgmath"]⟩,
    ⟨.cpp26, ["codecvt", "strstream"]⟩ ]

/-- The revision following `r` (the edition whose differences [diff.cppNN]
lists). -/
def Revision.next : Revision → Revision
  | .cpp03 => .cpp11 | .cpp11 => .cpp14 | .cpp14 => .cpp17 | .cpp17 => .cpp20
  | .cpp20 => .cpp23 | .cpp23 => .cpp26 | .cpp26 => .current | .current => .current

/-- Headers added by each edition, as Annex D lists them under
[diff.cppNN.library]: a header listed under `cppNN` is new in the edition
after `cppNN`. `charconv` is listed both under [diff.cpp14.library] and
[diff.cpp17.library]. -/
def newHeaders : List (Revision × List String) :=
  [ ⟨.cpp11, ["shared_mutex"]⟩,
    ⟨.cpp14, ["any", "charconv", "execution", "filesystem", "memory_resource", "optional",
      "string_view", "variant"]⟩,
    ⟨.cpp17, ["barrier", "bit", "charconv", "compare", "concepts", "coroutine", "format", "latch",
      "numbers", "ranges", "semaphore", "source_location", "span", "stop_token", "syncstream",
      "version"]⟩,
    ⟨.cpp20, ["expected", "flat_map", "flat_set", "generator", "mdspan", "print", "spanstream",
      "stacktrace", "stdatomic.h", "stdfloat"]⟩,
    ⟨.cpp26, ["contracts", "debugging", "hazard_pointer", "hive", "inplace_vector", "linalg", "meta",
      "rcu", "simd", "stdbit.h", "stdckdint.h", "text_encoding"]⟩ ]

/-- Headers added by the editions up to `r`. -/
def addedHeadersUpTo (r : Revision) : List String :=
  (newHeaders.filter fun (rev, _) => rev.next ≤ r).flatMap (·.2)

/-- Headers removed by the editions up to `r`. -/
def removedUpTo (r : Revision) : List String :=
  (removedHeaders.filter fun (rev, _) => rev.next ≤ r).flatMap (·.2)

/-- Every header that exists or existed at some edition: the replacements
the draft names for the vacuous headers, the removed ones, and those added
up to `r`. -/
def allHeadersUpTo (r : Revision) : List String :=
  ["cmath", "complex"] ++ removedHeaders.flatMap (·.2) ++ addedHeadersUpTo r

/-- Headers defined by an edition: all headers up to it, minus those removed
up to it. -/
def headersOf (r : Revision) : List String :=
  (allHeadersUpTo r).filter fun h => !(removedUpTo r).contains h

/-- Status of `#include <h>` under revision `r`: defined if the edition
defines the header, `absent` otherwise. -/
def headerStatus (r : Revision) (h : String) : Status :=
  if (headersOf r).contains h then .defined else .absent

theorem newHeaders_cpp26 :
    (newHeaders.filter fun (rev, _) => rev = .cpp26).flatMap (·.2) =
      ["contracts", "debugging", "hazard_pointer", "hive", "inplace_vector", "linalg", "meta",
        "rcu", "simd", "stdbit.h", "stdckdint.h", "text_encoding"] := rfl

theorem newHeaders_cpp20 :
    (newHeaders.filter fun (rev, _) => rev = .cpp20).flatMap (·.2) =
      ["expected", "flat_map", "flat_set", "generator", "mdspan", "print", "spanstream",
        "stacktrace", "stdatomic.h", "stdfloat"] := rfl

theorem newHeaders_cpp17 :
    (newHeaders.filter fun (rev, _) => rev = .cpp17).flatMap (·.2) =
      ["barrier", "bit", "charconv", "compare", "concepts", "coroutine", "format", "latch",
        "numbers", "ranges", "semaphore", "source_location", "span", "stop_token", "syncstream",
        "version"] := rfl

theorem newHeaders_cpp14 :
    (newHeaders.filter fun (rev, _) => rev = .cpp14).flatMap (·.2) =
      ["any", "charconv", "execution", "filesystem", "memory_resource", "optional", "string_view",
        "variant"] := rfl

theorem newHeaders_cpp11 :
    (newHeaders.filter fun (rev, _) => rev = .cpp11).flatMap (·.2) = ["shared_mutex"] := rfl

/-- The new headers of this revision are new: none was defined in
C++ 2023, and each is defined now. -/
theorem cpp26_headers_new :
    ∀ h ∈ ["contracts", "debugging", "hazard_pointer", "hive", "inplace_vector", "linalg", "meta",
        "rcu", "simd", "stdbit.h", "stdckdint.h", "text_encoding"],
      headerStatus .cpp23 h = .absent ∧ headerStatus .current h = .defined := by
  decide

/-- No header added by an edition is one that an edition removes. -/
theorem newHeaders_disjoint_removed : ∀ h ∈ newHeaders.flatMap (·.2),
    h ∉ removedHeaders.flatMap (·.2) := by decide

/-- Every header any edition added is defined in this revision. -/
theorem newHeaders_defined :
    ∀ h ∈ newHeaders.flatMap (·.2), headerStatus .current h = .defined := by decide

/-- [diff.cpp23.depr]: `<codecvt>` and `<strstream>` are removed; a
C++ 2023 program including them may fail to compile. -/
theorem removedHeaders_cpp26 :
    headerStatus .cpp23 "codecvt" = .defined ∧ headerStatus .current "codecvt" = .absent ∧
      headerStatus .cpp23 "strstream" = .defined ∧ headerStatus .current "strstream" = .absent := by
  decide

/-- [diff.cpp17.library]: the vacuous headers are removed in C++ 2020. -/
theorem vacuousHeaders_removed :
    ∀ h ∈ ["ccomplex", "ciso646", "cstdalign", "cstdbool", "ctgmath"],
      headerStatus .cpp17 h = .defined ∧ headerStatus .current h = .absent := by decide

/-- [diff.cpp17.library]: the vacuous headers removed in this revision, with
their replacements as the draft lists them. -/
def vacuousHeaderReplacements : List (String × List String) :=
  [ ("ccomplex", ["complex"]), ("ctgmath", ["cmath", "complex"]),
    ("ciso646", []), ("cstdalign", []), ("cstdbool", []) ]

/-- Every removed vacuous header has a replacement entry and vice versa. -/
theorem vacuousHeaderReplacements_complete :
    (vacuousHeaderReplacements.map (·.1)).eraseDups =
      ["ccomplex", "ctgmath", "ciso646", "cstdalign", "cstdbool"] := by decide

/-- The replacements of the vacuous headers are headers of this revision
(the draft's "To retain the same behavior"). -/
theorem vacuousHeaderReplacements_defined :
    ∀ p ∈ vacuousHeaderReplacements, ∀ h ∈ p.2, headerStatus .current h = .defined := by
  decide

end CppStd.Compatibility.Part01

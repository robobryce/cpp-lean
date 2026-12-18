import CppStd.Text.Part05.Regex
import CppStd.Text.Part05.Results
/-!
# [re.syn]: header `<regex>` synopsis

The class templates and their members are specified in the other modules of
this unit; this module records the alias declarations of the synopsis.
-/

namespace CppStd.Text.Part05

/-- [re.syn]: the character types used by the synopsis's aliases. -/
inductive CharKind where
  | char | wchar_t
  deriving Repr, DecidableEq

/-- [re.syn]: the iterator types used by the synopsis's aliases:
`const charT*` and `basic_string<charT>::const_iterator`. -/
inductive IterKind where
  | constPtr (c : CharKind)
  | stringConstIterator (c : CharKind)
  deriving Repr, DecidableEq

/-- [re.submatch.general] synopsis: `value_type =
iterator_traits<BidirectionalIterator>::value_type`. -/
def IterKind.valueType : IterKind → CharKind
  | .constPtr c => c
  | .stringConstIterator c => c

/-- [re.syn]: the allocator of a `match_results` alias: the default
`allocator<sub_match<It>>`, or `polymorphic_allocator<sub_match<It>>` for
the aliases in namespace `pmr`. -/
inductive AllocKind where
  | allocator | polymorphicAllocator
  deriving Repr, DecidableEq

/-- [re.syn]: `using regex = basic_regex<char>; using wregex =
basic_regex<wchar_t>;`. -/
inductive RegexAlias where
  | regex | wregex
  deriving Repr, DecidableEq

/-- [re.syn]: the `charT` of each `basic_regex` alias (the `traits`
argument is the default `regex_traits<charT>`). -/
def RegexAlias.charT : RegexAlias → CharKind
  | .regex => .char
  | .wregex => .wchar_t

/-- [re.syn]: `csub_match`, `wcsub_match`, `ssub_match`, `wssub_match`. -/
inductive SubMatchAlias where
  | csub_match | wcsub_match | ssub_match | wssub_match
  deriving Repr, DecidableEq

/-- [re.syn]: the `BidirectionalIterator` of each `sub_match` alias. -/
def SubMatchAlias.iterator : SubMatchAlias → IterKind
  | .csub_match => .constPtr .char
  | .wcsub_match => .constPtr .wchar_t
  | .ssub_match => .stringConstIterator .char
  | .wssub_match => .stringConstIterator .wchar_t

/-- [re.syn]: `cmatch`, `wcmatch`, `smatch`, `wsmatch`, in namespace `std`
(`pmr := false`) and in namespace `std::pmr` (`pmr := true`). -/
structure MatchAlias where
  /-- Which of the four names. -/
  name : SubMatchAlias
  /-- Whether this is the `std::pmr` alias. -/
  pmr : Bool
  deriving Repr, DecidableEq

/-- [re.syn]: the `BidirectionalIterator` of each `match_results` alias:
`cmatch` uses the iterator of `csub_match`, and so on. -/
def MatchAlias.iterator (a : MatchAlias) : IterKind := a.name.iterator

/-- [re.syn]: the `Allocator` of each `match_results` alias;
`pmr::match_results<It>` is `std::match_results<It,
polymorphic_allocator<sub_match<It>>>`. -/
def MatchAlias.allocator (a : MatchAlias) : AllocKind :=
  if a.pmr then .polymorphicAllocator else .allocator

/-- [re.syn], [re.results.general] synopsis: the `value_type` of a
`match_results` alias is the `sub_match` alias over the same iterator. -/
def MatchAlias.valueType (a : MatchAlias) : SubMatchAlias := a.name

/-- [re.syn]: the `value_type` of a `match_results` alias has the same
iterator, and `char_type` is that iterator's value type. -/
theorem MatchAlias.valueType_iterator (a : MatchAlias) :
    a.valueType.iterator = a.iterator := rfl

/-- [re.syn]: each `basic_regex` alias can be used with exactly the
`match_results` aliases whose character type agrees (e.g. `regex` with
`cmatch` and `smatch`). -/
def RegexAlias.compatible (r : RegexAlias) (m : MatchAlias) : Bool :=
  r.charT == m.iterator.valueType

#guard RegexAlias.regex.compatible ⟨.csub_match, false⟩
#guard RegexAlias.regex.compatible ⟨.ssub_match, true⟩
#guard !RegexAlias.regex.compatible ⟨.wssub_match, false⟩
#guard RegexAlias.wregex.compatible ⟨.wcsub_match, false⟩
#guard (MatchAlias.mk .ssub_match true).allocator == .polymorphicAllocator
#guard SubMatchAlias.wssub_match.iterator.valueType == .wchar_t

end CppStd.Text.Part05

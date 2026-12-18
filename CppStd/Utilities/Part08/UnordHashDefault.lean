import CppStd.Utilities.Part08.Hash

/-!
# [unord.hash]/1: `hash` as the default hash function of the unordered containers

[unord.hash]/1: "The unordered associative containers defined in [unord] use
specializations of the class template `hash` as the default hash function."
The containers themselves are owned by [unord] (`containers.tex`); here they
are reduced to what /1 needs: which class templates they are, their `Key`
parameter and their `Hash` template argument, whose default ([unord.set.syn],
[unord.map.syn]) is `hash<Key>`.
-/

namespace CppStd.Utilities.Part08

/-- [unord.req]/1: "The library provides four unordered associative
containers: `unordered_set`, `unordered_map`, `unordered_multiset`, and
`unordered_multimap`", in that order. -/
inductive UnorderedContainerKind where
  | set | map | multiset | multimap
  deriving Repr, DecidableEq

/-- [unord.req]/1 (auxiliary) All four containers, in the order listed. -/
def UnorderedContainerKind.all : List UnorderedContainerKind :=
  [.set, .map, .multiset, .multimap]

/-- [unord.req]/1 Auxiliary lemma. -/
theorem UnorderedContainerKind.mem_all (k : UnorderedContainerKind) :
    k ∈ UnorderedContainerKind.all := by cases k <;> decide

/-- [unord.req]/1: the class template name of each container. -/
def UnorderedContainerKind.name : UnorderedContainerKind → String
  | .set => "unordered_set"
  | .map => "unordered_map"
  | .multiset => "unordered_multiset"
  | .multimap => "unordered_multimap"

/-- [unord.set.syn], [unord.map.syn]: the header whose synopsis declares the
class template. -/
def UnorderedContainerKind.header : UnorderedContainerKind → String
  | .set | .multiset => "<unordered_set>"
  | .map | .multimap => "<unordered_map>"

/-- [unord.req]/3: "`unordered_map` and `unordered_multimap` associate an
arbitrary *mapped type* `T` with the `Key`", so their template parameter list
is `Key, T, Hash, Pred, Alloc` while the set-like containers' is `Key, Hash,
Pred, Alloc`. -/
def UnorderedContainerKind.hasMappedType : UnorderedContainerKind → Bool
  | .map | .multimap => true
  | .set | .multiset => false

/-- [unord.set.syn], [unord.map.syn]: the `Hash` template argument of a
container specialization: omitted, so that the default argument `hash<Key>`
applies, or explicitly supplied. -/
inductive HashArg where
  /-- The default template argument `Hash = hash<Key>`. -/
  | default_
  /-- An explicitly supplied function object type. -/
  | explicit (H : CppType)

/-- [unord.req]/3: an unordered associative container specialization: its kind,
its `Key`, its `Hash` argument and — since the default argument names
`hash<Key>` — the program's explicit or partial specialization of `hash<Key>`
for that key, if any ([unord.hash]/2). -/
structure UnorderedContainerSpec where
  kind : UnorderedContainerKind
  /-- The `Key` template parameter ([unord.req]/3). -/
  key : QualType
  /-- The `Hash` template argument. -/
  hashArg : HashArg
  /-- `some s`: the program provides a specialization of `hash<Key>` whose
  status is `s` ([unord.hash]/2). -/
  hashSpecialization : Option HashStatus

/-- [unord.req]/4: "The container's object of type `Hash` — denoted by
`hash` — is called the *hash function* of the container." Its type is either
a specialization of the class template `hash` or a program-supplied type. -/
inductive HashFunctionType where
  /-- A specialization of the class template `hash` ([functional.syn]) for
  the container's `Key`, as provided by `provider` ([unord.hash]/2–3). -/
  | hashSpecialization (provider : HashProvider)
  /-- A program-supplied function object type meeting the *Hash*
  requirements. -/
  | userDefined (H : CppType)

/-- [unord.hash]/1: the hash function type of a container specialization: the
`Hash` argument, with the default resolved to `hash<key>` as provided by the
library or the program ([unord.hash]/2). -/
def UnorderedContainerSpec.hashFunction (u : UnorderedContainerSpec) : HashFunctionType :=
  match u.hashArg with
  | .default_ => .hashSpecialization (headerProvider u.key u.hashSpecialization)
  | .explicit H => .userDefined H

/-- [unord.hash]/2: the status of a hash function type; only specializations
of `hash` are "enabled" or "disabled". -/
def HashFunctionType.status : HashFunctionType → Option HashStatus
  | .hashSpecialization p => some p.status
  | .userDefined _ => none

/-- [unord.hash]/1: a container specialization with the default `Hash`
argument. -/
def UnorderedContainerSpec.withDefaultHash (k : UnorderedContainerKind) (key : QualType)
    (sp : Option HashStatus) : UnorderedContainerSpec := ⟨k, key, .default_, sp⟩

/-- [unord.hash]/1: every unordered associative container defined in [unord]
uses a specialization of the class template `hash` for its `Key` as the
default hash function. -/
theorem withDefaultHash_hashFunction (k : UnorderedContainerKind) (key : QualType)
    (sp : Option HashStatus) :
    (UnorderedContainerSpec.withDefaultHash k key sp).hashFunction =
      .hashSpecialization (headerProvider key sp) := rfl

/-- [unord.hash]/1: the default hash function is a `hash` specialization for
every kind of container and every key. -/
theorem withDefaultHash_isHashSpecialization (u : UnorderedContainerSpec)
    (h : u.hashArg = .default_) :
    ∃ p, u.hashFunction = .hashSpecialization p := by
  cases u; subst h; exact ⟨_, rfl⟩

/-- [unord.hash]/1, /2: the default hash function is enabled exactly when the
header-provided specialization covers `Key` or the program provides an
enabled specialization of `hash<Key>`. -/
theorem withDefaultHash_status (k : UnorderedContainerKind) (key : QualType)
    (sp : Option HashStatus) :
    ((UnorderedContainerSpec.withDefaultHash k key sp).hashFunction.status) =
      some (headerProvider key sp).status := rfl

/-- [unord.hash]/1, /2, /4 note: conforming use of a container's hash function
type as a *Hash*: a disabled `hash` specialization makes the use ill-formed
("any attempts to use it as a *Hash* will be ill-formed"); a user-supplied
type is not the draft's concern here. -/
def HashFunctionType.useConformance : HashFunctionType → Option Conformance
  | .hashSpecialization p => some (useAsHash p.status)
  | .userDefined _ => none

/-- [unord.hash]/1 with /4: a container specialized with the default `Hash`
argument is well-formed in this respect exactly when `hash<Key>` is enabled. -/
theorem withDefaultHash_useConformance (k : UnorderedContainerKind) (key : QualType)
    (sp : Option HashStatus) :
    ((UnorderedContainerSpec.withDefaultHash k key sp).hashFunction.useConformance) =
      some (useAsHash (headerProvider key sp).status) := rfl

/-- [unord.hash]/1, /2: `unordered_set<int>`, `unordered_map<string, int>`-
like specializations whose `Key` is cv-unqualified arithmetic get an enabled,
library-provided default hash function. -/
example : ∀ k ∈ UnorderedContainerKind.all,
    ((UnorderedContainerSpec.withDefaultHash k (Fundamental.int : CppType) none).hashFunction.status) =
      some .enabled := by
  intro k hk
  cases k <;> rfl

/-- [unord.hash]/1, /2, /4: for `Key = const int` or a class type without a
`hash` specialization, the default hash function is the disabled primary
template, so using it as the container's hash function is ill-formed. -/
example : ((UnorderedContainerSpec.withDefaultHash .set
      (.mk .c (Fundamental.int : CppType)) none).hashFunction.useConformance) = some .illFormed ∧
    ((UnorderedContainerSpec.withDefaultHash .map (.unqual (.class_ ⟨7⟩)) none).hashFunction.useConformance)
      = some .illFormed := by decide

/-- [unord.hash]/1, /2: a program-provided enabled specialization of
`hash<Key>` makes the default hash function of every container enabled. -/
example : ∀ k ∈ UnorderedContainerKind.all,
    ((UnorderedContainerSpec.withDefaultHash k (.unqual (.class_ ⟨7⟩)) (some .enabled)).hashFunction.status) =
      some .enabled := by
  intro k hk
  cases k <;> rfl
end CppStd.Utilities.Part08

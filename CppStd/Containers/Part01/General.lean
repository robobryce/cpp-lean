import CppStd.Containers.Part01.Seq

/-!
# [containers.general]/1: what the Clause covers
-/

namespace CppStd.Containers.Part01

/-! ## [containers.general]/1 -/

/-- [containers.general]/1: the Clause of the working draft that defines each
standard container. The Containers library proper describes the components
of Table [tab:containers.summary]; `basic_string`, `basic_stacktrace` and
`match_results` are containers defined by other Clauses. -/
def StdContainer.definingClause : StdContainer → String
  | basicString => "strings"
  | basicStacktrace => "stacktrace"
  | matchResults => "re"
  | _ => "containers"

/-- [containers.general]/1: the container class templates the Clause
describes: every standard container it defines. Each organizes collections of information:
an object of the component holds a finite collection of elements of one
type, modelled by `CState` ([container.requirements.pre]/1). -/
def clauseComponents : List StdContainer :=
  [.array, .deque, .forwardList, .hive, .inplaceVector, .list, .vector, .vectorBool, .map, .set,
   .multimap, .multiset, .unorderedMap, .unorderedSet, .unorderedMultimap, .unorderedMultiset,
   .flatMap, .flatSet, .flatMultimap, .flatMultiset]

/-- [containers.general]/1: membership in the components of the Clause. -/
theorem mem_clauseComponents {k : StdContainer} :
    k ∈ clauseComponents ↔ k ∈ StdContainer.all ∧ k.definingClause = "containers" := by
  cases k <;> simp [clauseComponents, StdContainer.definingClause, StdContainer.all]

/-- [containers.general]/1: the containers defined outside this Clause are
not components of it. -/
theorem not_mem_clauseComponents_of_foreign (k : StdContainer)
    (h : k.definingClause ≠ "containers") : k ∉ clauseComponents := by
  simp [mem_clauseComponents, h]

/-- [containers.general]/1: no component is described twice. -/
theorem clauseComponents_nodup : clauseComponents.Nodup := by decide

/-- [containers.general]/1 with /2: every component of the Clause is
declared by a header of Table [tab:containers.summary]. -/
theorem clauseComponents_header {k : StdContainer} (h : k ∈ clauseComponents) :
    ∃ hd, k.header = some hd ∧ hd ∈ containersHeaders := by
  have : ∀ k ∈ clauseComponents, (containersHeaders.any fun hd => k.header == some hd) = true := by
    decide
  have := this k h
  simp only [List.any_eq_true, beq_iff_eq] at this
  obtain ⟨hd, h1, h2⟩ := this
  exact ⟨hd, h2, h1⟩

/-- [containers.general]/1 with /2: the components of the Clause that are
views of collections rather than container class templates. -/
inductive ClauseView where
  /-- `span`, declared by `<span>`. -/
  | span
  /-- `mdspan`, declared by `<mdspan>`. -/
  | mdspan
  deriving Repr, DecidableEq

/-- [containers.general]/2: the header declaring each view. -/
def ClauseView.header : ClauseView → String
  | span => "<span>"
  | mdspan => "<mdspan>"

/-- [containers.general]/2: the header declaring each container adaptor. -/
def ContainerAdaptor.header : ContainerAdaptor → String
  | stack => "<stack>"
  | queue => "<queue>"
  | flatMap | flatMultimap => "<flat_map>"
  | flatSet | flatMultiset => "<flat_set>"

/-- [containers.general]/1 with /2: every header of Table [tab:containers.summary]
declares a component of the Clause: a container class template, a container
adaptor, or a view (`containersSummary` lists `queue` and `stack`, the
adapted containers `flat_map` and `flat_set`, and the views). -/
def adaptorsAndViews : List (ContainerAdaptor ⊕ ClauseView) :=
  [Sum.inl ContainerAdaptor.stack, Sum.inl .queue, Sum.inl .flatMap, Sum.inl .flatSet,
   Sum.inl .flatMultiset, Sum.inr ClauseView.span, Sum.inr .mdspan]

/-- The header of an adaptor or view. -/
def adaptorsAndViews.header : ContainerAdaptor ⊕ ClauseView → String
  | .inl a => a.header
  | .inr v => v.header

theorem table_header_declares_component {hd : String} (h : hd ∈ containersHeaders) :
    (∃ k ∈ clauseComponents, k.header = some hd) ∨
      ∃ c ∈ adaptorsAndViews, adaptorsAndViews.header c = hd := by
  have hall : (containersHeaders.all fun hd =>
      decide ((∃ k ∈ clauseComponents, k.header = some hd) ∨
        ∃ c ∈ adaptorsAndViews, adaptorsAndViews.header c = hd)) = true := by
    decide
  have := List.all_eq_true.mp hall hd h
  exact of_decide_eq_true this

/-- [containers.general]/1: a "collection of information" organized by a
component: the elements of an object of the component, with their values. -/
structure Collection (T : Type) where
  /-- The information organized, in the component's arrangement. -/
  elements : List T
  deriving Repr, DecidableEq

/-- [containers.general]/1: every object of a component of the Clause
organizes a collection: its elements. -/
def CState.collection (s : CState T A) : Collection T := ⟨s.vals⟩

/-- [containers.general]/1: the size of the collection an object organizes
is `size()` ([container.reqmts]/53). -/
theorem CState.collection_size (s : CState T A) : s.collection.elements.length = s.size := by
  simp [CState.collection, CState.vals, CState.size]

/-- [containers.general]/1: a freshly constructed object of a component
organizes the empty collection ([container.reqmts]/11). -/
theorem CState.collection_of_default {T A : Type} (u : CState T A)
    (h : (defaultCtorSpec (T := T) (A := A)).ensures () u) : u.collection = ⟨[]⟩ := by
  simp only [CState.collection, CState.vals]
  have h' : u.elems = [] := h
  simp [h']

/-- [containers.general]/1: C++ programs *may* use the components: use is
permitted and never required. A program is subject to the requirements of
this Clause only through the components it uses. -/
def UsesComponent (uses : StdContainer → Bool) : Prop :=
  ∃ k ∈ clauseComponents, uses k = true

/-- [containers.general]/1: a program using no component of the Clause is
not subject to it; a program using a foreign container only (e.g.
`basic_string`) uses no component of the Clause. -/
theorem usesComponent_iff {uses : StdContainer → Bool} :
    UsesComponent uses ↔ ∃ k ∈ StdContainer.all, uses k = true ∧ k.definingClause = "containers" := by
  simp only [UsesComponent, mem_clauseComponents]
  constructor
  · rintro ⟨k, hk, hu⟩; exact ⟨k, hk.1, hu, hk.2⟩
  · rintro ⟨k, hk, hu, hd⟩; exact ⟨k, ⟨hk, hd⟩, hu⟩

/-- [containers.general]/1: if every component of the Clause is unused, the
program does not use the Clause's components, whatever else it uses. -/
theorem not_usesComponent (uses : StdContainer → Bool)
    (h : ∀ k ∈ clauseComponents, uses k = false) : ¬ UsesComponent uses := by
  rw [usesComponent_iff]
  rintro ⟨k, _, hk, hk'⟩
  have := h k (mem_clauseComponents.mpr ⟨by cases k <;> decide, hk'⟩)
  rw [hk] at this
  exact Bool.noConfusion this

-- [containers.general]/1: a program that uses `vector` uses a component; one that
-- uses only `basic_string` does not.
example : UsesComponent (fun k => k == .vector) := ⟨.vector, by decide, rfl⟩
example : ¬ UsesComponent (fun k => k == .basicString) := by
  intro h
  obtain ⟨k, hk, hu⟩ := h
  have hk' : k = .basicString := by simpa using hu
  rw [hk'] at hk
  exact absurd hk (by decide)

end CppStd.Containers.Part01

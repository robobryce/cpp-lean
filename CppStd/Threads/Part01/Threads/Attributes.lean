import CppStd.Threads.Part01.Threads.General

/-!
# [thread.attributes] Thread attributes
-/

namespace CppStd.Threads.Part01

/-! ## [thread.attributes.general] -/

/-- [thread.attributes.general]/2: the set of thread attribute types contains
`thread::name_hint`, `thread::stack_size_hint`, and an implementation-defined
set of additional thread attribute types. -/
inductive AttributeKind where
  | nameHint
  | stackSizeHint
  /-- An implementation-defined additional thread attribute type. -/
  | additional (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- [thread.attributes.general]/1-3: thread attributes define additional
implementation-defined behaviors on a `thread` or `jthread` object; when passed
to a constructor they may affect the new thread's behavior. -/
structure ThreadAttribute where
  /-- The kind of attribute; additional implementation-defined kinds are
  represented by `.additional`. -/
  kind : AttributeKind
  deriving Repr, DecidableEq, Inhabited

/-- [thread.attributes.general]/2: the set of thread attribute types contains
`thread::name_hint`, `thread::stack_size_hint`, and the implementation-defined
set `impl` of additional thread attribute types. -/
def threadAttributeTypes (impl : List String) : List AttributeKind :=
  [.nameHint, .stackSizeHint] ++ impl.map AttributeKind.additional

theorem threadAttributeTypes_contains (impl : List String) (k : AttributeKind)
    (h : k ∈ threadAttributeTypes impl) :
    k = .nameHint ∨ k = .stackSizeHint ∨ ∃ n, k = .additional n := by
  simp only [threadAttributeTypes, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at h
  rcases h with ((h | h) | ⟨a, _, rfl⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, rfl⟩)

/-- [thread.attributes.general]/3: whether an attribute may affect the new
thread is implementation-defined. -/
def ThreadAttribute.effect_behavior : BehaviorClass := .implementationDefined

/-! ## [thread.attributes.hint] Class `thread::name_hint` -/

/-- [thread.attributes.hint]: `thread::name_hint` is a class template
constrained on `same_as<char> T`; its `exposid{name}` member is a
`basic_string_view<T>`. -/
structure NameHint (T : Type) where
  /-- `exposid{name}`. -/
  name : List T
  deriving Repr, DecidableEq, Inhabited

#guard threadAttributeTypes [] == [.nameHint, .stackSizeHint]
#guard (threadAttributeTypes ["affinity"]).length == 3

/-- [thread.attributes.hint] Recommended: implementations should not store the
value of the `name_hint` attribute in the `thread` or `jthread` object. -/
def nameHintNotStored (storesName : Thread → Prop) : Recommendation := ⟨∀ t, ¬ storesName t⟩

/-- [thread.attributes.hint] Recommended: `exposid{name}` is interpreted as a
string in the associated character encoding of `T`. -/
def nameHintEncoding (T : Type) (interpret : List T → String)
    (encodingOf : (U : Type) → List U → String) : Recommendation :=
  ⟨interpret = encodingOf T⟩

/-- [thread.attributes.hint]: Mandates: `T` is `char` (`same_as<char>`). -/
def NameHint.mandates (tt : TypeTraits) (T : CppType) : Requirement :=
  ⟨tt.sameAsChar T = true, Conformance.illFormed⟩

/-- [thread.attributes.hint]: `name_hint(name_hint&&) = delete;` and
`name_hint(const name_hint&) = delete;`: copying and moving are ill-formed. -/
def NameHint.copyDeleted (tt : TypeTraits) (T : CppType) : Requirement :=
  ⟨tt.copyable T = false ∧ tt.isConstructible T [T] = false, Conformance.illFormed⟩

/-- [thread.attributes.hint]/2: `constexpr explicit name_hint(basic_string_view<T> n) noexcept;`
Effects: initializes `exposid{name}` with `n`. -/
def NameHint.ctor (T : Type) (n : List T) : NameHint T := ⟨n⟩

theorem NameHint.ctor_spec (T : Type) (n : List T) : (NameHint.ctor T n).name = n := rfl

/-! ## [thread.attributes.size] Class `thread::stack_size_hint` -/

/-- [thread.attributes.size]/1: `stack_size_hint` configures a desired size in
bytes for platform-specific storage required by a thread; its exposition-only
`size_t` member is `size`. -/
structure StackSizeHint where
  /-- `exposid{size}`. -/
  size : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [thread.attributes.size]/2: the stack size set by the implementation may
be adjusted up or down to meet platform-specific requirements; the
implementation's adjustment is a parameter and the standard places no
constraint on it. -/
def StackSizeHint.adjusted (adjust : Nat → Nat) (h : StackSizeHint) : Nat := adjust h.size

theorem StackSizeHint.adjusted_any (adjust : Nat → Nat) (h : StackSizeHint) :
    StackSizeHint.adjusted adjust h = adjust h.size := rfl

/-- [thread.attributes.size]/3: if `exposid{size}` is zero the thread attribute
is ignored. -/
def StackSizeHint.applies (h : StackSizeHint) : Bool := h.size != 0

theorem StackSizeHint.ignoredIfZero (h : StackSizeHint) (hs : h.size = 0) : h.applies = false := by
  simp [StackSizeHint.applies, hs]

/-- [thread.attributes.size]/3: a non-zero size is not ignored. -/
theorem StackSizeHint_applies_of_ne_zero (h : StackSizeHint) (hs : h.size ≠ 0) : h.applies = true := by
  simp [StackSizeHint.applies, hs]

/-- [thread.attributes.size]/4: `constexpr explicit stack_size_hint(size_t s) noexcept;`
Effects: initializes `exposid{size}` with `s`. -/
def StackSizeHint.ctor (s : Nat) : StackSizeHint := ⟨s⟩

theorem StackSizeHint.ctor_spec (s : Nat) : (StackSizeHint.ctor s).size = s := rfl

end CppStd.Threads.Part01

import CppStd.Core
import CppStd.Text.Part01.Locale.Syn
import CppStd.Text.Part01.Locale.Locale

/-!
# [locale.categories.general]: general

Draft: `source/text.tex`, subclause [locale.categories.general]/1–3.

The standard categories contain families of facets; some of them format or
parse a datum for the iostream operators `<<` and `>>` as members `put()` and
`get()`. -/

namespace CppStd.Text.Part01

/-- [ios.base]: the members of `std::ios_base` that specify the format of a
datum: `flags()`, `precision()` and `width()`. -/
structure IOSBase where
  /-- `flags()`: the format flags. -/
  flags : Nat
  /-- `precision()`: the precision. -/
  precision : Nat
  /-- `width()`: the minimum field width. -/
  width : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [ios.base]: `ios_base::iostate` values. -/
inductive IOState where
  /-- `goodbit`. -/
  | good
  /-- `eofbit`. -/
  | eof
  /-- `failbit`. -/
  | fail
  /-- `badbit`. -/
  | bad
  deriving Repr, DecidableEq, Inhabited

/-- [locale.categories.general]/1: the formatting information that `put()`
and `get()` take from the `ios_base` argument, together with the `fill`
character and the locale imbued in the stream (`getloc()`), which facets
that need other facets use. -/
structure FormatContext (ω : Type) where
  /-- The `ios_base` argument. -/
  iosBase : IOSBase
  /-- The `fill` character argument of formatting facets: used to fill out
  the specified width where necessary. -/
  fill : Char
  /-- The locale imbued in the stream, `getloc()`. -/
  getloc : Locale ω
  deriving Inhabited

/-- [locale.categories.general]/1: a formatting (`put`) / parsing (`get`)
facet member for a datum of type `δ`: it writes the formatted datum as a
sequence of characters, or parses one from a sequence of characters. -/
structure PutGet (δ : Type) (ω : Type) where
  /-- `put(ctx, datum)`: writes the datum; no provision is made for error
  reporting ([locale.categories.general]/2). -/
  put : FormatContext ω → δ → List Char
  /-- `get(ctx, state, input)`: parses a datum from the input and returns
  the new `iostate`. -/
  get : FormatContext ω → IOState → List Char → Option δ × IOState

/-- [locale.categories.general]/2: the `get()` members ignore the incoming
`iostate` value and set it to `failbit` in case of a parse error. -/
def PutGet.GetSpec (f : PutGet δ ω) : Prop :=
  (∀ ctx s₁ s₂ input, (f.get ctx s₁ input).1 = (f.get ctx s₂ input).1) ∧
    ∀ ctx s input, (f.get ctx s input).1 = none → (f.get ctx s input).2 = .fail

/-- [locale.categories.general]/2: a parsing member that always fails to
parse conforms: it ignores the state and reports `failbit`. -/
def PutGet.alwaysFail : PutGet δ ω where
  put _ _ := []
  get _ _ _ := (none, .fail)

theorem PutGet.alwaysFail_getSpec : (PutGet.alwaysFail : PutGet δ ω).GetSpec := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ h => rfl⟩

/-- [locale.categories.general]/3: whether one virtual function calls another
is unspecified; only the results of `put` and `get` are specified. Hence a
facet is characterized, for the purposes of the library, by the results of its
members: two facets with the same results are interchangeable. -/
def PutGet.Interchangeable (f g : PutGet δ ω) : Prop :=
  (∀ ctx d, f.put ctx d = g.put ctx d) ∧ ∀ ctx s input, f.get ctx s input = g.get ctx s input

/-- Interchangeability is an equivalence relation. -/
theorem PutGet.Interchangeable.refl (f : PutGet δ ω) : f.Interchangeable f := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem PutGet.Interchangeable.symm {f g : PutGet δ ω} (h : f.Interchangeable g) : g.Interchangeable f :=
  ⟨fun ctx d => (h.1 ctx d).symm, fun ctx s input => (h.2 ctx s input).symm⟩

theorem PutGet.Interchangeable.trans {f g h : PutGet δ ω} (h1 : f.Interchangeable g)
    (h2 : g.Interchangeable h) : f.Interchangeable h :=
  ⟨fun ctx d => (h1.1 ctx d).trans (h2.1 ctx d), fun ctx s input => (h1.2 ctx s input).trans (h2.2 ctx s input)⟩

/-- Interchangeable facets both satisfy the `get()` specification or both
fail it. -/
theorem PutGet.interchangeable_getSpec {f g : PutGet δ ω} (h : f.Interchangeable g)
    (hf : f.GetSpec) : g.GetSpec := by
  refine ⟨fun ctx s₁ s₂ input => ?_, fun ctx s input hnone => ?_⟩
  · rw [← h.2 ctx s₁ input, ← h.2 ctx s₂ input]
    exact hf.1 ctx s₁ s₂ input
  · have h1 : (f.get ctx s input).1 = none := by rw [h.2 ctx s input]; exact hnone
    rw [← h.2 ctx s input]
    exact hf.2 ctx s input h1

end CppStd.Text.Part01

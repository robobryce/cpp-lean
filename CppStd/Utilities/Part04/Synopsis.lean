import CppStd.Utilities.Part04.Basic

/-!
# [variant.syn], [any.synop]: header synopses as data
-/

set_option autoImplicit false

namespace CppStd.Utilities.Part04

/-- Freestanding status of a synopsis declaration ([freestanding.item]),
as marked by the comments in [variant.syn] and [any.synop]. -/
inductive HeaderItemStatus where
  /-- Covered by a `// mostly freestanding` header comment. -/
  | freestanding
  /-- `// freestanding-deleted`: may be defined as deleted in a freestanding
  implementation. -/
  | freestandingDeleted
  /-- Declared in a header with no freestanding marking. -/
  | hosted
  deriving Repr, DecidableEq

/-- What kind of entity a synopsis line declares. -/
inductive HeaderItemKind where
  | classTemplate | classType | variableTemplate | aliasTemplate | variable | functionTemplate
  | function
  deriving Repr, DecidableEq

/-- One group of declarations in a header synopsis: the declared name, the
subclause that specifies it, the number of declarations (overloads or
specializations) the synopsis lists under that name and comment, whether
they are all declared `noexcept`, and the freestanding status. -/
structure HeaderItem where
  name : String
  owner : String
  kind : HeaderItemKind
  declarations : Nat
  noexcept : Bool
  status : HeaderItemStatus
  deriving Repr, DecidableEq

/-- [variant.syn]: the declarations of header `<variant>` (which is
`// mostly freestanding` and includes `<compare>`), in order. The eight
`get` overloads — the functions that throw `bad_variant_access` — are
`// freestanding-deleted`. -/
def variantSynopsis : List HeaderItem :=
  [ ⟨"variant", "variant.variant", .classTemplate, 1, false, .freestanding⟩,
    ⟨"variant_size", "variant.helper", .classTemplate, 3, false, .freestanding⟩,
    ⟨"variant_size_v", "variant.helper", .variableTemplate, 1, false, .freestanding⟩,
    ⟨"variant_alternative", "variant.helper", .classTemplate, 3, false, .freestanding⟩,
    ⟨"variant_alternative_t", "variant.helper", .aliasTemplate, 1, false, .freestanding⟩,
    ⟨"variant_npos", "variant.syn", .variable, 1, false, .freestanding⟩,
    ⟨"holds_alternative", "variant.get", .functionTemplate, 1, true, .freestanding⟩,
    ⟨"get<I>", "variant.get", .functionTemplate, 4, false, .freestandingDeleted⟩,
    ⟨"get<T>", "variant.get", .functionTemplate, 4, false, .freestandingDeleted⟩,
    ⟨"get_if<I>", "variant.get", .functionTemplate, 2, true, .freestanding⟩,
    ⟨"get_if<T>", "variant.get", .functionTemplate, 2, true, .freestanding⟩,
    ⟨"operator==", "variant.relops", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"operator!=", "variant.relops", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"operator<", "variant.relops", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"operator>", "variant.relops", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"operator<=", "variant.relops", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"operator>=", "variant.relops", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"operator<=>", "variant.relops", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"visit", "variant.visit", .functionTemplate, 2, false, .freestanding⟩,
    ⟨"monostate", "variant.monostate", .classType, 1, false, .freestanding⟩,
    ⟨"operator==(monostate, monostate)", "variant.monostate.relops", .function, 1, true,
      .freestanding⟩,
    ⟨"operator<=>(monostate, monostate)", "variant.monostate.relops", .function, 1, true,
      .freestanding⟩,
    ⟨"swap", "variant.specalg", .functionTemplate, 1, false, .freestanding⟩,
    ⟨"bad_variant_access", "variant.bad.access", .classType, 1, false, .freestanding⟩,
    ⟨"hash", "variant.hash", .classTemplate, 3, false, .freestanding⟩ ]

/-- [variant.syn]: the four ref-qualified signatures of each `get` family
(`&`, `&&`, `const&`, `const&&`): the result is a reference to (const)
`variant_alternative_t<I, variant<Types...>>` of the same kind as the
argument. Each pair is (argument is const, reference kind), which is also
the (const, reference kind) of the result. -/
def variantGetSignatures : List (Bool × RefKind) :=
  [(false, .lvalue), (false, .rvalue), (true, .lvalue), (true, .rvalue)]

/-- [variant.syn]: the `get` rows list exactly the signatures of
`variantGetSignatures`. -/
theorem variantSynopsis_get_count :
    ∀ it ∈ variantSynopsis, it.status = .freestandingDeleted →
      it.declarations = variantGetSignatures.length := by decide

/-- [variant.syn]: the freestanding-deleted declarations are exactly the
`get` function templates of [variant.get]. -/
theorem variantSynopsis_freestandingDeleted :
    (variantSynopsis.filter (·.status == .freestandingDeleted)).map (·.name)
      = ["get<I>", "get<T>"] := by decide

/-- [variant.syn]: total number of declarations in the synopsis. -/
theorem variantSynopsis_total : (variantSynopsis.map (·.declarations)).sum = 40 := by decide

/-- [any.synop]: the declarations of header `<any>` (which includes
`<initializer_list>` and `<typeinfo>` and carries no freestanding marking),
in order. -/
def anySynopsis : List HeaderItem :=
  [ ⟨"bad_any_cast", "any.bad.any.cast", .classType, 1, false, .hosted⟩,
    ⟨"any", "any.class", .classType, 1, false, .hosted⟩,
    ⟨"swap", "any.nonmembers", .function, 1, true, .hosted⟩,
    ⟨"make_any", "any.nonmembers", .functionTemplate, 2, false, .hosted⟩,
    ⟨"any_cast (reference operand)", "any.nonmembers", .functionTemplate, 3, false, .hosted⟩,
    ⟨"any_cast (pointer operand)", "any.nonmembers", .functionTemplate, 2, true, .hosted⟩ ]

/-- [any.synop]: the headers `<any>` includes. -/
def anySynopsisIncludes : List String := ["initializer_list", "typeinfo"]

/-- [variant.syn]: the header `<variant>` includes. -/
def variantSynopsisIncludes : List String := ["compare"]

/-- [any.synop]: the `noexcept` declarations of `<any>` are `swap` and the
pointer overloads of `any_cast`; the reference overloads (which throw
`bad_any_cast`) and `make_any` are not. -/
theorem anySynopsis_noexcept :
    (anySynopsis.filter (·.noexcept)).map (·.name) = ["swap", "any_cast (pointer operand)"] := by
  decide

/-- [any.synop]: nothing in `<any>` is freestanding. -/
theorem anySynopsis_hosted : ∀ it ∈ anySynopsis, it.status = .hosted := by decide

end CppStd.Utilities.Part04

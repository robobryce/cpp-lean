import CppStd.Numerics.Part08.Basic

/-!
# [simd.syn]: Header `<simd>` synopsis

The synopsis is a list of declarations of `namespace std::simd` followed by
the `using`-declarations of `namespace std`. It is recorded here as data: one
`SynEntry` per declaration (in order), with the subclause that specifies the
entity. The entities that this unit specifies (type traits, flags,
`simd-iterator`, `basic_vec`) are given real definitions in the other modules
of this unit and are related to the table by `modeledDecls`; the remaining
declarations are specified in subclauses outside this unit ([simd.reductions],
[simd.loadstore], [simd.permute], [simd.creation], [simd.alg], [simd.math],
[simd.bit], [simd.complex.math], [simd.mask.class], [simd.mask.reductions]).
-/

namespace CppStd.Numerics.Part08

/-- Kind of a declaration in the [simd.syn] synopsis. -/
inductive SynKind where
  /-- Function template or function (including `friend` functions). -/
  | function
  /-- Variable template or `inline constexpr` variable. -/
  | variable
  /-- Class template. -/
  | classTemplate
  /-- Alias template. -/
  | typeAlias
  /-- Deduction guide. -/
  | deductionGuide
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of the [simd.syn] synopsis. -/
structure SynEntry where
  /-- Unqualified name. -/
  name : String
  kind : SynKind
  /-- Label of the subclause that specifies the entity (the `// \ref{...}`
  comment preceding it in the synopsis). -/
  owner : String
  /-- Declared `noexcept`. -/
  noexcept : Bool
  /-- Declared `constexpr`. -/
  constexpr : Bool
  /-- Declared `consteval`. -/
  consteval : Bool
  /-- Has a `requires`-clause. -/
  hasRequiresClause : Bool
  /-- Has an `explicit`-specifier. -/
  hasExplicitSpecifier : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [simd.syn]: the declarations of `namespace std::simd`, in synopsis order. -/
def simdSynopsis : List SynEntry :=
  [ { name := "alignment", kind := SynKind.classTemplate, owner := "simd.traits", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "alignment_v", kind := SynKind.variable, owner := "simd.traits", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "rebind", kind := SynKind.classTemplate, owner := "simd.traits", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "rebind_t", kind := SynKind.typeAlias, owner := "simd.traits", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "resize", kind := SynKind.classTemplate, owner := "simd.traits", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "resize_t", kind := SynKind.typeAlias, owner := "simd.traits", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "flags", kind := SynKind.classTemplate, owner := "simd.flags", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "flag_default", kind := SynKind.variable, owner := "simd.flags", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "flag_convert", kind := SynKind.variable, owner := "simd.flags", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "flag_aligned", kind := SynKind.variable, owner := "simd.flags", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "flag_overaligned", kind := SynKind.variable, owner := "simd.flags", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "simd-iterator", kind := SynKind.classTemplate, owner := "simd.iterator", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "basic_vec", kind := SynKind.classTemplate, owner := "simd.class", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "vec", kind := SynKind.typeAlias, owner := "simd.class", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce", kind := SynKind.function, owner := "simd.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce", kind := SynKind.function, owner := "simd.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce", kind := SynKind.function, owner := "simd.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce", kind := SynKind.function, owner := "simd.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_min", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_min", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_max", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_max", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_min", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_min", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_max", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_max", kind := SynKind.function, owner := "simd.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "unchecked_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "unchecked_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_load", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "unchecked_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "unchecked_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "partial_store", kind := SynKind.function, owner := "simd.loadstore", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "zero_element", kind := SynKind.variable, owner := "simd.permute.static", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "uninit_element", kind := SynKind.variable, owner := "simd.permute.static", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "permute", kind := SynKind.function, owner := "simd.permute.static", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "permute", kind := SynKind.function, owner := "simd.permute.static", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "size", kind := SynKind.function, owner := "simd.permute.dynamic", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "size", kind := SynKind.function, owner := "simd.permute.dynamic", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "compress", kind := SynKind.function, owner := "simd.permute.mask", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "compress", kind := SynKind.function, owner := "simd.permute.mask", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "compress", kind := SynKind.function, owner := "simd.permute.mask", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "compress", kind := SynKind.function, owner := "simd.permute.mask", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "expand", kind := SynKind.function, owner := "simd.permute.mask", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "expand", kind := SynKind.function, owner := "simd.permute.mask", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "unchecked_gather_from", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "unchecked_gather_from", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_gather_from", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_gather_from", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "unchecked_scatter_to", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "unchecked_scatter_to", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_scatter_to", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "partial_scatter_to", kind := SynKind.function, owner := "simd.permute.memory", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := true, hasExplicitSpecifier := false },
    { name := "chunk", kind := SynKind.function, owner := "simd.creation", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "chunk", kind := SynKind.function, owner := "simd.creation", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "chunk", kind := SynKind.function, owner := "simd.creation", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "chunk", kind := SynKind.function, owner := "simd.creation", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "resize_t", kind := SynKind.function, owner := "simd.creation", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "resize_t", kind := SynKind.function, owner := "simd.creation", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "iota", kind := SynKind.variable, owner := "simd.creation", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "min", kind := SynKind.function, owner := "simd.alg", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "max", kind := SynKind.function, owner := "simd.alg", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "minmax", kind := SynKind.function, owner := "simd.alg", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "clamp", kind := SynKind.function, owner := "simd.alg", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "select", kind := SynKind.function, owner := "simd.alg", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "select", kind := SynKind.function, owner := "simd.alg", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "acos", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "asin", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "atan", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "atan2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "atan2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "atan2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cos", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sin", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "tan", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "acosh", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "asinh", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "atanh", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cosh", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sinh", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "tanh", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "exp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "exp2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "expm1", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "frexp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ilogb", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ldexp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "log", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "log10", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "log1p", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "log2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "logb", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "modf", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "scalbn", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "scalbln", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cbrt", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "abs", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "abs", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fabs", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hypot", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "pow", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "pow", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "pow", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sqrt", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "erf", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "erfc", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lgamma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "tgamma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ceil", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "floor", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "nearbyint", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "rint", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lrint", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "llrint", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "round", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lround", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "llround", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "trunc", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmod", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmod", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmod", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "remainder", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "remainder", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "remainder", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "remquo", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "remquo", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "remquo", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "copysign", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "copysign", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "copysign", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "nextafter", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "nextafter", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "nextafter", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fdim", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fdim", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fdim", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmax", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmax", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmax", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmin", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmin", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fmin", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fma", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lerp", kind := SynKind.function, owner := "simd.math", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lerp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lerp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lerp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lerp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lerp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "lerp", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "fpclassify", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isfinite", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isinf", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isnan", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isnormal", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "signbit", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isgreater", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isgreater", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isgreater", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isgreaterequal", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isgreaterequal", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isgreaterequal", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isless", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isless", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isless", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "islessequal", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "islessequal", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "islessequal", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "islessgreater", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "islessgreater", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "islessgreater", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isunordered", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isunordered", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "isunordered", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "assoc_laguerre", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "assoc_legendre", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "beta", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "beta", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "beta", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "comp_ellint_1", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "comp_ellint_2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "comp_ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "comp_ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "comp_ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_i", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_i", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_i", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_j", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_j", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_j", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_k", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_k", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_bessel_k", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_neumann", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_neumann", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cyl_neumann", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_1", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_1", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_1", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_2", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "ellint_3", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "expint", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "hermite", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "laguerre", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "legendre", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "riemann_zeta", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sph_bessel", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sph_legendre", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sph_neumann", kind := SynKind.function, owner := "simd.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "byteswap", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_reverse", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_ceil", kind := SynKind.function, owner := "simd.bit", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_floor", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "has_single_bit", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "shl", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "shl", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "shr", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "shr", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "rotl", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "rotl", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "rotr", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "rotr", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_repeat", kind := SynKind.function, owner := "simd.bit", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_repeat", kind := SynKind.function, owner := "simd.bit", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_width", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "countl_zero", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "countl_one", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "countr_zero", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "countr_one", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "popcount", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_compress", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_expand", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_compress", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "bit_expand", kind := SynKind.function, owner := "simd.bit", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "real", kind := SynKind.function, owner := "simd.complex.math", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "imag", kind := SynKind.function, owner := "simd.complex.math", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "abs", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "arg", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "norm", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "conj", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "proj", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "exp", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "log", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "log10", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sqrt", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sin", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "asin", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cos", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "acos", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "tan", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "atan", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "sinh", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "asinh", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "cosh", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "acosh", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "tanh", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "atanh", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "polar", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "pow", kind := SynKind.function, owner := "simd.complex.math", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "basic_mask", kind := SynKind.classTemplate, owner := "simd.mask.class", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "mask", kind := SynKind.typeAlias, owner := "simd.mask.class", noexcept := false, constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "all_of", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "any_of", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "none_of", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_count", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_min_index", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_max_index", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "all_of", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "any_of", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "none_of", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_count", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := true, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_min_index", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "reduce_max_index", kind := SynKind.function, owner := "simd.mask.reductions", noexcept := false, constexpr := true, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false } ]

/-- [simd.syn]: the `using simd::x;` declarations of `namespace std`, each
with the label of the subclause its group comment refers to. -/
def stdUsing : List (String × String) :=
  [ ("min", "simd.alg"),
    ("max", "simd.alg"),
    ("minmax", "simd.alg"),
    ("clamp", "simd.alg"),
    ("acos", "simd.math"),
    ("asin", "simd.math"),
    ("atan", "simd.math"),
    ("atan2", "simd.math"),
    ("cos", "simd.math"),
    ("sin", "simd.math"),
    ("tan", "simd.math"),
    ("acosh", "simd.math"),
    ("asinh", "simd.math"),
    ("atanh", "simd.math"),
    ("cosh", "simd.math"),
    ("sinh", "simd.math"),
    ("tanh", "simd.math"),
    ("exp", "simd.math"),
    ("exp2", "simd.math"),
    ("expm1", "simd.math"),
    ("frexp", "simd.math"),
    ("ilogb", "simd.math"),
    ("ldexp", "simd.math"),
    ("log", "simd.math"),
    ("log10", "simd.math"),
    ("log1p", "simd.math"),
    ("log2", "simd.math"),
    ("logb", "simd.math"),
    ("modf", "simd.math"),
    ("scalbn", "simd.math"),
    ("scalbln", "simd.math"),
    ("cbrt", "simd.math"),
    ("abs", "simd.math"),
    ("fabs", "simd.math"),
    ("hypot", "simd.math"),
    ("pow", "simd.math"),
    ("sqrt", "simd.math"),
    ("erf", "simd.math"),
    ("erfc", "simd.math"),
    ("lgamma", "simd.math"),
    ("tgamma", "simd.math"),
    ("ceil", "simd.math"),
    ("floor", "simd.math"),
    ("nearbyint", "simd.math"),
    ("rint", "simd.math"),
    ("lrint", "simd.math"),
    ("llrint", "simd.math"),
    ("round", "simd.math"),
    ("lround", "simd.math"),
    ("llround", "simd.math"),
    ("trunc", "simd.math"),
    ("fmod", "simd.math"),
    ("remainder", "simd.math"),
    ("remquo", "simd.math"),
    ("copysign", "simd.math"),
    ("nextafter", "simd.math"),
    ("fdim", "simd.math"),
    ("fmax", "simd.math"),
    ("fmin", "simd.math"),
    ("fma", "simd.math"),
    ("lerp", "simd.math"),
    ("fpclassify", "simd.math"),
    ("isfinite", "simd.math"),
    ("isinf", "simd.math"),
    ("isnan", "simd.math"),
    ("isnormal", "simd.math"),
    ("signbit", "simd.math"),
    ("isgreater", "simd.math"),
    ("isgreaterequal", "simd.math"),
    ("isless", "simd.math"),
    ("islessequal", "simd.math"),
    ("islessgreater", "simd.math"),
    ("isunordered", "simd.math"),
    ("assoc_laguerre", "simd.math"),
    ("assoc_legendre", "simd.math"),
    ("beta", "simd.math"),
    ("comp_ellint_1", "simd.math"),
    ("comp_ellint_2", "simd.math"),
    ("comp_ellint_3", "simd.math"),
    ("cyl_bessel_i", "simd.math"),
    ("cyl_bessel_j", "simd.math"),
    ("cyl_bessel_k", "simd.math"),
    ("cyl_neumann", "simd.math"),
    ("ellint_1", "simd.math"),
    ("ellint_2", "simd.math"),
    ("ellint_3", "simd.math"),
    ("expint", "simd.math"),
    ("hermite", "simd.math"),
    ("laguerre", "simd.math"),
    ("legendre", "simd.math"),
    ("riemann_zeta", "simd.math"),
    ("sph_bessel", "simd.math"),
    ("sph_legendre", "simd.math"),
    ("sph_neumann", "simd.math"),
    ("byteswap", "simd.bit"),
    ("bit_ceil", "simd.bit"),
    ("bit_floor", "simd.bit"),
    ("bit_reverse", "simd.bit"),
    ("has_single_bit", "simd.bit"),
    ("shl", "simd.bit"),
    ("shr", "simd.bit"),
    ("rotl", "simd.bit"),
    ("rotr", "simd.bit"),
    ("bit_repeat", "simd.bit"),
    ("bit_width", "simd.bit"),
    ("countl_zero", "simd.bit"),
    ("countl_one", "simd.bit"),
    ("countr_zero", "simd.bit"),
    ("countr_one", "simd.bit"),
    ("popcount", "simd.bit"),
    ("bit_compress", "simd.bit"),
    ("bit_expand", "simd.bit"),
    ("real", "simd.complex.math"),
    ("imag", "simd.complex.math"),
    ("arg", "simd.complex.math"),
    ("norm", "simd.complex.math"),
    ("conj", "simd.complex.math"),
    ("proj", "simd.complex.math"),
    ("polar", "simd.complex.math") ]

/-- [simd.overview]: the two deduction guides of `basic_vec`, which appear in
the class synopsis rather than in [simd.syn]. -/
def basicVecDeductionGuides : List SynEntry :=
  [ { name := "basic_vec", kind := SynKind.deductionGuide, owner := "simd.overview", noexcept := false,
      constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false },
    { name := "basic_vec", kind := SynKind.deductionGuide, owner := "simd.overview", noexcept := false,
      constexpr := false, consteval := false, hasRequiresClause := false, hasExplicitSpecifier := false } ]

/-! ## Consistency of the synopsis -/

set_option maxRecDepth 10000

theorem stdUsing_nodup : (stdUsing.map Prod.fst).Nodup := by decide

/-- Every name made available in `namespace std` is declared in
`namespace std::simd` by the synopsis, under the subclause its group names. -/
theorem stdUsing_declared : ∀ u ∈ stdUsing, ∃ e ∈ simdSynopsis, e.name = u.1 ∧ e.owner = u.2 := by
  decide

/-- The names imported for a group equal the names declared for that subclause
(algorithm, mathematical and bit-manipulation functions), except that the
customization point `select` is not imported and the complex functions
imported are exactly those whose names do not collide with a mathematical
function of [simd.math]. -/
def declaredNames (owner : String) : List String :=
  ((simdSynopsis.filter fun e => e.owner == owner).map (·.name)).eraseDups

/-- Two lists have the same elements. -/
def sameElems (a b : List String) : Bool :=
  a.eraseDups.all (b.contains ·) && b.eraseDups.all (a.contains ·)

theorem usingAlg_eq_declared :
    sameElems ((stdUsing.filter fun u => u.2 == "simd.alg").map Prod.fst)
      ((declaredNames "simd.alg").filter fun n => n != "select") := by decide

theorem usingMath_eq_declared :
    sameElems ((stdUsing.filter fun u => u.2 == "simd.math").map Prod.fst) (declaredNames "simd.math") := by
  decide

theorem usingBit_eq_declared :
    sameElems ((stdUsing.filter fun u => u.2 == "simd.bit").map Prod.fst) (declaredNames "simd.bit") := by
  decide

theorem usingComplex_eq_declared :
    sameElems ((stdUsing.filter fun u => u.2 == "simd.complex.math").map Prod.fst)
      ((declaredNames "simd.complex.math").filter fun n => !(declaredNames "simd.math").contains n) := by
  decide

/-- The subclauses that own synopsis entries. -/
def synopsisOwners : List String :=
  (simdSynopsis.map (·.owner)).eraseDups

/-- Each owner label names a subclause of [simd]. -/
theorem synopsisOwners_subset :
    ∀ o ∈ synopsisOwners, o ∈ ["simd.traits", "simd.flags", "simd.iterator", "simd.class",
      "simd.reductions", "simd.loadstore", "simd.permute.static", "simd.permute.dynamic",
      "simd.permute.mask", "simd.permute.memory", "simd.creation", "simd.alg", "simd.math", "simd.bit",
      "simd.complex.math", "simd.mask.class", "simd.mask.reductions"] := by decide
/-- No entry is both `constexpr` and `consteval`. -/
theorem synopsis_not_constexpr_consteval : ∀ e ∈ simdSynopsis, !(e.constexpr && e.consteval) := by
  decide
end CppStd.Numerics.Part08

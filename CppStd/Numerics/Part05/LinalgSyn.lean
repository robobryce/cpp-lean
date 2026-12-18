import CppStd.Core

/-!
# [linalg.overview], [linalg.syn]: Header `<linalg>` synopsis

Every declaration of the synopsis as data: the tag types and objects, the
class templates, the exposition-only helpers, the Givens result structs, and
all function templates.
-/

namespace CppStd.Numerics.Part05

/-! ## Tags -/

/-- [linalg.syn] synopsis, [linalg.tags.order]: the storage order tags
`column_major` and `row_major`. -/
inductive StorageOrder where
  | columnMajor | rowMajor
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis, [linalg.tags.triangle], [linalg.general]/3: the
triangle tags `upper_triangle` and `lower_triangle`. -/
inductive Triangle where
  | upper | lower
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis, [linalg.tags.diagonal], [linalg.general]/5: the
diagonal tags `implicit_unit_diagonal` and `explicit_diagonal`. -/
inductive DiagonalStorage where
  | implicitUnit | explicit
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: a tag: `struct NAME_t;` together with
`inline constexpr NAME_t NAME;`, and the subclause the synopsis refers to. -/
structure TagDecl where
  typeName : String
  objectName : String
  ref : String
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: the name of a storage-order tag object. -/
def StorageOrder.objectName : StorageOrder → String
  | .columnMajor => "column_major" | .rowMajor => "row_major"

/-- [linalg.syn] synopsis: the name of a triangle tag object. -/
def Triangle.objectName : Triangle → String
  | .upper => "upper_triangle" | .lower => "lower_triangle"

/-- [linalg.syn] synopsis: the name of a diagonal tag object. -/
def DiagonalStorage.objectName : DiagonalStorage → String
  | .implicitUnit => "implicit_unit_diagonal" | .explicit => "explicit_diagonal"

/-- [linalg.syn] synopsis: the six tag declarations, in synopsis order. -/
def tagDecls : List TagDecl :=
  ([StorageOrder.columnMajor, .rowMajor].map fun t =>
      ⟨t.objectName ++ "_t", t.objectName, "linalg.tags.order"⟩) ++
  ([Triangle.upper, .lower].map fun t =>
      ⟨t.objectName ++ "_t", t.objectName, "linalg.tags.triangle"⟩) ++
  ([DiagonalStorage.implicitUnit, .explicit].map fun t =>
      ⟨t.objectName ++ "_t", t.objectName, "linalg.tags.diagonal"⟩)

#guard tagDecls.map (·.typeName) =
  ["column_major_t", "row_major_t", "upper_triangle_t", "lower_triangle_t",
   "implicit_unit_diagonal_t", "explicit_diagonal_t"]

/-! ## Class templates and exposition-only helpers -/

/-- [linalg.syn] synopsis: a class template declaration
`template<class P...> class NAME;`. -/
structure ClassTemplateDecl where
  name : String
  tparams : List String
  ref : String
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: the four class templates, in synopsis order. -/
def classTemplates : List ClassTemplateDecl := [
  ⟨"layout_blas_packed", ["Triangle", "StorageOrder"], "linalg.layout.packed"⟩,
  ⟨"scaled_accessor", ["ScalingFactor", "NestedAccessor"], "linalg.scaled.scaledaccessor"⟩,
  ⟨"conjugated_accessor", ["NestedAccessor"], "linalg.conj.conjugatedaccessor"⟩,
  ⟨"layout_transpose", ["Layout"], "linalg.transp.layout.transpose"⟩]

/-- [linalg.syn] synopsis: how a template parameter of a function template is
introduced: `class`, or one of the exposition-only linear algebra argument
concepts of [linalg.helpers.concepts]. -/
inductive TConstraint where
  | class_ | inVector | outVector | inoutVector | inMatrix | outMatrix | inoutMatrix
  | possiblyPackedOutMatrix | inObject | outObject | inoutObject | scalar
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: the exposition-only concept a constraint names;
`none` for `class`. -/
def TConstraint.conceptName : TConstraint → Option String
  | .class_ => none
  | .inVector => some "in-vector" | .outVector => some "out-vector"
  | .inoutVector => some "inout-vector" | .inMatrix => some "in-matrix"
  | .outMatrix => some "out-matrix" | .inoutMatrix => some "inout-matrix"
  | .possiblyPackedOutMatrix => some "possibly-packed-out-matrix"
  | .inObject => some "in-object" | .outObject => some "out-object"
  | .inoutObject => some "inout-object" | .scalar => some "scalar"

/-- [linalg.syn] synopsis: all concept constraints, in the order the synopsis
declares the concepts. -/
def TConstraint.concepts : List TConstraint :=
  [.inVector, .outVector, .inoutVector, .inMatrix, .outMatrix, .inoutMatrix,
   .possiblyPackedOutMatrix, .inObject, .outObject, .inoutObject, .scalar]

/-- [linalg.syn] synopsis: the kind of an exposition-only helper declared in
the synopsis. -/
inductive ExposKind where
  /-- `template<class T> constexpr bool NAME = see below;` -/
  | boolVariableTemplate
  /-- `template<class T> concept NAME = see below;` -/
  | concept_
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: the exposition-only helpers of
[linalg.helpers.concepts], in synopsis order: *is-mdspan* and the eleven
concepts. Their definitions ("see below") are in [linalg.helpers.concepts]. -/
def exposHelpers : List (String × ExposKind) :=
  ("is-mdspan", .boolVariableTemplate) ::
    TConstraint.concepts.filterMap fun c => c.conceptName.map fun n => (n, .concept_)

#guard exposHelpers.length = 12
#guard exposHelpers.map (·.1) =
  ["is-mdspan", "in-vector", "out-vector", "inout-vector", "in-matrix", "out-matrix",
   "inout-matrix", "possibly-packed-out-matrix", "in-object", "out-object", "inout-object",
   "scalar"]

/-- [linalg.overview]/1: "The algorithms that access the elements of arrays
view those elements through `mdspan`": the argument concepts whose models are
`mdspan` specializations (each is defined in [linalg.helpers.concepts] in
terms of *is-mdspan*); `class` and *scalar* parameters are not arrays. -/
def TConstraint.viewsThroughMdspan : TConstraint → Bool
  | .class_ | .scalar => false
  | _ => true

/-- [linalg.syn] synopsis, [linalg.helpers.concepts]: whether the concept
admits writing through the parameter (its name has `out`). -/
def TConstraint.isOutput : TConstraint → Bool
  | .outVector | .inoutVector | .outMatrix | .inoutMatrix | .possiblyPackedOutMatrix
  | .outObject | .inoutObject => true
  | _ => false

/-- [linalg.syn] synopsis, [linalg.helpers.concepts]: whether the concept is
one of the matrix concepts. -/
def TConstraint.isMatrix : TConstraint → Bool
  | .inMatrix | .outMatrix | .inoutMatrix | .possiblyPackedOutMatrix => true
  | _ => false

/-! ## Givens rotation result -/

/-- [linalg.syn] synopsis: `template<class Real> struct
setup_givens_rotation_result { Real c; Real s; Real r; };` and its partial
specialization for `complex<Real>` `{ Real c; complex<Real> s; complex<Real>
r; }`: `c` always has the real type, `s` and `r` the scalar type (`Scalar` is
`Real` for the primary template and `complex<Real>` for the specialization). -/
structure SetupGivensRotationResult (Real Scalar : Type) where
  c : Real
  s : Scalar
  r : Scalar

/-- [linalg.syn] synopsis: the member declarations of the two
`setup_givens_rotation_result` structs: member name and whether its type is
`complex<Real>` (otherwise `Real`), for the primary template (`false`) and the
`complex<Real>` specialization (`true`). -/
def givensResultMembers (complexSpecialization : Bool) : List (String × Bool) :=
  [("c", false), ("s", complexSpecialization), ("r", complexSpecialization)]

/-! ## Function templates -/

/-- [linalg.syn] synopsis: a template parameter of a function template. -/
structure TParam where
  constraint : TConstraint
  name : String
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: the types that occur as parameter and return types
of the function templates. -/
inductive LType where
  /-- A template parameter, by name. -/
  | tparam (name : String)
  /-- A forwarding reference `P&&` to a template parameter. -/
  | fwdRef (name : String)
  /-- `complex<P>`. -/
  | complexOf (name : String)
  /-- `mdspan<ElementType, Extents, Layout, Accessor>`. -/
  | mdspan
  /-- `void`. -/
  | void
  /-- `auto` (deduced return type). -/
  | auto
  /-- `typename P::size_type`. -/
  | sizeTypeOf (name : String)
  /-- `setup_givens_rotation_result<Real>` (`false`) or
  `setup_givens_rotation_result<complex<Real>>` (`true`). -/
  | givensResult (complex : Bool)
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: a function parameter. -/
structure LParam where
  type : LType
  name : String
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: a function template declaration: name, template
parameters, return type, parameters, `constexpr`, `noexcept`, and the
subclause the preceding synopsis comment refers to. -/
structure LFn where
  name : String
  tparams : List TParam
  ret : LType
  params : List LParam
  isConstexpr : Bool
  isNoexcept : Bool
  ref : String
  deriving Repr, DecidableEq

/-- [linalg.syn] synopsis: function templates, part 1 of 3, in synopsis order. -/
def linalgFunctionsPart1 : List LFn := [
  ⟨"scaled", [⟨.class_, "ScalingFactor"⟩, ⟨.class_, "ElementType"⟩, ⟨.class_, "Extents"⟩, ⟨.class_, "Layout"⟩, ⟨.class_, "Accessor"⟩], .auto,
    [⟨.tparam "ScalingFactor", "alpha"⟩, ⟨.mdspan, "x"⟩], true, false, "linalg.scaled.scaled"⟩,
  ⟨"conjugated", [⟨.class_, "ElementType"⟩, ⟨.class_, "Extents"⟩, ⟨.class_, "Layout"⟩, ⟨.class_, "Accessor"⟩], .auto,
    [⟨.mdspan, "a"⟩], true, false, "linalg.conj.conjugated"⟩,
  ⟨"transposed", [⟨.class_, "ElementType"⟩, ⟨.class_, "Extents"⟩, ⟨.class_, "Layout"⟩, ⟨.class_, "Accessor"⟩], .auto,
    [⟨.mdspan, "a"⟩], true, false, "linalg.transp.transposed"⟩,
  ⟨"conjugate_transposed", [⟨.class_, "ElementType"⟩, ⟨.class_, "Extents"⟩, ⟨.class_, "Layout"⟩, ⟨.class_, "Accessor"⟩], .auto,
    [⟨.mdspan, "a"⟩], true, false, "linalg.conjtransposed"⟩,
  ⟨"setup_givens_rotation", [⟨.class_, "Real"⟩], .givensResult false,
    [⟨.tparam "Real", "a"⟩, ⟨.tparam "Real", "b"⟩], false, true, "linalg.algs.blas1.givens.lartg"⟩,
  ⟨"setup_givens_rotation", [⟨.class_, "Real"⟩], .givensResult true,
    [⟨.complexOf "Real", "a"⟩, ⟨.complexOf "Real", "b"⟩], false, true, "linalg.algs.blas1.givens.lartg"⟩,
  ⟨"apply_givens_rotation", [⟨.inoutVector, "InOutVec1"⟩, ⟨.inoutVector, "InOutVec2"⟩, ⟨.class_, "Real"⟩], .void,
    [⟨.tparam "InOutVec1", "x"⟩, ⟨.tparam "InOutVec2", "y"⟩, ⟨.tparam "Real", "c"⟩, ⟨.tparam "Real", "s"⟩], false, false, "linalg.algs.blas1.givens.rot"⟩,
  ⟨"apply_givens_rotation", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inoutVector, "InOutVec1"⟩, ⟨.inoutVector, "InOutVec2"⟩, ⟨.class_, "Real"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InOutVec1", "x"⟩, ⟨.tparam "InOutVec2", "y"⟩, ⟨.tparam "Real", "c"⟩, ⟨.tparam "Real", "s"⟩], false, false, "linalg.algs.blas1.givens.rot"⟩,
  ⟨"apply_givens_rotation", [⟨.inoutVector, "InOutVec1"⟩, ⟨.inoutVector, "InOutVec2"⟩, ⟨.class_, "Real"⟩], .void,
    [⟨.tparam "InOutVec1", "x"⟩, ⟨.tparam "InOutVec2", "y"⟩, ⟨.tparam "Real", "c"⟩, ⟨.complexOf "Real", "s"⟩], false, false, "linalg.algs.blas1.givens.rot"⟩,
  ⟨"apply_givens_rotation", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inoutVector, "InOutVec1"⟩, ⟨.inoutVector, "InOutVec2"⟩, ⟨.class_, "Real"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InOutVec1", "x"⟩, ⟨.tparam "InOutVec2", "y"⟩, ⟨.tparam "Real", "c"⟩, ⟨.complexOf "Real", "s"⟩], false, false, "linalg.algs.blas1.givens.rot"⟩,
  ⟨"swap_elements", [⟨.inoutObject, "InOutObj1"⟩, ⟨.inoutObject, "InOutObj2"⟩], .void,
    [⟨.tparam "InOutObj1", "x"⟩, ⟨.tparam "InOutObj2", "y"⟩], false, false, "linalg.algs.blas1.swap"⟩,
  ⟨"swap_elements", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inoutObject, "InOutObj1"⟩, ⟨.inoutObject, "InOutObj2"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InOutObj1", "x"⟩, ⟨.tparam "InOutObj2", "y"⟩], false, false, "linalg.algs.blas1.swap"⟩,
  ⟨"scale", [⟨.scalar, "Scalar"⟩, ⟨.inoutObject, "InOutObj"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InOutObj", "x"⟩], false, false, "linalg.algs.blas1.scal"⟩,
  ⟨"scale", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inoutObject, "InOutObj"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InOutObj", "x"⟩], false, false, "linalg.algs.blas1.scal"⟩,
  ⟨"copy", [⟨.inObject, "InObj"⟩, ⟨.outObject, "OutObj"⟩], .void,
    [⟨.tparam "InObj", "x"⟩, ⟨.tparam "OutObj", "y"⟩], false, false, "linalg.algs.blas1.copy"⟩,
  ⟨"copy", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inObject, "InObj"⟩, ⟨.outObject, "OutObj"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InObj", "x"⟩, ⟨.tparam "OutObj", "y"⟩], false, false, "linalg.algs.blas1.copy"⟩,
  ⟨"add", [⟨.inObject, "InObj1"⟩, ⟨.inObject, "InObj2"⟩, ⟨.outObject, "OutObj"⟩], .void,
    [⟨.tparam "InObj1", "x"⟩, ⟨.tparam "InObj2", "y"⟩, ⟨.tparam "OutObj", "z"⟩], false, false, "linalg.algs.blas1.add"⟩,
  ⟨"add", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inObject, "InObj1"⟩, ⟨.inObject, "InObj2"⟩, ⟨.outObject, "OutObj"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InObj1", "x"⟩, ⟨.tparam "InObj2", "y"⟩, ⟨.tparam "OutObj", "z"⟩], false, false, "linalg.algs.blas1.add"⟩,
  ⟨"dot", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"dot", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"dot", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩], .auto,
    [⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"dot", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩], .auto,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"dotc", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"dotc", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"dotc", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩], .auto,
    [⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"dotc", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩], .auto,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "v1"⟩, ⟨.tparam "InVec2", "v2"⟩], false, false, "linalg.algs.blas1.dot"⟩,
  ⟨"vector_two_norm", [⟨.inVector, "InVec"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.tparam "InVec", "v"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.nrm2"⟩,
  ⟨"vector_two_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec", "v"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.nrm2"⟩,
  ⟨"vector_two_norm", [⟨.inVector, "InVec"⟩], .auto,
    [⟨.tparam "InVec", "v"⟩], false, false, "linalg.algs.blas1.nrm2"⟩,
  ⟨"vector_two_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec"⟩], .auto,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec", "v"⟩], false, false, "linalg.algs.blas1.nrm2"⟩,
  ⟨"vector_abs_sum", [⟨.inVector, "InVec"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.tparam "InVec", "v"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.asum"⟩,
  ⟨"vector_abs_sum", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec", "v"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.asum"⟩,
  ⟨"vector_abs_sum", [⟨.inVector, "InVec"⟩], .auto,
    [⟨.tparam "InVec", "v"⟩], false, false, "linalg.algs.blas1.asum"⟩,
  ⟨"vector_abs_sum", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec"⟩], .auto,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec", "v"⟩], false, false, "linalg.algs.blas1.asum"⟩,
  ⟨"vector_idx_abs_max", [⟨.inVector, "InVec"⟩], .sizeTypeOf "InVec",
    [⟨.tparam "InVec", "v"⟩], false, false, "linalg.algs.blas1.iamax"⟩,
  ⟨"vector_idx_abs_max", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec"⟩], .sizeTypeOf "InVec",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec", "v"⟩], false, false, "linalg.algs.blas1.iamax"⟩,
  ⟨"matrix_frob_norm", [⟨.inMatrix, "InMat"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.matfrobnorm"⟩,
  ⟨"matrix_frob_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.matfrobnorm"⟩,
  ⟨"matrix_frob_norm", [⟨.inMatrix, "InMat"⟩], .auto,
    [⟨.tparam "InMat", "A"⟩], false, false, "linalg.algs.blas1.matfrobnorm"⟩,
  ⟨"matrix_frob_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩], .auto,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩], false, false, "linalg.algs.blas1.matfrobnorm"⟩,
  ⟨"matrix_one_norm", [⟨.inMatrix, "InMat"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.matonenorm"⟩,
  ⟨"matrix_one_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.matonenorm"⟩,
  ⟨"matrix_one_norm", [⟨.inMatrix, "InMat"⟩], .auto,
    [⟨.tparam "InMat", "A"⟩], false, false, "linalg.algs.blas1.matonenorm"⟩,
  ⟨"matrix_one_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩], .auto,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩], false, false, "linalg.algs.blas1.matonenorm"⟩,
  ⟨"matrix_inf_norm", [⟨.inMatrix, "InMat"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.matinfnorm"⟩,
  ⟨"matrix_inf_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.scalar, "Scalar"⟩], .tparam "Scalar",
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Scalar", "init"⟩], false, false, "linalg.algs.blas1.matinfnorm"⟩,
  ⟨"matrix_inf_norm", [⟨.inMatrix, "InMat"⟩], .auto,
    [⟨.tparam "InMat", "A"⟩], false, false, "linalg.algs.blas1.matinfnorm"⟩,
  ⟨"matrix_inf_norm", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩], .auto,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩], false, false, "linalg.algs.blas1.matinfnorm"⟩,
  ⟨"matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.gemv"⟩,
  ⟨"matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.gemv"⟩,
  ⟨"matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.gemv"⟩,
  ⟨"matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.gemv"⟩,
  ⟨"symmetric_matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.symv"⟩,
  ⟨"symmetric_matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.symv"⟩,
  ⟨"symmetric_matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.symv"⟩,
  ⟨"symmetric_matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.symv"⟩,
  ⟨"hermitian_matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.hemv"⟩,
  ⟨"hermitian_matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.hemv"⟩,
  ⟨"hermitian_matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.hemv"⟩,
  ⟨"hermitian_matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.hemv"⟩]

/-- [linalg.syn] synopsis: function templates, part 2 of 3, in synopsis order. -/
def linalgFunctionsPart2 : List LFn := [
  ⟨"triangular_matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.trmv"⟩,
  ⟨"triangular_matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutVec", "y"⟩], false, false, "linalg.algs.blas2.trmv"⟩,
  ⟨"triangular_matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutVector, "InOutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutVec", "y"⟩], false, false, "linalg.algs.blas2.trmv"⟩,
  ⟨"triangular_matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutVector, "InOutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutVec", "y"⟩], false, false, "linalg.algs.blas2.trmv"⟩,
  ⟨"triangular_matrix_vector_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.trmv"⟩,
  ⟨"triangular_matrix_vector_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutVec", "z"⟩], false, false, "linalg.algs.blas2.trmv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec", "b"⟩, ⟨.tparam "OutVec", "x"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec", "b"⟩, ⟨.tparam "OutVec", "x"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec", "b"⟩, ⟨.tparam "OutVec", "x"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inVector, "InVec"⟩, ⟨.outVector, "OutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InVec", "b"⟩, ⟨.tparam "OutVec", "x"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutVector, "InOutVec"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutVec", "b"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutVector, "InOutVec"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutVec", "b"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutVector, "InOutVec"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutVec", "b"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"triangular_matrix_vector_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutVector, "InOutVec"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutVec", "b"⟩], false, false, "linalg.algs.blas2.trsv"⟩,
  ⟨"matrix_rank_1_update", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"matrix_rank_1_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"matrix_rank_1_update_c", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"matrix_rank_1_update_c", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"matrix_rank_1_update", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"matrix_rank_1_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"matrix_rank_1_update_c", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"matrix_rank_1_update_c", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩], false, false, "linalg.algs.blas2.rank1"⟩,
  ⟨"symmetric_matrix_rank_1_update", [⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"symmetric_matrix_rank_1_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"hermitian_matrix_rank_1_update", [⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"hermitian_matrix_rank_1_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"symmetric_matrix_rank_1_update", [⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"symmetric_matrix_rank_1_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"hermitian_matrix_rank_1_update", [⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"hermitian_matrix_rank_1_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inVector, "InVec"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InVec", "x"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.symherrank1"⟩,
  ⟨"symmetric_matrix_rank_2_update", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"symmetric_matrix_rank_2_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"hermitian_matrix_rank_2_update", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"hermitian_matrix_rank_2_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"symmetric_matrix_rank_2_update", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"symmetric_matrix_rank_2_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"hermitian_matrix_rank_2_update", [⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"hermitian_matrix_rank_2_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inVector, "InVec1"⟩, ⟨.inVector, "InVec2"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InVec1", "x"⟩, ⟨.tparam "InVec2", "y"⟩, ⟨.tparam "InMat", "E"⟩, ⟨.tparam "OutMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas2.rank2"⟩,
  ⟨"matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.gemm"⟩,
  ⟨"matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.gemm"⟩,
  ⟨"matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.gemm"⟩,
  ⟨"matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.gemm"⟩,
  ⟨"symmetric_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"symmetric_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"symmetric_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"symmetric_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"symmetric_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"symmetric_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩]

/-- [linalg.syn] synopsis: function templates, part 3 of 3, in synopsis order. -/
def linalgFunctionsPart3 : List LFn := [
  ⟨"symmetric_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"symmetric_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"hermitian_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩], false, false, "linalg.algs.blas3.xxmm"⟩,
  ⟨"triangular_matrix_left_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "C"⟩], false, false, "linalg.algs.blas3.trmm"⟩,
  ⟨"triangular_matrix_left_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "C"⟩], false, false, "linalg.algs.blas3.trmm"⟩,
  ⟨"triangular_matrix_right_product", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "C"⟩], false, false, "linalg.algs.blas3.trmm"⟩,
  ⟨"triangular_matrix_right_product", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "C"⟩], false, false, "linalg.algs.blas3.trmm"⟩,
  ⟨"symmetric_matrix_rank_k_update", [⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"symmetric_matrix_rank_k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"hermitian_matrix_rank_k_update", [⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"hermitian_matrix_rank_k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"symmetric_matrix_rank_k_update", [⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"symmetric_matrix_rank_k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"hermitian_matrix_rank_k_update", [⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"hermitian_matrix_rank_k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.scalar, "Scalar"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "Scalar", "alpha"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rankk"⟩,
  ⟨"symmetric_matrix_rank_2k_update", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"symmetric_matrix_rank_2k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"hermitian_matrix_rank_2k_update", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"hermitian_matrix_rank_2k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"symmetric_matrix_rank_2k_update", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"symmetric_matrix_rank_2k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"hermitian_matrix_rank_2k_update", [⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"hermitian_matrix_rank_2k_update", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.inMatrix, "InMat3"⟩, ⟨.possiblyPackedOutMatrix, "OutMat"⟩, ⟨.class_, "Triangle"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "InMat3", "E"⟩, ⟨.tparam "OutMat", "C"⟩, ⟨.tparam "Triangle", "t"⟩], false, false, "linalg.algs.blas3.rank2k"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat1"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inMatrix, "InMat2"⟩, ⟨.outMatrix, "OutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat1", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InMat2", "B"⟩, ⟨.tparam "OutMat", "X"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_left_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩, ⟨.class_, "BinaryDivideOp"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩, ⟨.tparam "BinaryDivideOp", "divide"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩], false, false, "linalg.algs.blas3.trsm"⟩,
  ⟨"triangular_matrix_matrix_right_solve", [⟨.class_, "ExecutionPolicy"⟩, ⟨.inMatrix, "InMat"⟩, ⟨.class_, "Triangle"⟩, ⟨.class_, "DiagonalStorage"⟩, ⟨.inoutMatrix, "InOutMat"⟩], .void,
    [⟨.fwdRef "ExecutionPolicy", "exec"⟩, ⟨.tparam "InMat", "A"⟩, ⟨.tparam "Triangle", "t"⟩, ⟨.tparam "DiagonalStorage", "d"⟩, ⟨.tparam "InOutMat", "B"⟩], false, false, "linalg.algs.blas3.trsm"⟩]

/-- [linalg.syn] synopsis: every function template declared in namespace `std::linalg`,
in synopsis order. -/
def linalgFunctions : List LFn :=
  linalgFunctionsPart1 ++ linalgFunctionsPart2 ++ linalgFunctionsPart3

#guard linalgFunctions.length = 162

/-- [linalg.syn] synopsis: the template parameter names a type mentions. -/
def LType.mentions : LType → List String
  | .tparam n | .fwdRef n | .complexOf n | .sizeTypeOf n => [n]
  | .mdspan => ["ElementType", "Extents", "Layout", "Accessor"]
  | .givensResult _ => ["Real"]
  | _ => []

/-- [linalg.syn] synopsis: well-formedness of a declaration: every template
parameter name is distinct, every type mentioned is a declared template
parameter, and every template parameter is used by a function parameter (so
it is deducible). -/
def LFn.wellScoped (f : LFn) : Bool :=
  let names := f.tparams.map (·.name)
  names.eraseDups.length == names.length &&
  (f.ret.mentions ++ f.params.flatMap (·.type.mentions)).all names.contains &&
  names.all (f.params.flatMap (·.type.mentions)).contains

#guard linalgFunctions.all LFn.wellScoped

/-- [linalg.syn] synopsis: whether the declaration is the parallel overload:
its first template parameter is `class ExecutionPolicy` and its first
parameter is `ExecutionPolicy&& exec`. -/
def LFn.hasExecutionPolicy (f : LFn) : Bool :=
  f.tparams.head? == some ⟨.class_, "ExecutionPolicy"⟩ &&
  f.params.head? == some ⟨.fwdRef "ExecutionPolicy", "exec"⟩

/-- [linalg.syn] synopsis: the declaration with the execution-policy template
parameter and function parameter removed. -/
def LFn.withoutExecutionPolicy (f : LFn) : LFn :=
  { f with tparams := f.tparams.drop 1, params := f.params.drop 1 }

-- every parallel overload immediately follows its sequential counterpart
#guard (linalgFunctions.zip (linalgFunctions.drop 1)).all fun (a, b) =>
  !b.hasExecutionPolicy || b.withoutExecutionPolicy == a
-- the in-place transformations and `setup_givens_rotation` are the only
-- functions without a parallel overload
#guard ((linalgFunctions.zip (linalgFunctions.drop 1 ++ linalgFunctions.take 1)).filter
    fun (a, b) => !a.hasExecutionPolicy && !b.hasExecutionPolicy).map (·.1.name) =
  ["scaled", "conjugated", "transposed", "conjugate_transposed", "setup_givens_rotation",
   "setup_givens_rotation"]
#guard (linalgFunctions.filter (·.hasExecutionPolicy)).length = 78
-- only the in-place transformations are `constexpr`; only
-- `setup_givens_rotation` is `noexcept`
#guard ((linalgFunctions.filter (·.isConstexpr)).map (·.name)) =
  ["scaled", "conjugated", "transposed", "conjugate_transposed"]
#guard ((linalgFunctions.filter (·.isNoexcept)).map (·.name)) =
  ["setup_givens_rotation", "setup_givens_rotation"]
-- the Givens overloads return the result struct matching their argument type
#guard (linalgFunctions.filter (·.name == "setup_givens_rotation")).map
    (fun f => (f.params.map (·.type), f.ret)) =
  [([.tparam "Real", .tparam "Real"], .givensResult false),
   ([.complexOf "Real", .complexOf "Real"], .givensResult true)]

/-- [linalg.syn] synopsis: the constraint of the template parameter that is
the type of a function parameter, if its type is a template parameter. -/
def LFn.constraintOf (f : LFn) (p : LParam) : Option TConstraint :=
  match p.type with
  | .tparam n => (f.tparams.find? (·.name == n)).map (·.constraint)
  | _ => none

/-- [linalg.overview]/1: the parameters through which a function accesses the
elements of arrays: those whose type models an `mdspan`-based argument concept
or is spelled `mdspan<...>`. -/
def LFn.arrayParams (f : LFn) : List LParam :=
  f.params.filter fun p =>
    p.type == .mdspan || (f.constraintOf p).any TConstraint.viewsThroughMdspan

-- [linalg.overview]/1: every function of the synopsis other than
-- `setup_givens_rotation` takes at least one array, viewed through `mdspan`
#guard linalgFunctions.all fun f =>
  f.name == "setup_givens_rotation" || !f.arrayParams.isEmpty

/-- [linalg.syn] synopsis: the distinct function names, in order of first
declaration. -/
def linalgFunctionNames : List String := (linalgFunctions.map (·.name)).eraseDups

#guard linalgFunctionNames.length = 41

/-- [linalg.syn] synopsis: total number of declarations in the synopsis:
6 tag types and 6 tag objects, 4 class templates, 12 exposition-only helpers,
2 result structs and 162 function templates. -/
def linalgSynopsisSize : Nat :=
  2 * tagDecls.length + classTemplates.length + exposHelpers.length + 2 +
    linalgFunctions.length

#guard linalgSynopsisSize = 192

end CppStd.Numerics.Part05

import CppStd.Expressions.Part04.Common

/-!
# `sizeof` and `alignof` ([expr.sizeof], [expr.alignof])
-/

namespace CppStd.Expressions.Part04

variable (P : ExprParams)

/-- [expr.sizeof]/1: the operand of `sizeof` is either an expression (an
unevaluated operand) or a parenthesized `nofun-type-id`. -/
inductive SizeofOperand where
  /-- An unevaluated expression. -/
  | expr (e : TypedExpr)
  /-- A parenthesized `nofun-type-id`. -/
  | typeId (ty : QualType)

/-- [expr.sizeof]/1: `sizeof` shall not be applied to an expression that has
function or incomplete type, to the parenthesized name of such types, or to a
glvalue that designates a bit-field. -/
def SizeofOperand.valid (isBitField : TypedExpr → Bool) : SizeofOperand → Bool
  | .expr e => !(e.ty.ty.isFunction || !P.isComplete e.ty) && !(e.isGlvalue && isBitField e)
  | .typeId ty => !(ty.ty.isFunction || !P.isComplete ty)

/-- [expr.sizeof]/1: the size in bytes of a non-potentially-overlapping object
of a type; an implementation-defined quantity for fundamental types other than
the narrow character types. -/
structure SizeofParams extends ExprParams where
  /-- Size of a complete object type ([expr.sizeof]/1–2). -/
  sizeOf : QualType → Nat
  /-- [expr.sizeof]/1: the result of `sizeof` applied to any of the narrow
  character types is `1`. -/
  sizeOf_char : sizeOf (.unqual (.fundamental .char)) = 1
  sizeOf_signedChar : sizeOf (.unqual (.fundamental .signedChar)) = 1
  sizeOf_unsignedChar : sizeOf (.unqual (.fundamental .unsignedChar)) = 1
  /-- [expr.sizeof]/2: when applied to a reference type, the result is the size
  of the referenced type. -/
  sizeOf_reference : ∀ r, sizeOf (.mk {} (.reference .lvalue r)) = sizeOf r
  /-- [expr.sizeof]/2: when applied to an array of `n` elements, the result is
  `n` times the size of an element. -/
  sizeOf_array : ∀ e n, sizeOf (.mk {} (.array e (some n))) = n * sizeOf e

/-- [expr.sizeof]/5: the result of `sizeof` and `sizeof...` is a prvalue of
type `std::size_t`. -/
def sizeofResult (S : SizeofParams) : TypedExpr := ⟨.unqual (.fundamental S.sizeT), .prvalue⟩

theorem sizeofResult_prvalue (S : SizeofParams) : (sizeofResult S).isPrvalue := rfl

theorem sizeofResult_sizeT (S : SizeofParams) : (sizeofResult S).ty = .unqual (.fundamental S.sizeT) := rfl

/-- [expr.sizeof]/1: `sizeof` of an operand. -/
def sizeof (S : SizeofParams) : SizeofOperand → Nat
  | .expr e => S.sizeOf e.ty
  | .typeId ty => S.sizeOf ty

/-- [expr.sizeof]/3: `sizeof` depends only on the type of the operand: the
lvalue-to-rvalue, array-to-pointer and function-to-pointer conversions are
not applied. -/
theorem sizeof_expr_type (S : SizeofParams) (e e' : TypedExpr) (h : e.ty = e'.ty) :
    sizeof S (.expr e) = sizeof S (.expr e') := by simp [sizeof, h]

/-- [expr.sizeof]/2: the size of a potentially-overlapping subobject is the
size of its type (`sizeOf` is a function of the type only). -/
theorem sizeof_potentiallyOverlapping (S : SizeofParams) (q : QualType) (subobject : TypedExpr)
    (h : subobject.ty = q) : sizeof S (.expr subobject) = S.sizeOf q := by simp [sizeof, h]

/-- [expr.sizeof]/2: `sizeof` of an array of `n` elements of type `e` is
`n * sizeof e`. -/
theorem sizeof_array (S : SizeofParams) (e : QualType) (n : Nat) :
    sizeof S (.typeId (.mk {} (.array e (some n)))) = n * sizeof S (.typeId e) := S.sizeOf_array e n

/-- [expr.sizeof]/2: `sizeof` of a reference is the size of the referenced
type. -/
theorem sizeof_reference (S : SizeofParams) (r : QualType) :
    sizeof S (.typeId (.mk {} (.reference .lvalue r))) = sizeof S (.typeId r) := S.sizeOf_reference r

/-- [expr.sizeof]/4: the `identifier` in a `sizeof...` expression shall name a
pack; the operator yields the number of elements in the pack. -/
def sizeofPack (pack : List α) : Nat := pack.length

/-- [expr.sizeof]/4: a `sizeof...` expression is a pack expansion: it
expands to the number of elements of every pack in its operand list. -/
def sizeofPackExpansion (packs : List (List α)) : List Nat := packs.map sizeofPack

theorem sizeofPackExpansion_cons (p : List α) (ps : List (List α)) :
    sizeofPackExpansion (p :: ps) = p.length :: sizeofPackExpansion ps := rfl

/-! ### [expr.alignof] Alignof -/

/-- [expr.alignof]/1: an `alignof` expression yields the alignment requirement
of its operand type. The operand shall be a `nofun-type-id` representing a
complete object type, or an array thereof, or a reference to one of those
types. -/
def alignofOperandValid (P : ExprParams) : QualType → Bool
  | .mk _ (.reference _ r) => alignofOperandValid P r
  | .mk _ (.array e _) => P.isCompleteObject e
  | q => P.isCompleteObject q

/-- [expr.alignof]/1: the alignment requirement of the operand type. -/
def alignof (P : ExprParams) : QualType → Nat
  | .mk _ (.reference _ r) => alignof P r
  | .mk _ (.array e _) => P.alignOf e
  | q => P.alignOf q

/-- [expr.alignof]/2: the result is a prvalue of type `std::size_t`. -/
def alignofResult (P : ExprParams) : QualType := .unqual (.fundamental P.sizeT)

/-- [expr.alignof]/3: when `alignof` is applied to a reference type, the result
is the alignment of the referenced type. -/
theorem alignof_reference (P : ExprParams) (r : QualType) :
    alignof P (.mk {} (.reference .lvalue r)) = alignof P r := rfl

/-- [expr.alignof]/3: when `alignof` is applied to an array type, the result is
the alignment of the element type. -/
theorem alignof_array (P : ExprParams) (e : QualType) (n : Option Nat) :
    alignof P (.mk {} (.array e n)) = P.alignOf e := rfl

end CppStd.Expressions.Part04

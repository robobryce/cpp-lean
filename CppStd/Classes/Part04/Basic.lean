import CppStd.Core

/-!
# [class.compare] Comparisons — shared model

Vocabulary used by all subclauses of [class.compare]: comparison operators,
the class shape that defaulted comparisons inspect, operands, the interface
to overload resolution ([over.match]) and expression typing ([expr]), the
notion of a *usable* binary operator expression ([class.compare.default]/3)
and the expanded list of subobjects ([class.compare.default]/5).
-/

namespace CppStd.Classes.Part04

/-! ## Operators and comparison categories -/

/-- [class.compare.default]/1, [over.binary]: the comparison operators for
which an operator function can be defaulted: `==`, `!=`, `<`, `>`, `<=`,
`>=` ([expr.eq], [expr.rel]) and `<=>` ([expr.spaceship]). -/
inductive CompOp where
  | eq | ne | lt | gt | le | ge | spaceship
  deriving Repr, DecidableEq, Inhabited

/-- [class.spaceship]/1, /6: the comparison category types
`std::partial_ordering`, `std::weak_ordering`, `std::strong_ordering`
(owned by [cmp.categories.pre]). -/
inductive ComparisonCategory where
  | partialOrdering | weakOrdering | strongOrdering
  deriving Repr, DecidableEq, Inhabited

/-! ## Type classifiers -/

/-- [class.compare.default]/1: `some C` iff the type is exactly (unqualified)
class type `C` — the parameter form "of type `C`". -/
def classOf : QualType → Option EntityId
  | .mk ⟨false, false⟩ (.class_ c) => some c
  | _ => none

/-- [class.compare.default]/1: `some C` iff the type is exactly `const C&` —
the parameter form "of type `const C&`". -/
def constRefClassOf : QualType → Option EntityId
  | .mk _ (.reference .lvalue (.mk ⟨true, false⟩ (.class_ c))) => some c
  | _ => none

/-- [class.eq]/1, [class.compare.secondary]/2: the type is exactly `bool`
(not cv-qualified, not a reference). -/
def isBool : QualType → Bool
  | .mk ⟨false, false⟩ (.fundamental .bool) => true
  | _ => false

/-- [class.eq]/1: the type `bool` ([basic.fundamental]), the type of the
operand of `return true;`. -/
def boolType : QualType := .unqual (.fundamental .bool)

/-- [class.eq]/1: `bool` is recognised by `isBool`. -/
theorem isBool_boolType : isBool boolType = true := rfl

/-! ## Classes -/

/-- [class.compare.default]/2, /5: a direct non-static data member, as far as
defaulted comparisons are concerned: its declared type and whether it is
`mutable` ([dcl.stc]), which affects the type of the member access
expression on a const object ([expr.ref]). -/
structure DataMember where
  type : QualType
  isMutable : Bool := false

/-- [class.compare.default]/2, /5: the shape of a complete class `C` (owned by
[class.pre], [class.mem], [class.derived]): its direct base classes in the
order of the *base-specifier-list*, its direct non-static data members in
the order of the *member-specification*, and whether it has variant members
([class.union.anon]). -/
structure ClassInfo where
  bases : List EntityId
  members : List DataMember
  hasVariantMembers : Bool := false

/-- [class.compare.default]/2: some non-static data member of `C` is of
reference type. -/
def ClassInfo.hasReferenceMember (C : ClassInfo) : Bool :=
  C.members.any (·.type.ty.isReference)

/-- [class.compare.default]/2: a defaulted `<=>` or `==` operator function for
class `C` is defined as deleted if any non-static data member of `C` is of
reference type or `C` has variant members. The rule applies to those two
operators only. -/
def deletedByClassShape (op : CompOp) (C : ClassInfo) : Bool :=
  (op == .eq || op == .spaceship) && (C.hasReferenceMember || C.hasVariantMembers)

/-- [class.compare.default]/2: the rule does not apply to secondary
operators. -/
theorem deletedByClassShape_secondary (op : CompOp) (C : ClassInfo)
    (h₁ : op ≠ .eq) (h₂ : op ≠ .spaceship) : deletedByClassShape op C = false := by
  cases op <;> simp_all [deletedByClassShape]

/-- [class.compare.default]/2: a class with variant members has deleted
defaulted `==` and `<=>`. -/
theorem deletedByClassShape_variant (C : ClassInfo) (h : C.hasVariantMembers = true) :
    deletedByClassShape .eq C = true ∧ deletedByClassShape .spaceship C = true := by
  simp [deletedByClassShape, h]

/-! ## Operands, overload resolution, usable expressions -/

/-- [class.compare.default]/3, [class.spaceship]/1: an operand `a` of a binary
operator expression, abstracted to what the rules inspect: its
(non-reference) type and value category ([expr.prop]). -/
structure Operand where
  type : QualType
  category : ValueCategory := .lvalue

/-- [class.compare.default]/3: "`a` … is of class or enumeration type". -/
def Operand.isClassOrEnum (o : Operand) : Bool :=
  o.type.ty.isClass || o.type.ty.isEnum

/-- [class.compare.secondary]/3: how a rewritten candidate ([over.match.oper])
interprets `x @ y`: through `<=>` as `(x <=> y) @ 0` (or, reversed,
`0 @ (y <=> x)`), or through `==` as `!(x == y)` (or, reversed, `!(y == x)`). -/
inductive RewriteKind where
  | spaceship (reversed : Bool)
  | equality (reversed : Bool)
  deriving Repr, DecidableEq

/-- [class.compare.default]/3, [class.compare.secondary]/3: the candidate
selected by overload resolution (owned by [over.match]), with the properties
[class.compare] depends on. -/
structure Candidate where
  /-- `false` for a built-in candidate ([over.built]), which "is not a
  function". -/
  isFunction : Bool
  /-- The function is deleted ([dcl.fct.def.delete]). -/
  deleted : Bool := false
  /-- The function is accessible from the context in which overload
  resolution was performed ([class.access]). -/
  accessible : Bool := true
  /-- `some k` iff this is a rewritten candidate ([over.match.oper]). -/
  rewritten : Option RewriteKind := none
  /-- Type and value category of the call of this candidate on the
  (possibly reversed) operands; for a rewritten `<=>` candidate this is the
  operand `(x <=> y)` of the second overload resolution. -/
  call : Operand

/-- [over.match.general]/3 as used by [class.compare.default]/3: outcome of
overload resolution: no viable candidate, no unique best viable candidate, or
success with a selected candidate. -/
inductive OverloadResult where
  | noViable
  | ambiguous
  | selected (c : Candidate)

/-- [over.match.general]/4, used by [class.compare.default]/3: the selected
candidate "is either not a function, or is a function that is not deleted and
is accessible from the context in which overload resolution was performed". -/
def Candidate.usable (c : Candidate) : Bool :=
  !c.isFunction || (!c.deleted && c.accessible)

/-- [over.match.general]/4, used by [class.compare.default]/3: overload
resolution *results in a usable candidate* if it succeeds and the selected
candidate is usable. -/
def OverloadResult.usable : OverloadResult → Bool
  | .selected c => c.usable
  | _ => false

/-- [class.spaceship]/1: overload resolution "finds at least one viable
candidate". -/
def OverloadResult.hasViable : OverloadResult → Bool
  | .noViable => false
  | _ => true

/-- [class.spaceship]/1: a usable candidate is in particular a viable one, so
the second bullet's disjunction is not redundant only through its second
arm. -/
theorem OverloadResult.hasViable_of_usable (r : OverloadResult) (h : r.usable = true) :
    r.hasViable = true := by
  cases r <;> simp_all [usable, hasViable]

/-- [class.compare.default]/1, [class.compare.secondary]/3: the context of an
overload resolution performed for the implicit definition of a defaulted
comparison operator function: name lookups and access checks are performed
from a context equivalent to the *function-body* of `function`; if
`excludeFunction` is set, that function "is not considered as a candidate". -/
structure ResolutionContext where
  function : EntityId
  excludeFunction : Bool := false
  deriving Repr, DecidableEq

/-- [class.compare.default]/1: "Name lookups and access checks in the implicit
definition of a comparison operator function are performed from a context
equivalent to its *function-body*." -/
def implicitDefinitionContext (f : EntityId) : ResolutionContext := { function := f }

/-- The parts of the language that [class.compare] delegates to other
subclauses, as explicit parameters. -/
structure Semantics where
  /-- [over.match], [over.match.oper]: overload resolution as applied to
  `a @ b` from the given context. -/
  resolve : ResolutionContext → CompOp → Operand → Operand → OverloadResult
  /-- [expr.rel], [expr.eq], [expr.spaceship]: for operands neither of which
  is of class or enumeration type, whether `a @ b` is a valid expression. -/
  builtinValid : CompOp → Operand → Operand → Bool
  /-- [expr]: type and value category of the expression `a @ b`
  (after any rewrite), or `none` if the expression is ill-formed. -/
  exprOf : ResolutionContext → CompOp → Operand → Operand → Option Operand
  /-- [expr.static.cast]: the operand can be explicitly converted to the
  type using `static_cast`. -/
  staticCastable : Operand → QualType → Bool
  /-- [conv.general]: the operand can be implicitly converted to `bool`. -/
  implicitlyConvertibleToBool : Operand → Bool
  /-- [cmp.categories.pre]: whether a type is a comparison category type,
  and which. -/
  category : QualType → Option ComparisonCategory
  /-- [cmp.partialord], [cmp.weakord], [cmp.strongord]: the class types
  `std::partial_ordering`, `std::weak_ordering`, `std::strong_ordering`. -/
  categoryType : ComparisonCategory → CppType
  /-- The three class types are the comparison category types. -/
  category_categoryType : ∀ c, category (.unqual (categoryType c)) = some c

/-- [class.compare.default]/3: a binary operator expression `a @ b` is
*usable* if either `a` or `b` is of class or enumeration type and overload
resolution as applied to `a @ b` results in a usable candidate, or neither is
of class or enumeration type and `a @ b` is a valid expression. -/
def usable (S : Semantics) (ctx : ResolutionContext) (op : CompOp) (a b : Operand) : Bool :=
  if a.isClassOrEnum || b.isClassOrEnum then (S.resolve ctx op a b).usable
  else S.builtinValid op a b

/-- [class.compare.default]/3, first bullet. -/
theorem usable_of_classOrEnum (S : Semantics) (ctx : ResolutionContext) (op : CompOp)
    (a b : Operand) (h : a.isClassOrEnum = true ∨ b.isClassOrEnum = true) :
    usable S ctx op a b = (S.resolve ctx op a b).usable := by
  unfold usable; cases h <;> simp_all

/-- [class.compare.default]/3, second bullet. -/
theorem usable_of_not_classOrEnum (S : Semantics) (ctx : ResolutionContext) (op : CompOp)
    (a b : Operand) (ha : a.isClassOrEnum = false) (hb : b.isClassOrEnum = false) :
    usable S ctx op a b = S.builtinValid op a b := by
  simp [usable, ha, hb]

/-- [class.compare.secondary]/3: the operand `0` of the rewritten expression
`(x <=> y) @ 0`: a prvalue literal of type `int` ([lex.icon]). -/
def zeroOperand : Operand := { type := .unqual (.fundamental .int), category := .prvalue }

/-! ## The expanded list of subobjects ([class.compare.default]/5) -/

/-- [class.compare.default]/5: one step of the sequence of derived-to-base
conversions ([over.best.ics]), *class-member-access-expression*s and
*subscript-expression*s that forms `xᵢ` from `x`: conversion to the `i`-th
direct base, access to the `i`-th direct member, or subscript `[i]`. -/
inductive Step where
  | base (i : Nat)
  | member (i : Nat)
  | subscript (i : Nat)
  deriving Repr, DecidableEq

/-- [class.compare.default]/5: "any subobject of array type is recursively
expanded to the sequence of its elements, in the order of increasing
subscript". Returns, for each element, its subscripts (outermost first) and
its type. A non-array type is a single element with no subscripts. -/
def expandElems : QualType → List (List Nat × QualType)
  | .mk _ (.array elem (some n)) =>
    (List.range n).flatMap fun i => (expandElems elem).map fun p => (i :: p.1, p.2)
  | t => [([], t)]

/-- [class.compare.default]/5: an element `xᵢ` of the expanded list of
subobjects: the path from `x` and the declared type of the subobject. -/
structure Subobject where
  path : List Step
  type : QualType
  /-- The enclosing direct member is `mutable`. -/
  isMutable : Bool := false

/-- [class.compare.default]/5: the direct base class subobjects, in the order
of their declaration in the *base-specifier-list*. -/
def ClassInfo.baseSubobjects (C : ClassInfo) : List Subobject :=
  C.bases.zipIdx.map fun (b, i) => { path := [.base i], type := .unqual (.class_ b) }

/-- [class.compare.default]/5: the direct member subobjects, in the order of
their declaration in the *member-specification*, with arrays expanded. -/
def ClassInfo.memberSubobjects (C : ClassInfo) : List Subobject :=
  C.members.zipIdx.flatMap fun (m, i) =>
    (expandElems m.type).map fun p =>
      { path := .member i :: p.1.map .subscript, type := p.2, isMutable := m.isMutable }

/-- [class.compare.default]/5: the expanded list of subobjects for an object
of class `C`: bases, followed by members, arrays recursively expanded. Its
length is the draft's `n`. -/
def ClassInfo.subobjects (C : ClassInfo) : List Subobject :=
  C.baseSubobjects ++ C.memberSubobjects

/-- [class.compare.default]/5: `xᵢ` as an operand: an lvalue whose type is the
subobject's type, with the cv-qualification of `x` added ([expr.ref],
[expr.sub]; `mutable` members do not acquire `const`), references replaced
by the type referred to ([expr.type]). `objCV` is the cv-qualification of
`x`: `const` for parameters of type `const C&`, none for parameters of type
`C`. -/
def Subobject.operand (objCV : CV) (s : Subobject) : Operand :=
  let cv : CV := if s.isMutable then { objCV with const := false } else objCV
  match s.type with
  | .mk _ (.reference _ r) => { type := r, category := .lvalue }
  | t => { type := t.addCV cv, category := .lvalue }

/-- [class.compare.default]/5: `xᵢ` is an lvalue. -/
theorem Subobject.operand_lvalue (objCV : CV) (s : Subobject) :
    (s.operand objCV).category = .lvalue := by
  unfold Subobject.operand
  repeat' split
  all_goals rfl

/-- [class.compare.default]/1, /5: cv-qualification of the object `x` denoted
by a parameter of type `const C&` (const) or `C` (none). -/
def paramObjectCV : QualType → CV
  | .mk _ (.reference _ r) => r.cv
  | q => q.cv

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih, Nat.succ_mul, Nat.add_comm]

/-- [class.compare.default]/5: an array of `n` elements expands to `n` times
the expansion of its element type. -/
theorem expandElems_array_length (cv : CV) (e : QualType) (n : Nat) :
    (expandElems (.mk cv (.array e (some n)))).length = n * (expandElems e).length := by
  rw [expandElems]
  rw [length_flatMap_const _ _ (expandElems e).length (by intro a; simp)]
  simp

/-- [class.compare.default]/5: the list is the bases followed by the
members; the first `bases.length` elements are the base class subobjects. -/
theorem ClassInfo.subobjects_take_bases (C : ClassInfo) :
    C.subobjects.take C.bases.length = C.baseSubobjects := by
  simp [subobjects, baseSubobjects]

/-- [class.compare.default]/5: every base contributes exactly one element. -/
theorem ClassInfo.baseSubobjects_length (C : ClassInfo) :
    C.baseSubobjects.length = C.bases.length := by
  simp [baseSubobjects]

section Examples

private def intT : QualType := .unqual (.fundamental .int)
private def arr (t : QualType) (n : Nat) : QualType := .unqual (.array t (some n))

/-- `struct C : B0, B1 { int a; int m[2][3]; int z; };` -/
private def exC : ClassInfo :=
  { bases := [⟨10⟩, ⟨11⟩], members := [{ type := intT }, { type := arr (arr intT 3) 2 }, { type := intT }] }

-- [class.compare.default]/5: bases first, then members; arrays in increasing subscript order.
#guard exC.subobjects.map (·.path) =
  [[.base 0], [.base 1], [.member 0],
   [.member 1, .subscript 0, .subscript 0], [.member 1, .subscript 0, .subscript 1],
   [.member 1, .subscript 0, .subscript 2], [.member 1, .subscript 1, .subscript 0],
   [.member 1, .subscript 1, .subscript 1], [.member 1, .subscript 1, .subscript 2],
   [.member 2]]
#guard exC.subobjects.length = 10
-- [class.compare.default]/2
#guard deletedByClassShape .eq exC = false
#guard deletedByClassShape .spaceship
  { bases := [], members := [{ type := .unqual (.reference .lvalue intT) }] } = true
#guard deletedByClassShape .lt
  { bases := [], members := [{ type := .unqual (.reference .lvalue intT) }] } = false
#guard deletedByClassShape .eq { bases := [], members := [], hasVariantMembers := true } = true

end Examples

end CppStd.Classes.Part04

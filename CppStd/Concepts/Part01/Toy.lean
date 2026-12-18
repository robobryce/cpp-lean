import CppStd.Concepts.Part01.Types

/-!
# A small concrete `Lang` used to check the draft's examples

`toyLang` describes a program with the arithmetic types, pointers to
functions, and three classes: `S` (copyable, with its own `swap(S&, S&)
noexcept` found by ADL), `N::A` (a copyable aggregate) and `N::Proxy` (as in
the example of [concept.swappable]/5: constructible from `A&`, with
`friend void swap(Proxy, Proxy)`). It is deliberately simplified (it is test
data, not a model of the language): arithmetic types convert to each other,
a type converts to itself, and `common_reference_t` / `common_type_t` are
only provided for types that agree up to cv-qualifiers and references.
-/

namespace CppStd.Concepts.Part01
open CppStd

namespace Toy

/-- [concepts] test data: the class `S` with an ADL-visible `swap(S&, S&) noexcept`. -/
def S : QualType := .unqual (.class_ ⟨1⟩)
/-- [concepts] test data: `N::A` of [concept.swappable]/5. -/
def A : QualType := .unqual (.class_ ⟨2⟩)
/-- [concepts] test data: `N::Proxy` of [concept.swappable]/5. -/
def Proxy : QualType := .unqual (.class_ ⟨3⟩)
/-- [concepts] test data: `int`. -/
def int : QualType := .unqual (.fundamental .int)
/-- [concepts] test data: `long`. -/
def long : QualType := .unqual (.fundamental .long)
/-- [concepts] test data: `bool`. -/
def bool : QualType := .unqual (.fundamental .bool)
/-- [concepts] test data: `double`. -/
def double : QualType := .unqual (.fundamental .double)
/-- [concepts] test data: `void`. -/
def void : QualType := .unqual (.fundamental .void)
/-- [concepts] test data: `T&`. -/
def lref (q : QualType) : QualType := .unqual (.reference .lvalue q)
/-- [concepts] test data: `T&&`. -/
def rref (q : QualType) : QualType := .unqual (.reference .rvalue q)
/-- [concepts] test data: `const T`. -/
def const (q : QualType) : QualType := q.addCV .c
/-- [concepts] test data: `T[n]`. -/
def arr (q : QualType) (n : Nat) : QualType := .unqual (.array q (some n))
/-- [concepts] test data: pointer to function `R(*)(Params...)`. -/
def fnPtr (r : QualType) (ps : List QualType) : QualType :=
  .unqual (.pointer (.unqual (.function r ps false {} none false)))

/-- [concepts] test data: two types agree up to cv-qualifiers and references, or are
both arithmetic. -/
def compatible (s d : QualType) : Bool :=
  decide (removeCVRef s = removeCVRef d) ||
  ((removeCVRef s).ty.isArithmetic && (removeCVRef d).ty.isArithmetic)

/-- [concepts] test data for [conv.general]: an expression with `decltype((E))` = `s`
converts to `d`. -/
def conv (s d : QualType) : Bool :=
  compatible s d &&
  match d.ty with
  | .reference .lvalue r =>
    r.cv.const || (isLvalueReference s && decide (removeReference s = r))
  | .reference .rvalue r =>
    if removeCVRef s = removeCVRef d then
      !isLvalueReference s && (r.cv.const || !(removeReference s).cv.const)
    else true
  | .array .. => false
  | .function .. => false
  | _ => true

/-- [concepts] test data: `N::Proxy` or something implicitly convertible to it (a
non-const lvalue `A`). -/
def proxyArg (e : ExprTy) : Bool :=
  decide (e.ty.removeCV = Proxy) ||
  (decide (e.ty = A) && decide (e.cat = .lvalue))

/-- [concepts] test data: a non-const lvalue of type `q`. -/
def isLv (q : QualType) (e : ExprTy) : Bool := decide (e.ty = q) && decide (e.cat = .lvalue)

end Toy

open Toy in
/-- [concepts] test data: the toy program described in the module docstring. -/
def toyLang : Lang where
  isBaseOf b d := d.ty.isClass && decide (d.removeCV = b.removeCV)
  isConvertible := conv
  staticCastValid d e := conv e.decltypeParen d
  commonReference a b :=
    if removeCVRef a = removeCVRef b then
      if isLvalueReference a && isLvalueReference b then
        some (lref (.mk ((removeReference a).cv.union (removeReference b).cv) (removeCVRef a).ty))
      else some (removeCVRef a)
    else none
  commonType a b := if removeCVRef a = removeCVRef b then some (removeCVRef a) else none
  isNothrowDestructible T := (isObject T && !T.ty.isArray) || T.ty.isReference
  isConstructible T args :=
    match args with
    | [] => isObject T
    | [a] => conv a T
    | _ => false
  isNothrowMoveConstructible _ := true
  isNothrowMoveAssignable _ := true
  varDefWellFormed _ T := isObject T && !T.cv.const
  braceInitValid T := isObject T
  binop op l r :=
    match op with
    | .assign =>
      if l.cat = .lvalue && !l.ty.cv.const && !l.ty.ty.isArray && compatible l.ty r.ty then
        some (lref l.ty)
      else none
    | _ => if l.ty.ty.isArithmetic && r.ty.ty.isArithmetic then some bool else none
  lnot e := if e.ty.ty.isArithmetic then some bool else none
  invokeResult F args :=
    match (removeCVRef F).ty with
    | .pointer (.mk _ (.function ret params false _ _ _)) =>
      if params.length = args.length &&
          (args.zip params).all (fun p => conv (ExprTy.declval p.1).decltypeParen p.2) then
        some ret
      else none
    | _ => none
  adlSwap e₁ e₂ :=
    if isLv S e₁ && isLv S e₂ then some true
    else if proxyArg e₁ && proxyArg e₂ && !(isLv A e₁ && isLv A e₂) then some false
    else none
  isLiteral _ := true
  moveAssignsConstant _ _ := true
  moveInitsConstant _ _ := true

end CppStd.Concepts.Part01

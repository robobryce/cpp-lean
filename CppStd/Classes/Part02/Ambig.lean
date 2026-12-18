import CppStd.Classes.Part02.Model

/-!
# [class.mem.ambig] Ambiguity resolution
-/

namespace CppStd.Classes.Part02

/-- The two interpretations of a `member-declaration` in which a `type-name`
is enclosed in parentheses ([class.mem.ambig]/1). -/
inductive MemberDeclInterpretation where
  /-- A function with an unnamed parameter: `A(t1);` declares a
  constructor of `A` with a parameter of type `t1`. -/
  | functionWithUnnamedParam
  /-- A member with redundant parentheses around the `declarator-id`:
  `typedef A(t2);` declares `t2` as an alias for `A`. -/
  | memberWithParenthesizedDeclaratorId
  deriving Repr, DecidableEq

/-- The `decl-specifier-seq` of the member-declaration, as relevant here. -/
structure DeclSpecs where
  /-- Contains `friend`. -/
  hasFriend : Bool := false
  /-- Contains a `decl-specifier` that is not permitted for a constructor
  (e.g. `typedef`, `static`, `constexpr`). -/
  hasNonConstructorSpec : Bool := false
  deriving Repr, DecidableEq

/-- The name before the parenthesized `type-name`: either the
injected-class-name of the enclosing class or another `type-name`. -/
structure AmbigMemberDecl where
  /-- The leading name. -/
  leadingName : String
  /-- Whether `leadingName` is the injected-class-name of the enclosing
  class (or class template). -/
  isInjectedClassName : Bool := false
  /-- The `decl-specifier-seq`. -/
  specs : DeclSpecs := {}
  deriving Repr, DecidableEq

/-- [class.mem.ambig]/1: the former interpretation is chosen if it declares a
function whose name is the injected-class-name of the enclosing class and
the `decl-specifier-seq` contains neither `friend` nor a `decl-specifier`
not permitted for a constructor; otherwise the latter is chosen. -/
def AmbigMemberDecl.resolve (d : AmbigMemberDecl) : MemberDeclInterpretation :=
  if d.isInjectedClassName && !d.specs.hasFriend && !d.specs.hasNonConstructorSpec then
    .functionWithUnnamedParam
  else
    .memberWithParenthesizedDeclaratorId

/-- `struct A { A(t1); };` declares a constructor with an unnamed parameter
of type `int`, not a data member named `t1`. -/
example : ({ leadingName := "A", isInjectedClassName := true } : AmbigMemberDecl).resolve
    = .functionWithUnnamedParam := by decide

/-- The declaration `typedef A(t2);`. -/
def aTypedefT2 : AmbigMemberDecl :=
  { leadingName := "A", isInjectedClassName := true, specs := { hasNonConstructorSpec := true } }

/-- `typedef A(t2);` declares `t2` as an alias for `A`. -/
example : aTypedefT2.resolve = .memberWithParenthesizedDeclaratorId := by decide

/-- The declaration `friend A(A);`. -/
def aFriendDecl : AmbigMemberDecl :=
  { leadingName := "A", isInjectedClassName := true, specs := { hasFriend := true } }

/-- A `friend` declaration also forces the latter interpretation. -/
example : aFriendDecl.resolve = .memberWithParenthesizedDeclaratorId := by decide

/-- If the leading name is not the injected-class-name, the latter
interpretation is chosen. -/
example : ({ leadingName := "t" } : AmbigMemberDecl).resolve = .memberWithParenthesizedDeclaratorId := by
  decide

/-- The disambiguation is purely syntactic and can yield an ill-formed
interpretation: `A(u1);` is interpreted as a constructor declaration whose
parameter type is a placeholder for a deduced class type, which cannot
appear in this context ([dcl.type.class.deduct]). -/
def resolvesToIllFormed (d : AmbigMemberDecl) (paramIsDeducedClassPlaceholder : Bool) : Bool :=
  d.resolve == .functionWithUnnamedParam && paramIsDeducedClassPlaceholder

/-- `A(u1);` with `template<class> struct u1;`: error. -/
example : resolvesToIllFormed { leadingName := "A", isInjectedClassName := true } true := by decide

/-- `A(t1);` with `typedef int t1;`: fine. -/
example : !resolvesToIllFormed { leadingName := "A", isInjectedClassName := true } false := by decide

end CppStd.Classes.Part02

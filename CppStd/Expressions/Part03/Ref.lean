import CppStd.Expressions.Part03.TypeConv

/-!
# [expr.ref] Class member access
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard (rules.find? "class-member-access-expression").map (·.alts.length) == some 4
#guard rules.find? "class-member-access-expression" == some ⟨"class-member-access-expression", "expr.ref", [
  [.nt "postfix-expression", .t ".", .opt (.t "template"), .nt "id-expression"],
  [.nt "postfix-expression", .t ".", .nt "splice-expression"],
  [.nt "postfix-expression", .t "->", .opt (.t "template"), .nt "id-expression"],
  [.nt "postfix-expression", .t "->", .nt "splice-expression"]]⟩
#guard (rules.find? "id-expression").map (·.alts) ==
  some [[.nt "unqualified-id"], [.nt "qualified-id"], [.nt "pack-index-expression"]]

/-- The form of the id-expression of a class member access. -/
inductive IdForm where
  /-- An unqualified-id, possibly preceded by `template`. -/
  | unqualified (template : Bool) (name : String)
  /-- A qualified-id `C::m` or `C::template m`; a qualified-id never performs
  virtual dispatch. -/
  | qualified (template : Bool) (name : String)
  /-- A splice-expression `[: splice-specifier :]`. -/
  | splice (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The name designated by the id-expression. -/
def IdForm.name : IdForm → String
  | .unqualified _ n | .qualified _ n | .splice n => n

/-- Why a class member access is ill-formed. -/
inductive RefError where
  /-- The object expression has class type but the member is not found. -/
  | notMember (cls : EntityId) (name : String)
  /-- The object expression is not of class type and the id-expression does
  not name a destructor ([expr.ref]/2.1). -/
  | notClassAndNotDtor
  /-- The class of the object expression is incomplete ([expr.ref]/2.2). -/
  | incompleteClass (cls : EntityId)
  /-- The member found is a nested type, a destructor of another class, or an
  enumerator accessed through `->`. -/
  | badMemberKind (kind : MemberKind)
  /-- A non-static member accessed without an object expression of appropriate
  class type ([expr.ref]/5), e.g. from a static member function. -/
  | noObject (m : Member)
  /-- A static member accessed with `->` on something not of class type
  ([expr.ref]/4.2) or a member of a class not usable through the object
  expression. -/
  | badStaticAccess (m : Member)
  /-- `E1.E2` names a member of an ambiguous base or an ambiguous set of
  members ([expr.ref]/6). -/
  | ambiguous (name : String)
  /-- The object expression's class and the member's class are unrelated. -/
  | unrelatedClass (object : EntityId) (member : EntityId)
  deriving Inhabited

/-- Why a class member access has undefined behavior. -/
inductive RefUB where
  /-- The class of `E1` and the class of `E2` are not the same and the member
  belongs to an ambiguous base class `B` of `E1` ([expr.ref]/6). -/
  | ambiguousBase (C D B : EntityId) (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- A class member access expression `E1.E2` or `E1->E2`. -/
structure MemberAccess where
  /-- `E1`. -/
  object : Expr
  /-- Whether the operator is `->` (`false`: `.`). -/
  arrow : Bool
  /-- `E2`. -/
  id : IdForm
  deriving Inhabited

def ClassGraph.declarers (g : ClassGraph) (C : EntityId) (n : String) : List (Member × EntityId) :=
  (g.subobjects C).filterMap fun p =>
    match pathClass? p with
    | none => none
    | some c => (g.member? c n).map (fun m => (m, c))

/-- [expr.ref]/6: the lookup succeeds when exactly one subobject declares the
member and fails (ambiguity) otherwise. -/
def ClassGraph.lookupMember (g : ClassGraph) (C : EntityId) (n : String) : Option (Member × EntityId) :=
  match g.declarers C n with
  | [x] => some x
  | _ => none

/-- A member name is ambiguous in `C` if it is declared in more than one
subobject of `C`. -/
def ClassGraph.isAmbiguousMember (g : ClassGraph) (C : EntityId) (n : String) : Bool :=
  (g.declarers C n).length > 1

theorem ClassGraph.isAmbiguousMember_iff (g : ClassGraph) (C : EntityId) (n : String) :
    g.isAmbiguousMember C n = true ↔ (g.declarers C n).length > 1 := by
  simp [ClassGraph.isAmbiguousMember]

/-- A unique declaration is found. -/
theorem ClassGraph.lookupMember_unique (g : ClassGraph) (C : EntityId) (n : String) (x : Member × EntityId)
    (h : g.declarers C n = [x]) : g.lookupMember C n = some x := by
  simp [ClassGraph.lookupMember, h]

/-- Nothing declared: not found, not ambiguous. -/
theorem ClassGraph.lookupMember_none (g : ClassGraph) (C : EntityId) (n : String)
    (h : g.declarers C n = []) : g.lookupMember C n = none ∧ g.isAmbiguousMember C n = false := by
  simp [ClassGraph.lookupMember, ClassGraph.isAmbiguousMember, h]

/-- The pointee of a pointer type, if any. -/
def QualType.pointee? (q : QualType) : Option QualType :=
  match q.ty with
  | .pointer p => some p
  | _ => none

/-- The class of the object expression, after applying `->` ([expr.ref]/2). -/
def MemberAccess.objectClass (E : Env) (a : MemberAccess) : Except RefError EntityId :=
  if a.arrow then
    match (QualType.pointee? a.object.ty) with
    | some p => match CppType.classId? p.ty with
      | some c => return c
      | none => throw RefError.notClassAndNotDtor
    | none => throw RefError.notClassAndNotDtor
  else
    match CppType.classId? a.object.ty.ty with
    | some c => return c
    | none => throw .notClassAndNotDtor

/-- [expr.ref]/2: `E1.E2` is a dot and `E1` is of class type `C`, or a `->`
whose `E1` is of pointer to class type `C`. -/
theorem MemberAccess.objectClass_dot (E : Env) (e : Expr) (c : EntityId)
    (h : e.ty = .mk {} (CppType.class_ c)) :
    (MemberAccess.objectClass E ⟨e, false, .unqualified false "m"⟩) = Except.ok c := by
  simp [MemberAccess.objectClass, h, CppType.classId?, QualType.ty]
  rfl

theorem MemberAccess.objectClass_arrow (E : Env) (e : Expr) (c : EntityId)
    (h : e.ty = QualType.ptrTo (.mk {} (CppType.class_ c))) :
    MemberAccess.objectClass E ⟨e, true, .unqualified false "m"⟩ = Except.ok c := by
  simp [MemberAccess.objectClass, h, CppType.classId?, QualType.ptrTo, QualType.pointee?, QualType.ty]
  rfl

/-- [expr.ref]/2: an object expression not of class type (after `->`) is
ill-formed unless `E2` names a destructor. -/
theorem MemberAccess.objectClass_notClass (E : Env) (e : Expr)
    (h : CppType.classId? e.ty.ty = none) :
    MemberAccess.objectClass E ⟨e, false, .unqualified false "m"⟩ = Except.error RefError.notClassAndNotDtor := by
  simp [MemberAccess.objectClass, h]
  rfl

/-- The member access `E1.E2` is well-formed: the class is complete,
`E2` names a member of the class of `E1` or of a base class, the lookup is
unambiguous, and the member is a data member or member function that may be
accessed through an object expression. -/
def checkMemberAccess (E : Env) (a : MemberAccess) : Except RefError (Member × EntityId) := do
  let C ← a.objectClass E
  if E.graph.isComplete C then
    if E.graph.isAmbiguousMember C a.id.name then
      throw (.ambiguous a.id.name)
    else
      match E.graph.lookupMember C a.id.name with
      | none => throw (.notMember C a.id.name)
      | some (m, D) =>
        match m.kind with
        | .nestedType | .enumerator | .directBaseClass _ _ => throw (.badMemberKind m.kind)
        | .staticDataMember | .staticMemberFunction | .overloadSet true => return (m, D)
        | .nonStaticDataMember | .nonStaticMemberFunction | .overloadSet false =>
          if E.graph.isBase D C then return (m, D)
          else throw (.unrelatedClass C D)
  else throw (.incompleteClass C)

/-- The declared type of the member, with the cv-qualification of the object
expression added for a non-static data member ([expr.ref]/1: a non-static
data member of an object of type `cv C` has type `cv T`). -/
def MemberAccess.resultType (a : MemberAccess) (m : Member) : QualType :=
  match m.kind with
  | .nonStaticDataMember =>
    if a.arrow then m.ty.addCV (QualType.cv (QualType.referent a.object.ty))
    else m.ty.addCV (QualType.cv a.object.ty)
  | _ => m.ty

/-- [expr.ref]/1: `E1.E2` is an lvalue if `E2` names a non-static data member
and `E1` is an lvalue (for `->`, `*E1` is an lvalue when the pointee is an
object type), or a static data member or enumerator; an xvalue if `E2` names
a non-static data member and `E1` is an xvalue (e.g. a prvalue of class type
used with `.`); otherwise a prvalue. -/
def MemberAccess.resultCategory (a : MemberAccess) (m : Member) : ValueCategory :=
  match m.kind with
  | .staticDataMember | .enumerator => .lvalue
  | .nonStaticDataMember =>
    if a.arrow || a.object.isLvalue || a.object.isPrvalue then .lvalue else .xvalue
  | _ => .prvalue

/-- A static data member is an lvalue regardless of the object expression. -/
theorem MemberAccess.resultCategory_static (a : MemberAccess) (m : Member)
    (h : m.kind = .staticDataMember) : a.resultCategory m = .lvalue := by simp [MemberAccess.resultCategory, h]

/-- A non-static data member of an lvalue object is an lvalue ([expr.ref]/1). -/
theorem MemberAccess.resultCategory_lvalue (a : MemberAccess) (m : Member)
    (h : m.kind = .nonStaticDataMember) (hl : a.object.isLvalue = true) :
    a.resultCategory m = .lvalue := by simp [MemberAccess.resultCategory, h, hl]

/-- A non-static data member of an xvalue object is an xvalue ([expr.ref]/1). -/
theorem MemberAccess.resultCategory_xvalue (a : MemberAccess) (m : Member)
    (h : m.kind = .nonStaticDataMember) (ha : a.arrow = false) (hx : a.object.isXvalue = true) :
    a.resultCategory m = .xvalue := by
  have hcx : a.object.cat = .xvalue := by
    simpa only [Expr.isXvalue] using
      (beq_iff_eq (a := a.object.cat) (b := ValueCategory.xvalue)).mp hx
  simp [MemberAccess.resultCategory, h, hcx, ha, Expr.isLvalue, Expr.isPrvalue]

/-- A non-static data member accessed through `->` is an lvalue. -/
theorem MemberAccess.resultCategory_arrow (a : MemberAccess) (m : Member)
    (h : m.kind = .nonStaticDataMember) (ha : a.arrow = true) :
    a.resultCategory m = .lvalue := by simp [MemberAccess.resultCategory, h, ha]

/-- A member function call designation is a prvalue. -/
theorem MemberAccess.resultCategory_memberFunction (a : MemberAccess) (m : Member)
    (h : m.kind = .nonStaticMemberFunction) : a.resultCategory m = .prvalue := by
  simp [MemberAccess.resultCategory, h]

/-- The type of a member access is the member's type qualified by the object
expression's cv-qualification. -/
theorem MemberAccess.resultType_nonStatic_dot (a : MemberAccess) (m : Member)
    (h : m.kind = .nonStaticDataMember) (ha : a.arrow = false) (c : CV)
    (ho : a.object.ty = .mk c (CppType.class_ 1)) :
    a.resultType m = m.ty.addCV c := by simp [MemberAccess.resultType, h, ho, ha, QualType.cv]

/-- Undefined behavior ([expr.ref]/6): the class of `E1` is `C`, the member
is declared in class `D`, and `D` is (or is derived from) an ambiguous base
`B` of `C`. -/
def MemberAccess.ambiguousBaseUB (E : Env) (a : MemberAccess) (D B : EntityId) : Option RefUB :=
  match a.objectClass E with
  | .ok C =>
    if E.graph.isAmbiguousBase B C && (D == B || E.graph.isBase B D) then
      some (.ambiguousBase C D B a.id.name)
    else none
  | .error _ => none

/-- A member declared in an ambiguous base is reached through an ambiguous
subobject: undefined behavior. -/
theorem MemberAccess.ambiguousBaseUB_intro (E : Env) (a : MemberAccess) (C D B : EntityId)
    (hC : a.objectClass E = Except.ok C) (hB : E.graph.isAmbiguousBase B C = true)
    (hD : (D == B || E.graph.isBase B D) = true) : a.ambiguousBaseUB E D B = some (.ambiguousBase C D B a.id.name) := by
  simp [MemberAccess.ambiguousBaseUB, hC, hB, hD]

/-- With a well-formed object expression there is no such undefined behavior
when `B` is not ambiguous. -/
theorem MemberAccess.ambiguousBaseUB_none (E : Env) (a : MemberAccess) (C D B : EntityId)
    (hC : a.objectClass E = Except.ok C) (hB : E.graph.isAmbiguousBase B C = false) :
    a.ambiguousBaseUB E D B = none := by
  simp [MemberAccess.ambiguousBaseUB, hC, hB]

/-! ### Examples -/

/-- The example class graph: `C` (1) has a public base `B` (2) declaring a
data member `x` and a static data member `s`; `C` declares a member function
`f`; `V` (3) declares `v`; `D1` (4) has base `V`; `Diamond` (5) has bases
`V` and `D1`, so `v` is declared in two subobjects of `Diamond`. -/
def voidFn : QualType := .mk {} (CppType.function (.mk {} (CppType.fundamental .void)) [] false {} none false)
def intT : QualType := .mk {} (CppType.fundamental .int)

def ExampleGraph : ClassGraph where
  classList := [cls 1, cls 2, cls 3, cls 4, cls 5]
  info := fun c =>
    match c.id with
    | 1 => { bases := [⟨cls 2, .publ, false⟩],
             polymorphic := true,
             members := [⟨"f", .nonStaticMemberFunction, voidFn, false, false⟩] }
    | 2 => { members := [⟨"x", .nonStaticDataMember, intT, false, false⟩,
                        ⟨"s", .staticDataMember, intT, false, false⟩] }
    | 3 => { members := [⟨"v", .nonStaticDataMember, intT, false, false⟩] }
    | 4 => { bases := [⟨cls 3, .publ, false⟩] }
    | 5 => { bases := [⟨cls 3, .publ, false⟩, ⟨cls 4, .publ, false⟩] }
    | _ => {}

/-- The environment of the examples. -/
def exampleRefEnv : Env := { graph := ExampleGraph, enumInfo := fun _ => { isScoped := false } }

/-- The data member `x` of the example. -/
def xm : Member := ⟨"x", .nonStaticDataMember, intT, false, false⟩

/-- The success value of a check, for the `#guard` examples. -/
def result? : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

/-- The error of a check, for the `#guard` examples. -/
def err? : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-! In the example the class `C` has an unambiguous base `B` that declares
`x`; `E1.x` with `E1` of type `C` lvalue is well-formed and found in `B`;
through a pointer to `C` as well; an unknown name is ill-formed. -/
#guard ExampleGraph.isBase (cls 2) (cls 1)
#guard (ExampleGraph.lookupMember (cls 1) "x").map (·.2) == some (cls 2)
#guard !ExampleGraph.isAmbiguousMember (cls 1) "x"
#guard ((ExampleGraph.lookupMember (cls 1) "x")).map (fun r => r.1.name) == some "x"

example : checkMemberAccess exampleRefEnv ⟨Expr.ofType (.mk {} (CppType.class_ 1)) .lvalue, false, .unqualified false "x"⟩ =
    Except.ok (xm, cls 2) := rfl
example : (checkMemberAccess exampleRefEnv ⟨Expr.ofType (QualType.ptrTo (.mk {} (CppType.class_ 1))) .prvalue, true, .unqualified false "x"⟩).map (fun r => (r.1.name, r.2)) =
    Except.ok ("x", cls 2) := rfl
example : checkMemberAccess exampleRefEnv ⟨Expr.ofType (.mk {} (CppType.class_ 1)) .lvalue, false, .unqualified false "zzz"⟩ =
    Except.error (RefError.notMember (cls 1) "zzz") := rfl

/-! `E1.s` where `s` is a static data member is an lvalue even when `E1` is
a prvalue; `c.f` designates a member function, a prvalue; `x` through a `const`
lvalue of type `C` has type `const int`. -/
#guard MemberAccess.resultCategory ⟨Expr.ofType (.mk {} (CppType.class_ 1)) .prvalue, false, .unqualified false "s"⟩
  ⟨"s", .staticDataMember, intT, false, false⟩ == .lvalue
#guard MemberAccess.resultCategory ⟨Expr.ofType (.mk {} (CppType.class_ 1)) .lvalue, false, .unqualified false "f"⟩
  ⟨"f", .nonStaticMemberFunction, voidFn, false, false⟩ == .prvalue
example : MemberAccess.resultType ⟨Expr.ofType (.mk CV.c (CppType.class_ 1)) .lvalue, false, .unqualified false "x"⟩ xm =
    .mk CV.c (CppType.fundamental .int) := rfl

/-! The diamond: `v` is found in two subobjects of `Diamond`, so the lookup is
ambiguous and `d.v` is ill-formed; `V` is an ambiguous base of `Diamond`,
while `B` is an unambiguous base of `C`. -/
#guard (ExampleGraph.declarers (cls 5) "v").length == 2
#guard ExampleGraph.isAmbiguousMember (cls 5) "v"
#guard (ExampleGraph.lookupMember (cls 5) "v").isNone
example : checkMemberAccess exampleRefEnv ⟨Expr.ofType (.mk {} (CppType.class_ 5)) .lvalue, false, .unqualified false "v"⟩ =
    Except.error (RefError.ambiguous "v") := rfl
#guard ExampleGraph.isAmbiguousBase (cls 3) (cls 5)
#guard !ExampleGraph.isAmbiguousBase (cls 2) (cls 1)
#guard ((MemberAccess.ambiguousBaseUB exampleRefEnv ⟨Expr.ofType (.mk {} (CppType.class_ 5)) .lvalue, false, .unqualified false "v"⟩ (cls 3) (cls 3)).isSome)

end CppStd.Expressions.Part03

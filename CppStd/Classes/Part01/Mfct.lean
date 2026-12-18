import CppStd.Classes.Part01.MemLayout

/-!
# [class.mfct] Member functions and [class.mfct.non.static] Non-static member functions
-/

namespace CppStd.Classes.Part01

/-! ## [class.mfct]/1–2 – definitions in the class, inline-ness -/

/-- Where a member function definition appears and how the function is
declared, as far as [class.mfct]/1 is concerned. -/
structure MemberFunctionDecl where
  /-- The function is attached to the global module ([module.unit]). -/
  attachedToGlobalModule : Bool := true
  /-- The function is defined ([dcl.fct.def]) in its class definition. -/
  definedInClass : Bool := false
  /-- Declared with the `inline` specifier ([dcl.inline]). -/
  declaredInline : Bool := false
  /-- Declared `constexpr` ([dcl.constexpr]). -/
  declaredConstexpr : Bool := false
  /-- Declared `consteval` ([dcl.constexpr]). -/
  declaredConsteval : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- [class.mfct]/1 (note): a member function is inline if it is defined in
its class definition (when attached to the global module), or if it is
declared `inline`, `constexpr`, or `consteval`. -/
def MemberFunctionDecl.isInline (d : MemberFunctionDecl) : Bool :=
  (d.attachedToGlobalModule && d.definedInClass) || d.declaredInline || d.declaredConstexpr ||
    d.declaredConsteval

/-- [class.mfct]/1: "If a member function is attached to the global module and
is defined in its class definition, it is inline." -/
theorem MemberFunctionDecl.inline_of_definedInClass (d : MemberFunctionDecl)
    (h : d.attachedToGlobalModule = true) (h' : d.definedInClass = true) : d.isInline = true := by
  simp [MemberFunctionDecl.isInline, h, h']

/-- [class.mfct]/1 note: a function attached to a named module and defined in
its class is not thereby inline (only the explicit specifiers make it so). -/
theorem MemberFunctionDecl.notInline_of_notDefined (d : MemberFunctionDecl)
    (h : d.attachedToGlobalModule = false ∨ d.definedInClass = false)
    (h' : d.declaredInline = false) (h'' : d.declaredConstexpr = false)
    (h''' : d.declaredConsteval = false) : d.isInline = false := by
  simp only [MemberFunctionDecl.isInline, h', h'', h''', Bool.or_false, Bool.false_or]
  cases h with
  | inl hl => simp [hl]
  | inr hr => simp [hr]

/-- [class.mfct]/1 example: `struct X { typedef int T; static T count; void f(T); };`
and `void X::f(T t = count) { }` defined outside the class. -/
def exX : MemberFunctionDecl :=
  { attachedToGlobalModule := true, definedInClass := false, declaredInline := false }

/-- The example's out-of-class definition is not inline. -/
example : exX.isInline = false := by decide

/-- The scope in which a name used in the definition of a member function is
looked up ([basic.lookup], [class.member.lookup]). -/
inductive LookupContext where
  /-- The scope of the class `X` (the `X::` qualification; members such as
  typedefs and static data members are found here). -/
  | classScope (cls : String)
  /-- The enclosing (global) scope. -/
  | outerScope (name : String)
  deriving DecidableEq, Repr

/-- A name found by lookup, with where it was found. -/
inductive FoundName where
  /-- A typedef member `T` of the class. -/
  | typedefMember (cls name : String)
  /-- A static data member of the class. -/
  | staticDataMember (cls name : String)
  /-- A member function of the class. -/
  | memberFunction (cls name : String)
  /-- An entity of the outer scope. -/
  | outer (name : String)
  deriving DecidableEq, Repr

/-- [class.mfct]/2 (example): the definition `void X::f(T t = count) { }`
inhabits the global scope, but the notation `X::f` puts the function in the
scope of `X`; within the definition, `T` refers to the typedef member `T`
and `count` to the static data member `count` declared in `X`.
Lookup goes through the class scope first, then the outer scope. -/
def lookupInMemberDefinition (ctx : LookupContext) (name : String) : FoundName :=
  match ctx with
  | .classScope cls => .outer name
  | .outerScope _ => .outer name

/-- The members of the example class `X` that are found by lookup from a
member function definition qualified with `X::`. -/
def exXMembers : String → Option FoundName
  | "T" => some (.typedefMember "X" "T")
  | "count" => some (.staticDataMember "X" "count")
  | "f" => some (.memberFunction "X" "f")
  | _ => none

/-- Lookup of a name from within the definition of `X::f`: the class members
shadow the outer scope. -/
def lookupFromXFunction (name : String) : FoundName :=
  (exXMembers name).getD (.outer name)

/- `T` refers to the typedef member `T` declared in class `X`. -/
example : lookupFromXFunction "T" = FoundName.typedefMember "X" "T" := by decide
/- The default argument `count` refers to the static data member `count`. -/
example : lookupFromXFunction "count" = FoundName.staticDataMember "X" "count" := by decide
/- A name not declared in `X` is found in the outer scope. -/
example : lookupFromXFunction "t" = FoundName.outer "t" := by decide

/-! ## [class.mfct]/3 – local classes -/

/-- [class.mfct]/3: "Member functions of a local class shall be defined inline
in their class definition, if they are defined at all." -/
def localClassMemberFunctionRule (isLocalClass : Bool) (isDefined : Bool) (definedInClass : Bool) :
    Requirement :=
  ⟨!(isLocalClass && isDefined && !definedInClass), Conformance.illFormed⟩

/-- A defined member function of a local class must be defined in the class. -/
example : ¬ (localClassMemberFunctionRule true true false).holds := by simp [localClassMemberFunctionRule]
/-- A member function of a local class that is only declared is fine. -/
example : (localClassMemberFunctionRule true false false).holds := by simp [localClassMemberFunctionRule]
/-- A non-local class may define its members outside the class. -/
example : (localClassMemberFunctionRule false true false).holds := by simp [localClassMemberFunctionRule]

/-! ## [class.mfct]/4 – typedef for a function type -/

/-- A function type as declared through a typedef ([dcl.fct], [dcl.typedef]):
return type, whether the implicit object parameter is cv-qualified and
whether the function is const. -/
structure FunctionType where
  ret : String := "void"
  /-- The parameter list, as source text. -/
  params : String := ""
  /-- Trailing cv-qualifier on the function declarator (`() const`). -/
  cv : CV := {}
  deriving DecidableEq, Repr, Inhabited

/-- A member function declared either with a function declarator or with a
typedef for a function type ([class.mfct]/4 note). -/
structure MemberFunction where
  name : String
  /-- The declarator is a typedef-name for a function type. -/
  viaTypedef : Bool := false
  /-- The typedef's type (when `viaTypedef`) or the written function type. -/
  ty : FunctionType := {}
  deriving DecidableEq, Repr, Inhabited

/-- [class.mfct]/4 note: "The resulting member function has exactly the same
type as it would have if the function declarator were provided explicitly." -/
theorem MemberFunction.type_independent_of_typedef (f : MemberFunction) :
    (f.ty : FunctionType) = ({ name := f.name, viaTypedef := false, ty := f.ty } : MemberFunction).ty := rfl

/-- [class.mfct]/4 example: `typedef void fv();`. -/
def fv : FunctionType := {}
/-- [class.mfct]/4 example: `typedef void fvc() const;`. -/
def fvc : FunctionType := { cv := CV.c }
/-- `fv memfunc1;` is equivalent to `void memfunc1();`. -/
def memfunc1 : MemberFunction := { name := "memfunc1", viaTypedef := true, ty := fv }
/-- `void memfunc2();`. -/
def memfunc2 : MemberFunction := { name := "memfunc2", ty := fv }
/-- `fvc memfunc3;` is equivalent to `void memfunc3() const;`. -/
def memfunc3 : MemberFunction := { name := "memfunc3", viaTypedef := true, ty := fvc }

/- `memfunc1` and `memfunc2` have the same type and `memfunc3` is const. -/
example : memfunc1.ty = memfunc2.ty := by decide
example : memfunc3.ty = { cv := CV.c } := by decide

/-! ## [class.mfct.non.static]/1–3 – non-static member functions -/

/-- The syntactic form of a call of a non-static member function
([class.mfct.non.static]/1). -/
inductive CallSyntax where
  /-- Class member access syntax `x.f()` or `p->f()` ([expr.ref]). -/
  | memberAccess
  /-- Function call syntax `f()` from within the class or a derived class
  ([expr.call]). -/
  | unqualifiedCall (fromWithin : EntityId)
  deriving DecidableEq, Repr, Inhabited

/-- [class.mfct.non.static]/1: a non-static member function may be called for an
object of its class type, or of a class derived from it, using the class
member access syntax; and directly using function call syntax from within its
class, a class derived from its class, or a member thereof. -/
def mayCallNonStatic (objectClass : EntityId) (derivedFrom : EntityId → EntityId → Bool)
    (memberOf : EntityId → EntityId → Bool) (f : MemberFunction) (fClass : EntityId)
    (form : CallSyntax) : Bool :=
  match form with
  | .memberAccess =>
      objectClass == fClass || derivedFrom objectClass fClass || memberOf objectClass fClass
  | .unqualifiedCall caller =>
      caller == fClass || derivedFrom caller fClass || memberOf caller fClass

/-- A function of class `A` can be called on an object of `A` or of a class
derived from `A`; a function of `B` cannot be called on an unrelated `A` object. -/
example :
    mayCallNonStatic (EntityId.mk 1) (fun a b => a == EntityId.mk 2 && b == EntityId.mk 1)
      (fun _ _ => false) { name := "f", ty := fv } (EntityId.mk 1) CallSyntax.memberAccess = true := by simp [mayCallNonStatic]
example :
    mayCallNonStatic (EntityId.mk 2) (fun a b => a == EntityId.mk 2 && b == EntityId.mk 1)
      (fun _ _ => false) { name := "g", ty := fv } (EntityId.mk 3) CallSyntax.memberAccess = false := by simp [mayCallNonStatic]

/-- The type of the `this` pointer of an implicit object member function
([expr.prim.this]): `cv T*`, `cv T&` or `cv T&&` depending on the
cv-qualifier-seq and the ref-qualifier. -/
inductive ThisPointerType where
  /-- No ref-qualifier: `cv T*`. -/
  | pointer (cv : CV)
  /-- `&` ref-qualifier: `cv T&`. -/
  | lvalueRef (cv : CV)
  /-- `&&` ref-qualifier: `cv T&&`. -/
  | rvalueRef (cv : CV)
  deriving DecidableEq, Repr

/-- [class.mfct.non.static]/2: the cv-qualifiers of an implicit object member
function determine the cv-qualification of its `this` pointer and the
ref-qualifier its kind. -/
def thisPointerType (cv : CV) (ref : RefQualifier) : ThisPointerType :=
  match ref with
  | none => .pointer cv
  | some .lvalue => .lvalueRef cv
  | some .rvalue => .rvalueRef cv

/- `void f() const &;` has a `const T&` this-pointer; `void f();` has `T*`. -/
example : thisPointerType CV.c (some .lvalue) = ThisPointerType.lvalueRef CV.c := by decide
example : thisPointerType {} none = ThisPointerType.pointer {} := by decide

/-- [class.mfct.non.static]/2: both the cv-qualifiers and the ref-qualifier
affect overload resolution ([over.match.funcs]): two implicit object member
functions differ in their implicit object parameter type iff their
cv-qualifier-seqs or ref-qualifiers differ. -/
def implicitObjectParamType (cv : CV) (ref : RefQualifier) : CV × RefQualifier := (cv, ref)

/-- Overload resolution distinguishes functions by the implicit object
parameter type; a difference in either component is a difference of type. -/
theorem implicitObjectParamType_inj (cv₁ cv₂ : CV) (ref₁ ref₂ : RefQualifier)
    (h : implicitObjectParamType cv₁ ref₁ = implicitObjectParamType cv₂ ref₂) :
    cv₁ = cv₂ ∧ ref₁ = ref₂ := by
  simp only [implicitObjectParamType, Prod.mk.injEq] at h
  exact h

/-- A non-static member function with its cv-qualifier-seq, ref-qualifier and
virtual status, as far as [class.mfct.non.static]/2–3 go. -/
structure NonStaticMemberFunction where
  cv : CV := {}
  ref : RefQualifier := none
  /-- Declared `virtual` ([class.virtual]). -/
  isVirtual : Bool := false
  /-- Declared with a pure-specifier ([class.abstract]); implies `isVirtual`. -/
  isPureVirtual : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- [class.mfct.non.static]/3: an implicit object member function may be
declared `virtual` or pure virtual; a pure virtual function is virtual. -/
def NonStaticMemberFunction.wellFormedVirtual (f : NonStaticMemberFunction) : Requirement :=
  ⟨!(f.isPureVirtual && !f.isVirtual), Conformance.illFormed⟩

/-- A pure-virtual declaration without `virtual` is ill-formed. -/
example : ¬ ({ isPureVirtual := true } : NonStaticMemberFunction).wellFormedVirtual.holds := by
  simp [NonStaticMemberFunction.wellFormedVirtual]
/-- `virtual void f() = 0;` is well-formed. -/
example :
    ({ isVirtual := true, isPureVirtual := true } : NonStaticMemberFunction).wellFormedVirtual.holds := by
  simp [NonStaticMemberFunction.wellFormedVirtual]
/-- A plain virtual function is well-formed. -/
example : ({ isVirtual := true } : NonStaticMemberFunction).wellFormedVirtual.holds := by simp [NonStaticMemberFunction.wellFormedVirtual]

/-- The `this`-pointer type of a non-static member function. -/
def NonStaticMemberFunction.thisType (f : NonStaticMemberFunction) : ThisPointerType :=
  thisPointerType f.cv f.ref

end CppStd.Classes.Part01

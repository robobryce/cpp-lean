import CppStd.Declarations.Part03.String

/-!
# Initialization of references ([dcl.init.ref])

Variables of reference type must be initialized ([dcl.init.ref]/1); the
initializer selects a binding ([dcl.init.ref]/4–5).
-/

namespace CppStd.Declarations.Part03

/-- A variable or parameter of reference type. -/
structure RefVariable where
  /-- The referenced type `T`, `T&` or `T&&` as declared. -/
  ty : QualType
  /-- The identifier, if any. -/
  name : String := ""
  deriving Repr, BEq

/-- The contexts in which a reference may be declared. -/
inductive RefDeclContext where
  /-- A parameter ([dcl.fct.func] /8.3.5). -/
  | parameter
  /-- The return type of a function ([dcl.fct] /8.3.5). -/
  | returnType
  /-- A member in a class definition ([class.mem]). -/
  | memberInClassDefinition
  /-- A declaration with the `extern` specifier in a block scope. -/
  | externInBlockScope
  /-- Any other declaration. -/
  | other
  deriving Repr, BEq, DecidableEq

/-- [dcl.init.ref]/3: the contexts in which the initializer of a reference may
be omitted. -/
def RefDeclContext.initializerMayBeOmitted : RefDeclContext → Bool
  | .parameter | .returnType | .memberInClassDefinition | .externInBlockScope => true
  | .other => false

/-- [dcl.init.ref]/1: a variable of reference type shall be initialized. -/
def refVariableConformance (ctx : RefDeclContext) (hasInitializer : Bool) : Conformance :=
  if hasInitializer || ctx.initializerMayBeOmitted then .wellFormed else .illFormed

/-- [dcl.init.ref]/2: a reference cannot be reseated: assignment to it assigns
to the object it denotes. In the environment `env` (object name → value),
`r1 = ...` changes the value of `r1`'s referent and leaves the binding of
`r1` and of `r2` (a reference to `r1`) intact. -/
structure Environment where
  /-- Values of objects. -/
  values : List (String × Int) := []
  /-- Bindings of references: reference name → referent name. -/
  bindings : List (String × String) := []
  deriving Repr, BEq

/-- The referent of a reference, following the chain of bindings (`fuel` levels). -/
def Environment.referentF (env : Environment) (fuel : Nat) (name : String) : String :=
  match fuel with
  | 0 => name
  | fuel + 1 =>
      match env.bindings.lookup name with
      | some t => env.referentF fuel t
      | none => name

/-- The referent of a reference, following the chain of bindings. -/
def Environment.referent (env : Environment) (name : String) : String := env.referentF 16 name

/-- The referent depends only on the bindings. -/
theorem Environment.referentF_congr (env₁ env₂ : Environment) (fuel : Nat)
    (hb : env₁.bindings = env₂.bindings) : ∀ name, env₁.referentF fuel name = env₂.referentF fuel name := by
  induction fuel with
  | zero => intro _; rfl
  | succ n ih => intro name; simp [Environment.referentF, ih, hb]

/-- Assignment `r = v` to a reference `r`: writes `v` into the referent; the
binding is unchanged ([dcl.init.ref]/2). -/
def Environment.assign (env : Environment) (name : String) (v : Int) : Environment :=
  let t := env.referent name
  { env with values := env.values.map fun (n, x) => if n == t then (n, v) else (n, x) }

/-- The binding of a reference is unchanged by assignment to it. -/
theorem Environment.assign_keeps_binding (env : Environment) (name v : String) (x : Int) :
    (env.assign name x).bindings = env.bindings := rfl

/-- The referent of a reference is unchanged by assignment to it. -/
theorem Environment.assign_keeps_referent (env : Environment) (name : String) (x : Int) :
    (env.assign name x).referent name = env.referent name :=
  Environment.referentF_congr _ _ 16 (env.assign_keeps_binding name "x" x) name

/-! ## Reference-related and reference-compatible types ([dcl.init.ref]/4) -/

/-- A class hierarchy: for each class, its base classes ([class.derived]). -/
abbrev Hierarchy := EntityId → List EntityId

/-- Whether `D` is derived from `B` (or is `B`), searching the hierarchy with
`fuel` levels ([class.derived]). -/
def Hierarchy.derivedFrom (h : Hierarchy) (fuel : Nat) (D B : EntityId) : Bool :=
  match fuel with
  | 0 => D == B
  | fuel + 1 => D == B || (h D).any fun b => h.derivedFrom fuel b B

/-- [conv.qual]/2: two types are similar if they have the same form down to
cv-qualification, i.e. they are the same type up to typedef names, or their
forms are `M X` / `M Y`, `M X&` / `M Y&` or `M X&&` / `M Y&&` with similar
`X` and `Y`, or pointers, pointers-to-member, arrays with similar types. -/
def similarF (h : Hierarchy) (fuel : Nat) : QualType → QualType → Bool
  | q₁, q₂ =>
    match fuel with
    | 0 => false
    | fuel + 1 =>
      q₁.ty == q₂.ty && q₂.ty.isReference == false && q₂.ty.isArray == false && q₂.ty.isPointer == false ||
      (match q₁.ty, q₂.ty with
      | .reference k₁ r₁, .reference k₂ r₂ => k₁ == k₂ && similarF h fuel r₁ r₂
      | .pointer a, .pointer b => similarF h fuel a b
      | .array a _, .array b _ => similarF h fuel a b
      | _, _ => false)

/-- [conv.qual]/2 (with the recursion bounded by the depth of the types). -/
def similar (h : Hierarchy) (q₁ q₂ : QualType) : Bool := similarF h 8 q₁ q₂

/-- Whether `D` is derived from `B` (or is `B`), with the search bounded by
the depth of the hierarchy. -/
def Hierarchy.derivedFrom' (h : Hierarchy) (D B : EntityId) : Bool := Hierarchy.derivedFrom h 8 D B

/-- The identifier of a class type. -/
def classId? (T : QualType) : Option EntityId := match T.ty with
  | .class_ c => some c
  | _ => none

/-- Whether `a` is at least as cv-qualified as `b` ([conv.qual]): every
qualifier of `b` is also in `a`. -/
def cvAtLeast (a b : CV) : Bool := (!b.const || a.const) && (!b.volatile || a.volatile)

/-- [class.derived]: `T1` is `T2` or a base class of `T2` (both class types). -/
def isBaseOf (h : Hierarchy) (T₁ T₂ : QualType) : Bool :=
  match classId? T₁, classId? T₂ with
  | some c₁, some c₂ => Hierarchy.derivedFrom' h c₂ c₁
  | _, _ => false

/-- [dcl.init.ref]/4: `T1` is reference-related to `T2` if `T1` is similar to
`T2`, or `T1` is a base class of `T2`, or `T2` is a base class of `T1`. -/
def referenceRelated (h : Hierarchy) (T₁ T₂ : QualType) : Bool :=
  similar h T₁ T₂ || isBaseOf h T₁ T₂ || isBaseOf h T₂ T₁

/-- [dcl.init.ref]/4: `T1` is reference-compatible with `T2` if `T1` is
reference-related to `T2`, and `T1` is at least as cv-qualified as `T2`, and
either `T1` and `T2` are the same class type or `T1` is a base class of `T2`. -/
def referenceCompatible (h : Hierarchy) (T₁ T₂ : QualType) : Bool :=
  (similar h T₁ T₂ || isBaseOf h T₁ T₂) && cvAtLeast T₁.cv T₂.cv

/-- Reference-compatibility implies reference-relatedness. -/
theorem referenceCompatible_related (h : Hierarchy) (T₁ T₂ : QualType) :
    referenceCompatible h T₁ T₂ → referenceRelated h T₁ T₂ := by
  intro hc
  simp only [referenceCompatible, referenceRelated, Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
  exact Or.inl hc.1

/-! ## Binding ([dcl.init.ref]/5) -/

/-- How a reference of type `R` is bound to an initializer expression. -/
inductive RefBinding where
  /-- [dcl.init.ref]/5.1: `R` binds directly to an lvalue of a
  reference-compatible type (a `T&` binding to an lvalue, or an `R&&` binding
  to an lvalue of `const`-qualified type). -/
  | directLvalue (T : QualType)
  /-- [dcl.init.ref]/5.1: a `T&&` binds to an xvalue or prvalue of a
  reference-compatible type. -/
  | directRvalue (T : QualType)
  /-- [dcl.init.ref]/5.2–5.3: the expression is of class or enumeration type and
  a conversion function ([conv.obj]) of the class yields an lvalue (or an
  rvalue for `R&&`) of reference-compatible type. -/
  | directConverted (conversionFunction : String) (target : QualType)
  /-- [dcl.init.ref]/5.4–5.5: a temporary of type `T` is created from the
  expression and the reference binds to it. -/
  | temporary (T : QualType)
  /-- Ill-formed: no binding possible. -/
  | illFormed
  deriving Repr, BEq

/-- The type referenced by `R`. -/
def referencedType (R : QualType) : QualType :=
  match R.ty with
  | .reference _ r => r
  | _ => R

/-- Whether `R` is an rvalue reference (`some true`), an lvalue reference
(`some false`), or not a reference (`none`). -/
def refIsRvalue (R : QualType) : Option Bool :=
  match R.ty with
  | .reference .lvalue _ => some false
  | .reference .rvalue _ => some true
  | _ => none

/-- [dcl.init.ref]/5: the binding chosen for a reference of type `R` from an
expression `e` of type `E` and value category `cat`, where `convFns` are the
conversion functions of `E`'s class (the glvalue type they yield and its value
category), and `conv` tells whether a standard conversion sequence from `E`
to the referenced type exists ([over.match.ref]). -/
def refBinding (h : Hierarchy) (R : QualType) (E : QualType) (cat : ValueCategory)
    (convFns : List (String × QualType × ValueCategory)) (conv : QualType → Bool) : RefBinding :=
  let T := referencedType R
  match refIsRvalue R with
  | none => .illFormed
  | some isRvalueRef =>
      -- [dcl.init.ref]/5.1: an lvalue for `T&`; an lvalue of const-qualified
      -- `T` or an xvalue/prvalue for `T&&` and for `const T&`.
      if referenceCompatible h T E && cat == .lvalue && (!isRvalueRef || T.cv.const) then .directLvalue E
      else if referenceCompatible h T E && cat.isRvalue && (isRvalueRef || T.cv.const) then .directRvalue E
      else
        -- [dcl.init.ref]/5.2, 5.3
        let fn := convFns.find? fun (_, target, c) =>
          referenceCompatible h T target && (if isRvalueRef then c.isRvalue else c == .lvalue)
        match fn with
        | some (f, target, _) => .directConverted f target
        | none =>
            -- [dcl.init.ref]/5.4, 5.5: a temporary; `E` is a class or
            -- enumeration type only via a user-defined conversion (which `conv`
            -- covers for a class `T`), otherwise a standard conversion.
            -- A temporary can be bound only to `const T&` or to `T&&`.
            if conv T && (isRvalueRef || T.cv.const) then .temporary T
            else .illFormed

/-- The reference is bound directly, without a temporary. -/
def RefBinding.isDirect : RefBinding → Bool
  | .directLvalue _ | .directRvalue _ | .directConverted _ _ => true
  | _ => false

/-! ## Lifetime of a temporary ([dcl.init.ref]/6) -/

/-- [dcl.init.ref]/6: the lifetime of a temporary bound to a reference. -/
inductive TemporaryLifetime where
  /-- To the end of the full-expression of the reference's initialization. -/
  | fullExpression
  /-- A temporary bound to a reference member in a constructor's
  `ctor-initializer` persists only to the end of the constructor. -/
  | constructorBody
  /-- The lifetime of the reference object: a reference with static storage
  duration, or a `static` local, extends the temporary's lifetime. -/
  | referenceObject
  /-- Ill-formed: a temporary bound to a reference parameter in a function
  call exists until the end of the full-expression (the callee sees it);
  binding a temporary to a returned reference leaves a dangling reference. -/
  | dangling
  deriving Repr, BEq, DecidableEq

/-- [dcl.init.ref]/6 and [class.copy.elision]/3: the lifetime of a temporary
bound to a reference declared in context `ctx`. -/
def TemporaryLifetime.ofContext (isReferenceMember : Bool) (inMemInitializer : Bool) (staticStorage : Bool) :
    TemporaryLifetime :=
  if isReferenceMember && inMemInitializer then .constructorBody
  else if staticStorage then .referenceObject
  else .fullExpression

/-- Returning a reference to a temporary: dangling ([stmt.return]/2). -/
def TemporaryLifetime.returned : TemporaryLifetime := .dangling

/-! ## Checks on the examples of [dcl.init.ref] -/

namespace RefExamples

open CppStd.Declarations.Part03

/-- `struct A { }; struct B : A { operator int&(); };` -/
def h : Hierarchy := fun i => if i.id == 2 then [⟨1⟩] else []

/-- `A` and `B`. -/
def AT : QualType := classT 1
def BT : QualType := classT 2
def intRef : QualType := lrefT intT
def intRRef : QualType := rrefT intT
def cintRef : QualType := lrefT (constT intT)

-- `int& r1;` is ill-formed; `extern int& r2;` is OK as is `void f(int& r3);`.
#guard refVariableConformance .other false == .illFormed
#guard refVariableConformance .other true == .wellFormed
#guard refVariableConformance .externInBlockScope false == .wellFormed
#guard refVariableConformance .parameter false == .wellFormed
#guard refVariableConformance .returnType false == .wellFormed
#guard refVariableConformance .memberInClassDefinition false == .wellFormed

-- `int i; int& r1 = i; r1 = 1;` changes `i`, not the binding of `r1`.
def env0 : Environment := ⟨[("i", 0), ("j", 0)], [("r1", "i"), ("r2", "r1")]⟩

#guard env0.referent "r2" == "i"
#guard (env0.assign "r2" 7).values == [("i", 7), ("j", 0)]
#guard (env0.assign "r2" 7).bindings == env0.bindings

-- Similarity and reference-relatedness.
#guard similar h AT AT
#guard similar h intT intT
#guard similar h (lrefT intT) (lrefT intT)
#guard !similar h intT doubleT
#guard !similar h AT BT
#guard referenceRelated h BT AT
#guard referenceRelated h AT BT
#guard referenceCompatible h AT BT
#guard !referenceCompatible h BT AT
#guard referenceCompatible h AT AT
#guard referenceCompatible h AT (constT AT) == false
#guard referenceCompatible h (constT AT) AT
#guard referenceCompatible h BT (constT AT) == false
#guard referenceCompatible h (constT BT) (constT AT) == false
#guard referenceCompatible h (constT AT) (constT BT)

-- `A& ra = a;` (`A a`): direct binding to an lvalue.
#guard refBinding h (lrefT AT) AT .lvalue [] (fun _ => false) == .directLvalue AT
-- `const A& rca = b;` (`B b`): `B` is derived from `A`, the lvalue binds.
#guard refBinding h (lrefT (constT AT)) BT .lvalue [] (fun _ => false) == .directLvalue BT
-- `A&& rra = A();`: binds to the prvalue.
#guard refBinding h (rrefT AT) AT .prvalue [] (fun _ => false) == .directRvalue AT
-- `const A& rca = A();`: an rvalue of reference-compatible type binds directly.
#guard refBinding h (lrefT (constT AT)) AT .prvalue [] (fun _ => false) == .directRvalue AT
#guard refBinding h (lrefT (constT AT)) AT .xvalue [] (fun _ => false) == .directRvalue AT
-- `A&& rra = a;` (`A a`): an lvalue does not bind to `A&&`.
#guard refBinding h (rrefT AT) AT .lvalue [] (fun _ => false) == .illFormed
-- `const double& rcd = 2;`: a temporary of type `double` is created and bound.
#guard refBinding h (lrefT (constT doubleT)) intT .prvalue [] (fun T => T == constT doubleT) == .temporary (constT doubleT)
-- `const A& r = B();`: `B` is reference-compatible with `A`: binds directly.
#guard refBinding h (lrefT (constT AT)) BT .prvalue [] (fun _ => false) == .directRvalue BT
-- `double& rd = 2;` is ill-formed: a non-`const` lvalue reference to a
-- temporary of a different type.
#guard refBinding h (lrefT doubleT) intT .prvalue [] (fun T => T == doubleT) == .illFormed
-- `int& r = 1;`: error; `const int& r = 1;` and `int&& r = 1;` bind to temporaries.
#guard refBinding h intRef intT .prvalue [] (fun _ => true) == .illFormed
-- `const int& r = 1;`: binds directly to the temporary materialized from the
-- prvalue conversion result ([dcl.init.ref]/5.1).
#guard refBinding h cintRef intT .prvalue [] (fun _ => true) == .directRvalue intT
-- `int&& r = 1;`: binds directly to the temporary materialized from the prvalue.
#guard refBinding h intRRef intT .prvalue [] (fun _ => true) == .directRvalue intT
-- `const int&& r = 1;`: also binds directly (const-qualified referenced type).
#guard refBinding h (rrefT (constT intT)) intT .prvalue [] (fun _ => true) == .directRvalue intT
-- `int&& r = std::move(ci);` (`const int` xvalue): not reference-compatible, so
-- a temporary of type `int` is materialized from the conversion.
#guard refBinding h intRRef (constT intT) .xvalue [] (fun _ => true) == .temporary intT
-- `int& r = std::move(ci);`: an lvalue reference cannot bind to a temporary: ill-formed.
#guard refBinding h intRef (constT intT) .xvalue [] (fun _ => true) == .illFormed
-- `const int& r = 2.0;` (`double` → `int` via a standard conversion): a
-- temporary of type `const int` is created and bound.
#guard refBinding h cintRef doubleT .prvalue [] (fun T => T == constT intT) == .temporary (constT intT)
-- `int& ri = i;` where `i` is `const int`: `int&` to a `const int` lvalue is ill-formed.
#guard refBinding h intRef (constT intT) .lvalue [] (fun _ => true) == .illFormed
#guard refBinding h cintRef (constT intT) .lvalue [] (fun _ => true) == .directLvalue (constT intT)

-- `B b; A& ra = b;`: `A` is reference-compatible with the base of `B`, so the
-- `B` lvalue binds directly (no conversion function is consulted).
#guard refBinding h (lrefT AT) BT .lvalue [("operator A&", AT, .lvalue)] (fun _ => false)
  == .directLvalue BT
#guard refBinding h (lrefT AT) BT .lvalue [] (fun _ => true) == .directLvalue BT
-- `struct C { operator A&(); }; C c; A& ra = c;`: direct binding through the
-- conversion function ([dcl.init.ref]/5.3) to the lvalue it yields.
#guard refBinding h (lrefT AT) (classT 3) .lvalue [("operator A&", AT, .lvalue)] (fun _ => false)
  == .directConverted "operator A&" AT
-- Without the conversion function `C` is not reference-related to `A`: a
-- temporary would be needed, which `A&` cannot bind: ill-formed.
#guard refBinding h (lrefT AT) (classT 3) .lvalue [] (fun _ => true) == .illFormed
-- `A&& rra = c;` with `operator A&()` (an lvalue): does not bind.
#guard refBinding h (rrefT AT) (classT 3) .lvalue [("operator A&", AT, .lvalue)] (fun _ => false) == .illFormed

-- A reference to a reference: binding is unchanged.
#guard (RefBinding.directLvalue AT).isDirect
#guard !(RefBinding.temporary AT).isDirect

-- Lifetimes ([dcl.init.ref]/6).
#guard TemporaryLifetime.ofContext false false false == .fullExpression
#guard TemporaryLifetime.ofContext false false true == .referenceObject
#guard TemporaryLifetime.ofContext true true false == .constructorBody
#guard TemporaryLifetime.ofContext true false false == .fullExpression
#guard TemporaryLifetime.returned == .dangling

end RefExamples

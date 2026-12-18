import CppStd.Core
import CppStd.Intro.Part01.Defs.Core

/-!
# Type and signature terms of [intro.defs]
-/

namespace CppStd.Intro.Part01

/-! ## [defns.static.type], [defns.dynamic.type] -/

/-- A path from a complete object to one of its subobjects: the object
itself, or a base class subobject reached through `i`-th base. -/
inductive Path where
  /-- The complete object. -/
  | here
  /-- A subobject reached through a base class subobject. -/
  | base (i : Nat) (p : Path)
  deriving Repr, DecidableEq, Inhabited

/-- An object of class type of the model: its class and its base class
subobjects, in declaration order ([class.derived]). -/
structure Object where
  /-- Class of the object. -/
  cls : EntityId
  /-- Base class subobjects. -/
  bases : List Object
  deriving Repr, Inhabited

/-- The subobject reached by a path, if the path exists in the object. -/
def Object.subobject : Object → Path → Option Object
  | o, .here => some o
  | o, .base i p => match o.bases[i]? with
    | some b => b.subobject p
    | none => none

/-- A glvalue of the model refers to a subobject of a complete object and has
a static type. -/
structure ObjectGlvalue where
  /-- The complete (most derived) object. -/
  root : Object
  /-- Path to the referred subobject. -/
  path : Path
  /-- Static type of the glvalue expression ([defns.static.type]). -/
  staticType : QualType
  /-- The path exists. -/
  valid : root.subobject path ≠ none

/-- [defns.dynamic.type] *dynamic type* (glvalue): type of the most derived
object to which the glvalue refers. -/
def ObjectGlvalue.dynamicType (g : ObjectGlvalue) : CppType := .class_ g.root.cls

/-- [defns.dynamic.type.prvalue] *dynamic type* (prvalue): static type of the prvalue
expression. -/
def prvalueDynamicType (staticType : QualType) : CppType := staticType.ty

/-- A prvalue's dynamic type is its static type. -/
theorem prvalueDynamicType_eq (t : QualType) : prvalueDynamicType t = t.ty := rfl

/-- Example of [defns.dynamic.type]: a pointer `p` of type "pointer to `B`"
pointing to a base class subobject of class `B` whose most derived object is of
class `D` derived from `B`: the dynamic type of `*p` is `D`, its static type
`B`. -/
def exampleD : Object := ⟨⟨2⟩, [⟨⟨1⟩, []⟩]⟩

#guard exampleD.cls == ⟨2⟩
#guard (exampleD.subobject (Path.base 0 Path.here)).map Object.cls = some (EntityId.mk 1)
def exampleG : ObjectGlvalue :=
  { root := exampleD, path := Path.base 0 Path.here,
    staticType := QualType.unqual (CppType.class_ (EntityId.mk 1)), valid := by decide }

#guard match exampleG.dynamicType with
  | .class_ id => id == ⟨2⟩
  | _ => false
#guard match prvalueDynamicType (.unqual (.fundamental .int)) with
  | .fundamental .int => true
  | _ => false

/-- The dynamic type of a glvalue referring to the complete object is the
class of that object. -/
theorem dynamicType_here (o : Object) :
    ({ root := o, path := .here, staticType := .unqual (.class_ o.cls),
       valid := by simp [Object.subobject] } : ObjectGlvalue).dynamicType = .class_ o.cls := rfl

/-- For a glvalue referring to a complete object of its static type, the
dynamic type is the static type: dynamic type and static type coincide except
through base class subobjects. -/
theorem dynamicType_eq_staticType_of_here (o : Object) :
    ({ root := o, path := .here, staticType := .unqual (.class_ o.cls),
       valid := by simp [Object.subobject] } : ObjectGlvalue).dynamicType =
        ({ root := o, path := .here, staticType := .unqual (.class_ o.cls),
           valid := by simp [Object.subobject] } : ObjectGlvalue).staticType.ty := rfl

/-- [defns.static.type] *static type*: type of an expression resulting from
analysis of the program without considering execution semantics. In the model,
the static type of an expression is computed from its form alone. -/
def staticType : AExpr → QualType
  | .lit _ => .unqual (.fundamental .int)
  | .var _ => .unqual (.fundamental .int)
  | .add _ _ => .unqual (.fundamental .int)
  | .call _ _ => .unqual (.fundamental .int)
  | .throwE _ => .unqual (.fundamental .void)

/-- The static type depends only on the form of the program: it is the same in
every state of any execution (it does not change while the program is
executing). -/
theorem staticType_indep (e : AExpr) (s : Unit) :
    (fun _ : Unit => staticType e) s = staticType e := rfl

/-- The static type of a subexpression of a core constant expression does not
depend on its value. -/
example (x y : Int) : staticType (.lit x) = staticType (.lit y) := rfl

/-! ## [defns.referenceable] referenceable type -/

/-- [defns.referenceable] *referenceable type*: a type that is either an
object type, a function type that does not have cv-qualifiers or a
ref-qualifier, or a reference type. -/
def QualType.isReferenceable (q : QualType) : Bool :=
  match q.ty with
  | .function _ _ _ cv ref _ => cv == CV.none && ref.isNone
  | .reference _ _ => true
  | t => t.isObjectType

/-- Every reference type is referenceable: the term describes a type to which a
reference can be created, including reference types. -/
theorem isReferenceable_of_reference (k : RefKind) (t : QualType) :
    QualType.isReferenceable (QualType.mk CV.none (.reference k t)) = true := rfl

/-- Every object type is referenceable, cv-qualified or not. -/
theorem isReferenceable_of_object_type {t : CppType} (h : t.isObjectType = true) (cv : CV) :
    QualType.isReferenceable (QualType.mk cv t) = true := by
  cases t with
  | fundamental f =>
    cases cv <;> cases f <;> first
      | rfl
      | exact absurd h (by
          rw [show CppType.isObjectType (CppType.fundamental Fundamental.void) = false from rfl]
          simp)
  | pointer _ => cases cv <;> rfl
  | array _ _ => cases cv <;> rfl
  | reference k t =>
    rw [show CppType.isObjectType (CppType.reference k t) = false from rfl] at h
    exact absurd h (by decide)
  | function a b c d e f =>
    rw [show CppType.isObjectType (CppType.function a b c d e f) = false from rfl] at h
    exact absurd h (by decide)
  | class_ _ => cases cv <;> rfl
  | enum _ => cases cv <;> rfl
  | memberPointer _ _ => cases cv <;> rfl

/-- An unqualified function type without ref-qualifier is referenceable. -/
theorem isReferenceable_function (ret : QualType) (ps : List QualType) (v : Bool) (n : Bool) :
    QualType.isReferenceable (QualType.mk CV.none (.function ret ps v CV.none none n)) = true := rfl

/-- A cv-qualified or ref-qualified function type is not referenceable. -/
theorem not_isReferenceable_of_qualified_function (ret : QualType) (ps : List QualType) (v : Bool)
    (n : Bool) (cv : CV) (r : RefQualifier) (h : cv ≠ CV.none ∨ r.isSome = true) :
    QualType.isReferenceable (QualType.mk CV.none (.function ret ps v cv r n)) = false := by
  simp only [QualType.isReferenceable, QualType.ty, QualType.unqual]
  cases cv <;> cases r <;> simp_all [CV.const, CV.volatile]

-- `int` & `int&` are referenceable; `const ()` function types are not.
#guard QualType.isReferenceable (QualType.unqual (.fundamental .int)) = true
#guard QualType.isReferenceable (QualType.mk {} (.reference .lvalue (.unqual (.fundamental .int)))) = true
#guard QualType.isReferenceable (QualType.mk {} (.function (.unqual (.fundamental .void)) [] false CV.c none false)) = false
#guard QualType.isReferenceable (QualType.mk {} (.function (.unqual (.fundamental .void)) [] false CV.none none false)) = true

/-! ## [defns.signature] signature -/

mutual
  /-- The kind of a template parameter, as it contributes to a signature: types
  only, no names, no default arguments. -/
  inductive TemplateParamKind where
    /-- A type template parameter. -/
    | typeParam
    /-- A non-type template parameter of the given type. -/
    | nonTypeParam (t : QualType)
    /-- A template template parameter with the given template-head signature. -/
    | templateParam (head : TemplateHeadSig)
    deriving Inhabited

  /-- [defns.signature.template.head] *signature* (template-head): template
  parameter list, excluding template parameter names and default arguments,
  and requires-clause (if any). -/
  structure TemplateHeadSig where
    params : List TemplateParamKind
    /-- The requires-clause, if any. -/
    requires : Option String
    deriving Inhabited
end

/-- A template parameter as written: name, kind and default argument. -/
structure TemplateParam where
  /-- Name, excluded from the signature. -/
  name : String
  kind : TemplateParamKind
  /-- Default argument, excluded from the signature. -/
  default : Option String
  deriving Inhabited

/-- A template-head: parameter list and optional requires-clause. -/
structure TemplateHead where
  params : List TemplateParam
  requires : Option String
  deriving Inhabited

/-- [defns.signature.template.head] *signature* of a template-head: the
template parameter list with names and default arguments excluded, and the
requires-clause (if any). -/
def TemplateHead.signature (h : TemplateHead) : TemplateHeadSig :=
  ⟨h.params.map (·.kind), h.requires⟩

/-- Renaming template parameters does not change the signature. -/
theorem TemplateHead.signature_rename (h : TemplateHead) (f : String → String) :
    { h with params := h.params.map (fun p : TemplateParam => TemplateParam.mk (f p.name) p.kind p.default) }.signature =
      h.signature := by
  simp only [TemplateHead.signature, List.map_map]
  rw [show List.map ((fun x => x.kind) ∘ fun p : TemplateParam =>
    TemplateParam.mk (f p.name) p.kind p.default) h.params = List.map (fun p : TemplateParam => p.kind) h.params from
    List.map_congr_left (fun p _ => rfl)]

/-- Changing default arguments does not change the signature. -/
theorem TemplateHead.signature_default (h : TemplateHead) (d : TemplateParam → Option String) :
    { h with params := h.params.map (fun p : TemplateParam => TemplateParam.mk p.name p.kind (d p)) }.signature =
      h.signature := by
  simp only [TemplateHead.signature, List.map_map]
  rw [show List.map ((fun x => x.kind) ∘ fun p : TemplateParam =>
    TemplateParam.mk p.name p.kind (d p)) h.params = List.map (fun p : TemplateParam => p.kind) h.params from
    List.map_congr_left (fun p _ => rfl)]

/-- The signature is determined by the parameter list and the requires-clause:
two template-heads with the same kinds and requires-clause have the same
signature. -/
theorem TemplateHead.signature_eq_of_eq (h₁ h₂ : TemplateHead)
    (hp : h₁.params.map (·.kind) = h₂.params.map (·.kind)) (hr : h₁.requires = h₂.requires) :
    h₁.signature = h₂.signature := by
  simp only [TemplateHead.signature, hp, hr]

/-- A requires-clause, as an opaque entity identified by its source text. -/
abbrev RequiresClause := String

/-- [defns.signature] *signature* of a function, in each of the nine contexts
the definition enumerates. -/
inductive Signature where
  /-- Function: name, parameter-type-list, and enclosing namespace
  ([defns.signature]). -/
  | function (name : String) (params : List QualType) (ns : String)
  /-- Non-template friend function with trailing requires-clause: name,
  parameter-type-list, enclosing class, and trailing requires-clause
  ([defns.signature.friend]). -/
  | friend (name : String) (params : List QualType) (cls : String) (reqs : RequiresClause)
  /-- Function template: name, parameter-type-list, enclosing namespace, return
  type, signature of the template-head, and trailing requires-clause (if any)
  ([defns.signature.templ]). -/
  | fnTemplate (name : String) (params : List QualType) (ns : String) (ret : QualType)
      (head : TemplateHeadSig) (reqs : Option RequiresClause)
  /-- Friend function template with constraint involving enclosing template
  parameters: name, parameter-type-list, return type, enclosing class,
  signature of the template-head, and trailing requires-clause (if any)
  ([defns.signature.templ.friend]). -/
  | friendFnTemplate (name : String) (params : List QualType) (ret : QualType) (cls : String)
      (head : TemplateHeadSig) (reqs : Option RequiresClause)
  /-- Function template specialization: signature of the template of which it
  is a specialization and its template arguments ([defns.signature.spec]). -/
  | fnTemplateSpec (sig : Signature) (args : List TemplateArgument)
  /-- Class member function: name, parameter-type-list, class of which the
  function is a member, cv-qualifiers (if any), ref-qualifier (if any), and
  trailing requires-clause (if any) ([defns.signature.member]). -/
  | member (name : String) (params : List QualType) (cls : String) (cv : CV)
      (ref : RefQualifier) (reqs : Option RequiresClause)
  /-- Class member function template: name, parameter-type-list, class,
  cv-qualifiers, ref-qualifier, return type (if any), signature of the
  template-head, and trailing requires-clause (if any)
  ([defns.signature.member.templ]). -/
  | memberTemplate (name : String) (params : List QualType) (cls : String) (cv : CV)
      (ref : RefQualifier) (ret : Option QualType) (head : TemplateHeadSig)
      (reqs : Option RequiresClause)
  /-- Class member function template specialization: signature of the member
  function template of which it is a specialization and its template arguments
  ([defns.signature.member.spec]). -/
  | memberTemplateSpec (sig : Signature) (args : List TemplateArgument)
  deriving Inhabited

/-- The signature of the template of which a specialization is a
specialization. -/
def Signature.templateOf : Signature → Option Signature
  | .fnTemplateSpec s _ => some s
  | .memberTemplateSpec s _ => some s
  | _ => none

/-- The template arguments of a specialization's signature. -/
def Signature.templateArgs : Signature → List TemplateArgument
  | .fnTemplateSpec _ a => a
  | .memberTemplateSpec _ a => a
  | _ => []

/-- The template-head signature of a function template or member function
template signature. -/
def Signature.head : Signature → Option TemplateHeadSig
  | .fnTemplate _ _ _ _ h _ => some h
  | .friendFnTemplate _ _ _ _ h _ => some h
  | .memberTemplate _ _ _ _ _ _ h _ => some h
  | _ => none

/-- Name and parameter-type-list: the components present in every kind of
signature except the specializations, which inherit them from the template. -/
def Signature.nameParams : Signature → Option (String × List QualType)
  | .function n p _ => some (n, p)
  | .friend n p _ _ => some (n, p)
  | .fnTemplate n p _ _ _ _ => some (n, p)
  | .friendFnTemplate n p _ _ _ _ => some (n, p)
  | .member n p _ _ _ _ => some (n, p)
  | .memberTemplate n p _ _ _ _ _ _ => some (n, p)
  | .fnTemplateSpec s _ => s.nameParams
  | .memberTemplateSpec s _ => s.nameParams

/-- A specialization's signature is determined by the template's signature and
the template arguments: two specializations with the same template signature
and arguments are equal. -/
theorem Signature.spec_inj {s₁ s₂ : Signature} {a₁ a₂ : List TemplateArgument}
    (h : Signature.fnTemplateSpec s₁ a₁ = Signature.fnTemplateSpec s₂ a₂) :
    s₁ = s₂ ∧ a₁ = a₂ := by
  injection h with h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The trailing requires-clause of a signature, if any. -/
def Signature.requires : Signature → Option RequiresClause
  | .function _ _ _ => none
  | .friend _ _ _ r => some r
  | .fnTemplate _ _ _ _ _ r => r
  | .friendFnTemplate _ _ _ _ _ r => r
  | .fnTemplateSpec s _ => s.requires
  | .member _ _ _ _ _ r => r
  | .memberTemplate _ _ _ _ _ _ _ r => r
  | .memberTemplateSpec s _ => s.requires

/-- The signature of a member function `void C::f(int) const` as an example. -/
def exampleMemberSig : Signature :=
  .member "f" [.unqual (.fundamental .int)] "C" CV.c none none

#guard exampleMemberSig.nameParams.map (fun (n, p) => (n, p.length)) == some ("f", 1)
#guard exampleMemberSig.head.isNone
#guard Signature.requires (.friend "g" [] "C" "requires (sizeof(T) > 0)") ==
  some "requires (sizeof(T) > 0)"
#guard (Signature.fnTemplateSpec (.fnTemplate "h" [] "ns" (.unqual (.fundamental .void))
  ⟨[.typeParam], none⟩ none) [.typeId (.unqual (.fundamental .int))]).templateOf.isSome

end CppStd.Intro.Part01

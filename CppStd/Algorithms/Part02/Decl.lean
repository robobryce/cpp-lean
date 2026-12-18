import CppStd.Algorithms.Part02.Syntax

/-!
# [algorithm.syn] — declarations of the synopsis and their annotations

The kinds of entity the `<algorithm>` synopsis declares, the comments that
annotate them (`freestanding-deleted`, `hosted`, "see
[algorithms.parallel.overloads]") and what those comments mean
([freestanding.item]).
-/

namespace CppStd.Algorithms.Part02

/-- [algorithm.syn]: the namespace a declaration of the synopsis is a member
of: `std` or `std::ranges`. -/
inductive Namespace where
  | std
  | ranges
  deriving Repr, DecidableEq, Inhabited

/-- [algorithm.syn]: the exposition-only class template *`flipped`* declared
in the synopsis ([alg.fold]): its template head, its exposition-only data
members and its member function templates. -/
structure ExposClass where
  /-- Template parameters of the class template. -/
  tparams : List TParam
  /-- The (exposition-only) class name. -/
  name : String
  /-- Non-static data members, as (type, name). -/
  members : List (Ty × String)
  /-- Public member function templates. -/
  functions : List FunDecl
  deriving Repr, Inhabited

/-- [algorithm.syn]: what a declaration of the synopsis declares. -/
inductive Entity where
  /-- `#include <header>`; `ref` is the synopsis the comment refers to. -/
  | include (header : String) (ref : String)
  /-- A class template declared but not defined in the synopsis
  (`template<...> struct name;`), defined in [algorithms.results]. -/
  | classTemplate (tparams : List TParam) (name : String)
  /-- An alias template `template<...> using name = target;`
  ([temp.alias]). -/
  | aliasTemplate (tparams : List TParam) (name : String) (target : Ty)
  /-- An exposition-only *concept-definition* ([temp.concept]). -/
  | concept (tparams : List TParam) (name : String) (body : Constraint)
  /-- An exposition-only class template with its members. -/
  | exposClass (c : ExposClass)
  /-- A function template. -/
  | function (f : FunDecl)
  deriving Repr, Inhabited

/-- [freestanding.item]/3–4: the freestanding annotation that follows a
declaration of the synopsis. -/
inductive FreestandingComment where
  /-- No comment. -/
  | none
  /-- `// freestanding-deleted`. -/
  | freestandingDeleted
  /-- `// hosted`. -/
  | hosted
  deriving Repr, DecidableEq, Inhabited

/-- [algorithm.syn]: one declaration of the synopsis with its position and
annotations. -/
structure Decl where
  /-- Enclosing namespace. -/
  ns : Namespace
  /-- Label of the subclause that specifies the entity, taken from the
  closest preceding `// [label], title` comment of the synopsis. -/
  sec : String
  /-- First line of the declaration in `source/algorithms.tex`. -/
  line : Nat
  /-- The freestanding annotation. -/
  comment : FreestandingComment := .none
  /-- Whether the declaration's comment says "see
  [algorithms.parallel.overloads]". -/
  seeParallel : Bool := false
  /-- The declared entity. -/
  entity : Entity
  deriving Repr, Inhabited

namespace Entity

/-- [algorithm.syn]: the name an entity is declared with. -/
def name : Entity → String
  | .include h _ => h
  | .classTemplate _ n => n
  | .aliasTemplate _ n _ => n
  | .concept _ n _ => n
  | .exposClass c => c.name
  | .function f => f.name

/-- [algorithm.syn]: the template parameters of the declaration. -/
def tparams : Entity → List TParam
  | .include _ _ => []
  | .classTemplate ps _ => ps
  | .aliasTemplate ps _ _ => ps
  | .concept ps _ _ => ps
  | .exposClass c => c.tparams
  | .function f => f.tparams

/-- [algorithm.syn]: the function template declared, if the entity is
one. -/
def function? : Entity → Option FunDecl
  | .function f => some f
  | _ => none

/-- [basic.lookup]: whether the entity introduces a name that a *type-id*
can denote (class template or alias template). -/
def isTypeName : Entity → Bool
  | .classTemplate .. | .aliasTemplate .. | .exposClass .. => true
  | _ => false

end Entity

/-- [algorithm.syn]: the function template a declaration declares, if
any. -/
def Decl.function? (d : Decl) : Option FunDecl := d.entity.function?

/-- [algorithm.syn]: the declared name. -/
def Decl.name (d : Decl) : String := d.entity.name

/-! ## Freestanding annotations ([freestanding.item]) -/

/-- [algorithm.syn]: the synopsis begins with the comment `// mostly
freestanding`, a comment that includes *freestanding*
([freestanding.item]/4.3). -/
def headerComment : String := "mostly freestanding"

/-- [freestanding.item]/4.3: whether the header synopsis "begins with a
comment that includes *freestanding*". -/
def headerIsFreestanding : Bool := (headerComment.splitOn "freestanding").length > 1

/-- [freestanding.item]/4: a declaration of this synopsis is a freestanding
item if it is followed by a comment that includes *freestanding-deleted*,
or the header synopsis begins with a comment that includes *freestanding*
and the declaration is not followed by a comment that includes *hosted*. -/
def Decl.isFreestandingItem (d : Decl) : Bool :=
  d.comment == .freestandingDeleted || (headerIsFreestanding && d.comment != .hosted)

/-- [freestanding.item]/3: function (template) declarations followed by a
comment that includes *freestanding-deleted* are *freestanding deleted
functions*. -/
def Decl.isFreestandingDeleted (d : Decl) : Bool :=
  d.function?.isSome && d.comment == .freestandingDeleted

/-- [compliance]: the two kinds of implementation ([intro.compliance]). -/
inductive ImplKind where
  | hosted
  | freestanding
  deriving Repr, DecidableEq, Inhabited

/-- [freestanding.item]: what an implementation owes for a declaration of
the synopsis. -/
inductive Obligation where
  /-- The entity is provided with the requirements of a hosted
  implementation. -/
  | provided
  /-- [freestanding.item]/3: it is implementation-defined whether the entity
  is a deleted function or is provided as on a hosted implementation. -/
  | providedOrDeleted
  /-- Not a freestanding item: a freestanding implementation need not
  declare it. -/
  | notRequired
  deriving Repr, DecidableEq, Inhabited

/-- [freestanding.item]/1–4: the obligation an implementation of the given
kind has for a declaration. A hosted implementation provides everything; a
freestanding one provides the freestanding items, where freestanding deleted
functions may instead be deleted. -/
def Decl.obligation (d : Decl) : ImplKind → Obligation
  | .hosted => .provided
  | .freestanding =>
      if d.isFreestandingDeleted then .providedOrDeleted
      else if d.isFreestandingItem then .provided
      else .notRequired

/-- [freestanding.item]/3: the implementation-defined choice a freestanding
implementation makes for the synopsis: which entities it defines as
deleted. -/
structure FreestandingChoice where
  /-- Whether the implementation defines the declaration as deleted
  ([dcl.fct.def.delete]). -/
  deleted : Decl → Bool
  /-- Whether the implementation declares the entity at all. -/
  declared : Decl → Bool
  deriving Inhabited

/-- [freestanding.item]/1–4: a freestanding implementation's choice conforms
for a list of declarations when only freestanding deleted functions are
deleted, and every freestanding item is declared. -/
def FreestandingChoice.Conforms (c : FreestandingChoice) (ds : List Decl) : Prop :=
  ∀ d ∈ ds,
    (c.deleted d = true → d.isFreestandingDeleted = true) ∧
    (d.isFreestandingItem = true → c.declared d = true)

/-- [freestanding.item]/2: declaring everything and deleting nothing (what a
hosted implementation does) is a conforming choice for a freestanding
implementation. -/
theorem FreestandingChoice.hosted_conforms (ds : List Decl) :
    FreestandingChoice.Conforms { deleted := fun _ => false, declared := fun _ => true } ds := by
  intro d _; exact ⟨by simp, by simp⟩

/-- [freestanding.item]/3–4: deleting exactly the freestanding deleted
functions and omitting exactly the non-freestanding items is conforming. -/
theorem FreestandingChoice.minimal_conforms (ds : List Decl) :
    FreestandingChoice.Conforms
      { deleted := Decl.isFreestandingDeleted, declared := Decl.isFreestandingItem } ds := by
  intro d _; exact ⟨id, id⟩

/-- [freestanding.item]/4: a freestanding deleted function is a freestanding
item. -/
theorem Decl.freestandingDeleted_isItem (d : Decl) (h : d.isFreestandingDeleted = true) :
    d.isFreestandingItem = true := by
  simp only [isFreestandingDeleted, Bool.and_eq_true] at h
  simp [isFreestandingItem, h.2]

/-- [freestanding.item]: on a hosted implementation every declaration is
provided. -/
theorem Decl.obligation_hosted (d : Decl) : d.obligation .hosted = .provided := rfl

/-- [freestanding.item]/4: a declaration marked *hosted* is not required of
a freestanding implementation. -/
theorem Decl.obligation_hosted_comment (d : Decl) (h : d.comment = .hosted) :
    d.obligation .freestanding = .notRequired := by
  simp [obligation, isFreestandingDeleted, isFreestandingItem, h]

/-! ## Execution-policy overloads -/

/-- [algorithm.syn]: the two ways the synopsis introduces the execution
policy template parameter: `class ExecutionPolicy` in namespace `std`
(constrained by [algorithms.parallel.overloads]) and
*`execution-policy`*` Ep` in namespace `std::ranges`
([algorithms.parallel.defns]). -/
def TParam.isPolicy (p : TParam) : Bool :=
  match p.constraint with
  | none => p.name == "ExecutionPolicy"
  | some tc => tc.concept == "execution-policy" && tc.expos

/-- [algorithm.syn]: a declaration is a *parallel algorithm overload* when
its first template parameter is the execution policy and its first function
parameter is a forwarding reference to it named `exec`
([algorithms.parallel.defns]/2: "a function template ... with a template
parameter named `ExecutionPolicy`" or constrained by
*`execution-policy`*). -/
def FunDecl.isParallel (f : FunDecl) : Bool :=
  match f.tparams, f.params with
  | tp :: _, p :: _ => tp.isPolicy && p.ty == .rref (.n tp.name) && p.name == some "exec"
  | _, _ => false

/-- [algorithm.syn]: the signature with the execution policy template
parameter and the `exec` function parameter removed; the identity on
non-parallel overloads. -/
def FunDecl.dropPolicy (f : FunDecl) : FunDecl :=
  if f.isParallel then { f with tparams := f.tparams.tail, params := f.params.tail } else f

/-- [algorithm.syn]: dropping the policy removes exactly one function
parameter from a parallel overload. -/
theorem FunDecl.dropPolicy_params_length (f : FunDecl) (h : f.isParallel = true) :
    f.dropPolicy.params.length + 1 = f.params.length := by
  have hp : f.params ≠ [] := by
    intro hp
    unfold isParallel at h
    rw [hp] at h
    cases f.tparams <;> simp at h
  simp only [dropPolicy, h, ite_true]
  cases hq : f.params with
  | nil => exact absurd hq hp
  | cons _ _ => simp

/-- [algorithm.syn]: `dropPolicy` leaves a non-parallel signature
unchanged. -/
theorem FunDecl.dropPolicy_of_not_parallel (f : FunDecl) (h : f.isParallel = false) :
    f.dropPolicy = f := by
  simp [dropPolicy, h]

end CppStd.Algorithms.Part02

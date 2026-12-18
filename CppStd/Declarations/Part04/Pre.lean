import CppStd.Core

/-!
# Shared model for unit `declarations-04`

A minimal model of declarations, scopes and name lookup that the subclauses of
this unit ([namespace.udir], [namespace.udecl], [dcl.link], ...) reason about.
The notions are owned by the subclauses cited in each docstring; they are
defined here because `CppStd.Core` does not provide them and the paragraphs of
this unit refer to them.
-/

namespace CppStd.Declarations.Part04

/-! ## Declarations -/

/-- Kinds of entity a declaration can introduce ([basic.pre], [basic.def],
[basic.scope.scope]: "declares a type", "declares a function", ...). -/
inductive DeclKind where
  /-- Function or function template ([dcl.fct]). -/
  | function (isTemplate : Bool)
  | constructor
  | destructor
  /-- Variable or non-static data member. -/
  | variable
  | member
  /-- Class type, enumeration type, or (if `isAlias`) a type alias. -/
  | type_ (isAlias : Bool)
  | enumerator
  | namespace_
  deriving Repr, DecidableEq, Inhabited

/-- Access of a member ([class.access]). -/
inductive Access where
  | accPublic | accProtected | accPrivate
  /-- Not a member. -/
  | accNone
  deriving Repr, DecidableEq, Inhabited

/- Structural code of a type ([basic.types]); used to compare parameter
types, since the core types carry no equality instance. -/
mutual
  def typeCode (q : QualType) : String :=
    match q with
    | .mk cv t => "(" ++ reprStr cv ++ "," ++ cppTypeCode t ++ ")"
  def cppTypeCode : CppType → String
    | .fundamental f => "f" ++ reprStr f
    | .pointer q => "*" ++ typeCode q
    | .reference k q => "&" ++ reprStr k ++ typeCode q
    | .array q b => "[]" ++ typeCode q ++ "<" ++ toString b ++ ">"
    | .function r ps v cv ref ne =>
      "fn" ++ typeCode r ++ "(" ++ String.intercalate "," (ps.map typeCode) ++ ")" ++
        toString v ++ reprStr cv ++ reprStr ref ++ toString ne
    | .class_ e => "C" ++ toString e.id
    | .enum e => "E" ++ toString e.id
    | .memberPointer c m => "M" ++ toString c.id ++ typeCode m
end

instance : BEq QualType := ⟨fun a b => typeCode a == typeCode b⟩
instance : BEq CppType := ⟨fun a b => cppTypeCode a == cppTypeCode b⟩

/-- Object parameter of a non-static member function ([dcl.fct]/...). -/
inductive ObjectParam where
  /-- Implicit object parameter `this`; `cls` is the (possibly cv-qualified)
  class type it refers to. -/
  | implicit (cls : QualType)
  /-- Explicit object parameter. -/
  | explicit (ty : QualType)
  deriving Inhabited

structure Decl where
  name : String
  kind : DeclKind
  /-- The entity declared. Declarations of the same entity agree on this
  ([basic.link]). -/
  entity : Nat
  /-- Non-object parameter types ([dcl.fct]). -/
  params : List CppType := []
  /-- Object parameter, if a non-static member function. -/
  objParam : Option ObjectParam := none
  /-- Accessibility, if a member ([class.access]). -/
  access : Access := .accNone
  /-- The declaration is itself a `using-declarator` ([namespace.udecl]). -/
  isUsing : Bool := false
  /-- The declaration is name-independent ([basic.scope.scope], name `_`). -/
  nameIndependent : Bool := false
  /-- A function template whose parameters are all of template-parameter
  types: any argument converts to them (first approximation of [over.ics.rank]
  for the examples of [dcl.fct.def.delete]). -/
  isGenericTemplate : Bool := false
  deriving Inhabited

/-- Equality test on the parts of a declaration that the examples of this unit
observe (name, kind, entity, parameter types, object parameter, access). -/
instance : BEq Decl := ⟨fun a b =>
  a.name == b.name && a.kind == b.kind && a.entity == b.entity &&
    (a.params.map cppTypeCode == b.params.map cppTypeCode) &&
    (match a.objParam, b.objParam with
     | none, none => true
     | some (.implicit c), some (.implicit c') => typeCode c == typeCode c'
     | some (.explicit t), some (.explicit t') => typeCode t == typeCode t'
     | _, _ => false) &&
    a.access == b.access && a.isUsing == b.isUsing && a.nameIndependent == b.nameIndependent &&
    a.isGenericTemplate == b.isGenericTemplate⟩

namespace Decl

/-- Declares a function or function template (constructors and destructors
included). -/
def isFunction (d : Decl) : Bool :=
  match d.kind with
  | .function _ | .constructor | .destructor => true
  | _ => false

/-- Declares a function template. -/
def isFunctionTemplate (d : Decl) : Bool :=
  match d.kind with
  | .function true => true
  | _ => false

/-- Declares a type that is not a type alias. -/
def isTypeNotAlias (d : Decl) : Bool := d.kind == .type_ false

/-- Declares a variable, non-static data member, enumerator, function or
function template. -/
def isNonType (d : Decl) : Bool :=
  match d.kind with
  | .variable | .member | .enumerator | .function _ | .constructor | .destructor => true
  | _ => false

/-- Declares a namespace. -/
def isNamespace (d : Decl) : Bool := d.kind == .namespace_

/-- Declares an enumerator. -/
def isEnumerator (d : Decl) : Bool := d.kind == .enumerator

/-- Declares a constructor. -/
def isConstructor (d : Decl) : Bool := d.kind == .constructor

/-- Access check for a use from a context with access `from` ([class.access]):
  a public member is always accessible, a protected one only from a derived
  class or member, a private one only from a member or friend. -/
def accessibleFrom (d : Decl) (fromAcc : Access) : Bool :=
  match d.access with
  | .accNone | .accPublic => true
  | .accProtected => fromAcc == .accProtected || fromAcc == .accPrivate
  | .accPrivate => fromAcc == .accPrivate

end Decl

/-! ## Correspondence and conflicts ([basic.scope.scope]) -/

/-- [basic.scope.scope]: two function declarations declare *corresponding
overloads* if their non-object parameter type lists agree and their object
parameters correspond. -/
def correspondingOverloads (a b : Decl) : Bool :=
  (a.params.map cppTypeCode == b.params.map cppTypeCode) &&
    (match a.objParam, b.objParam with
     | none, none => true
     | some (.implicit c), some (.implicit c') => c == c'
     | some (.explicit t), some (.explicit t') => t == t'
     | _, _ => false)

/-- [basic.scope.scope]: two declarations *correspond* if they (re)introduce
the same name, both declare constructors, or both declare destructors, unless
one of the listed exceptions applies. -/
def corresponds (a b : Decl) : Bool :=
  ((a.name == b.name) || (a.isConstructor && b.isConstructor) ||
      ((a.kind == .destructor) && (b.kind == .destructor))) &&
    !a.isUsing && !b.isUsing &&
    !(a.isTypeNotAlias && b.isNonType) && !(b.isTypeNotAlias && a.isNonType) &&
    !(a.isFunction && b.isFunction && !correspondingOverloads a b)

/-- [basic.scope.scope]: two declarations *potentially conflict* if they
correspond and their shared name denotes different entities. -/
def potentiallyConflicts (a b : Decl) : Bool := corresponds a b ∧ a.entity ≠ b.entity

theorem not_potentiallyConflicts_self (a : Decl) : ¬potentiallyConflicts a a := by
  simp [potentiallyConflicts]

theorem not_potentiallyConflicts_sameEntity {a b : Decl} (h : a.entity = b.entity) :
    ¬potentiallyConflicts a b := by
  simp [potentiallyConflicts, h]

/-- Functions with different non-object parameter type lists never correspond. -/
theorem functions_differing_params_not_correspond {a b : Decl}
    (ha : a.isFunction) (hb : b.isFunction)
    (h : a.params.map cppTypeCode ≠ b.params.map cppTypeCode) :
    ¬corresponds a b := by
  intro c
  have h3 := (Bool.and_eq_true_iff.mp c).2
  simp only [Bool.not_eq_true'] at h3
  simp [ha, hb] at h3
  have hp := (Bool.and_eq_true_iff.mp h3).1
  exact h (beq_iff_eq.mp hp)

/-! ## Namespace tree and using-directives ([basic.namespace], [namespace.udir]) -/

/-- A namespace scope in a program snapshot: its parent (the global namespace
has none), the declarations inhabiting it in order, and the namespaces
designated by the `using-directive`s in it, including the implicit directive of
an inline or unnamed namespace ([namespace.def.general]/6, [namespace.unnamed]/1). -/
structure Namespace where
  parent : Option Nat := none
  decls : List Decl := []
  udirs : List Nat := []
  isInline : Bool := false
  isUnnamed : Bool := false
  deriving Inhabited

/-- A program as a list of namespaces indexed by position; index 0 is the
global namespace. -/
abbrev Program := List Namespace

/-- Namespace `i` (the empty namespace if out of range). -/
def Program.ns (p : Program) (i : Nat) : Namespace := p.getD i {}

def Program.containsAux (p : Program) (x : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, cur =>
    if cur == x then true
    else match (p.ns cur).parent with
      | some par => containsAux p x fuel par
      | none => false

/-- `x` contains `n`: `x` is `n` or an enclosing namespace of `n`. -/
def Program.contains (p : Program) (x n : Nat) : Bool := containsAux p x p.length n

theorem Program.contains_self (p : Program) (hp : p ≠ []) (x : Nat) :
    p.contains x x = true := by
  unfold Program.contains
  cases h : p.length with
  | zero => exact absurd (List.eq_nil_of_length_eq_zero h) hp
  | succ n => simp [containsAux]

/-- `x` strictly contains `n`. -/
def Program.strictlyContains (p : Program) (x n : Nat) : Bool :=
  x ≠ n ∧ p.contains x n

/-- Declarations named `n` in namespace `i`. -/
def Program.namedIn (p : Program) (i : Nat) (n : String) : List Decl :=
  (p.ns i).decls.filter (·.name == n)

/-- The namespaces nominated by the using-directives *active* at a point in
scope `S` ([basic.lookup.unqual]/1–2): `seeds` are the scopes that contain the
point and are contained by or equal to `S` (the block and the inner namespaces
of the chain); `blockUdirs` are the directives of the block scope. A directive
is active if it is in a seed, or in a namespace nominated by an active
directive. Returns the nominated namespaces in order of discovery. -/
def Program.activeTargets (p : Program) (seeds : List Nat) (blockUdirs : List Nat) :
    List Nat :=
  let fuel := blockUdirs.length + p.foldl (fun acc ns => acc + ns.udirs.length + 1) 0 + seeds.length
  let rec go : Nat → List Nat → List Nat → List Nat → List Nat
    | 0, _, _, acc => acc
    | _ + 1, [], _, acc => acc
    | fuel + 1, x :: front, seen, acc =>
      let ds := (p.ns x).udirs.filter (fun n => !(n ∈ seen))
      go fuel (front ++ ds) (x :: seen) (acc ++ ds)
  -- directives in the block scope are transitive as well ([namespace.udir]/5)
  go fuel (seeds ++ blockUdirs) [] blockUdirs

/-- Result of unqualified name lookup for a name. -/
inductive LookupResult where
  /-- No declarations found. -/
  | notFound
  /-- A single entity is denoted. -/
  | unique (d : Decl)
  /-- Only functions or function templates were found: an overload set. -/
  | overloadSet (ds : List Decl)
  /-- Declarations of different entities that are not all functions were found
  in different namespaces: the use of the name is ill-formed. -/
  | ambiguous (ds : List Decl)

/-- Structural equality test for lookup results. -/
instance : BEq LookupResult :=
  ⟨fun a b => match a, b with
    | .notFound, .notFound => true
    | .unique d, .unique e => d == e
    | .overloadSet ds, .overloadSet es => ds == es
    | .ambiguous ds, .ambiguous es => ds == es
    | _, _ => false⟩

/-- The declarations found by a lookup. -/
def LookupResult.candidates : LookupResult → List Decl
  | .notFound => []
  | .unique d => [d]
  | .overloadSet ds => ds
  | .ambiguous ds => ds

/-- [namespace.udir]/7: if name lookup finds a declaration of a name in two
different namespaces, the declarations do not declare the same entity and do
not declare functions or function templates, the use of the name is
ill-formed. -/
def classify : List Decl → LookupResult
  | [] => .notFound
  | [d] => if d.isFunction then .overloadSet [d] else .unique d
  | d :: ds =>
    if (d :: ds).all (·.isFunction) then .overloadSet (d :: ds)
    else if (d :: ds).all (·.entity == d.entity) then .unique d
    else .ambiguous (d :: ds)

theorem classify_singleton_nonfunction (d : Decl) (h : ¬d.isFunction) :
    classify [d] = .unique d := by
  simp [classify, h]

theorem classify_notFound_iff_empty {ds : List Decl} : classify ds = .notFound ↔ ds.isEmpty := by
  cases ds with
  | nil => simp [classify]
  | cons d ds =>
    constructor
    · intro h
      rcases ds with _ | ⟨d', ds'⟩
      · simp only [classify] at h; split at h <;> simp at h
      · simp only [classify] at h
        split at h
        · simp at h
        · split at h <;> simp at h
    · intro h; exact absurd h (by simp)

theorem classify_single_function (d : Decl) (h : d.isFunction) :
    classify [d] = .overloadSet [d] := by
  simp [classify, h]

/-- Unqualified name lookup ([basic.lookup.unqual]/2, [namespace.udir]/3) of
`n` from a block scope in namespace `start` with block-local declarations
`locals` and block using-directives `blockUdirs`. In each scope `S` along the
chain the search includes the declarations of `S` and the declarations of every
namespace nominated by an active using-directive that `S` contains. If nothing
is found the search continues in the parent scope. -/
def unqualifiedLookup (p : Program) (locals : List Decl) (blockUdirs : List Nat)
    (start : Nat) (n : String) : LookupResult :=
  let own := locals.filter (·.name == n)
  if !own.isEmpty then classify own
  else
    let rec go : Nat → List Nat → Nat → LookupResult
      | 0, _, _ => .notFound
      | fuel + 1, inner, x =>
        let targets := (p.activeTargets (inner ++ [x]) blockUdirs).filter (p.contains x) |>.eraseDups
        let found := p.namedIn x n ++ targets.flatMap (fun t => p.namedIn t n)
        if found.isEmpty then
          match (p.ns x).parent with
          | some par => go fuel (x :: inner) par
          | none => .notFound
        else classify found
    go p.length [] start

/-- Position of the first occurrence of `a` in the list (its length if
absent); structurally recursive, so it evaluates on literal lists. -/
def indexOfStruct [BEq α] (a : α) : List α → Nat
  | [] => 0
  | b :: bs => if a == b then 0 else (indexOfStruct a bs) + 1

/-! ## Overload resolution, first approximation ([over.match]) -/

/-- Rank of passing an argument of fundamental type `arg` for a parameter of
type `q` ([over.ics.rank], first cut): `0` for an exact match, `1` for an
integral or floating-point conversion, `none` if the parameter is not a
candidate for that argument at all. -/
def convRank (arg : Fundamental) (q : QualType) : Option Nat :=
  match q.ty with
  | .fundamental f =>
    if f = arg then some 0
    else if (f.isIntegral && arg.isIntegral) || (f.isFloatingPoint && arg.isFloatingPoint) then some 1
    else none
  | _ => none

/-- Outcome of overload resolution over a set of candidate functions. -/
inductive OverloadResult where
  /-- No viable function. -/
  | noMatch
  /-- A unique best match. -/
  | selected (d : Decl)
  /-- Two or more best matches: the call is ill-formed ([over.match.best]). -/
  | ambiguous (ds : List Decl)

/-- Overload resolution over `cands` for a call with arguments of types
`args` ([over.match.viable], [over.match.best], first cut): a candidate is
viable if it has one parameter per argument and every argument converts
(ranked by `convRank`); the best candidates are those with least total rank. -/
def resolveOverloaded (cands : List Decl) (args : List Fundamental) : OverloadResult :=
  let rankOf (d : Decl) : Option Nat :=
    if d.params.length != args.length then none
    else if d.isGenericTemplate then some args.length
    else (d.params.zip args).foldl (fun acc (q, a) =>
      match acc, convRank a (.mk {} q) with
      | some s, some r => some (s + r)
      | _, _ => none) (some 0)
  let viable := cands.map (fun d => (d, rankOf d)) |>.filterMap
    (fun (d, r) => r.map (fun r => (d, r)))
  if viable.isEmpty then .noMatch
  else
    let best := (viable.map Prod.snd).foldl min (viable.head!).2
    let bests := (viable.filter (·.2 = best)).map Prod.fst
    if bests.length = 1 then .selected bests.head! else .ambiguous bests

end CppStd.Declarations.Part04

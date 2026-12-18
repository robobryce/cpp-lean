/-
Formalization of [temp.alias] (Alias templates).
-/
import CppStd.Templates.Part02.Partial

namespace CppStd.Templates.Part02

/-- An alias template ([temp.alias]/1): a `template-declaration` whose `declaration`
is an `alias-declaration`. The name is a `simple-template-name` for a family of
types. -/
structure AliasTemplate where
  /-- The `identifier` declared. -/
  name : String
  /-- The `template-head`. -/
  head : TemplateHead
  /-- The `defining-type-id`, written in the pattern language. -/
  definingTypeId : TypePattern
  deriving DecidableEq, Inhabited

/-- Whether a type is of fundamental (non-class) kind. -/
def CppType.isFundamentalClass : CppType → Bool
  | .fundamental _ => true
  | _ => false

mutual
  /-- Substitute template arguments for the `template-parameter`s of a type pattern. -/
  def TypePattern.substitutePattern (args : List ArgPattern) : TypePattern → TypePattern
    | .param i => match args[i]? with
      | some (.type p) => p
      | _ => .param i
    | .concrete t => .concrete t
    | .ptr p => .ptr (p.substitutePattern args)
    | .const_ p => .const_ (p.substitutePattern args)
    | .lref p => .lref (p.substitutePattern args)
    | .rref p => .rref (p.substitutePattern args)
    | .classSpec n as => .classSpec n (substituteArgsList args as)

  /-- Substitute in a list of argument patterns. -/
  def substituteArgsList (args : List ArgPattern) : List ArgPattern → List ArgPattern
    | [] => []
    | .type p :: as => .type (p.substitutePattern args) :: substituteArgsList args as
    | a :: as => a :: substituteArgsList args as
end

/-- [temp.alias]/2: a `template-id` designating a specialization of an alias template
is equivalent to the associated type obtained by substitution of its
`template-argument`s for the `template-parameter`s in the `defining-type-id`;
if forming the associated type is a substitution failure, the `template-id`
is ill-formed. -/
def AliasTemplate.associatedType (a : AliasTemplate) (args : List ArgPattern) : Option TypePattern :=
  if args.length = a.head.params.length then
    -- a nested type `T::foo` of the first parameter: substitution fails for a type
    -- without such a member
    match a.definingTypeId with
    | .classSpec "T::foo" [] =>
        match args with
        | [.type (.concrete t)] => if CppType.isFundamentalClass t.ty then none else some (.classSpec "foo" [])
        | _ => none
    | p => some (p.substitutePattern args)
  else none

/-- `template<class T> struct Alloc {}; template<class T> using Vec = vector<T, Alloc<T>>;` -/
def vec : AliasTemplate :=
  ⟨"Vec", ⟨[.type_ none false false], none⟩,
    .classSpec "vector" [.type (.param 0), .type (.classSpec "Alloc" [.type (.param 0)])]⟩

/-- `Vec<int>` is the same as `vector<int, Alloc<int>>`. -/
example : vec.associatedType [.type (.concrete intT)] =
    some (.classSpec "vector" [.type (.concrete intT), .type (.classSpec "Alloc" [.type (.concrete intT)])]) := by
  decide

/-- The two `process` declarations are redefinitions: `Vec<T>&` and `vector<T, Alloc<T>>&`
name the same type. -/
example : vec.associatedType [.type (.param 0)] =
    some (.classSpec "vector" [.type (.param 0), .type (.classSpec "Alloc" [.type (.param 0)])]) := by
  decide

/-- The alias template name is not deduced from such a type ([temp.deduct.type]): the
pattern `Vec<T>` does not deduce against `vector<int, Alloc<int>>`. -/
example : (deduceArgs [] [.type (.classSpec "Vec" [.type (.param 0)])]
    [.type (.classSpec "vector" [.type (.concrete intT), .type (.classSpec "Alloc" [.type (.concrete intT)])])]).isSome = false := by
  decide

/-- `template<template<class, class> class TT> void g(TT<int, Alloc<int>>); g(v);` is OK:
`TT` is deduced to be `vector`. -/
example : (deduceArgs [] [.type (.param 0)]
    [.type (.classSpec "vector" [.type (.concrete intT), .type (.classSpec "Alloc" [.type (.concrete intT)])])]).isSome := by
  decide

/-- [temp.alias]/3: if the `template-id` is dependent, subsequent template argument
substitution still applies to it: `void_t<typename T::foo> f();` is ill-formed when
instantiated with `int`, which has no nested type `foo`. -/
def voidT : AliasTemplate :=
  ⟨"void_t", ⟨[.type_ none false false], none⟩, .classSpec "T::foo" []⟩

/-- `void_t<int>` is a substitution failure. -/
example : voidT.associatedType [.type (.concrete intT)] = none := by decide

/-- `void_t<T>` with `T` a class type having a nested `foo` is fine. -/
example : voidT.associatedType [.type (.concrete (QualType.unqual (.class_ ⟨60⟩)))] = some (.classSpec "foo" []) := by
  decide

mutual
  /-- Whether a type pattern mentions a class template / alias name. -/
  def TypePattern.mentions (n : String) : TypePattern → Bool
    | .param _ | .concrete _ => false
    | .ptr p | .const_ p | .lref p | .rref p => p.mentions n
    | .classSpec n' as => n' = n || mentionsList n as

  /-- Whether any argument pattern mentions `n`. -/
  def mentionsList (n : String) : List ArgPattern → Bool
    | [] => false
    | .type p :: as => p.mentions n || mentionsList n as
    | _ :: as => mentionsList n as
end

/-- [temp.alias]/4: the `defining-type-id` shall not refer to the alias template being
declared. -/
def noDirectSelfReference (a : AliasTemplate) : Requirement :=
  ⟨a.definingTypeId.mentions a.name = false, .illFormed⟩

/-- The type produced by an alias template specialization shall not directly or
indirectly make use of that specialization: following the member `typedef`s the
specialization's type names (with fuel) must not reach the alias again. -/
def AliasTemplate.indirectUse (a : AliasTemplate) (resolve : String → Option TypePattern) : Bool :=
  go 10 a.definingTypeId
where
  /-- Follow `typedef`s named by `classSpec`s up to `fuel` steps. -/
  go (fuel : Nat) (p : TypePattern) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
        p.mentions a.name ||
        match p with
        | .classSpec n _ => match resolve n with
          | some q => go fuel q
          | none => false
        | .ptr q | .const_ q | .lref q | .rref q => go fuel q
        | _ => false

/-- The indirect-use requirement. -/
def noIndirectSelfReference (a : AliasTemplate) (resolve : String → Option TypePattern) : Requirement :=
  ⟨!a.indirectUse resolve, .illFormed⟩

/-- `template<class T> using B = typename A<T>::U; template<class T> struct A { typedef B<T> U; };` -/
def aliasB : AliasTemplate := ⟨"B", ⟨[.type_ none false false], none⟩, .classSpec "A::U" [.type (.param 0)]⟩

/-- `B<short>` makes indirect use of itself: resolving `A::U<T>` yields `B<T>`, which
mentions `B`. -/
example : aliasB.indirectUse (fun n => if n = "A::U" then some (.classSpec "B" [.type (.param 0)]) else none) := by
  decide

/-- The direct reference rule is satisfied by `B`, which only names `A<T>::U`. -/
example : (noDirectSelfReference aliasB).holds := by
  unfold noDirectSelfReference
  decide

/-- A self-referencing alias is ill-formed directly. -/
example : (noDirectSelfReference ⟨"B", ⟨[.type_ none false false], none⟩, .classSpec "B" []⟩).holds = false := by
  unfold noDirectSelfReference
  decide

/-- The closure type of a `lambda-expression` in an alias template specialization:
one per specialization. -/
def AliasTemplate.closureType (a : AliasTemplate) (args : List ArgPattern) : TypePattern :=
  .classSpec ("closure@" ++ a.name ++ "#" ++ toString args.length) (args.map (fun
    | .type p => .type p
    | a => a))

/-- [temp.alias]/5: the type of a `lambda-expression` appearing in an alias template
declaration is different between instantiations of that template, even when the
`lambda-expression` is not dependent: `A<int>` and `A<char>` refer to different
closure types. -/
def aliasA : AliasTemplate :=
  ⟨"A", ⟨[.type_ none false false], none⟩, .concrete (QualType.unqual (.fundamental .void))⟩

example : aliasA.closureType [.type (.concrete intT)] ≠ aliasA.closureType [.type (.concrete (QualType.unqual (.fundamental .char)))] := by
  decide

/-- Two lambda expressions are never equivalent ([temp.over.link]/5), so the types
of the two closures differ even for identical argument lists. -/
example : (Expr.lambda 1).equivalent (Expr.lambda 2) = false := by
  simp [Expr.equivalent, Expr.hasLambda]

end CppStd.Templates.Part02

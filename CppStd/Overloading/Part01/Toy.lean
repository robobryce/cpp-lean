import CppStd.Overloading.Part01.Resolve
/-!
# A local model of the conversion-sequence oracle
The implicit conversion sequences of [over.best.ics] and the comparison of
[over.match.best] are owned by other subclauses. To exercise the definitions of
this unit on the draft's examples, this file supplies a crude executable
`Oracles` instance: a conversion sequence is ranked as an identity match, a
standard conversion, a user-defined conversion or an ellipsis match, and a
candidate is better than another when it matches every argument at least as
well and some argument strictly better. The model is only used for examples
and is not a formalization of [over.ics.*].
-/
namespace CppStd.Overloading.Part01
/-- The conversion sequences of the local model, in order of decreasing
quality ([over.ics.rank]). -/
inductive ToyICS where
  /-- Identity conversion or direct reference binding. -/
  | identity
  /-- A standard conversion (promotion or conversion). -/
  | standard
  /-- A user-defined conversion. -/
  | userDefined
  /-- Matches the ellipsis. -/
  | ellipsis
  deriving DecidableEq, Repr, Ord, Inhabited
/-- Quality of a sequence: smaller is better. -/
def ToyICS.rank : ToyICS → Nat
  | .identity => 0
  | .standard => 1
  | .userDefined => 2
  | .ellipsis => 3
/-- Whether the restriction on a parameter forbids the sequence. -/
def ToyICS.allowed (r : ConversionRestriction) (s : ToyICS) : Bool :=
  match r, s with
  | .all, _ => true
  | .noUserDefined, .userDefined => false
  | .standardOnly, .userDefined => false
  | .noUserDefined, .ellipsis => false
  | .standardOnly, .ellipsis => false
  | _, _ => true
/-- The conversion sequence of the local model from an argument to a
parameter, or `none` if there is none. Reference binding follows the rules
of [over.ics.ref] for non-class types: an lvalue reference to non-`const`
does not bind an rvalue (unless the parameter is the implicit object
parameter of a function without a ref-qualifier, [over.match.funcs.general]/5)
and an rvalue reference does not bind an lvalue. -/
def toyConversion (a : Argument) (p : Param) : Option ToyICS :=
  if p.matchesAnyObject then some .identity
  else match p.type.ty with
  | .reference kind r =>
      let ty := r.ty
      let types := a.type.ty == ty || (a.type.ty.isClass && r.ty.isClass && a.type.cv.const)
      if kind == .lvalue then
        if a.category.isRvalue && !(r.cv.const || p.unqualifiedObjectParam) then none
        else if types then some .identity else none
      else
        if a.category.isRvalue && a.type.ty == ty then some .identity else none
  | _ =>
      if a.type.ty == p.type.ty then some .identity
      else if a.type.ty.isArithmetic && p.type.ty.isArithmetic then some .standard
      else if a.type.ty.isClass || p.type.ty.isClass then some .userDefined
      else none
/-- `toyBetter ics c d args`: `c` matches every argument at least as well as
`d` and some argument strictly better ([over.match.best], without
tie-breakers). -/
def toyBetter (ics : Argument → Param → Option ToyICS) (ell : ToyICS)
    (c d : Candidate) (args : List Argument) : Bool :=
  let m := args.length
  let conv (c : Candidate) (i : Nat) : Option ToyICS :=
    match (truncatedParams m c)[i]? with
    | some p => ics (args[i]?.getD default) p
    | none => if c.variadic then some ell else none
  let rank (s : Option ToyICS) := s.map ToyICS.rank |>.getD 99
  let cs := (List.range m).map (conv c)
  let ds := (List.range m).map (conv d)
  ((List.range m).all fun i => rank (cs[i]?.getD none) ≤ rank (ds[i]?.getD none)) &&
    ((List.range m).any fun i => rank (cs[i]?.getD none) < rank (ds[i]?.getD none))

/-- The oracle's conversion function: the modelled sequence, if the
parameter's restriction allows it. -/
def toyICS (a : Argument) (p : Param) : Option ToyICS :=
  (toyConversion a p).filter (ToyICS.allowed p.restriction)

/-- The local model's oracle: sequences as above; candidates compared argument
by argument (a candidate with an ellipsis-matched argument is worse on that
argument than any real parameter); every candidate satisfies its constraints
and is accessible. -/
def toyOracles : Oracles ToyICS where
  ics := toyICS
  ellipsis := .ellipsis
  satisfied := fun _ => true
  accessible := fun _ => true
  userDefinedConversions := fun s => if s == .userDefined then 1 else 0
  better := toyBetter toyICS .ellipsis

/-! ## Shorthand for the examples -/
/-- `int`. -/
def intT : QualType := .unqual (.fundamental .int)
/-- `double`. -/
def doubleT : QualType := .unqual (.fundamental .double)
/-- `bool`. -/
def boolT : QualType := .unqual (.fundamental .bool)
/-- `const char*`. -/
def ccharPtrT : QualType := .unqual (.pointer (.mk CV.c (.fundamental .char)))
/-- A non-member function candidate with the given name and parameter types. -/
def fn (id : Nat) (name : String) (ps : List QualType) : Candidate :=
  { id := id, fn := { name := name, params := ps }, params := ps.map Param.ofType }
/-- Resolves a call of candidates `cs` with arguments `args` and returns the
name of the selected candidate, or `"?"` if resolution fails. -/
def resolveName (cs : List Candidate) (args : List Argument) : String :=
  (resolve toyOracles ⟨.callDesignated, cs, args⟩).map (·.name) |>.getD "?"
/-- The names of the viable candidates. -/
def viableNames (cs : List Candidate) (args : List Argument) : List String :=
  (viableSet toyOracles cs args).map (·.name)

namespace CppStd.Overloading.Part01
/-- [over.pre]/2 example: `double abs(double); int abs(int);` -/
def absInt : Candidate := fn 1 "abs(int)" [intT]
def absDouble : Candidate := fn 2 "abs(double)" [doubleT]
-- `abs(1)` calls `abs(int)`: an identity match beats a floating-integral
-- conversion; `abs(1.0)` calls `abs(double)`.
#guard resolveName [absInt, absDouble] [prval intT] == "abs(int)"
#guard resolveName [absInt, absDouble] [prval doubleT] == "abs(double)"
-- [over.match.general]/3: two equally good candidates are ambiguous.
#guard resolveName [absInt, fn 3 "abs(int) duplicate" [intT]] [prval intT] == "?"
#guard viableNames [absInt, absDouble] [prval intT] == ["abs(int)", "abs(double)"]

end CppStd.Overloading.Part01

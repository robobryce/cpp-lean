import CppStd.Declarations.Part03.GeneralSem

/-!
# Aggregate initialization ([dcl.init.aggr])

Appertainment of `initializer-clause`s to elements ([dcl.init.aggr]/16),
including brace elision, is an executable algorithm; the explicitly
initialized elements ([dcl.init.aggr]/4) and the initialization of every
element ([dcl.init.aggr]/6–8, /20) are computed from its result.
-/

namespace CppStd.Declarations.Part03

/-- Whether an `Except` is an error. -/
def Except.isError (e : Except String α) : Bool := e matches .error _

instance [BEq α] : BEq (Except String α) :=
  ⟨fun a b =>
    match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false⟩

/-! ## Appertainment ([dcl.init.aggr]/16) -/

/-- State of the appertainment analysis: the next top-level element index and
the stack of elements of subaggregates that have been expanded (most recently
expanded first), each with its path from the aggregate being initialized. -/
structure AssignState where
  next : Nat := 0
  pending : List (List Nat × Element) := []
  deriving Repr

/-- The next aggregate element: the most recently expanded subaggregate
element, or the next element of the aggregate being initialized. -/
def nextElement (tbl : ClassTable) (T : InitType) (s : AssignState) :
    Option (Element × List Nat × AssignState) :=
  match s.pending with
  | (p, e) :: rest => some (e, p, ⟨s.next, rest⟩)
  | [] => (T.elementAt tbl s.next).map fun e => (e, [s.next], ⟨s.next + 1, []⟩)

/-- Nesting depth of a type, bounding the number of subaggregate expansions a
single clause can trigger. -/
def InitType.depth : InitType → Nat
  | .array e _ => 1 + e.depth
  | .initList e => 1 + e.depth
  | .class_ _ _ subs => 1 + (subs.map (·.depth)).foldl max 0
  | _ => 0

/-- [dcl.init.aggr]/16: an `initializer-clause` appertains to the
corresponding aggregate element if the element is not an aggregate, or the
clause begins with a left brace, or the clause is an expression and an
implicit conversion sequence can be formed converting it to the element's
type, or the element is an aggregate that itself has no aggregate elements. -/
def appertains (tbl : ClassTable) (conv : Conversions) (c : InitClause) (e : Element) : Bool :=
  !e.ty.isAggregate tbl || c.beginsWithBrace ||
    (match c with
      | .expr x _ => conv.implicitConv x e.ty
      | .braced _ => false) ||
    e.ty.isAggregateWithoutElements tbl

/-- Assign one clause: otherwise the aggregate element is an aggregate and
that subaggregate is replaced in the list of aggregate elements by the
sequence of its own aggregate elements, and the analysis resumes with the
first such element and the same clause. -/
def assignStep (tbl : ClassTable) (conv : Conversions) (T : InitType) :
    Nat → AssignState → InitClause → Except String (List Nat × AssignState)
  | 0, _, _ => .error "initializer clause does not appertain to any element"
  | fuel + 1, s, c =>
      match nextElement tbl T s with
      | none => .error "too many initializers"
      | some (e, p, s') =>
        if appertains tbl conv c e then .ok (p, s')
        else
          let sub := ((e.ty.elementList? tbl).getD []).zipIdx.map fun (el, i) => (p ++ [i], el)
          assignStep tbl conv T fuel ⟨s'.next, sub ++ s'.pending⟩ c

/-- Appertainment of a sequence of clauses to elements of `T`: each clause
with the path of the element it appertains to. -/
def assignClauses (tbl : ClassTable) (conv : Conversions) (T : InitType) :
    AssignState → List InitClause → Except String (List (List Nat × InitClause) × AssignState)
  | _, [] => .ok ([], {})
  | s, c :: cs =>
      match assignStep tbl conv T (T.depth + 1) s c with
      | .error msg => .error msg
      | .ok (p, s') =>
          match assignClauses tbl conv T s' cs with
          | .error msg => .error msg
          | .ok (rest, s'') => .ok ((p, c) :: rest, s'')

/-- The element of `T` at a path of element indices. -/
def elementAtPath (tbl : ClassTable) (T : InitType) : List Nat → Option Element
  | [] => none
  | i :: rest =>
      (T.elementAt tbl i) >>= fun e =>
      if rest.isEmpty then some e else elementAtPath tbl e.ty rest

/-- [dcl.init.aggr]/15 note: if an initializer is itself an initializer list
whose clause appertains to a subaggregate element, the element is
list-initialized by that clause; this resolves such clauses into the clauses
appertaining to the subaggregate's own elements, giving for each leaf element
the clause that initializes it. Empty braced lists and designated lists are kept
as they are. -/
def flattenClauses (tbl : ClassTable) (conv : Conversions) (T : InitType) :
    Nat → List (List Nat × InitClause) → Except String (List (List Nat × InitClause))
  | _, [] => .ok []
  | 0, _ => .error "initializer list nested too deeply"
  | fuel + 1, (p, .braced b) :: rest =>
      if b.numElements == 0 then
        match flattenClauses tbl conv T fuel rest with
        | .error msg => .error msg
        | .ok r => .ok ((p, .braced b) :: r)
      else
        match elementAtPath tbl T p with
        | some e =>
            if e.ty.isAggregate tbl then
              match assignClauses tbl conv e.ty {} b.initListClauses with
              | .error msg => .error msg
              | .ok (inner, _) =>
                  match flattenClauses tbl conv T fuel (inner.map (fun (q, c) => (p ++ q, c)) ++ rest) with
                  | .error msg => .error msg
                  | .ok r => .ok r
            else
              match flattenClauses tbl conv T fuel rest with
              | .error msg => .error msg
              | .ok r => .ok ((p, .braced b) :: r)
        | none => .error "no element at path"
  | fuel + 1, (p, c) :: rest =>
      match flattenClauses tbl conv T fuel rest with
      | .error msg => .error msg
      | .ok r => .ok ((p, c) :: r)

/-! ## Explicitly initialized elements ([dcl.init.aggr]/4) -/

/-- The result of analyzing an initializer list for aggregate `T`. -/
structure AggregateAnalysis where
  /-- Clauses of the `initializer-list` part with the path of the leaf
  element each appertains to. -/
  fromList : List (List Nat × InitClause)
  /-- Designated clauses with the index of the associated element of the
  designated member. -/
  designated : List (String × Nat × InitClause)
  /-- The explicitly initialized elements of the aggregate. -/
  explicit : List Nat
  deriving Repr

/-- Whether the designated clauses are in non-decreasing order of their
associated elements ([dcl.init.list]/3). -/
def designatedOrderOK (ds : List (String × Nat × InitClause)) : Bool :=
  match ds with
  | [] => true
  | _ :: rest => (ds.zip rest).all fun (a, b) => a.2.1 <= b.2.1

/-- The explicitly initialized elements: the elements containing a leaf
path's first index. -/
def heads (ps : List (List Nat)) : List Nat := (ps.filterMap (·.head?)).eraseDups

/-- Analyze the initializer list `b` for the aggregate `T`
([dcl.init.aggr]/4): designated members are looked up, the clauses of an
`initializer-list` are appertained (and shall appertain to direct base class
subobjects when a `designated-initializer-list` follows), and the explicitly
initialized elements are determined; an element explicitly initialized both
ways makes the program ill-formed. -/
def analyzeAggregate (tbl : ClassTable) (conv : Conversions) (T : InitType) (b : BracedInitList) :
    Except String AggregateAnalysis :=
  if !T.isAggregate tbl then .error "not an aggregate"
  else
    let designated : Except String (List (String × Nat × InitClause)) :=
      if b.hasDesignated then
        match T.classId? with
        | none => .error "designated-initializer-list for a non-class"
        | some C =>
            b.designatedClauses.foldlM (fun acc d =>
              match tbl.designate C d.name with
              | .ok i => .ok (acc ++ [(d.name, i, d.init)])
              | .notFound => .error s!"no member {d.name}"
              | .ambiguous => .error s!"ambiguous designator {d.name}"
              | .notAggregateBase => .error s!"{d.name} found in a non-aggregate base") []
      else .ok []
    match designated with
    | .error msg => .error msg
    | .ok des =>
        match assignClauses tbl conv T {} b.initListClauses with
        | .error msg => .error msg
        | .ok (assigned, _) =>
            if b.hasDesignated &&
                !assigned.all fun (p, _) => p.length == 1 &&
                  (elementAtPath tbl T p).all (·.desc.isBase) then
              .error "initializer-clause appertains to a non-static data member"
            else
              match flattenClauses tbl conv T ((assigned.length + 1) * 4 ^ (T.depth + 1)) assigned with
              | .error msg => .error msg
              | .ok flat =>
                  let expList := heads (flat.map (·.1))
                  let expDes := des.map (·.2.1)
                  if expList.any (· ∈ expDes) then
                    .error "element initialized both per initializer-list and designated-initializer-list"
                  else .ok ⟨flat, des, (expList ++ expDes).eraseDups⟩

/-! ## Initialization of the elements ([dcl.init.aggr]/6–8, /20) -/

/-- How one element of an aggregate is initialized. -/
inductive ElementInit where
  /-- Copy-initialized from the `initializer-clause` appertaining to it. -/
  | fromClause (c : InitClause)
  /-- Copy-initialized from a brace-enclosed `initializer-list` consisting of
  all the clauses appertaining to subobjects of the element, in order. -/
  | fromBracedSublist (cs : List InitClause)
  /-- Initialized with the `brace-or-equal-initializer` of the designated
  clause for this non-static data member. -/
  | fromDesignated (c : InitClause)
  /-- A base class subobject copy-initialized from a brace-enclosed
  `designated-initializer-list` of all the designated clauses whose associated
  element it is. -/
  | fromDesignatedSublist (ds : List DesignatedClause)
  /-- An anonymous union member initialized by `{ D }` where `D` is the
  designated clause whose associated element it is. -/
  | fromDesignatedAnon (d : DesignatedClause)
  /-- Initialized from its default member initializer. -/
  | fromDMI (c : InitClause)
  /-- Copy-initialized from an empty initializer list. -/
  | fromEmptyList
  /-- A reference element without default member initializer: ill-formed. -/
  | illFormedRef
  deriving Repr, BEq

/-- Whether the element's initialization is possible: a clause appertaining
directly to the element must be convertible to the element's type. -/
def elementInitPossible (conv : Conversions) (e : Element) : ElementInit → Bool
  | .fromClause (.expr x _) => conv.implicitConv x e.ty
  | _ => true

/-- Aggregate initialization of `T` with the braced-init-list `b`
([dcl.init.aggr]): for each element of `T` (a finite aggregate), how it is
initialized. A union shall not have more than one explicitly initialized
element ([dcl.init.aggr]/20); if the aggregate is a union and the initializer
list is empty, the member with a default member initializer, if any, is
initialized from it, otherwise the first member ([dcl.init.aggr]/7). -/
def aggrInit (tbl : ClassTable) (conv : Conversions) (T : InitType) (b : BracedInitList) :
    Except String (List (Nat × ElementInit)) :=
  match analyzeAggregate tbl conv T b with
  | .error msg => .error msg
  | .ok a =>
      let els := (T.elementList? tbl).getD []
      let isUnion := match T with
        | .class_ _ i _ => (tbl i).isUnion
        | _ => false
      if isUnion && a.explicit.length > 1 then .error "more than one explicitly initialized element of a union"
      else if isUnion && b.numElements == 0 then
        let withDMI := els.find? fun e => e.desc.dmi.isSome
        match withDMI with
        | some e =>
            match e.desc.dmi with
            | some c => .ok [(e.index, .fromDMI c)]
            | none => .ok []
        | none =>
            match els with
            | e :: _ => .ok [(e.index, .fromEmptyList)]
            | [] => .ok []
      else
        let plan : Element → Option ElementInit := fun e =>
          if e.index ∈ a.explicit then
            if a.designated.any (·.2.1 == e.index) then
              let ds := a.designated.filter (·.2.1 == e.index)
              if e.desc.isAnonymousUnion then
                if ds.length == 1 then
                  match ds with
                  | [(n, _, c)] => some (.fromDesignatedAnon ⟨n, c⟩)
                  | _ => none
                else none
              else if e.desc.isBase then
                some (.fromDesignatedSublist (ds.map fun (n, _, c) => ⟨n, c⟩))
              else
                match ds with
                | [(_, _, c)] => some (.fromDesignated c)
                | _ => none
            else
              let direct := a.fromList.filter fun (p, _) => p == [e.index]
              let nested := a.fromList.filter fun (p, _) => p.head? == some e.index && p.length > 1
              match direct, nested with
              | [(p, c)], [] => if p == [e.index] then some (.fromClause c) else none
              | [], _ :: _ => some (.fromBracedSublist (nested.map (·.2)))
              | _, _ => none
          else
            match e.desc.dmi with
            | some c => some (.fromDMI c)
            | none => if e.ty.isReference then some .illFormedRef else some .fromEmptyList
        let plan' : Element → Option ElementInit := fun e =>
          if isUnion && e.index ∉ a.explicit then none else plan e
        match els.all fun e => (plan' e).all (elementInitPossible conv e) with
        | false => .error "element cannot be initialized"
        | true =>
            let result := els.filterMap fun e => (plan' e).map (e.index, ·)
            if els.all fun e => (plan' e).all (elementInitPossible conv e) then
              .ok result
            else .error "no conversion for an element initializer"
